/-!
# Executable prototype of Layer 2, stage 2a (signature level)

Implements `docs/layer2-spec.md` §1–§4 and the open-record operations of §5.1 that the examples
use (`remove`, `ext`), as plain programs tested with `#guard` (`ProtoRowsTests.lean`).
Independent of the de Bruijn development and of the Layer 1 prototype.

Simplifications, all on purpose for a prototype:
* named variables; substitution is capture-avoiding and functor subtyping renames binders apart
  (P2.1), with fresh names made by priming (`a`, `a'`, `a''`, …);
* matching finds type witnesses **by lookup only** (rooted types); unrooted types, which Layer 1
  solves by unification (`layer1-spec.md` §7.3), are reported as unsupported;
* no `[= Ξ]` components, no `∃ρ` and no row components (stage 2b).
-/

namespace RowModules.ProtoRows

/-! ## Semantic objects (§1) -/

inductive Ty where
  | var : String → Ty
  | base : String → Ty
  | arr : Ty → Ty → Ty
  deriving BEq, Inhabited, Repr

/-- Signatures and rows in one type. A record `str fs t` has named fields `fs` and a tail `t`,
which is `nil` (closed), `rvar ρ` (`..ρ`) or another `str` (a nested row `..(r)`). -/
inductive Sig where
  | val : Ty → Sig
  | typ : Ty → Sig
  | str : List (String × Sig) → Sig → Sig
  | nil : Sig
  | rvar : String → Sig
  /-- `[= r]`: a row component (stage 2b, D7). `r` is a row, written as a record `str fs t`;
  the component is abstract when `r = ..ρ`. -/
  | rcomp : Sig → Sig
  /-- `∀ᾱ ρ̄. P ⇒ Σ → ∃β̄. Σ'`; the lacks constraints `P` are attached to the row variables. -/
  | fct : List String → List (String × List String) → Sig → List String → Sig → Sig
  deriving Inhabited

abbrev Fields := List (String × Sig)

/-- Rigid variables and lacks constraints in scope. -/
structure Ctx where
  tvars : List String := []
  rows : List (String × List String) := []
  /-- **D8:** row witnesses in functor subtyping, tried when the exact remainder fails.
  The default `3` is the specified rule. `0`: exact remainder only (the rule before D8). `1`: option 1, width-sub-remainders (subsets of the
  named fields, with or without the tail). `2`: option 1′, as 1, but a kept field may also take a
  component that the target functor puts at that label next to one of its own row variables.
  `3`: option 1″, the witness computed from its bounds (`collect`, `solveRow`); decided. -/
  fctSearch : Nat := 3

def ok {α} (r : Except String α) : Bool := match r with | .ok _ => true | .error _ => false

def err {α} (r : Except String α) : String := match r with | .ok _ => "ok" | .error e => e

def Ty.toStr : Ty → String
  | .var a => a
  | .base b => b
  | .arr a b =>
    let l := match a with | .arr .. => s!"({a.toStr})" | _ => a.toStr
    s!"{l} → {b.toStr}"

def sortFields (fs : Fields) : Fields :=
  (fs.toArray.qsort fun a b => decide (a.1 < b.1)).toList

def tailSig : Option String → Sig
  | some ρ => .rvar ρ
  | none => .nil

/-! ## Flat view (§1) -/

/-- `⌊r⌋ = (F, t)`. Fails on duplicate labels (also across nested tails) and on non-records. -/
partial def Sig.flat : Sig → Except String (Fields × Option String)
  | .nil => pure ([], none)
  | .rvar ρ => pure ([], some ρ)
  | .str fs t => do
    let (fs', t') ← t.flat
    let all := fs ++ fs'
    for (l, _) in all do
      if (all.filter (·.1 == l)).length > 1 then throw s!"duplicate label `{l}`"
    pure (all, t')
  | _ => throw "not a structure"

/-- Canonical printing: records flattened, labels sorted. Used to compare results. -/
partial def Sig.toStr : Sig → String
  | .val t => s!"[{t.toStr}]"
  | .typ t => s!"[= {t.toStr}]"
  | .fct as rs d bs c =>
    let q := as ++ rs.map fun (ρ, L) => s!"{ρ}#{L}"
    s!"∀{q}. {d.toStr} → ∃{bs}. {c.toStr}"
  | .rcomp r => s!"[= {r.toStr}]"
  | s => match s.flat with
    | .ok (fs, t) =>
      let parts := (sortFields fs).map (fun (l, c) => s!"{l} : {c.toStr}") ++
        (match t with | some ρ => [s!"..{ρ}"] | none => [])
      "{" ++ ", ".intercalate parts ++ "}"
    | .error e => s!"<{e}>"

/-! ## Substitution (§1): rows nest (`..ρ` becomes `..(r)`) -/

def Ty.subst (θ : List (String × Ty)) : Ty → Ty
  | .var a => (θ.lookup a).getD (.var a)
  | .base b => .base b
  | .arr a b => .arr (a.subst θ) (b.subst θ)

def Ty.fv : Ty → List String
  | .var a => [a]
  | .base _ => []
  | .arr a b => a.fv ++ b.fv

/-- Free type variables. -/
partial def Sig.ftv : Sig → List String
  | .val t | .typ t => t.fv
  | .rcomp r => r.ftv
  | .str fs t => fs.flatMap (·.2.ftv) ++ t.ftv
  | .nil | .rvar _ => []
  | .fct as _ d bs c =>
    (d.ftv.filter (!as.contains ·)) ++ (c.ftv.filter fun a => !as.contains a && !bs.contains a)

/-- Free row variables. -/
partial def Sig.frv : Sig → List String
  | .val _ | .typ _ | .nil => []
  | .rvar ρ => [ρ]
  | .rcomp r => r.frv
  | .str fs t => fs.flatMap (·.2.frv) ++ t.frv
  | .fct _ rs d _ c => (d.frv ++ c.frv).filter fun ρ => !(rs.map (·.1)).contains ρ

/-- The first of `x`, `x'`, `x''`, … not in `avoid`. -/
partial def fresh (avoid : List String) (x : String) : String :=
  if avoid.contains x then fresh avoid (x ++ "'") else x

/-- Rename each name in `xs` that is in `clash` to a fresh one, avoiding `clash`, `avoid` and the
other names; returns the new names and the renaming (only the changed names). -/
def freshen (clash avoid xs : List String) : List String × List (String × String) :=
  xs.foldl (fun (acc, ren) x =>
    let x' := if clash.contains x then fresh (clash ++ avoid ++ acc ++ xs) x else x
    (acc ++ [x'], if x' == x then ren else ren ++ [(x, x')])) ([], [])

mutual

/-- Capture-avoiding simultaneous substitution of types θ and rows φ. Rows nest (§1). -/
partial def Sig.subst (θ : List (String × Ty)) (φ : List (String × Sig)) : Sig → Sig
  | .val t => .val (t.subst θ)
  | .typ t => .typ (t.subst θ)
  | .rcomp r => .rcomp (r.subst θ φ)
  | .str fs t => .str (fs.map fun (l, s) => (l, s.subst θ φ)) (t.subst θ φ)
  | .nil => .nil
  | .rvar ρ => match φ.lookup ρ with
    | some r => .str [] r
    | none => .rvar ρ
  | s@(.fct ..) =>
    let rangeT := θ.flatMap (·.2.fv) ++ φ.flatMap (·.2.ftv)
    let rangeR := φ.flatMap (·.2.frv)
    match s.renameBinders rangeT rangeR with
    | .fct as rs d bs c =>
      let θd := θ.filter fun p => !as.contains p.1
      let θc := θd.filter fun p => !bs.contains p.1
      let φ' := φ.filter fun p => !(rs.map (·.1)).contains p.1
      .fct as rs (d.subst θd φ') bs (c.subst θc φ')
    | s' => s'

/-- Rename the binders of a functor that occur in `clashT` (types) or `clashR` (rows). Fresh
names also avoid the functor's own free variables, so nothing free is captured. -/
partial def Sig.renameBinders (clashT clashR : List String) : Sig → Sig
  | s@(.fct as rs d bs c) =>
    let (as', renA) := freshen clashT (s.ftv ++ bs) as
    let (bs', renB) := freshen clashT (s.ftv ++ as') bs
    let (rns, renR) := freshen clashR s.frv (rs.map (·.1))
    if renA.isEmpty && renB.isEmpty && renR.isEmpty then .fct as rs d bs c else
    let tA := renA.map fun (x, y) => (x, Ty.var y)
    let tB := renB.map fun (x, y) => (x, Ty.var y)
    let r := renR.map fun (x, y) => (x, Sig.rvar y)
    .fct as' (rns.zip (rs.map (·.2))) (d.subst tA r) bs' (c.subst (tA ++ tB) r)
  | s => s

end

/-! ## Lacks entailment (§1) -/

def Ctx.lacks (Γ : Ctx) (ρ : String) (L : List String) : Bool :=
  let L' := (Γ.rows.filter (·.1 == ρ)).flatMap (·.2)
  L.all L'.contains

def rowLacks (Γ : Ctx) (r : Sig) (L : List String) : Except String Unit := do
  let (fs, t) ← r.flat
  for (l, _) in fs do
    if L.contains l then throw s!"the argument already has `{l}`"
  match t with
  | some ρ => unless Γ.lacks ρ L do throw s!"`{ρ}` is not known to lack {L}"
  | none => pure ()

/-! ## Paths and roots (§1) -/

def pathStr (p : List String) : String := ".".intercalate p

partial def Sig.lookupPath : Sig → List String → Option Sig
  | s, [] => some s
  | s, l :: p => match s.flat with
    | .ok (fs, _) => (fs.lookup l).bind (·.lookupPath p)
    | .error _ => none

/-- First tail root of ρ: pre-order, labels sorted, through records only. -/
partial def Sig.firstRoot (ρ : String) (s : Sig) : Option (List String) :=
  match s.flat with
  | .ok (fs, t) =>
    if t == some ρ then some []
    else (sortFields fs).findSome? fun (l, c) => (c.firstRoot ρ).map (l :: ·)
  | .error _ => none

/-- First component root of ρ (stage 2b): a path to a row component `[= r]` with `tail(r) = ρ`. -/
partial def Sig.compRoot (ρ : String) : Sig → Option (List String)
  | .rcomp r => match r.flat with
    | .ok (_, t) => if t == some ρ then some [] else none
    | .error _ => none
  | s => match s.flat with
    | .ok (fs, _) => (sortFields fs).findSome? fun (l, c) => (c.compRoot ρ).map (l :: ·)
    | .error _ => none

/-- The root matching uses (§1, D7 (c)): a component root if there is one, else a tail root. -/
def Sig.rowRoot (ρ : String) (s : Sig) : Option (List String) :=
  (s.compRoot ρ).orElse fun _ => s.firstRoot ρ

/-- Root of a type variable α: a path to `[= α]`. -/
partial def Sig.typeRoot (α : String) : Sig → Option (List String)
  | .typ (.var β) => if α == β then some [] else none
  | s => match s.flat with
    | .ok (fs, _) => (sortFields fs).findSome? fun (l, c) => (c.typeRoot α).map (l :: ·)
    | .error _ => none

/-! ## Well-formedness (§2) -/

def Ctx.scopeT (Γ : Ctx) (t : Ty) : Except String Unit := do
  for a in t.fv do
    unless Γ.tvars.contains a do throw s!"unbound type variable `{a}`"

partial def Sig.wf (Γ : Ctx) : Sig → Except String Unit
  | .val t | .typ t => Γ.scopeT t
  | .fct as rs d bs c => do
    let Γ' := { Γ with tvars := as ++ Γ.tvars, rows := rs ++ Γ.rows }
    d.wf Γ'
    c.wf { Γ' with tvars := bs ++ Γ'.tvars }
    for (ρ, _) in rs do
      if (d.rowRoot ρ).isNone then throw s!"row `{ρ}` is not rooted in the domain"
  | s@(.str _ _) => do
    let (fs, t) ← s.flat
    for (_, c) in fs do c.wf Γ
    match t with
    | some ρ =>
      unless Γ.rows.any (·.1 == ρ) do throw s!"unbound row variable `{ρ}`"
      let ls := fs.map (·.1)
      unless Γ.lacks ρ ls do throw s!"`..{ρ}` sits next to {ls}, not covered by its lacks constraint"
    | none => pure ()
  | .rcomp r => match r with
    | .str .. => r.wf Γ
    | _ => throw "a row component holds a row"
  | _ => throw "a bare row is not a signature"

/-! ## Normal form (§5.3), stage 2a -/

/-- Steps 1 and 4: flatten nested tails and sort labels, everywhere. -/
partial def Sig.flatten : Sig → Sig
  | s@(.str _ _) => match s.flat with
    | .ok (fs, t) => .str (sortFields (fs.map fun (l, c) => (l, c.flatten))) (tailSig t)
    | .error _ => s
  | .fct as rs d bs c => .fct as rs d.flatten bs c.flatten
  | .rcomp r => .rcomp r.flatten
  | s => s

/-- Polarities of the tail occurrences of ρ (`true` = positive). Functor domains flip. -/
partial def Sig.occ (ρ : String) (pol : Bool) : Sig → List Bool
  | .rvar σ => if σ == ρ then [pol] else []
  -- inside a row component an occurrence is invariant: both polarities
  | .rcomp r => if r.frv.contains ρ then [true, false] else []
  | .str fs t => fs.flatMap (·.2.occ ρ pol) ++ t.occ ρ pol
  | .fct _ rs d _ c => if rs.any (·.1 == ρ) then [] else d.occ ρ (!pol) ++ c.occ ρ pol
  | _ => []

/-- Type variables in order of their rooted occurrences (`[= α]`), pre-order, sorted labels. -/
partial def Sig.rootTypes : Sig → List String
  | .typ (.var a) => [a]
  | .str fs _ => fs.flatMap (·.2.rootTypes)
  | _ => []

/-- Row variables in order of their tail roots, pre-order, sorted labels. -/
partial def Sig.tailRows : Sig → List String
  | .str fs t => (match t with | .rvar ρ => [ρ] | _ => []) ++ fs.flatMap (·.2.tailRows)
  | _ => []

/-- Row variables in order of their component roots (stage 2b). -/
partial def Sig.compRows : Sig → List String
  | .rcomp r => match r.flat with
    | .ok (_, some ρ) => [ρ]
    | _ => []
  | .str fs _ => fs.flatMap (·.2.compRows)
  | _ => []

/-- Row variables in root order: component roots first, then tail roots (§5.3, step 5). -/
def Sig.rootRows (s : Sig) : List String := s.compRows ++ s.tailRows

/-- `∀ρ` of `∀ᾱρ̄.P ⇒ Σ → Ξ` is inert (§5.3, step 2) if every occurrence is a tail at a positive
position of Σ or at a negative position of Ξ. -/
def inertRow (ρ : String) (d c : Sig) : Bool :=
  (d.occ ρ true).all id && (c.occ ρ true).all (!·)

/-- Steps 2, 3, 5 and 6 (input already flattened and sorted). Inner functors first. -/
partial def Sig.nfCore : Sig → Sig
  | .str fs t => .str (fs.map fun (l, c) => (l, c.nfCore)) t
  | .fct as rs d bs c =>
    let d := d.nfCore
    let c := c.nfCore
    -- 2. collapse inert rows (this also collects rows that do not occur)
    let inert := (rs.map (·.1)).filter fun ρ => inertRow ρ d c
    let φ := inert.map fun ρ => (ρ, Sig.nil)
    let d := (d.subst [] φ).flatten
    let c := (c.subst [] φ).flatten
    let rs := rs.filter fun (ρ, _) => !inert.contains ρ
    -- 3 and 5. collect and order type variables: rooted in the domain, then by occurrence
    let as := (d.rootTypes ++ d.ftv ++ c.ftv).eraseDups.filter as.contains
    let bs := (c.rootTypes ++ c.ftv).eraseDups.filter bs.contains
    -- 5 and 6. order rows by first root in the domain; one sorted constraint each
    let rs := (d.rootRows.eraseDups.filter fun ρ => rs.any (·.1 == ρ)).map fun ρ =>
      (ρ, ((rs.filter (·.1 == ρ)).flatMap (·.2)).eraseDups.toArray.qsort (· < ·) |>.toList)
    .fct as rs d bs c
  | s => s

/-- Step 7: canonical names `α0, α1, …` and `ρ0, ρ1, …` by binding depth. -/
partial def Sig.canon (n m : Nat) : Sig → Sig
  | .str fs t => .str (fs.map fun (l, c) => (l, c.canon n m)) t
  | .fct as rs d bs c =>
    let as' := (List.range as.length).map fun i => s!"α{n + i}"
    let bs' := (List.range bs.length).map fun i => s!"α{n + as.length + i}"
    let rs' := (List.range rs.length).map fun i => s!"ρ{m + i}"
    let tA := as.zip (as'.map Ty.var)
    let tB := bs.zip (bs'.map Ty.var)
    let r := (rs.map (·.1)).zip (rs'.map Sig.rvar)
    let d' := (d.subst tA r).flatten.canon (n + as.length) (m + rs.length)
    let c' := (c.subst (tA ++ tB) r).flatten.canon (n + as.length + bs.length) (m + rs.length)
    .fct as' (rs'.zip (rs.map (·.2))) d' bs' c'
  | s => s

/-- `nf` (§5.3) for stage 2a. -/
def Sig.nf (s : Sig) : Sig := s.flatten.nfCore.canon 0 0

/-- Resolve a type under a triangular substitution. -/
partial def Ty.res (θ : List (String × Ty)) : Ty → Ty
  | .var a => match θ.lookup a with
    | some t => t.res θ
    | none => .var a
  | .base b => .base b
  | .arr a b => .arr (a.res θ) (b.res θ)

/-- First-order unification (Robinson) over the flexible variables `flex`, with occurs check.
`path` names the component the equation comes from. -/
partial def unify (flex : List String) (θ : List (String × Ty)) (path : String) (t₁ t₂ : Ty) :
    Except String (List (String × Ty)) := do
  let t₁ := t₁.res θ
  let t₂ := t₂.res θ
  let clash : Except String (List (String × Ty)) :=
    throw s!"`{path}` is `{t₁.toStr}` in one signature and `{t₂.toStr}` in the other"
  match t₁, t₂ with
  | .var a, .var b =>
    if a == b then pure θ
    else if flex.contains a then pure (θ ++ [(a, .var b)])
    else if flex.contains b then pure (θ ++ [(b, .var a)])
    else clash
  | .var a, t =>
    if !flex.contains a then clash
    else if t.fv.contains a then throw s!"`{path}`: `{a}` occurs in `{t.toStr}`"
    else pure (θ ++ [(a, t)])
  | t, .var b =>
    if !flex.contains b then clash
    else if t.fv.contains b then throw s!"`{path}`: `{b}` occurs in `{t.toStr}`"
    else pure (θ ++ [(b, t)])
  | .base a, .base b => if a == b then pure θ else clash
  | .arr a b, .arr a' b' => do
    let θ ← unify flex θ path a a'
    unify flex θ path b b'
  | _, _ => clash

/-- What the meet collects: type equations and functor pairs to check, each with its path. -/
structure MeetOut where
  eqs : List (String × Ty × Ty) := []
  fcts : List (String × Sig × Sig) := []
  /-- shared row components (stage 2b): equal rows required -/
  rcs : List (String × Sig × Sig) := []

/-- `meetΣ` (§5.2): the meet of two components at `path`, collecting equations. -/
partial def meetSig (Γ : Ctx) (path : List String) (s₁ s₂ : Sig) :
    StateT MeetOut (Except String) Sig := do
  let here := pathStr path
  match s₁, s₂ with
  | .typ t₁, .typ t₂ => modify (fun o => { o with eqs := o.eqs ++ [(here, t₁, t₂)] }); pure s₁
  | .val t₁, .val t₂ => modify (fun o => { o with eqs := o.eqs ++ [(here, t₁, t₂)] }); pure s₁
  | .fct .., .fct .. => modify (fun o => { o with fcts := o.fcts ++ [(here, s₁, s₂)] }); pure s₁
  | .rcomp r₁, .rcomp r₂ => modify (fun o => { o with rcs := o.rcs ++ [(here, r₁, r₂)] }); pure s₁
  | .str .., .str .. =>
    let (f₁, t₁) ← liftM (m := Except String) s₁.flat
    let (f₂, t₂) ← liftM (m := Except String) s₂.flat
    let k₁ := (f₁.filter fun (l, _) => !f₂.any (·.1 == l)).map (·.1)
    let k₂ := (f₂.filter fun (l, _) => !f₁.any (·.1 == l)).map (·.1)
    let check (ρ : String) (ls : List String) : StateT MeetOut (Except String) Unit := do
      unless Γ.lacks ρ ls do throw s!"`{ρ}` is not known to lack {ls}"
    let t ← match t₁, t₂ with
      | none, none => pure none
      | some ρ, some ρ' =>
        if ρ == ρ' then do check ρ (k₁ ++ k₂); pure (some ρ)
        else throw s!"different row tails `..{ρ}` and `..{ρ'}`"
      | some ρ, none => do check ρ k₂; pure (some ρ)
      | none, some ρ => do check ρ k₁; pure (some ρ)
    let mut fs : Fields := []
    for (l, c₁) in f₁ do
      match f₂.lookup l with
      | some c₂ => fs := fs ++ [(l, ← meetSig Γ (path ++ [l]) c₁ c₂)]
      | none => fs := fs ++ [(l, c₁)]
    pure (.str (fs ++ f₂.filter fun (l, _) => !f₁.any (·.1 == l)) (tailSig t))
  | _, _ => throw s!"component `{here}` has different sorts"

mutual

/-- Greatest lower bound of two concrete signatures (option 1″, D8). Records: union of labels,
glb at shared ones; tails as in the meet (§5.2). Monomorphic functors:
`∀.D₁ → C₁ ⊓ ∀.D₂ → C₂ = ∀.(D₁ ⊔ D₂) → (C₁ ⊓ C₂)`. Polymorphic functors only if equivalent
(`nf`). Fails if there is no glb. -/
partial def glbS (Γ : Ctx) (s₁ s₂ : Sig) : Except String Sig :=
  match s₁, s₂ with
  | .val t₁, .val t₂ => if t₁ == t₂ then pure s₁ else throw s!"no glb of [{t₁.toStr}] and [{t₂.toStr}]"
  | .typ t₁, .typ t₂ => if t₁ == t₂ then pure s₁ else throw s!"no glb of [= {t₁.toStr}] and [= {t₂.toStr}]"
  | .fct [] [] d₁ [] c₁, .fct [] [] d₂ [] c₂ => do
    pure (.fct [] [] (lubS d₁ d₂ |>.getD (.str [] .nil)) [] (← glbS Γ c₁ c₂))
  | .fct .., .fct .. =>
    if s₁.nf.toStr == s₂.nf.toStr then pure s₁ else throw "no glb of polymorphic functors"
  | .rcomp _, .rcomp _ =>
    if s₁.flatten.toStr == s₂.flatten.toStr then pure s₁ else throw "no glb of different row components"
  | .str .., .str .. => do
    let (f₁, t₁) ← s₁.flat
    let (f₂, t₂) ← s₂.flat
    let k₁ := (f₁.filter fun (l, _) => !f₂.any (·.1 == l)).map (·.1)
    let k₂ := (f₂.filter fun (l, _) => !f₁.any (·.1 == l)).map (·.1)
    let t ← match t₁, t₂ with
      | none, none => pure none
      | some ρ, some ρ' => if ρ == ρ' && Γ.lacks ρ (k₁ ++ k₂) then pure (some ρ) else throw "no glb: tails"
      | some ρ, none => if Γ.lacks ρ k₂ then pure (some ρ) else throw "no glb: tail"
      | none, some ρ => if Γ.lacks ρ k₁ then pure (some ρ) else throw "no glb: tail"
    let mut fs : Fields := []
    for (l, c₁) in f₁ do
      match f₂.lookup l with
      | some c₂ => fs := fs ++ [(l, ← glbS Γ c₁ c₂)]
      | none => fs := fs ++ [(l, c₁)]
    pure (.str (fs ++ f₂.filter fun (l, _) => !f₁.any (·.1 == l)) (tailSig t))
  | _, _ => throw "no glb: different sorts"

/-- Least upper bound of two concrete signatures, if any. Records always have one: the shared
labels whose components have a lub, and the tail if both have it. -/
partial def lubS (s₁ s₂ : Sig) : Option Sig :=
  match s₁, s₂ with
  | .val t₁, .val t₂ => if t₁ == t₂ then some s₁ else none
  | .typ t₁, .typ t₂ => if t₁ == t₂ then some s₁ else none
  | .fct [] [] d₁ [] c₁, .fct [] [] d₂ [] c₂ =>
    match glbS {} d₁ d₂, lubS c₁ c₂ with
    | .ok d, some c => some (.fct [] [] d [] c)
    | _, _ => none
  | .fct .., .fct .. => if s₁.nf.toStr == s₂.nf.toStr then some s₁ else none
  | .rcomp _, .rcomp _ => if s₁.flatten.toStr == s₂.flatten.toStr then some s₁ else none
  | .str .., .str .. =>
    match s₁.flat, s₂.flat with
    | .ok (f₁, t₁), .ok (f₂, t₂) =>
      some (.str (f₁.filterMap fun (l, c₁) => (f₂.lookup l).bind (lubS c₁ ·) |>.map (l, ·))
        (tailSig (if t₁ == t₂ then t₁ else none)))
    | _, _ => none
  | _, _ => none

end

/-- The glb of a list of components (option 1″). -/
def glb (Γ : Ctx) : List Sig → Except String Sig
  | [] => throw "glb of nothing"
  | c :: cs => cs.foldlM (init := c) fun acc u => glbS Γ acc u

/-- Option 1″ (D8): bounds on the witnesses of the flexible rows `flex`, from `s₁ ≤ s₂`.
Where a flexible row is the left tail, every label the right side names beyond the left's must
come from the row, with the right's component as an **upper bound**; a rigid right tail is
**required**. Functor domains swap sides. (Lower bounds and allowed labels are left to the final
check: the solution is chosen minimal, so they only need verifying.) -/
partial def collect (flex : List String) (s₁ s₂ : Sig) :
    List (String × String × Sig) × List (String × String) :=
  match s₁, s₂ with
  | .fct _ _ d₁ _ c₁, .fct _ _ d₂ _ c₂ =>
    let (u₁, t₁) := collect flex d₂ d₁
    let (u₂, t₂) := collect flex c₁ c₂
    (u₁ ++ u₂, t₁ ++ t₂)
  | .str .., .str .. =>
    match s₁.flat, s₂.flat with
    | .ok (f₁, t₁), .ok (f₂, t₂) =>
      let here : List (String × String × Sig) × List (String × String) :=
        match t₁ with
        | some ρ =>
          if flex.contains ρ then
            ((f₂.filter fun (l, _) => !f₁.any (·.1 == l)).map fun (l, u) => (ρ, l, u),
             match t₂ with | some π => if π != ρ then [(ρ, π)] else [] | none => [])
          else ([], [])
        | none => ([], [])
      f₂.foldl (init := here) fun (us, ts) (l, c₂) =>
        match f₁.lookup l with
        | some c₁ => let (u, t) := collect flex c₁ c₂; (us ++ u, ts ++ t)
        | none => (us, ts)
    | _, _ => ([], [])
  | _, _ => ([], [])

/-- Option 1″ (D8): the witness of ρ computed from its bounds: required labels only, each with
the glb of its upper bounds; the tail only if required. -/
def solveRow (Γ : Ctx) (ρ : String) (ups : List (String × String × Sig))
    (tails : List (String × String)) : Except String Sig := do
  let mine := ups.filter (·.1 == ρ)
  let labels := (mine.map (·.2.1)).eraseDups
  let mut fs : Fields := []
  for l in labels do
    fs := fs ++ [(l, ← glb Γ ((mine.filter (·.2.1 == l)).map (·.2.2)))]
  let ts := ((tails.filter (·.1 == ρ)).map (·.2)).eraseDups
  match ts with
  | [] => pure (.str fs .nil)
  | [π] => pure (.str fs (.rvar π))
  | _ => throw s!"`{ρ}` would need two tails {ts}"

/-! ## Subtyping (§3) and matching (§4) -/

/-- All combinations, one choice per list. -/
def choices {α} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (choices rest).map (x :: ·)

/-- Components at label `l` in records whose tail is one of `ρs`, anywhere in `s`. -/
partial def Sig.compsNextTo (ρs : List String) (l : String) : Sig → List Sig
  | s@(.str _ _) => match s.flat with
    | .ok (fs, t) =>
      (if t.any ρs.contains then (fs.lookup l).toList else []) ++
        fs.flatMap (·.2.compsNextTo ρs l)
    | .error _ => []
  | .fct _ _ d _ c => d.compsNextTo ρs l ++ c.compsNextTo ρs l
  | _ => []

/-- Option 1′ candidates: width-sub-remainders whose kept fields take either their own component
or one of `alts l`. -/
def subRemsWith (alts : String → List Sig) (r : Sig) : List Sig :=
  match r.flat with
  | .ok (fs, t) =>
    let opts := fs.map fun (l, c) => (none :: (c :: alts l).map some).map (l, ·)
    let tails := match t with | some ρ => [some ρ, none] | none => [none]
    (choices opts).flatMap fun pick =>
      let kept := pick.filterMap fun (l, o) => o.map (l, ·)
      tails.map fun t => .str kept (tailSig t)
  | .error _ => [r]

mutual

/-- `Γ ⊢ src ≤ ∃as rs. tgt ↑ θ, φ` (§4). -/
partial def matchSig (Γ : Ctx) (src : Sig) (as : List String) (rs : List (String × List String))
    (tgt : Sig) : Except String (List (String × Ty) × List (String × Sig)) := do
  let (θ, φ) ← witnesses Γ src as rs tgt
  -- 3. lacks
  for (ρ, L) in rs do
    rowLacks Γ ((φ.lookup ρ).getD .nil) L
  -- 4. check
  sub Γ src (tgt.subst θ φ)
  pure (θ, φ)

/-- Steps 1–2 of matching: the witnesses, without checking them. -/
partial def witnesses (_Γ : Ctx) (src : Sig) (as : List String) (rs : List (String × List String))
    (tgt : Sig) : Except String (List (String × Ty) × List (String × Sig)) := do
  -- 1. row witnesses, by exact remainder at the first root
  let mut φ : List (String × Sig) := []
  for (ρ, _) in rs do
    let some p := tgt.rowRoot ρ | throw s!"row `{ρ}` is not rooted"
    let some sT := tgt.lookupPath p | throw "internal: root path"
    let some sS := src.lookupPath p | throw s!"no component `{pathStr p}`"
    -- at a component root (2b) both sides are row components; at a tail root, records
    let (sT, sS) ← match sT, sS with
      | .rcomp rT, .rcomp rS => pure (rT, rS)
      | .rcomp _, _ => throw s!"`{pathStr p}` is not a row component"
      | _, _ => pure (sT, sS)
    let (fT, _) ← sT.flat
    let .str .. := sS |
      throw (if p.isEmpty then "the argument is not a structure" else s!"`{pathStr p}` is not a structure")
    let (fS, tS) ← sS.flat
    for (l, _) in fT do
      unless fS.any (·.1 == l) do throw s!"missing component `{pathStr (p ++ [l])}`"
    let rem := Sig.str (fS.filter fun (l, _) => !fT.any (·.1 == l)) (tailSig tS)
    φ := φ ++ [(ρ, rem)]
  -- 2. type witnesses, by lookup
  let mut θ : List (String × Ty) := []
  for α in as do
    -- a variable that does not occur is unconstrained: ground it, as Layer 1's matcher does
    if !tgt.ftv.contains α then θ := θ ++ [(α, .base "int")]; continue
    let some p := tgt.typeRoot α | throw s!"type `{α}` is unrooted (unsupported in the prototype)"
    match src.lookupPath p with
    | some (.typ τ) => θ := θ ++ [(α, τ)]
    | _ => throw s!"no type component `{pathStr p}`"
  pure (θ, φ)

/-- `Γ ⊢ s₁ ≤ s₂` (§3). Only rigid row variables occur. -/
partial def sub (Γ : Ctx) : Sig → Sig → Except String Unit
  | .val t, .val t' =>
    unless t == t' do throw s!"value types differ: {t.toStr} vs {t'.toStr}"
  | .typ t, .typ t' =>
    unless t == t' do throw s!"types differ: {t.toStr} vs {t'.toStr}"
  -- row components (2b, rule (row-comp)): equivalence
  | .rcomp r₁, .rcomp r₂ =>
    tryCatch (do sub Γ r₁ r₂; sub Γ r₂ r₁) fun _ =>
      throw s!"row components differ: {(Sig.rcomp r₁).toStr} vs {(Sig.rcomp r₂).toStr}"
  | f₁@(.fct ..), f₂@(.fct ..) => do
    -- Rename the target's binders (they become rigid) and the source's codomain binders (they
    -- become rigid too) apart from everything in scope.
    let avoidT := Γ.tvars ++ f₁.ftv ++ f₂.ftv
    let avoidR := Γ.rows.map (·.1) ++ f₁.frv ++ f₂.frv
    let f₂ := f₂.renameBinders avoidT avoidR
    let .fct as' rs' d' bs' c' := f₂ | throw "internal: rename"
    let avoidT := avoidT ++ as' ++ bs'
    let .fct as rs d bs c := f₁.renameBinders avoidT (avoidR ++ rs'.map (·.1))
      | throw "internal: rename"
    let Γ' := { Γ with tvars := as' ++ Γ.tvars, rows := rs' ++ Γ.rows }
    let Γ'' := { Γ' with tvars := bs ++ Γ'.tvars }
    let exact : Except String Unit := do
      let (θ, φ) ← matchSig Γ' d' as rs d
      let _ ← matchSig Γ'' (c.subst θ φ) bs' [] c'
    match exact with
    | .ok () => pure ()
    | .error e =>
      if Γ.fctSearch == 0 || rs.isEmpty then throw e
      -- experiment (D8): retry with other witnesses
      let .ok (θ, φ) := witnesses Γ' d' as rs d | throw e
      let alts (l : String) : List Sig :=
        if Γ.fctSearch ≥ 2 then
          f₂.compsNextTo (rs'.map (·.1)) l
        else []
      let cands :=
        if Γ.fctSearch ≥ 3 then
          -- option 1″: one candidate, computed from the bounds
          let flexRs : List String := rs.map (·.1)
          let (u₁, t₁) := collect flexRs d' (d.subst θ [])
          let (u₂, t₂) := collect flexRs (c.subst θ []) c'
          let solved : Except String (List (String × Sig)) :=
            rs.mapM fun (ρ, _) => do pure (ρ, ← solveRow Γ' ρ (u₁ ++ u₂) (t₁ ++ t₂))
          match solved with
          | .ok φ' => [φ']
          | .error _ => []
        else choices (φ.map fun (ρ, r) => (subRemsWith alts r).map (ρ, ·))
      let found := cands.any fun φ' => ok (do
        for (ρ, L) in rs do rowLacks Γ' ((φ'.lookup ρ).getD .nil) L
        sub Γ' d' (d.subst θ φ')
        let _ ← matchSig Γ'' (c.subst θ φ') bs' [] c')
      unless found do throw e
  | s₁@(.str _ _), s₂@(.str _ _) => do
    let (f₁, t₁) ← s₁.flat
    let (f₂, t₂) ← s₂.flat
    for (l, c₂) in f₂ do
      match f₁.lookup l with
      | some c₁ => tryCatch (sub Γ c₁ c₂) fun e => throw s!"{l}: {e}"
      | none => throw s!"missing component `{l}`"
    match t₂ with
    | none => pure ()
    | some ρ => unless t₁ == some ρ do throw s!"tail `..{ρ}` is not provided"
  | s₁, s₂ => throw s!"sort mismatch: {s₁.toStr} vs {s₂.toStr}"

end

/-- Functor application (`layer2-spec.md` §7.2, rule (app)), at the signature level. The
result is `∃β̄. Σ`, with β̄ renamed apart from Γ (P2.2). -/
def applyEx (Γ : Ctx) (F arg : Sig) : Except String (List String × Sig) :=
  match F with
  | f@(.fct ..) => do
    let clashT := Γ.tvars ++ arg.ftv
    let .fct as rs d bs c := f.renameBinders clashT (Γ.rows.map (·.1) ++ arg.frv)
      | throw "internal: rename"
    let (θ, φ) ← matchSig Γ arg as rs d
    pure (bs, c.subst θ φ)
  | _ => throw "not a functor"

/-- Application of a functor with a non-generative result. -/
def apply (Γ : Ctx) (F arg : Sig) : Except String Sig := do
  let (bs, s) ← applyEx Γ F arg
  unless bs.isEmpty do throw s!"generative result ∃{bs}: use `applyEx`"
  pure s

/-! ## Operations on open records (§5.1) -/

def remove (s : Sig) (l : String) : Except String Sig := do
  let (fs, t) ← s.flat
  unless fs.any (·.1 == l) do throw s!"no component `{l}`"
  pure (.str (fs.filter (·.1 != l)) (tailSig t))

def ext (Γ : Ctx) (s₁ s₂ : Sig) : Except String Sig := do
  let (f₁, t₁) ← s₁.flat
  let (f₂, t₂) ← s₂.flat
  for (l, _) in f₂ do
    if f₁.any (·.1 == l) then throw s!"`{l}` is on both sides"
  let check (ρ : String) (other : Fields) : Except String Unit := do
    unless Γ.lacks ρ (other.map (·.1)) do
      throw s!"`{ρ}` is not known to lack {other.map (·.1)}"
  match t₁, t₂ with
  | some _, some _ => throw "two tails (D4)"
  | some ρ, none => do check ρ f₂; pure (.str (f₁ ++ f₂) (.rvar ρ))
  | none, some ρ => do check ρ f₁; pure (.str (f₁ ++ f₂) (.rvar ρ))
  | none, none => pure (.str (f₁ ++ f₂) .nil)

/-- `S₁ \\ S₂`: remove S₂'s top-level labels (§5.1). The right operand's tail must be `∅` or
the left's (then the tail goes too). -/
def diff (s₁ s₂ : Sig) : Except String Sig := do
  let (f₁, t₁) ← s₁.flat
  let (f₂, t₂) ← s₂.flat
  let rest := f₁.filter fun (l, _) => !f₂.any (·.1 == l)
  match t₂ with
  | none => pure (.str rest (tailSig t₁))
  | some ρ =>
    if t₁ == some ρ then pure (.str rest .nil)
    else throw s!"cannot remove the unknown labels of `..{ρ}`"

/-- `S₁ // S₂`: left-biased override (§5.1). At most one tail; it must lack the labels the
other operand contributes. -/
def override (Γ : Ctx) (s₁ s₂ : Sig) : Except String Sig := do
  let (f₁, t₁) ← s₁.flat
  let (f₂, t₂) ← s₂.flat
  let contrib := f₂.filter fun (l, _) => !f₁.any (·.1 == l)
  let check (ρ : String) (ls : List String) : Except String Unit := do
    unless Γ.lacks ρ ls do throw s!"`{ρ}` is not known to lack {ls}"
  match t₁, t₂ with
  | some _, some _ => throw "two tails (D4)"
  | some ρ, none => do check ρ (contrib.map (·.1)); pure (.str (f₁ ++ contrib) (.rvar ρ))
  -- the right tail might hide a field of the left operand, which override could not see
  | none, some ρ => do check ρ (f₁.map (·.1)); pure (.str (f₁ ++ contrib) (.rvar ρ))
  | none, none => pure (.str (f₁ ++ contrib) .nil)

/-- `S with D` / `M with B` at the signature level (§5.1): `d` is the record of the
declarations, which may override S's named components and add new ones. -/
def withS (Γ : Ctx) (s d : Sig) : Except String Sig := do
  let (f, t) ← s.flat
  let (fd, td) ← d.flat
  if td.isSome then throw "the declarations of `with` have no tail"
  let kept := f.filter fun (l, _) => !fd.any (·.1 == l)
  match t with
  | none => pure (.str (kept ++ fd) .nil)
  | some ρ =>
    let added := (fd.filter fun (l, _) => !f.any (·.1 == l)).map (·.1)
    unless Γ.lacks ρ added do throw s!"`{ρ}` is not known to lack {added}"
    pure (.str (kept ++ fd) (.rvar ρ))

/-! ## Abstract signatures `∃ᾱ. Σ` (top level) -/

abbrev ASig := List String × Sig

/-- `nf` of `∃ᾱ. Σ`: normalise Σ, collect unused ᾱ, order by root then occurrence, and rename
canonically to `β0, β1, …`. -/
def ASig.nf (a : ASig) : ASig :=
  let s := a.2.nf
  let vs := (s.rootTypes ++ s.ftv).eraseDups.filter a.1.contains
  let vs' := (List.range vs.length).map fun i => s!"β{i}"
  (vs', s.subst (vs.zip (vs'.map Ty.var)) [])

/-- `Γ ⊢ ∃ᾱ. Σ ≤ ∃β̄. Σ'`: ᾱ become rigid (renamed apart), then match. -/
def subA (Γ : Ctx) (a b : ASig) : Except String Unit := do
  let clash := Γ.tvars ++ b.1 ++ b.2.ftv
  let (vs, ren) := freshen clash a.2.ftv a.1
  let s := a.2.subst (ren.map fun (x, y) => (x, Ty.var y)) []
  let _ ← matchSig { Γ with tvars := vs ++ Γ.tvars } s b.1 [] b.2

def ASig.toStr (a : ASig) : String := s!"∃{a.1}. {a.2.toStr}"

/-! ## Join (§5.2), stage 2a -/

/-- `join(Ξ₁, Ξ₂)` (§5.2) for stage 2a: closed records, or records with the same rigid tail. -/
def join (Γ : Ctx) (a₁ a₂ : ASig) : Except String ASig := do
  let (.str .., .str ..) := (a₁.2, a₂.2) | throw "join: not a structure"
  -- rename the second prefix apart from the first and from Γ
  let clash := Γ.tvars ++ a₁.1 ++ a₁.2.ftv
  let (vs₂, ren) := freshen clash a₂.2.ftv a₂.1
  let s₂ := a₂.2.subst (ren.map fun (x, y) => (x, Ty.var y)) []
  let flex := a₁.1 ++ vs₂
  let (m, out) ← (meetSig Γ [] a₁.2 s₂).run {}
  let mut θ := []
  for (p, t₁, t₂) in out.eqs do
    θ ← unify flex θ p t₁ t₂
  let solved := θ.map fun (a, t) => (a, t.res θ)
  -- functor components are checked, not unified
  for (p, f₁, f₂) in out.fcts do
    unless (f₁.subst solved []).nf.toStr == (f₂.subst solved []).nf.toStr do
      throw s!"functor components `{p}` differ"
  -- row components: no flexible rows in stage 2a, so the rows must be equal
  for (p, r₁, r₂) in out.rcs do
    unless (r₁.subst solved []).flatten.toStr == (r₂.subst solved []).flatten.toStr do
      throw s!"row components `{p}` differ"
  let rest := flex.filter fun a => !solved.any (·.1 == a)
  pure (ASig.nf (rest, m.subst solved []))

/-- Result as text: the canonical signature, or `error: …`. -/
def render (r : Except String Sig) : String :=
  match r with
  | .ok s => s.toStr
  | .error e => s!"error: {e}"

def renderEx (r : Except String (List String × Sig)) : String :=
  match r with
  | .ok (bs, s) => s!"∃{bs}. {s.toStr}"
  | .error e => s!"error: {e}"

def renderA (r : Except String ASig) : String :=
  match r with
  | .ok a => a.toStr
  | .error e => s!"error: {e}"

end RowModules.ProtoRows
