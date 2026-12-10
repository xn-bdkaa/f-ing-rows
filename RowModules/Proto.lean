/-!
# Executable prototype of Layer 1 (signature level)

Implements `docs/layer1-spec.md` §§2–7.1 and §7.3 as plain programs, tested with `#guard`.
Independent of the proof skeleton in `Syntax`/`Subst`/`Sub`.

Fragment: kind Ω, monomorphic core, and signatures built from value components, type
components (abstract or manifest) and nested structures. Functor components and `[= Ξ]`
components are omitted, so semantic signatures have no inner binders. Modules are represented by
their concrete signatures (for matching).
-/

namespace RowModules.Proto

/-! ## Semantic objects -/

inductive Ty where
  | var : Nat → Ty
  | base : String → Ty
  | arr : Ty → Ty → Ty
  deriving BEq, Inhabited, Repr

/-- Concrete semantic signatures Σ: `[τ]`, `[= τ]`, `{r}`. -/
inductive Sig where
  | val : Ty → Sig
  | typ : Ty → Sig
  | str : List (String × Sig) → Sig
  deriving Inhabited

/-- Abstract semantic signatures `∃ vars. body`. -/
structure ASig where
  vars : List Nat
  body : Sig
  deriving Inhabited

abbrev Row := List (String × Sig)
abbrev Path := List String
abbrev Subst := List (Nat × Ty)

def showPath (p : Path) : String := ".".intercalate p

/-! ## Types: free variables, substitution -/

def Ty.fv : Ty → List Nat
  | .var n => [n]
  | .base _ => []
  | .arr a b => a.fv ++ b.fv

partial def Ty.apply (θ : Subst) : Ty → Ty
  | .var n => match θ.lookup n with
    | some t => t.apply θ
    | none => .var n
  | .base b => .base b
  | .arr a b => .arr (a.apply θ) (b.apply θ)

partial def Sig.mapTy (f : Ty → Ty) : Sig → Sig
  | .val t => .val (f t)
  | .typ t => .typ (f t)
  | .str r => .str (r.map fun (l, s) => (l, s.mapTy f))

def Sig.apply (θ : Subst) (s : Sig) : Sig := s.mapTy (Ty.apply θ)

/-- Simultaneous (one-step) renaming of variables. Unlike `apply`, it never chases chains, so it
is safe even if a new name coincides with an old one. -/
def Ty.ren (ρ : List (Nat × Nat)) : Ty → Ty
  | .var n => .var ((ρ.lookup n).getD n)
  | .base b => .base b
  | .arr a b => .arr (a.ren ρ) (b.ren ρ)

partial def Sig.fv : Sig → List Nat
  | .val t => t.fv
  | .typ t => t.fv
  | .str r => r.flatMap fun (_, s) => s.fv

/-! ## Monad: fresh variables, warnings, errors -/

structure St where
  next : Nat := 100
  warnings : Array String := #[]

abbrev M := StateT St (Except String)

def fresh : M Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })
def warn (msg : String) : M Unit := modify fun s => { s with warnings := s.warnings.push msg }
def fail {α} (msg : String) : M α := throw msg
def liftE {α} : Except String α → M α
  | .ok a => pure a
  | .error e => throw e

/-- Rename the ∃-prefix apart (operands of binary operations, reused named signatures). -/
def freshen (x : ASig) : M ASig := do
  let mut ρ : List (Nat × Nat) := []
  let mut vs : List Nat := []
  for v in x.vars do
    let v' ← fresh
    ρ := (v, v') :: ρ
    vs := vs ++ [v']
  return { vars := vs, body := x.body.mapTy (Ty.ren ρ) }

/-! ## Rows and paths (spec §2) -/

def labelsOf (r : Row) : List String := r.map (·.1)

def restrictL (r : Row) (L : List String) : Row := r.filter fun (l, _) => l ∈ L

def dropL (r : Row) (L : List String) : Row := r.filter fun (l, _) => l ∉ L

def concatR (r₁ r₂ : Row) : Except String Row :=
  match (labelsOf r₁).find? (· ∈ (labelsOf r₂)) with
  | some l => .error s!"duplicate component `{l}`"
  | none => .ok (r₁ ++ r₂)

partial def Sig.lookupPath : Sig → Path → Option Sig
  | s, [] => some s
  | .str r, l :: p => (r.lookup l).bind fun s => s.lookupPath p
  | _, _ => none

partial def Sig.removePath (s : Sig) (p : Path) (pre : Path := []) : Except String Sig :=
  match s, p with
  | .str r, [l] =>
      if l ∈ (labelsOf r) then .ok (.str (dropL r [l]))
      else .error s!"no component `{showPath (pre ++ [l])}`"
  | .str r, l :: q =>
      match r.lookup l with
      | some s' => do
          let s'' ← s'.removePath q (pre ++ [l])
          .ok (.str (r.map fun (k, x) => if k == l then (k, s'') else (k, x)))
      | none => .error s!"no component `{showPath (pre ++ [l])}`"
  | _, _ => .error s!"`{showPath pre}` is not a structure"

/-- Root paths: `(α, p)` whenever `Σ.p = [= α]`. -/
partial def Sig.roots (s : Sig) (pre : Path := []) : List (Nat × Path) :=
  match s with
  | .typ (.var n) => [(n, pre)]
  | .str r => r.flatMap fun (l, x) => x.roots (pre ++ [l])
  | _ => []

/-- Paths of components whose types mention α. -/
partial def Sig.usesOf (α : Nat) (s : Sig) (pre : Path := []) : List Path :=
  match s with
  | .val t => if α ∈ t.fv then [pre] else []
  | .typ t => if α ∈ t.fv then [pre] else []
  | .str r => r.flatMap fun (l, x) => x.usesOf α (pre ++ [l])

def Sig.rootedIn (s : Sig) (α : Nat) : Bool := s.roots.any (·.1 == α)

/-! ## Normal form (spec §5) -/

partial def Sig.sorted : Sig → Sig
  | .str r => .str ((r.map fun (l, s) => (l, s.sorted)).toArray.qsort (fun a b => a.1 < b.1)).toList
  | s => s

def dedup (xs : List Nat) : List Nat := xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

/-- gc, sort fields, order the prefix: rooted occurrences first, then first occurrence. -/
def nf (x : ASig) : ASig :=
  let body := x.body.sorted
  let fvs := body.fv
  let live := x.vars.filter (· ∈ fvs)
  let rootedOrder := dedup (body.roots.map (·.1)) |>.filter (· ∈ live)
  let rest := dedup fvs |>.filter fun v => v ∈ live ∧ v ∉ rootedOrder
  { vars := rootedOrder ++ rest, body }

/-! ## Printing (canonical names a, b, c, … for the prefix) -/

def varName (i : Nat) : String := String.singleton (Char.ofNat (97 + i % 26)) ++ (if i < 26 then "" else toString (i / 26))

partial def Ty.show (nm : Nat → String) : Ty → String
  | .var n => nm n
  | .base b => b
  | .arr a b =>
      let sa := match a with
        | .arr _ _ => s!"({a.show nm})"
        | _ => a.show nm
      s!"{sa} → {b.show nm}"

partial def Sig.show (nm : Nat → String) : Sig → String
  | .val t => s!"[{t.show nm}]"
  | .typ t => s!"[= {t.show nm}]"
  | .str r => "{" ++ ", ".intercalate (r.map fun (l, s) => s!"{l} : {s.show nm}") ++ "}"

def ASig.show (x : ASig) : String :=
  let x := nf x
  let nm := fun n => match x.vars.idxOf? n with
    | some i => varName i
    | none => s!"?{n}"
  let pre := if x.vars.isEmpty then "" else "∃" ++ " ".intercalate (x.vars.mapIdx fun i _ => varName i) ++ ". "
  pre ++ x.body.show nm

/-! ## Unification (spec §4) -/

/-- First-order unification; only `flex` variables may be bound. Equations carry a path for errors. -/
partial def unify (flex : List Nat) (nm : Nat → String) :
    List (Ty × Ty × Path) → Subst → Except String Subst
  | [], θ => .ok θ
  | (a, b, p) :: rest, θ =>
    let a := a.apply θ
    let b := b.apply θ
    if a == b then unify flex nm rest θ else
    let clash := Except.error s!"`{showPath p}` is {a.show nm} in one signature and {b.show nm} in the other"
    let bind (x : Nat) (t : Ty) : Except String Subst :=
      if x ∈ t.fv then .error s!"`{showPath p}`: cyclic type (occurs check)" else .ok ((x, t) :: θ)
    match a, b with
    | .var x, _ => if x ∈ flex then (bind x b).bind (unify flex nm rest)
                   else match b with
                     | .var y => if y ∈ flex then (bind y a).bind (unify flex nm rest) else clash
                     | _ => clash
    | _, .var y => if y ∈ flex then (bind y a).bind (unify flex nm rest) else clash
    | .arr a₁ a₂, .arr b₁ b₂ => unify flex nm ((a₁, b₁, p) :: (a₂, b₂, p) :: rest) θ
    | _, _ => clash

/-! ## Join: meet of rows (spec §4) -/

partial def meetSig (s₁ s₂ : Sig) (p : Path) : Except String (Sig × List (Ty × Ty × Path)) :=
  match s₁, s₂ with
  | .typ a, .typ b => .ok (.typ a, [(a, b, p)])
  | .val a, .val b => .ok (.val a, [(a, b, p)])
  | .str r₁, .str r₂ => do
      let (r, eqs) ← meetRow r₁ r₂ p
      .ok (.str r, eqs)
  | _, _ => .error s!"component `{showPath p}` has different sorts"
where
  meetRow (r₁ r₂ : Row) (p : Path) : Except String (Row × List (Ty × Ty × Path)) := do
    let mut out : Row := []
    let mut eqs : List (Ty × Ty × Path) := []
    for (l, s) in r₁ do
      match r₂.lookup l with
      | some s' =>
          let (m, e) ← meetSig s s' (p ++ [l])
          out := out ++ [(l, m)]
          eqs := eqs ++ e
      | none => out := out ++ [(l, s)]
    for (l, s) in r₂ do
      if l ∉ (labelsOf r₁) then out := out ++ [(l, s)]
    return (out, eqs)

/-! ## Matching with unrooted variables (spec §7.3) -/

/-- Generate the equations of `src ≤ tgt` (width/depth; equality on `[τ]` and `[= τ]`). -/
partial def subEqs (src tgt : Sig) (p : Path) : Except String (List (Ty × Ty × Path)) :=
  match src, tgt with
  | .val a, .val b => .ok [(a, b, p)]
  | .typ a, .typ b => .ok [(a, b, p)]
  | .str rs, .str rt => rt.foldlM (init := []) fun acc (l, st) =>
      match rs.lookup l with
      | some ss => return acc ++ (← subEqs ss st (p ++ [l]))
      | none => .error s!"missing component `{showPath (p ++ [l])}`"
  | _, _ => .error s!"component `{showPath p}` has the wrong sort"

/-- `src ≤ ∃ᾱ.Σ'`: rooted variables by lookup, the rest by unification. Returns the witnesses. -/
def matchSig (src : Sig) (tgt : ASig) : Except String Subst := do
  let mut θ : Subst := []
  for (α, p) in tgt.body.roots do
    if α ∈ tgt.vars ∧ (θ.lookup α).isNone then
      match src.lookupPath p with
      | some (.typ τ) => θ := (α, τ) :: θ
      | some _ => throw s!"`{showPath p}` is not a type component"
      | none => throw s!"missing type component `{showPath p}`"
  let unrooted := tgt.vars.filter fun α => (θ.lookup α).isNone
  let eqs ← subEqs src (tgt.body.apply θ) []
  unify unrooted (fun n => s!"?{n}") eqs θ

/-- Signature subtyping `Ξ ≤ Ξ'`: the left prefix stays rigid. -/
def subA (x y : ASig) : Bool := (matchSig x.body y).isOk

/-! ## Row operations on semantic signatures (spec §3) -/

def asStr (x : ASig) (what : String) : M Row :=
  match x.body with
  | .str r => pure r
  | _ => fail s!"{what}: not a structure"

/-- Disconnection warning (spec §3): rooted in the input, unrooted in the result, still used. -/
def warnDisconnected (input : Sig) (result : ASig) (op : String) : M Unit := do
  for α in result.vars do
    if input.rootedIn α ∧ !(result.body.rootedIn α) ∧ α ∈ result.body.fv then
      let root := (input.roots.find? (·.1 == α)).map (showPath ·.2) |>.getD "?"
      let uses := result.body.usesOf α |>.map showPath
      warn s!"{op} disconnects the abstract type previously named `{root}` (still used by {", ".intercalate uses})"

def opExt (x y : ASig) : M ASig := do
  let x ← freshen x; let y ← freshen y
  let r ← liftE (concatR (← asStr x "+") (← asStr y "+"))
  return nf { vars := x.vars ++ y.vars, body := .str r }

def opRemove (x : ASig) (p : Path) : M ASig := do
  let b ← liftE (x.body.removePath p)
  return nf { x with body := b }

def opDiff (x y : ASig) : M ASig := do
  let r ← asStr x "\\\\"
  let L := labelsOf (← asStr y "\\\\")
  return nf { x with body := .str (dropL r L) }

def opOverride (x y : ASig) : M ASig := do
  let x ← freshen x; let y ← freshen y
  let r₁ ← asStr x "//"; let r₂ ← asStr y "//"
  let res := nf { vars := x.vars ++ y.vars, body := .str (r₁ ++ dropL r₂ (labelsOf r₁)) }
  warnDisconnected y.body res "override"
  return res

def opJoin (x y : ASig) : M ASig := do
  let x ← freshen x; let y ← freshen y
  let (m, eqs) ← liftE (meetSig x.body y.body [])
  let θ ← liftE (unify (x.vars ++ y.vars) (fun n => s!"?{n}") eqs [])
  let vars := (x.vars ++ y.vars).filter fun v => (θ.lookup v).isNone
  return nf { vars, body := m.apply θ }

def opWhere (x : ASig) (p : Path) (τ : Ty) : M ASig := do
  match x.body.lookupPath p with
  | some (.typ (.var α)) =>
      if α ∈ x.vars then
        return nf { vars := x.vars.filter (· ≠ α), body := x.body.apply [(α, τ)] }
      else fail s!"where type: `{showPath p}` is not abstract"
  | _ => fail s!"where type: `{showPath p}` is not an abstract type component"

/-! ## Source language (spec §6, signature fragment) -/

inductive TyE where
  | name : Path → TyE
  | base : String → TyE
  | arr : TyE → TyE → TyE

mutual
  inductive SigE where
    | sig : List DeclE → SigE
    | name : String → SigE
    | ext : SigE → SigE → SigE
    | remove : SigE → Path → SigE
    | diff : SigE → SigE → SigE
    | over : SigE → SigE → SigE
    | join : SigE → SigE → SigE
    | with_ : SigE → List DeclE → SigE
    | whereType : SigE → Path → TyE → SigE
  inductive DeclE where
    | val : String → TyE → DeclE
    | typ : String → DeclE
    | typEq : String → TyE → DeclE
    | module : String → SigE → DeclE
    | include : SigE → DeclE
end

structure Env where
  types : List (String × Ty) := []
  mods : List (String × Sig) := []
  sigs : List (String × ASig) := []

def Env.bindComponent (env : Env) (l : String) (s : Sig) : Env :=
  match s with
  | .typ τ => { env with types := (l, τ) :: env.types }
  | .str _ => { env with mods := (l, s) :: env.mods }
  | .val _ => env

def elabTy (env : Env) : TyE → M Ty
  | .base b => pure (.base b)
  | .arr a b => return .arr (← elabTy env a) (← elabTy env b)
  | .name [t] => match env.types.lookup t with
      | some τ => pure τ
      | none => fail s!"unbound type `{t}`"
  | .name (m :: p) => match env.mods.lookup m with
      | some s => match s.lookupPath p with
        | some (.typ τ) => pure τ
        | _ => fail s!"`{showPath (m :: p)}` is not a type"
      | none => fail s!"unbound module `{m}`"
  | .name [] => fail "empty type path"

/-- State of a declaration sequence: prefix, fields, environment. -/
structure Seq where
  vars : List Nat
  fields : Row
  env : Env

def Seq.add (q : Seq) (l : String) (s : Sig) (allowOverride : Bool) : M Seq := do
  if l ∈ (labelsOf q.fields) ∧ !allowOverride then fail s!"duplicate component `{l}`"
  return { q with fields := dropL q.fields [l] ++ [(l, s)], env := q.env.bindComponent l s }

mutual
  partial def elabSig (env : Env) : SigE → M ASig
    | .sig ds => do
        let q ← elabDecls ds { vars := [], fields := [], env } false
        return nf { vars := q.vars, body := .str q.fields }
    | .name n => match env.sigs.lookup n with
        | some x => freshen x
        | none => fail s!"unbound signature `{n}`"
    | .ext a b => do opExt (← elabSig env a) (← elabSig env b)
    | .remove a p => do opRemove (← elabSig env a) p
    | .diff a b => do opDiff (← elabSig env a) (← elabSig env b)
    | .over a b => do opOverride (← elabSig env a) (← elabSig env b)
    | .join a b => do opJoin (← elabSig env a) (← elabSig env b)
    | .whereType a p t => do opWhere (← elabSig env a) p (← elabTy env t)
    | .with_ a ds => do
        let x ← freshen (← elabSig env a)
        let r ← asStr x "with"
        let env' := r.foldl (fun e (l, s) => e.bindComponent l s) env
        let q ← elabDecls ds { vars := x.vars, fields := r, env := env' } true
        let res := nf { vars := q.vars, body := .str q.fields }
        warnDisconnected x.body res "with"
        return res

  partial def elabDecls (ds : List DeclE) (q : Seq) (allowOverride : Bool) : M Seq := do
    let mut q := q
    for d in ds do
      match d with
      | .val x t => q ← q.add x (.val (← elabTy q.env t)) allowOverride
      | .typ x => do
          let α ← fresh
          q ← q.add x (.typ (.var α)) allowOverride
          q := { q with vars := q.vars ++ [α] }
      | .typEq x t => q ← q.add x (.typ (← elabTy q.env t)) allowOverride
      | .module x s => do
          let ξ ← freshen (← elabSig q.env s)
          q ← q.add x ξ.body allowOverride
          q := { q with vars := q.vars ++ ξ.vars }
      | .include s => do
          let ξ ← freshen (← elabSig q.env s)
          let r ← asStr ξ "include"
          q := { q with vars := q.vars ++ ξ.vars }
          for (l, c) in r do q ← q.add l c allowOverride
    return q
end

/-! ## Running -/

/-- Largest variable used by the named signatures, so fresh variables start above it. -/
def Env.maxVar (env : Env) : Nat :=
  env.sigs.foldl (fun m (_, x) => (x.vars ++ x.body.fv).foldl max m) 0

def Env.start (env : Env) : St := { next := env.maxVar + 1 }

/-- Elaborate and print, followed by warnings, or `error: …`. -/
def run (env : Env) (e : SigE) : String :=
  match (elabSig env e).run env.start with
  | .ok (x, st) => x.show ++ String.join (st.warnings.toList.map (" ⚠ " ++ ·))
  | .error msg => s!"error: {msg}"

/-- Does a module (given by its concrete signature, written as a `sig` with manifest types)
match the signature? -/
def modMatches (env : Env) (modSig : SigE) (s : SigE) : Bool :=
  match ((do
      let m ← elabSig env modSig
      let x ← elabSig env s
      return matchSig m.body x) : M (Except String Subst)).run' env.start with
  | .ok (.ok _) => true
  | _ => false

/-- `S₁ ≤ S₂` as signatures. -/
def subtype (env : Env) (a b : SigE) : Bool :=
  match ((do return subA (← elabSig env a) (← elabSig env b)) : M Bool).run' env.start with
  | .ok b => b
  | .error _ => false

/-- Bind named signatures in order. -/
def defineSigs (defs : List (String × SigE)) : Env :=
  defs.foldl (fun env (n, s) =>
    match (elabSig env s).run' env.start with
    | .ok x => { env with sigs := env.sigs ++ [(n, x)] }
    | .error _ => env) {}

end RowModules.Proto
