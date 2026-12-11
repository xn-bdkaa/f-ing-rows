import RowModules.ProtoRows

/-!
# Executable prototype of Layer 2, stage 2b: abstract rows

Implements the `[2b]` parts of `docs/layer2-spec.md`. These are abstract signatures
`∃ᾱ ρ̄. P. Σ` with packed lacks constraints (D3), together with:
* sealing (`sealR`) and subtyping, with rows found by lookup at row components or by remainder at tails
  (§4, D7 (c));
* `nf` with collapse of unobservable abstract rows (§5.3);
* `where row` (C7) and removal of a row component (§5.1);
* the join with **row sharing** (§5.2, C8).

Row components `[= r]` are in the core (`Sig.rcomp`, `ProtoRows.lean`).

Not covered: functors whose results create fresh abstract rows (C10, "follows" in the spec).
Functor codomains bind types only.
-/

namespace RowModules.ProtoRows

/-- `∃ᾱ ρ̄. P. Σ`: an abstract signature with abstract types and abstract rows. -/
structure RSig where
  tvars : List String := []
  rows : List (String × List String) := []
  body : Sig
  deriving Inhabited

def RSig.toStr (a : RSig) : String :=
  let q := a.tvars ++ a.rows.map fun (ρ, L) => s!"{ρ}#{L}"
  s!"∃{q}. {a.body.toStr}"

def renderR (r : Except String RSig) : String :=
  match r with
  | .ok a => a.toStr
  | .error e => s!"error: {e}"

def sortedSet (xs : List String) : List String := (xs.eraseDups.toArray.qsort (· < ·)).toList

/-- Γ extended with the prefix (after unpacking). -/
def RSig.ctx (Γ : Ctx) (a : RSig) : Ctx :=
  { Γ with tvars := a.tvars ++ Γ.tvars, rows := a.rows ++ Γ.rows }

/-- Well-formedness (§2): the body under the prefix, and every abstract row rooted (R-row). -/
def RSig.wf (Γ : Ctx) (a : RSig) : Except String Unit := do
  a.body.wf (a.ctx Γ)
  for (ρ, _) in a.rows do
    if a.body.frv.contains ρ && (a.body.rowRoot ρ).isNone then
      throw s!"row `{ρ}` is not rooted"

/-- Rename the prefix apart from `clashT` / `clashR`. -/
def RSig.freshen (clashT clashR : List String) (a : RSig) : RSig :=
  let (ts, renT) := RowModules.ProtoRows.freshen clashT a.body.ftv a.tvars
  let (rs, renR) := RowModules.ProtoRows.freshen clashR a.body.frv (a.rows.map (·.1))
  { tvars := ts, rows := rs.zip (a.rows.map (·.2)),
    body := (a.body.subst (renT.map fun (x, y) => (x, Ty.var y))
      (renR.map fun (x, y) => (x, Sig.rvar y))).flatten }

/-- Matching where **the checker** chooses the row witnesses (rule (ex), sealing): as D8 decides
for (fct), the exact remainder first, otherwise the witnesses solved from their bounds
(`collect`, `solveRow`). Application keeps `matchSig` (exact only, D1). -/
def matchSolve (Γ : Ctx) (src : Sig) (as : List String) (rs : List (String × List String))
    (tgt : Sig) : Except String (List (String × Ty) × List (String × Sig)) :=
  match matchSig Γ src as rs tgt with
  | .ok r => .ok r
  | .error e =>
    if Γ.fctSearch < 3 || rs.isEmpty then .error e else
    match witnesses Γ src as rs tgt with
    | .error _ => .error e
    | .ok (θ, _) =>
      let (ups, tls) := collect (rs.map (·.1)) src (tgt.subst θ [])
      let attempt : Except String (List (String × Ty) × List (String × Sig)) := do
        let φ ← rs.mapM fun (ρ, _) => do pure (ρ, ← solveRow Γ ρ ups tls)
        for (ρ, L) in rs do rowLacks Γ ((φ.lookup ρ).getD .nil) L
        sub Γ src (tgt.subst θ φ)
        pure (θ, φ)
      match attempt with
      | .ok r => .ok r
      | .error _ => .error e

/-- Sealing `X :> Ξ` (§4): match the concrete signature against `∃ᾱ ρ̄. P. Σ`. -/
def sealR (Γ : Ctx) (src : Sig) (a : RSig) :
    Except String (List (String × Ty) × List (String × Sig)) :=
  let a := a.freshen (Γ.tvars ++ src.ftv) (Γ.rows.map (·.1) ++ src.frv)
  matchSolve Γ src a.tvars a.rows a.body

/-- `Γ ⊢ Ξ ≤ Ξ'` (§3, rule (ex)): unpack the left prefix as rigid, then match. -/
def subR (Γ : Ctx) (a b : RSig) : Except String Unit := do
  let a := a.freshen (Γ.tvars ++ b.tvars ++ b.body.ftv) (Γ.rows.map (·.1) ++ b.rows.map (·.1) ++ b.body.frv)
  let _ ← matchSolve (a.ctx Γ) a.body b.tvars b.rows b.body

/-- `nf` (§5.3) for abstract signatures: normalise the body, collapse abstract rows that occur
only as tails at positive positions, collect, order (component roots, then tail roots), merge
constraints, rename canonically (`β0 …`, `ϱ0 …`). -/
def RSig.nf (a : RSig) : RSig := Id.run do
  let mut body := a.body.nf
  let inert := (a.rows.map (·.1)).filter fun ρ => (body.occ ρ true).all id
  body := (body.subst [] (inert.map fun ρ => (ρ, Sig.nil))).flatten
  let rows := a.rows.filter fun (ρ, _) => !inert.contains ρ && body.frv.contains ρ
  let tv := (body.rootTypes ++ body.ftv).eraseDups.filter a.tvars.contains
  let rorder := (body.rootRows ++ body.frv).eraseDups.filter fun ρ => rows.any (·.1 == ρ)
  let merged := rorder.map fun ρ => (ρ, sortedSet ((rows.filter (·.1 == ρ)).flatMap (·.2)))
  let tv' := (List.range tv.length).map fun i => s!"β{i}"
  let rn := (List.range merged.length).map fun i => s!"ϱ{i}"
  body := (body.subst (tv.zip (tv'.map Ty.var)) ((merged.map (·.1)).zip (rn.map Sig.rvar))).flatten
  return { tvars := tv', rows := rn.zip (merged.map (·.2)), body }

/-- `S where row p = r` (§7.2, C7): substitute an abstract row named by its component. -/
def whereRow (Γ : Ctx) (a : RSig) (p : List String) (r : Sig) : Except String RSig := do
  let some (.rcomp rc) := a.body.lookupPath p | throw s!"no row component `{pathStr p}`"
  let (fs, t) ← rc.flat
  let notAbs : Except String RSig := throw s!"row component `{pathStr p}` is not abstract"
  let some ρ := t | notAbs
  unless fs.isEmpty do throw s!"row component `{pathStr p}` is not abstract"
  let some (_, L) := a.rows.find? (·.1 == ρ) | notAbs
  for x in r.ftv do
    if a.tvars.contains x then throw s!"`{x}` would escape its scope"
  for x in r.frv do
    if a.rows.any (·.1 == x) then throw s!"`{x}` would escape its scope"
  let .str .. := r | throw "`where row` needs a row"
  r.wf Γ
  tryCatch (rowLacks Γ r L) fun e => throw s!"`where row {pathStr p}`: {e}"
  pure (RSig.nf { a with rows := a.rows.filter (·.1 != ρ), body := (a.body.subst [] [(ρ, r)]).flatten })

/-- `S − l` on an abstract signature (§5.1): removing a row component leaves its row anonymous
(rooted at a tail), collected (no longer occurs), or is an error (unrooted, C6). -/
def removeR (a : RSig) (l : String) : Except String RSig := do
  let body ← remove a.body l
  for (ρ, _) in a.rows do
    if body.frv.contains ρ && (body.rowRoot ρ).isNone then
      throw s!"removing `{l}` leaves row `{ρ}` unrooted"
  pure (RSig.nf { a with body })

/-! ## Join with row sharing (§5.2) -/

/-- Labels sitting next to ρ (named fields of records or row components whose tail is ρ). -/
partial def Sig.adjacent (ρ : String) : Sig → List String
  | .rcomp r => r.adjacent ρ
  | s@(.str _ _) => match s.flat with
    | .ok (fs, t) => (if t == some ρ then fs.map (·.1) else []) ++ fs.flatMap (·.2.adjacent ρ)
    | .error _ => []
  | .fct _ rs d _ c => if rs.any (·.1 == ρ) then [] else d.adjacent ρ ++ c.adjacent ρ
  | _ => []

/-- State of the join: the meet's output, row equations `v ≐ (K ; t)`, row-component
equations, and fresh rows. -/
structure JoinSt where
  out : MeetOut := {}
  reqs : List (String × Fields × Option String) := []
  fresh : Nat := 0
  newRows : List String := []

abbrev JoinM := StateT JoinSt (Except String)

def freshRow : JoinM String := do
  let st ← get
  let v := s!"ϱ'{st.fresh}"
  set { st with fresh := st.fresh + 1, newRows := st.newRows ++ [v] }
  pure v

def addReq (v : String) (k : Fields) (t : Option String) : JoinM Unit :=
  modify fun st => { st with reqs := st.reqs ++ [(v, k, t)] }

/-- The meet (§5.2) with flexible abstract rows `flex`. Record tails follow the table of §5.2:
a flexible tail absorbs the other side's extra fields (by a row equation), with a fresh tail
unless the other side's tail is rigid. -/
partial def meetR (Γ : Ctx) (flex : List (String × List String)) (path : List String) (s₁ s₂ : Sig) :
    JoinM Sig := do
  let here := pathStr path
  let mo (f : MeetOut → MeetOut) : JoinM Unit := modify fun st => { st with out := f st.out }
  match s₁, s₂ with
  | .typ t₁, .typ t₂ => mo (fun o => { o with eqs := o.eqs ++ [(here, t₁, t₂)] }); pure s₁
  | .val t₁, .val t₂ => mo (fun o => { o with eqs := o.eqs ++ [(here, t₁, t₂)] }); pure s₁
  | .fct .., .fct .. => mo (fun o => { o with fcts := o.fcts ++ [(here, s₁, s₂)] }); pure s₁
  | .rcomp r₁, .rcomp r₂ => mo (fun o => { o with rcs := o.rcs ++ [(here, r₁, r₂)] }); pure s₁
  | .str .., .str .. =>
    let (f₁, t₁) ← liftM (m := Except String) s₁.flat
    let (f₂, t₂) ← liftM (m := Except String) s₂.flat
    let k₁ := f₁.filter fun (l, _) => !f₂.any (·.1 == l)
    let k₂ := f₂.filter fun (l, _) => !f₁.any (·.1 == l)
    let check (ρ : String) (ls : Fields) : JoinM Unit := do
      unless Γ.lacks ρ (ls.map (·.1)) do throw s!"`{ρ}` is not known to lack {ls.map (·.1)}"
    let isFlex (t : String) : Bool := flex.any (·.1 == t)
    -- a flexible row absorbs the other side's extra fields, except those its packed constraint
    -- excludes: it cannot contain them, so they stay next to it (found by the law checks)
    let absorb (ρ : String) (k : Fields) : Fields :=
      let L := (flex.filter (·.1 == ρ)).flatMap (·.2)
      k.filter fun (l, _) => !L.contains l
    let t ← match t₁, t₂ with
      | none, none => pure none
      | some ρ, none =>
        if isFlex ρ then do let n ← freshRow; addReq ρ (absorb ρ k₂) (some n); pure (some n)
        else do check ρ k₂; pure (some ρ)
      | none, some ρ =>
        if isFlex ρ then do let n ← freshRow; addReq ρ (absorb ρ k₁) (some n); pure (some n)
        else do check ρ k₁; pure (some ρ)
      | some ρ, some ρ' =>
        match isFlex ρ, isFlex ρ' with
        | true, true => do
          let n ← freshRow; addReq ρ (absorb ρ k₂) (some n); addReq ρ' (absorb ρ' k₁) (some n)
          pure (some n)
        | true, false => do addReq ρ (absorb ρ k₂) (some ρ'); check ρ' k₁; pure (some ρ')
        | false, true => do addReq ρ' (absorb ρ' k₁) (some ρ); check ρ k₂; pure (some ρ)
        | false, false =>
          if ρ == ρ' then do check ρ (k₁ ++ k₂); pure (some ρ)
          else throw s!"different row tails `..{ρ}` and `..{ρ'}`"
    let mut fs : Fields := []
    for (l, c₁) in f₁ do
      match f₂.lookup l with
      | some c₂ => fs := fs ++ [(l, ← meetR Γ flex (path ++ [l]) c₁ c₂)]
      | none => fs := fs ++ [(l, c₁)]
    pure (.str (fs ++ k₂) (tailSig t))
  | _, _ => throw s!"component `{here}` has different sorts"

/-- Resolve a row through the bindings `φ`. -/
partial def resolveRow (φ : List (String × Fields × Option String)) (fs : Fields)
    (t : Option String) : Fields × Option String :=
  match t with
  | some v => match φ.lookup v with
    | some (fs', t') => resolveRow φ (fs ++ fs') t'
    | none => (fs, t)
  | none => (fs, none)

/-- Row unification (Rémy), for one tail per record (D4): unify `(F₁ ; t₁) ≐ (F₂ ; t₂)` over
the flexible rows. Returns the extended bindings and the component pairs at shared labels,
which must agree. Fresh tails come from `fresh`. -/
def unifyRows (flex : List String) (φ : List (String × Fields × Option String))
    (a b : Fields × Option String) : JoinM (List (String × Fields × Option String) ×
      List (Sig × Sig)) := do
  let (f₁, t₁) := resolveRow φ a.1 a.2
  let (f₂, t₂) := resolveRow φ b.1 b.2
  let pairs := f₁.filterMap fun (l, c₁) => (f₂.lookup l).map (c₁, ·)
  let d₁ := f₁.filter fun (l, _) => !f₂.any (·.1 == l)
  let d₂ := f₂.filter fun (l, _) => !f₁.any (·.1 == l)
  let isFlex (t : Option String) : Bool := t.any flex.contains
  let bind (v : String) (k : Fields) (t : Option String) :
      JoinM (List (String × Fields × Option String)) := do
    if k.any (·.2.frv.contains v) || t == some v then throw s!"row `{v}` occurs in its own solution"
    pure ((v, k, t) :: φ)
  let rowStr (fs : Fields) (t : Option String) : String := (Sig.str fs (tailSig t)).toStr
  let differ : JoinM (List (String × Fields × Option String) × List (Sig × Sig)) :=
    throw s!"rows {rowStr f₁ t₁} and {rowStr f₂ t₂} differ"
  if t₁ == t₂ then
    if d₁.isEmpty && d₂.isEmpty then pure (φ, pairs) else differ
  else if isFlex t₁ then
    let v := t₁.getD ""
    if d₁.isEmpty then pure (← bind v d₂ t₂, pairs)
    else if isFlex t₂ then do
      let n ← freshRow
      let φ ← bind v d₂ (some n)
      let φ := (t₂.getD "", d₁, some n) :: φ
      pure (φ, pairs)
    else differ
  else if isFlex t₂ then
    if d₂.isEmpty then pure (← bind (t₂.getD "") d₁ t₁, pairs) else differ
  else differ

/-- `join(Ξ₁, Ξ₂)` (§5.2) with row sharing: the meet, then row unification, then type
unification, then the checks; lacks constraints of the result are merged. -/
def joinR (Γ : Ctx) (a₁ a₂ : RSig) : Except String RSig := do
  let (.str .., .str ..) := (a₁.body, a₂.body) | throw "join: not a structure"
  let a₂ := a₂.freshen (Γ.tvars ++ a₁.tvars ++ a₁.body.ftv)
    (Γ.rows.map (·.1) ++ a₁.rows.map (·.1) ++ a₁.body.frv)
  let flexT := a₁.tvars ++ a₂.tvars
  let flexRs := a₁.rows ++ a₂.rows
  let run : JoinM (Sig × List (String × Fields × Option String) × List (Sig × Sig)) := do
    let m ← meetR Γ flexRs [] a₁.body a₂.body
    -- solve the row equations, including those from shared row components
    let mut φ : List (String × Fields × Option String) := []
    let mut pairs : List (Sig × Sig) := []
    let mut fuel := 20
    while fuel > 0 do
      fuel := fuel - 1
      let st ← get
      if st.reqs.isEmpty && st.out.rcs.isEmpty then break
      set { st with reqs := [], out := { st.out with rcs := [] } }
      let flex := flexRs.map (·.1) ++ st.newRows
      -- exact equations (shared row components) first
      for (_, r₁, r₂) in st.out.rcs do
        let (f₁, t₁) ← liftM (m := Except String) r₁.flat
        let (f₂, t₂) ← liftM (m := Except String) r₂.flat
        let (φ', ps) ← unifyRows flex φ (f₁, t₁) (f₂, t₂)
        φ := φ'; pairs := pairs ++ ps
      -- then the record meets' sharing: a row absorbs the other side's extra fields only as far
      -- as it can: what it already has, or (if its tail is still open) what it may contain
      for (v, k, t) in st.reqs do
        let (fv, tv) := resolveRow φ [] (some v)
        -- constraints follow equality: every row unified with v's tail restricts it
        let eff := (flexRs.filter fun (x, _) => (resolveRow φ [] (some x)).2 == tv).flatMap (·.2)
        let k := if tv.any flex.contains
          then k.filter fun (l, _) => fv.any (·.1 == l) || !eff.contains l
          else k.filter fun (l, _) => fv.any (·.1 == l)
        let (φ', ps) ← unifyRows flex φ ([], some v) (k, t)
        φ := φ'; pairs := pairs ++ ps
      -- shared components of unified rows: meet them too (their equations join the rest)
      for (c₁, c₂) in pairs do
        let _ ← meetR Γ (flexRs ++ ((← get).newRows.map (·, []))) [] c₁ c₂
      pairs := []
    pure (m, φ, pairs)
  let ((m, φ, _), st) ← run.run {}
  -- types
  let mut θ := []
  for (p, t₁, t₂) in st.out.eqs do
    θ ← unify flexT θ p t₁ t₂
  let solvedT := θ.map fun (a, t) => (a, t.res θ)
  let flexAll := flexRs.map (·.1) ++ st.newRows
  let solvedR := φ.map fun (v, _, _) =>
    let (fs, t) := resolveRow φ [] (some v)
    (v, Sig.str fs (tailSig t))
  let apply (s : Sig) : Sig := (s.subst solvedT solvedR).flatten
  -- functor components are checked, not unified
  for (p, f₁, f₂) in st.out.fcts do
    unless (apply f₁).nf.toStr == (apply f₂).nf.toStr do
      throw s!"functor components `{p}` differ"
  -- lacks: each solved row must respect its packed constraint; tails inherit it
  let mut inherited : List (String × List String) := []
  for (v, L) in flexRs do
    match solvedR.lookup v with
    | none => pure ()
    | some r =>
      let (fs, t) ← r.flat
      for (l, _) in fs do
        if L.contains l then throw s!"abstract row `{v}` must lack `{l}`"
      match t with
      | some w =>
        if flexAll.contains w then inherited := inherited ++ [(w, L)]
        else unless Γ.lacks w L do throw s!"`{w}` is not known to lack {L}"
      | none => pure ()
  let body := apply m
  let restT := flexT.filter fun a => !solvedT.any (·.1 == a)
  let restR := flexAll.filter fun v => !solvedR.any (·.1 == v)
  let rows := restR.map fun v =>
    (v, sortedSet (((flexRs.filter (·.1 == v)).flatMap (·.2)) ++
      ((inherited.filter (·.1 == v)).flatMap (·.2)) ++ body.adjacent v))
  pure (RSig.nf { tvars := restT, rows, body })

end RowModules.ProtoRows
