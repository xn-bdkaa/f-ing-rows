import RowModules.Match2GenSolver

/-!
# Termination probe (exploration, 2026-12-19)

`subO` is `subA` with three-valued results: `none` when the fuel runs out before the answer is
decided. For a problem, `needFuel` is the least fuel at which `subO` decides it. A problem whose
`subO` stays `none` at large fuel is a candidate for divergence. The solver keeps its own fuel
(its failures still read as "no proposal").

Plan: `docs/notes.md`, "Termination: exploration plan".

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules.TermProbe

/-- Three-valued `&&`: a definite `false` wins over an undecided side. -/
def andO : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Three-valued `||`. -/
def orO : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def allO : List (Option Bool) → Option Bool
  | [] => some true
  | x :: xs => andO x (allO xs)

mutual
  def subO (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Option Bool
    | 0, _, _, _ => none
    | f + 1, Γ, s, t =>
      if s = t then some true else
      match s, t with
      | .str r, .str r' => recO sv f Γ r r'
      | .rcomp r, .rcomp r' => andO (recO sv f Γ r r') (recO sv f Γ r' r)
      | .sig x, .sig y => andO (asubO sv f Γ x y) (asubO sv f Γ y x)
      | .fct ks s x, .fct ks' s' x' =>
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          let σ := Subst2.inst ks.length ks'.length ts rs
          andO (some (witFitsB (ks' ++ Γ) ks rs))
            (andO (subO sv f (ks' ++ Γ) s' (s.subst σ)) (asubO sv f (ks' ++ Γ) (x.subst σ) x'))
        let viaSolver := match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
          | some (ts', rs') => try_ ts' rs'
          | none => some false
        match wits ks s' s with
        | some (ts, rs) => orO (try_ ts rs) viaSolver
        | none => viaSolver
      | _, _ => some false
  def recO (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Option Bool
    | f, Γ, r, r' => andO (some (r.tailLeB r')) (allO (r'.fields.attach.map fun ⟨(l, s₂), _⟩ =>
        match r.lookup l with
        | some s₁ => subO sv f Γ s₁ s₂
        | none => some false))
  def asubO (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Option Bool
    | 0, _, _, _ => none
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
        andO (some (witFitsB (ks ++ Γ) ks' rs))
          (subO sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)))
      let viaSolver := match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
        | some (ts', rs') => try_ ts' rs'
        | none => some false
      match wits ks' s s' with
      | some (ts, rs) => orO (try_ ts rs) viaSolver
      | none => viaSolver
end

/-- The least fuel (up to `cap`) at which the problem is decided, with the answer. -/
def needFuel (cap : Nat) (s t : Sig2) : Option (Nat × Bool) := Id.run do
  for f in List.range (cap + 1) do
    match subO genSolver f [] s t with
    | some b => return some (f, b)
    | none => pure ()
  return none

/-! ## Random small problems -/

def nextR (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A number below `n` and the next state. -/
def pick (s n : Nat) : Nat × Nat := let s' := nextR s; ((s' / 65536) % (max n 1), s')

def labelsPool : List Label := ["a", "b", "c"]

def subsetOf (bits : Nat) : List Label :=
  (labelsPool.zipIdx.filter fun (_, i) => (bits / 2 ^ i) % 2 = 1).map (·.1)

mutual
  /-- A random signature at depth `d` with `rows` row variables in scope. -/
  partial def gen : Nat → Nat → Nat → Sig2 × Nat
    | 0, _, s => let (k, s) := pick s 2; (if k = 0 then .val .int else .val (.base "b"), s)
    | d + 1, rows, s =>
      let (k, s) := pick s 4
      match k with
      | 0 => (.val .int, s)
      | 1 | 2 => genRec d rows s
      | _ =>
        let (bits, s) := pick s 8
        let (fs₁, s) := genFields d (rows + 1) (subsetOf bits) s
        let (bits₂, s) := pick s 8
        let (fs₂, s) := genFields d (rows + 1) (subsetOf bits₂) s
        let (tk, s) := pick s (rows + 2)
        let tail : Option Nat := if tk = rows + 1 then none else some tk
        let (lb, s) := pick s 8
        (.fct [.row ⟨subsetOf lb, 0⟩] (.str (Row2.ofFlat fs₁ (some 0)))
          (.ex [] (.str (Row2.ofFlat fs₂ tail))), s)
  partial def genRec : Nat → Nat → Nat → Sig2 × Nat
    | d, rows, s =>
      let (bits, s) := pick s 8
      let (fs, s) := genFields d rows (subsetOf bits) s
      let (tk, s) := pick s (rows + 1)
      let tail : Option Nat := if rows = 0 ∨ tk = rows then none else some tk
      (.str (Row2.ofFlat fs tail), s)
  partial def genFields : Nat → Nat → List Label → Nat → List (Label × Sig2) × Nat
    | _, _, [], s => ([], s)
    | d, rows, l :: ls, s =>
      let (c, s) := gen d rows s
      let (fs, s) := genFields d rows ls s
      ((l, c) :: fs, s)
end

mutual
  /-- Mutate towards a subtype candidate: sometimes add a field, sometimes regenerate. -/
  partial def mutate : Nat → Nat → Sig2 → Nat → Sig2 × Nat
    | 0, _, t, s => (t, s)
    | d + 1, rows, t, s =>
      let (k, s) := pick s 8
      if k = 0 then gen (d + 1) rows s else
      match t with
      | .str r =>
        let (fs, s) := mutateFields d rows r.fields s
        let (k₂, s) := pick s 3
        if k₂ = 0 then
          let (c, s) := gen d rows s
          (.str (Row2.ofFlat (fs ++ [("z", c)]) r.tailVar), s)
        else (.str (Row2.ofFlat fs r.tailVar), s)
      | .fct ks dom (.ex [] cod) =>
        let (dom', s) := mutate d (rows + ks.length) dom s
        let (cod', s) := mutate d (rows + ks.length) cod s
        (.fct ks dom' (.ex [] cod'), s)
      | t => (t, s)
  partial def mutateFields : Nat → Nat → List (Label × Sig2) → Nat → List (Label × Sig2) × Nat
    | _, _, [], s => ([], s)
    | d, rows, (l, c) :: fs, s =>
      let (c', s) := mutate d rows c s
      let (fs', s) := mutateFields d rows fs s
      ((l, c') :: fs', s)
end

/-- `n` random pairs at depth `d`, from seed `s`. -/
def pairs (n d s : Nat) : List (Sig2 × Sig2) := Id.run do
  let mut out := []
  let mut st := s
  for _ in List.range n do
    let (g, s₁) := gen d 0 st
    let (f, s₂) := mutate d 0 g s₁
    out := (f, g) :: out
    st := s₂
  return out

/-- Distribution of needed fuel, and the undecided problems at `cap`. -/
def survey (n d s cap : Nat) : List (Nat × Nat) × List (Sig2 × Sig2) := Id.run do
  let mut hist : List (Nat × Nat) := []
  let mut stuck := []
  for (f, g) in pairs n d s do
    match needFuel cap f g with
    | some (k, _) =>
      hist := match hist.lookup k with
        | some c => (k, c + 1) :: hist.filter (·.1 != k)
        | none => (k, 1) :: hist
    | none => stuck := (f, g) :: stuck
  return (hist.mergeSort (fun a b => a.1 ≤ b.1), stuck)

/-- Summary: (decided-true, decided-false, max fuel needed, disagreements with `subA`, stuck). -/
def survey2 (n d s cap : Nat) : Nat × Nat × Nat × Nat × List (Sig2 × Sig2) := Id.run do
  let mut t := 0
  let mut fl := 0
  let mut mx := 0
  let mut dis := 0
  let mut stuck := []
  for (f, g) in pairs n d s do
    match needFuel cap f g with
    | some (k, b) =>
      if b then t := t + 1 else fl := fl + 1
      mx := max mx k
      if subA genSolver cap [] f g != b then dis := dis + 1
    | none => stuck := (f, g) :: stuck
  return (t, fl, mx, dis, stuck)

/-- For the real checker: the last fuel ≤ `cap` at which the answer changes, and whether it ever
goes from `true` to `false` (fuel non-monotonicity). -/
def stab (cap : Nat) (f g : Sig2) : Nat × Bool := Id.run do
  let mut last := 0
  let mut prev := subA genSolver 0 [] f g
  let mut flip := false
  for k in List.range cap do
    let cur := subA genSolver (k + 1) [] f g
    if cur != prev then
      last := k + 1
      if prev && !cur then flip := true
    prev := cur
  return (last, flip)

/-- (true answers, max stabilisation fuel, flips, problems still changing in the top half). -/
def survey3 (n d s cap : Nat) : Nat × Nat × Nat × List (Sig2 × Sig2) := Id.run do
  let mut t := 0
  let mut mx := 0
  let mut flips := 0
  let mut late := []
  for (f, g) in pairs n d s do
    let (last, flip) := stab cap f g
    if subA genSolver cap [] f g then t := t + 1
    mx := max mx last
    if flip then flips := flips + 1
    if 2 * last > cap then late := (f, g) :: late
  return (t, mx, flips, late)

mutual
  /-- Nesting depth over all constructors. -/
  def sdp : Sig2 → Nat
    | .val _ | .typ _ => 1
    | .sig x => adp x + 1
    | .str r | .rcomp r => rdp r + 1
    | .fct _ s x => max (sdp s) (adp x) + 1
  def adp : ASig2 → Nat
    | .ex _ s => sdp s + 1
  def rdp : Row2 → Nat
    | .nil => 0
    | .cons _ s r => max (sdp s) (rdp r)
    | .tail (.var _) => 0
    | .tail (.nest r) => rdp r
end

/-- The largest excess of the stabilisation fuel over the two depths, with a witness. -/
def excess (n d s cap : Nat) : Int × Option (Sig2 × Sig2) := Id.run do
  let mut best : Int := -1000
  let mut arg := none
  for (f, g) in pairs n d s do
    let (last, _) := stab cap f g
    let e : Int := (last : Int) - (sdp f + sdp g : Nat)
    if e > best then
      best := e
      arg := some (f, g)
  return (best, arg)

/-! ## A generator biased towards copying: binders reused inside nested functors -/

mutual
  /-- Like `gen`, but records end in a row variable whenever one is in scope, and functors are
  likelier, so binders are reused in nested domains and codomains. -/
  partial def genB : Nat → Nat → Nat → Sig2 × Nat
    | 0, _, s => let (k, s) := pick s 2; (if k = 0 then .val .int else .val (.base "b"), s)
    | d + 1, rows, s =>
      let (k, s) := pick s 5
      if k ≤ 1 then genRecB d rows s
      else if k = 2 then (.val .int, s)
      else
        let (bits, s) := pick s 8
        let (fs₁, s) := genFieldsB d (rows + 1) (subsetOf bits) s
        let (bits₂, s) := pick s 8
        let (fs₂, s) := genFieldsB d (rows + 1) (subsetOf bits₂) s
        let (tk, s) := pick s (rows + 1)
        (.fct [.row ⟨[], 0⟩] (.str (Row2.ofFlat fs₁ (some 0)))
          (.ex [] (.str (Row2.ofFlat fs₂ (some tk)))), s)
  partial def genRecB : Nat → Nat → Nat → Sig2 × Nat
    | d, rows, s =>
      let (bits, s) := pick s 8
      let (fs, s) := genFieldsB d rows (subsetOf bits) s
      let (tk, s) := pick s (rows + 1)
      (.str (Row2.ofFlat fs (if rows = 0 then none else some (tk % rows))), s)
  partial def genFieldsB : Nat → Nat → List Label → Nat → List (Label × Sig2) × Nat
    | _, _, [], s => ([], s)
    | d, rows, l :: ls, s =>
      let (c, s) := genB d rows s
      let (fs, s) := genFieldsB d rows ls s
      ((l, c) :: fs, s)
end

def pairsB (n d s : Nat) : List (Sig2 × Sig2) := Id.run do
  let mut out := []
  let mut st := s
  for _ in List.range n do
    let (g, s₁) := genB d 0 st
    let (f, s₂) := mutate d 0 g s₁
    out := (f, g) :: out
    st := s₂
  return out

/-- (max stabilisation fuel, max excess over the depth sum, flips, still changing late). -/
def surveyB (n d s cap : Nat) : Nat × Int × Nat × Nat := Id.run do
  let mut mx := 0
  let mut ex : Int := -1000
  let mut flips := 0
  let mut late := 0
  for (f, g) in pairsB n d s do
    let (last, flip) := stab cap f g
    mx := max mx last
    ex := max ex ((last : Int) - (sdp f + sdp g : Nat))
    if flip then flips := flips + 1
    if 2 * last > cap then late := late + 1
  return (mx, ex, flips, late)

/-! ## Hill-climbing on the excess -/

def excessOf (cap : Nat) (f g : Sig2) : Int :=
  ((stab cap f g).1 : Int) - (sdp f + sdp g : Nat)

/-- From `starts` random problems, `steps` mutations each (of either side, or a fresh deeper side),
keeping a mutation when the excess does not drop. Returns the best excess and its problem. -/
def climb (starts steps d s cap : Nat) : Int × Option (Sig2 × Sig2) := Id.run do
  let mut best : Int := -1000
  let mut arg := none
  let mut st := s
  for _ in List.range starts do
    let (g, s₁) := genB d 0 st
    let (f, s₂) := mutate d 0 g s₁
    st := s₂
    let mut cf := f
    let mut cg := g
    let mut ce := excessOf cap f g
    for _ in List.range steps do
      let (k, s₃) := pick st 3
      st := s₃
      let (nf, ng, s₄) := match k with
        | 0 => let (x, s') := mutate (d + 1) 0 cf st; (x, cg, s')
        | 1 => let (x, s') := mutate (d + 1) 0 cg st; (cf, x, s')
        | _ => let (x, s') := mutate (d + 1) 0 cg st; let (y, s'') := mutate (d + 1) 0 x s'; (y, x, s'')
      st := s₄
      let ne := excessOf cap nf ng
      if ne ≥ ce then
        cf := nf; cg := ng; ce := ne
    if ce > best then
      best := ce; arg := some (cf, cg)
  return (best, arg)

/-! ## Chains: thin deep records ending in row variables, binders used at several chain ends -/

/-- `chain n t`: `{x : {x : … {..t}}}`, `n` records deep, the last ending in `t`. -/
def chainR : Nat → Option Nat → Sig2
  | 0, t => .str (Row2.ofFlat [] t)
  | n + 1, t => .str (Row2.ofFlat [("x", chainR n t)] none)

mutual
  /-- Chain-shaped signatures: records have one or two fields (`x`, `y`), often a row tail;
  functors bind one row used at the end of several chains. -/
  partial def genC : Nat → Nat → Nat → Sig2 × Nat
    | 0, rows, s =>
      if rows = 0 then (.val .int, s) else
      let (k, s) := pick s 3
      if k = 0 then (.val .int, s) else let (t, s) := pick s rows; (chainR 0 (some t), s)
    | d + 1, rows, s =>
      let (k, s) := pick s 6
      if k ≤ 2 then
        let (c, s) := genC d rows s
        let (two, s) := pick s 3
        let (tk, s) := pick s (rows + 1)
        let tail : Option Nat := if rows = 0 ∨ tk = rows then none else some tk
        if two = 0 then
          let (c₂, s) := genC d rows s
          (.str (Row2.ofFlat [("x", c), ("y", c₂)] tail), s)
        else (.str (Row2.ofFlat [("x", c)] tail), s)
      else if k = 3 then (.val .int, s)
      else
        let (n₁, s) := pick s 3
        let (n₂, s) := pick s 3
        let (body, s) := genC d (rows + 1) s
        let (cod, s) := genC d (rows + 1) s
        (.fct [.row ⟨[], 0⟩] (.str (Row2.ofFlat [("x", chainR n₁ (some 0)), ("y", body)] (some 0)))
          (.ex [] (.str (Row2.ofFlat [("x", chainR n₂ (some 0)), ("y", cod)] none))), s)
end

mutual
  /-- Plant one difference (an extra field) at a random depth. -/
  partial def plant : Nat → Sig2 → Nat → Sig2 × Nat
    | 0, .str r, s => (.str (Row2.ofFlat (r.fields ++ [("z", .val .int)]) r.tailVar), s)
    | _, .str r, s =>
      match r.fields with
      | [] => (.str (Row2.ofFlat [("z", .val .int)] r.tailVar), s)
      | fs =>
        let (i, s) := pick s fs.length
        let (dd, s) := pick s 6
        let (c, s) := plant dd (fs[i]!).2 s
        (.str (Row2.ofFlat (fs.set i ((fs[i]!).1, c)) r.tailVar), s)
    | d, .fct ks dom (.ex [] cod), s =>
      let (k, s) := pick s 2
      if k = 0 then let (dom', s) := plant d dom s; (.fct ks dom' (.ex [] cod), s)
      else let (cod', s) := plant d cod s; (.fct ks dom (.ex [] cod'), s)
    | _, t, s => (t, s)
end

/-- (max stabilisation fuel, max excess over the depth sum, a worst problem). -/
def surveyC (n d s cap : Nat) : Nat × Int × Option (Sig2 × Sig2) := Id.run do
  let mut mx := 0
  let mut ex : Int := -1000
  let mut arg := none
  let mut st := s
  for _ in List.range n do
    let (g, s₁) := genC d 0 st
    let (dd, s₂) := pick s₁ 8
    let (f, s₃) := plant dd g s₂
    st := s₃
    let (last, _) := stab cap f g
    mx := max mx last
    let e : Int := (last : Int) - (sdp f + sdp g : Nat)
    if e > ex then
      ex := e; arg := some (f, g)
  return (mx, ex, arg)

/-- Max of `stab − max(depth)` and of `stab / max(depth)`-ish: (max stab, max (stab − max depth),
max depth seen). -/
def surveyMax (n d s cap : Nat) : Nat × Int × Nat := Id.run do
  let mut mx := 0
  let mut ex : Int := -1000
  let mut dmax := 0
  let mut st := s
  for _ in List.range n do
    let (g, s₁) := genC d 0 st
    let (dd, s₂) := pick s₁ 8
    let (f, s₃) := plant dd g s₂
    st := s₃
    let (last, _) := stab cap f g
    mx := max mx last
    ex := max ex ((last : Int) - (max (sdp f) (sdp g) : Nat))
    dmax := max dmax (max (sdp f) (sdp g))
  return (mx, ex, dmax)

/-! ## Copy-swap: a family refuting `stab ≤ max(depth F, depth G)` (2026-12-19)

`A = ∀ρ₁ρ₂. {d1 : ⟨..ρ₁⟩, d2 : ⟨..ρ₂⟩} → Chain_n[{p : ⟨..ρ₂⟩, q : ⟨..ρ₁⟩}]` and
`B = {d1 : ⟨w : D₁⟩, d2 : ⟨w : D₂⟩} → ∃ν. Chain_n[{p : ⟨..ν⟩, q : ⟨..ν⟩}]` (`⟨⟩` = `rcomp`, so
the rows are forced), with `D₁`, `D₂` depth-`m` chains equal up to field order at the bottom.
The domain copies `D₁`, `D₂` into `A`'s codomain; the codomain's `ν` copies `D₂` onto `D₁`'s
place, so two copies are compared at depth `n + m`. Measured: `stab = 2m + 6` for `n = m`,
while the depths are `m + 4` and `m + 5`. -/

def csRec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def csRc (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .rcomp (Row2.ofFlat fs t)
def csWrap : Nat → Sig2 → Sig2
  | 0, x => x
  | n + 1, x => csRec [("x", csWrap n x)]
def csDeep (m : Nat) (o : Bool) : Sig2 :=
  csWrap m (csRec (if o then [("e", .val .int), ("z", .val .int)]
    else [("z", .val .int), ("e", .val .int)]))
def csA (n : Nat) : Sig2 :=
  .fct [.row ⟨[], 0⟩, .row ⟨[], 0⟩] (csRec [("d1", csRc [] (some 0)), ("d2", csRc [] (some 1))])
    (.ex [] (csWrap n (csRec [("p", csRc [] (some 1)), ("q", csRc [] (some 0))])))
def csB (n m : Nat) : Sig2 :=
  .fct [] (csRec [("d1", csRc [("w", csDeep m true)]), ("d2", csRc [("w", csDeep m false)])])
    (.ex [.row ⟨[], 0⟩] (csWrap n (csRec [("p", csRc [] (some 0)), ("q", csRc [] (some 0))])))

/-- `(m, answer, stab, depth A, depth B)` along the family. -/
def copySwap (ms : List Nat) : List (Nat × Bool × Nat × Nat × Nat) :=
  ms.map fun m =>
    let cap := 5 * m + 40
    (m, subA genSolver cap [] (csA m) (csB m m), (stab cap (csA m) (csB m m)).1, sdp (csA m),
      sdp (csB m m))

/-! ## k-level copy-swap: refutes `stab ≤ depth F + depth G` (2026-12-19)

Level 1 only copies `D₁`, `D₂` (depth `m`) into the right codomain; every further level extends
the previous copies by a chain of length `n` in a functor domain (shallow in the syntax: the
copies are bare row variables there) and compares two extended copies under a further chain.
Measured with `n = m = 8`: the least fuel deciding (`true`) is 35, 47, 59, 71 for 2–5 levels
(+12 = m + 4 per level), while each side's depth grows by 3 per level (16, 19, 22, 25). -/

/-- A side, k levels: ∀ρa ρb. {e1:⟨..ρa⟩, e2:⟨..ρb⟩} → {cmp: Chain[{p:⟨..ρb⟩, q:⟨..ρa⟩}], p:⟨..ρb⟩, q:⟨..ρa⟩, h: next} -/
def ckA (n : Nat) : Nat → Sig2
  | 0 => .val .int
  | k + 1 => .fct [(.row ⟨[], 0⟩), (.row ⟨[], 0⟩)] (csRec [("e1", csRc [] (some 0)), ("e2", csRc [] (some 1))])
      (.ex [] (csRec [("cmp", csWrap n (csRec [("p", csRc [] (some 1)), ("q", csRc [] (some 0))])),
        ("p", csRc [] (some 1)), ("q", csRc [] (some 0)), ("h", ckA n k)]))
/-- B side codomain, under the p-copy (var 0) and the q-copy (var 1) of the previous level. -/
def ckCod (n : Nat) (next : Sig2) : ASig2 :=
  .ex [(.row ⟨[], 0⟩), (.row ⟨[], 0⟩), (.row ⟨[], 0⟩)] (csRec [("cmp", csWrap n (csRec [("p", csRc [] (some 2)), ("q", csRc [] (some 2))])),
    ("p", csRc [] (some 0)), ("q", csRc [] (some 1)), ("h", next)])
/-- B side, inner level: domain pieces extend the previous copies by a chain. -/
def ckB (n : Nat) : Nat → Sig2
  | 0 => .val .int
  | k + 1 => .fct [] (csRec [("e1", csRc [("w", csWrap n (csRc [] (some 1)))]), ("e2", csRc [("w", csWrap n (csRc [] (some 0)))])])
      (ckCod n (ckB n k))
def ckTop (n m k : Nat) : Sig2 :=
  .fct [] (csRec [("e1", csRc [("w", csDeep m true)]), ("e2", csRc [("w", csDeep m false)])]) (ckCod n (ckB n k))


/-- The least fuel at which the checker answers `true`, below `cap`. -/
def firstTrue (cap : Nat) (F G : Sig2) : Option Nat :=
  (List.range cap).find? fun f => subA genSolver f [] F G

/-- `(levels, least fuel, depth A, depth B)` for `m = n`, `k + 1` levels. -/
def copySwapK (m : Nat) (ks : List Nat) : List (Nat × Option Nat × Nat × Nat) :=
  ks.map fun k => (k + 1, firstTrue ((k + 3) * (m + 10)) (ckA m (k + 1)) (ckTop m m k),
    sdp (ckA m (k + 1)), sdp (ckTop m m k))

/-! ## Generator with `∃` row binders in codomains and `rcomp` records (2026-12-19)

The earlier generators never produced either, and copies of copies need both: `rcomp` forces
the row witnesses, and a codomain's `∃` re-copies pieces from a substituted codomain. -/

mutual
  partial def sz : Sig2 → Nat
    | .val _ | .typ _ => 1
    | .sig x => asz x + 1
    | .str r | .rcomp r => rsz r + 1
    | .fct _ s x => sz s + asz x + 1
  partial def asz : ASig2 → Nat
    | .ex _ s => sz s + 1
  partial def rsz : Row2 → Nat
    | .nil => 0
    | .cons _ s r => sz s + rsz r
    | .tail (.var _) => 1
    | .tail (.nest r) => rsz r
end

mutual
  /-- `rows`: row variables in scope. -/
  partial def genE : Nat → Nat → Nat → Sig2 × Nat
    | 0, rows, s =>
      let (k, s) := pick s 3
      if k = 0 ∨ rows = 0 then (.val .int, s)
      else let (t, s) := pick s rows; let (rc, s) := pick s 2
        (if rc = 0 then .rcomp (.tail (.var t)) else .str (.tail (.var t)), s)
    | d + 1, rows, s =>
      let (k, s) := pick s 7
      if k ≤ 2 then genRecE d rows s
      else if k = 3 then genE 0 rows s
      else
        let (nb, s) := pick s 3
        let (fs₁, s) := genFieldsE d (rows + nb) ["a", "b"] s
        let (nx, s) := pick s 3
        let (bits, s) := pick s 4
        let (fs₂, s) := genFieldsE d (rows + nb + nx) (subsetOf bits) s
        let (rc, s) := pick s 2
        let (tk, s) := pick s (rows + nb + nx + 1)
        let tail : Option Nat := if tk = rows + nb + nx then none else some tk
        (.fct (List.replicate nb (.row ⟨[], 0⟩)) (.str (Row2.ofFlat fs₁ none))
          (.ex (List.replicate nx (.row ⟨[], 0⟩))
            (if rc = 0 then .rcomp (Row2.ofFlat fs₂ tail) else .str (Row2.ofFlat fs₂ tail))), s)
  partial def genRecE : Nat → Nat → Nat → Sig2 × Nat
    | d, rows, s =>
      let (bits, s) := pick s 8
      let (fs, s) := genFieldsE d rows (subsetOf bits) s
      let (tk, s) := pick s (rows + 1)
      let tail : Option Nat := if rows = 0 ∨ tk = rows then none else some tk
      let (rc, s) := pick s 3
      (if rc = 0 then .rcomp (Row2.ofFlat fs tail) else .str (Row2.ofFlat fs tail), s)
  partial def genFieldsE : Nat → Nat → List Label → Nat → List (Label × Sig2) × Nat
    | _, _, [], s => ([], s)
    | d, rows, l :: ls, s =>
      let (c, s) := genE d rows s
      let (fs, s) := genFieldsE d rows ls s
      ((l, c) :: fs, s)
end

/-- A random pair: `G` fresh; `F` a fresh signature of the same shape class, or a mutation of `G`. -/
def pairE (d s : Nat) : (Sig2 × Sig2) × Nat :=
  let (g, s) := genE d 0 s
  let (k, s) := pick s 2
  if k = 0 then let (f, s) := genE d 0 s; ((f, g), s)
  else let (f, s) := mutate d 0 g s; ((f, g), s)

/-- (answers true, max stab, max (stab − max depth), max (stab − (size F + size G)), flips). -/
def surveyE (n d s cap : Nat) : Nat × Nat × Int × Int × Nat := Id.run do
  let mut t := 0
  let mut mx := 0
  let mut exD : Int := -1000
  let mut exS : Int := -1000
  let mut flips := 0
  let mut st := s
  for _ in List.range n do
    let ((f, g), s') := pairE d st
    st := s'
    let (last, flip) := stab cap f g
    if subA genSolver cap [] f g then t := t + 1
    mx := max mx last
    exD := max exD ((last : Int) - (max (sdp f) (sdp g) : Nat))
    exS := max exS ((last : Int) - (sz f + sz g : Nat))
    if flip then flips := flips + 1
  return (t, mx, exD, exS, flips)

mutual
  /-- Replace a random subterm by a fresh `genE` one. -/
  partial def mutE : Nat → Nat → Sig2 → Nat → Sig2 × Nat
    | d, rows, t, s =>
      let (k, s) := pick s 5
      if k = 0 then genE d rows s else
      match t with
      | .str r => let (fs, s) := mutFE d rows r.fields s; (.str (Row2.ofFlat fs r.tailVar), s)
      | .rcomp r => let (fs, s) := mutFE d rows r.fields s; (.rcomp (Row2.ofFlat fs r.tailVar), s)
      | .fct ks dom (.ex ks₂ cod) =>
        let (j, s) := pick s 2
        if j = 0 then let (dom', s) := mutE d (rows + ks.length) dom s; (.fct ks dom' (.ex ks₂ cod), s)
        else let (cod', s) := mutE d (rows + ks.length + ks₂.length) cod s; (.fct ks dom (.ex ks₂ cod'), s)
      | t => (t, s)
  partial def mutFE : Nat → Nat → List (Label × Sig2) → Nat → List (Label × Sig2) × Nat
    | _, _, [], s => ([], s)
    | d, rows, (l, c) :: fs, s =>
      let (i, s) := pick s (fs.length + 1)
      if i = 0 then let (c', s) := mutE d rows c s; ((l, c') :: fs, s)
      else let (fs', s) := mutFE d rows fs s; ((l, c) :: fs', s)
end

/-- Hill-climb on `stab − w·(max depth)` (score), from `starts` random pairs. Returns the best
(stab, max depth, size F + size G) per start, sorted by stab − max depth. -/
def climbE (starts steps d s cap : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut out := []
  let mut st := s
  for _ in List.range starts do
    let ((f, g), s₁) := pairE d st
    st := s₁
    let mut cf := f
    let mut cg := g
    let score := fun (f g : Sig2) => ((stab cap f g).1 : Int) - (max (sdp f) (sdp g) : Nat)
    let mut ce := score f g
    for _ in List.range steps do
      let (k, s₂) := pick st 3
      st := s₂
      let (nf, ng, s₃) := match k with
        | 0 => let (x, s') := mutE 2 0 cf st; (x, cg, s')
        | 1 => let (x, s') := mutE 2 0 cg st; (cf, x, s')
        | _ => let (x, s') := mutE 2 0 cg st; (x, cg, s')
      st := s₃
      if sz nf + sz ng ≤ 120 then
        let ne := score nf ng
        if ne ≥ ce then cf := nf; cg := ng; ce := ne
    out := ((stab cap cf cg).1, max (sdp cf) (sdp cg), sz cf + sz cg) :: out
  return out.mergeSort fun a b => (a.1 : Int) - a.2.1 ≥ (b.1 : Int) - b.2.1

/-! ## Origin tracking (2026-12-19)

Every record node of the input gets a tag field `§n` (`tagS`), which the instrumented checker
`subL` ignores: it decides with the erased terms (`eraseS`), but substitutes on tagged terms, so
copied pieces keep their tags (a spliced record node carries both its own tag and the piece's).
Witnesses proposed by the solver are untagged (fresh material). `subL` counts
* `inTerm`: calls where some root-to-leaf path of an argument meets a tag twice;
* `onPath`: record steps consuming a tag already consumed earlier on the recursion path. -/

def isTag (l : Label) : Bool := l.startsWith "§"

mutual
  partial def tagS : Sig2 → Nat → Sig2 × Nat
    | .str r, n => let (r', n') := tagR r (n + 1); (.str (.cons ("§" ++ toString n) (.val .int) r'), n')
    | .rcomp r, n => let (r', n') := tagR r (n + 1); (.rcomp (.cons ("§" ++ toString n) (.val .int) r'), n')
    | .sig x, n => let (x', n') := tagA x n; (.sig x', n')
    | .fct ks d x, n => let (d', n) := tagS d n; let (x', n) := tagA x n; (.fct ks d' x', n)
    | t, n => (t, n)
  partial def tagA : ASig2 → Nat → ASig2 × Nat
    | .ex ks b, n => let (b', n') := tagS b n; (.ex ks b', n')
  partial def tagR : Row2 → Nat → Row2 × Nat
    | .cons l s r, n => let (s', n) := tagS s n; let (r', n) := tagR r n; (.cons l s' r', n)
    | .tail (.nest r), n => let (r', n') := tagR r n; (.tail (.nest r'), n')
    | r, n => (r, n)
end

mutual
  partial def eraseS : Sig2 → Sig2
    | .str r => .str (eraseR r)
    | .rcomp r => .rcomp (eraseR r)
    | .sig x => .sig (eraseA x)
    | .fct ks d x => .fct ks (eraseS d) (eraseA x)
    | t => t
  partial def eraseA : ASig2 → ASig2
    | .ex ks b => .ex ks (eraseS b)
  partial def eraseR : Row2 → Row2
    | .cons l s r => if isTag l then eraseR r else .cons l (eraseS s) (eraseR r)
    | .tail (.nest r) => .tail (.nest (eraseR r))
    | r => r
end

def tagsOf (r : Row2) : List Label := r.labels.filter isTag

mutual
  /-- Some root-to-leaf path meets a tag twice. -/
  partial def repS (seen : List Label) : Sig2 → Bool
    | .str r | .rcomp r =>
      let ts := tagsOf r
      ts.any (· ∈ seen) || !(decide ts.Nodup) || r.fields.any fun (l, c) => !isTag l && repS (seen ++ ts) c
    | .sig (.ex _ b) => repS seen b
    | .fct _ d (.ex _ b) => repS seen d || repS seen b
    | _ => false
end

def remL (rs rt : Row2) : Option Tail2 :=
  let lt := (eraseR rt).labels
  if lt.all (· ∈ rs.labels) then
    some (.nest (Row2.ofFlat (rs.fields.filter fun p => p.1 ∉ lt) rs.tailVar))
  else none

/-- Tagged exact witnesses: decided on the erased terms, pieces cut from the tagged source. -/
def witsL (ks : List Kind2) (src tgt : Sig2) : Option ((Nat → Ty) × (Nat → Tail2)) := do
  let (ts, _) ← wits ks (eraseS src) (eraseS tgt)
  let rsL ← (List.range ks.length).mapM fun i =>
    match (ks[i]? : Option Kind2) with
    | some (Kind2.row _) => do
      let p ← (eraseS tgt).rowRoot i
      let st ← tgt.lookupPath p
      let ss ← src.lookupPath p
      match st, ss with
      | .str rt, .str rs => remL rs rt
      | .rcomp rt, .rcomp rs => remL rs rt
      | _, _ => none
    | _ => some (.var 0)
  pure (ts, fun i => rsL.getD i (.var 0))

def eraseT : Tail2 → Tail2
  | .nest r => .nest (eraseR r)
  | t => t

structure Viol where
  inTerm : Nat := 0
  onPath : Nat := 0
  calls : Nat := 0
  /-- The largest number of times one tag is consumed (per side) on one recursion path. -/
  mult : Nat := 0
deriving Inhabited

def Viol.add (a b : Viol) : Viol :=
  ⟨a.inTerm + b.inTerm, a.onPath + b.onPath, a.calls + b.calls, max a.mult b.mult⟩

mutual
  partial def subL : Nat → Ctx2 → List Label → Sig2 → Sig2 → Bool × Viol
    | 0, _, _, _, _ => (false, {})
    | f + 1, Γ, path, s, t =>
      let v₀ : Viol := { inTerm := if repS [] s || repS [] t then 1 else 0, calls := 1 }
      if eraseS s = eraseS t then (true, v₀) else
      let (b, v) : Bool × Viol := match s, t with
        | .str r, .str r' => recL f Γ path r r'
        | .rcomp r, .rcomp r' =>
          let (b₁, v₁) := recL f Γ path r r'
          if b₁ then let (b₂, v₂) := recL f Γ path r' r; (b₂, v₁.add v₂) else (false, v₁)
        | .sig x, .sig y =>
          let (b₁, v₁) := asubL f Γ path x y
          if b₁ then let (b₂, v₂) := asubL f Γ path y x; (b₂, v₁.add v₂) else (false, v₁)
        | .fct ks s₀ x, .fct ks' s' x' =>
          let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
            let σ := Subst2.inst ks.length ks'.length ts rs
            if witFitsB (ks' ++ Γ) ks (fun i => eraseT (rs i)) then
              let (b₁, v₁) := subL f (ks' ++ Γ) path s' (s₀.subst σ)
              if b₁ then let (b₂, v₂) := asubL f (ks' ++ Γ) path (x.subst σ) x'; (b₂, v₁.add v₂)
              else (false, v₁)
            else (false, {})
          let viaSolver := fun (_ : Unit) =>
            match genSolver f (ks' ++ Γ) ks
                (fctProbs ks ks' (eraseS s₀) (eraseA x) (eraseS s') (eraseA x')) with
            | some (ts', rs') => try_ ts' rs'
            | none => (false, {})
          match witsL ks s' s₀ with
          | some (ts, rs) =>
            let (b₁, v₁) := try_ ts rs
            if b₁ then (true, v₁) else let (b₂, v₂) := viaSolver (); (b₂, v₁.add v₂)
          | none => viaSolver ()
        | _, _ => (false, {})
      (b, v₀.add v)
  partial def recL : Nat → Ctx2 → List Label → Row2 → Row2 → Bool × Viol
    | f, Γ, path, r, r' =>
      let tl := (tagsOf r).map ("L" ++ ·)
      let tr := (tagsOf r').map ("R" ++ ·)
      let ts := tl ++ tr
      let path' := path ++ ts
      let v₀ : Viol := { onPath := if ts.any (· ∈ path) then 1 else 0,
                         mult := ts.foldl (fun m t => max m (path'.count t)) 0 }
      if !(eraseR r).tailLeB (eraseR r') then (false, v₀) else
      (r'.fields.filter fun (l, _) => !isTag l).foldl (init := (true, v₀)) fun (acc, v) (l, s₂) =>
        if !acc then (false, v) else
        match r.lookup l with
        | some s₁ => let (b, v') := subL f Γ path' s₁ s₂; (b, v.add v')
        | none => (false, v)
  partial def asubL : Nat → Ctx2 → List Label → ASig2 → ASig2 → Bool × Viol
    | 0, _, _, _, _ => (false, {})
    | f + 1, Γ, path, .ex ks s, .ex ks' s' =>
      let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
        if witFitsB (ks ++ Γ) ks' (fun i => eraseT (rs i)) then
          subL f (ks ++ Γ) path s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
        else (false, {})
      let viaSolver := fun (_ : Unit) =>
        match genSolver f (ks ++ Γ) ks' (exProbs ks ks' (eraseS s) (eraseS s')) with
        | some (ts', rs') => try_ ts' rs'
        | none => (false, {})
      match witsL ks' s s' with
      | some (ts, rs) =>
        let (b₁, v₁) := try_ ts rs
        if b₁ then (true, v₁) else let (b₂, v₂) := viaSolver (); (b₂, v₁.add v₂)
      | none => viaSolver ()
end

/-- The smallest (by size) violating problems among `n` random ones. -/
def worstL (n d s f : Nat) : List (Nat × Viol × Sig2 × Sig2) := Id.run do
  let mut out := []
  let mut st := s
  for _ in List.range n do
    let ((F, G), s') := pairE d st
    st := s'
    let (F', k) := tagS F 0
    let (G', _) := tagS G k
    let (_, v) := subL f [] [] F' G'
    if v.inTerm + v.onPath > 0 then out := (sz F + sz G, v, F, G) :: out
  return (out.mergeSort fun a b => a.1 ≤ b.1).take 2

def multOf (f : Nat) (F G : Sig2) : Nat :=
  let (F', k) := tagS F 0
  let (G', _) := tagS G k
  (subL f [] [] F' G').2.mult

/-- Hill-climb on the multiplicity; returns (mult, stab, size) per start, best first. -/
def climbMult (starts steps d s f : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut out := []
  let mut st := s
  for _ in List.range starts do
    let ((F, G), s₁) := pairE d st
    st := s₁
    let mut cf := F
    let mut cg := G
    let mut ce := multOf f F G
    for _ in List.range steps do
      let (k, s₂) := pick st 3
      st := s₂
      let (nf, ng, s₃) := match k with
        | 0 => let (x, s') := mutE 2 0 cf st; (x, cg, s')
        | 1 => let (x, s') := mutE 2 0 cg st; (cf, x, s')
        | _ => let (x, s') := mutE 2 0 cg st; (x, cg, s')
      st := s₃
      if sz nf + sz ng ≤ 150 then
        let ne := multOf f nf ng
        if ne ≥ ce then cf := nf; cg := ng; ce := ne
    out := (ce, (stab f cf cg).1, sz cf + sz cg) :: out
  return out.mergeSort fun a b => a.1 ≥ b.1

/-- Like `climbMult`, returning the problems themselves. -/
def climbMultP (starts steps d s f : Nat) : List (Nat × Sig2 × Sig2) := Id.run do
  let mut out := []
  let mut st := s
  for _ in List.range starts do
    let ((F, G), s₁) := pairE d st
    st := s₁
    let mut cf := F
    let mut cg := G
    let mut ce := multOf f F G
    for _ in List.range steps do
      let (k, s₂) := pick st 3
      st := s₂
      let (nf, ng, s₃) := match k with
        | 0 => let (x, s') := mutE 2 0 cf st; (x, cg, s')
        | 1 => let (x, s') := mutE 2 0 cg st; (cf, x, s')
        | _ => let (x, s') := mutE 2 0 cg st; (x, cg, s')
      st := s₃
      if sz nf + sz ng ≤ 150 then
        let ne := multOf f nf ng
        if ne ≥ ce then cf := nf; cg := ng; ce := ne
    out := (ce, cf, cg) :: out
  return out.mergeSort fun a b => a.1 ≥ b.1

/-- Tag both sides (disjoint tags) and run `subL`; also the real answer, for comparison. -/
def runL (f : Nat) (F G : Sig2) : Bool × Bool × Viol :=
  let (F', n) := tagS F 0
  let (G', _) := tagS G n
  let (b, v) := subL f [] [] F' G'
  (b, subA genSolver f [] F G, v)

/-- Over random `genE` pairs: (disagreements with `subA`, calls, inTerm, onPath, problems with any). -/
def surveyL (n d s f : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut dis := 0
  let mut calls := 0
  let mut it := 0
  let mut op := 0
  let mut bad := 0
  let mut st := s
  for _ in List.range n do
    let ((F, G), s') := pairE d st
    st := s'
    let (b, b', v) := runL f F G
    if b != b' then dis := dis + 1
    calls := calls + v.calls
    it := it + v.inTerm
    op := op + v.onPath
    if v.inTerm + v.onPath > 0 then bad := bad + 1
  return (dis, calls, it, op, bad)

end RowModules.TermProbe
