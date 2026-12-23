import RowModules.SubTDComplete
import RowModules.InterpRow

/-!
# A total checker with rows by interpolation (step 2 of `docs/levels.md`, 2026-12-23)

`Interp.le` is the subtyping checker with a third candidate for row witnesses. When the exact
remainder and D8's row fail, each field of the row is *interpolated*: built between its lower bounds
(from the domain) and its upper bounds (from the codomain), at the level of the row variable.

**Termination.** The checker's functions are not recursive: each gets the checker for smaller problems
(`Fns`), and one definition, `fns`, ties the recursion. A function compares its own problem with its
caller's measure: row-binding nodes per level from the top, then binder nodes, then size (`mvec`).
A problem that is not smaller is refused, so the checker is total whatever the interpolant is.
Refusals do happen: `Id@1 ≤ Id@0` has one more binder of level 0 than the interpolation problem it comes
from. Such a check is skipped where the construction guarantees it, and the result is checked again by the
caller. That no refusal ever loses an answer is not proved, and completeness would need it.

**Soundness.** `le_sound`, `leA_sound`: what the checker accepts holds in `Sub2`. The interpolated
rows need no proof, since every witness is checked.

**Completeness.** `leT_of_subTD`: it accepts everything the checker without interpolation (`subTD`)
does, since it tries the same candidates first, under the same measure. So it is complete for exact
subtyping (`leT_complete`). Completeness for `Sub2` is open, and so is the transitivity of `leT`.
Coercions along it are in `InterpCoe.lean`; it is the official checker (`Official.lean`).
-/

open RowModules

namespace Interp

/-! ## The measure -/

instance LexF.dec : ∀ N u v, Decidable (LexF N u v)
  | 0, u, v => inferInstanceAs (Decidable (u 0 < v 0))
  | N + 1, u, v =>
    have := LexF.dec N (fun i => u (i + 1)) (fun i => v (i + 1))
    inferInstanceAs (Decidable (u 0 < v 0 ∨ (u 0 = v 0 ∧ LexF N _ _)))

/-- The measure of a problem: the signatures it is about, and a tag (comparison 1,
interpolation 2). -/
def meas (K : Nat) (ss : List Sig2) (tag : Nat) : LV K :=
  ⟨mvec K (fun l => (ss.map (Sig2.cn maxLv l)).sum) (ss.map Sig2.bn).sum (ss.map Sig2.ssz).sum tag⟩

/-! ## Helpers -/

def E : Sig2 := .str .nil
def beqA (x y : ASig2) : Bool := decide (Sig2.sig x = Sig2.sig y)
def lv (Γ : Ctx2) (n : Nat) (s : Sig2) : Bool := s.lvLeB Γ n
def cutTail (Λ : Ctx2) (n : Nat) (t : Tail2) : Tail2 :=
  .nest (Row2.ofFlat (t.fields.filter fun p => lv Λ n p.2)
    (t.tailVar.bind fun k => if (Tail2.var k).lvLeB Λ n then some k else none))
def raise (n : Nat) (ks : List Kind2) : List Kind2 := ks.map fun k => match k with | .row K => .row ⟨K.lacks, n + 1⟩ | k => k
def unshiftA? (d : Nat) (x : ASig2) : Option ASig2 :=
  (Sig2.unshift? d (.sig x)).bind fun | .sig y => some y | _ => none
/-- under `off` inner and `post` outer blocks: weaken from Γ' (its own binders at 0) into a joint context -/
def shiftBlock (own before after : Nat) (s : Sig2) : Sig2 :=
  -- own binders 0..own-1 ↦ +before ; outer i ↦ i + before + after
  s.rename fun i => if i < own then i + before else i + before + after
def shiftBlockA (own before after : Nat) (x : ASig2) : ASig2 :=
  match shiftBlock own before after (.sig x) with | .sig y => y | _ => x

/-- Several functors' bodies, each moved under all of their binders at once. -/
def placeBlocks (tot : Nat) (before : Nat) : List (List Kind2 × Sig2 × ASig2) → List (Sig2 × ASig2)
  | [] => []
  | (k, s, x) :: r => (shiftBlock k.length before (tot - before - k.length) s,
      shiftBlockA k.length before (tot - before - k.length) x) :: placeBlocks tot (before + k.length) r

mutual
  /-- Drop covariant fields of level above `n`. -/
  def coarsen (n : Nat) (Λ : Ctx2) : Sig2 → Sig2
    | .str r => .str (coarsenR n Λ r)
    | .fct ks s x => .fct ks s (coarsenA n (ks ++ Λ) x)
    | s => s
  def coarsenA (n : Nat) (Λ : Ctx2) : ASig2 → ASig2
    | .ex ks s => .ex ks (coarsen n (ks ++ Λ) s)
  def coarsenR (n : Nat) (Λ : Ctx2) : Row2 → Row2
    | .nil => .nil
    | .cons l s r => if lv Λ n (coarsen n Λ s) then .cons l (coarsen n Λ s) (coarsenR n Λ r) else coarsenR n Λ r
    | .tail (.var k) => .tail (.var k)
    | .tail (.nest r) => .tail (.nest (coarsenR n Λ r))
end

/-! ## The checker

Each function below is not recursive: it gets the checker for smaller problems, `R : Fns`. The
recursion is tied once, in `fns`. -/

/-- The checker's functions, for problems below a given measure. -/
structure Fns where
  le : Ctx2 → Sig2 → Sig2 → Bool
  leA : Ctx2 → ASig2 → ASig2 → Bool
  interp : Nat → Ctx2 → Ctx2 → List Sig2 → List Sig2 → Option Sig2
  interpA : Nat → Ctx2 → Ctx2 → List ASig2 → List ASig2 → Option ASig2

def leR (R : Fns) (Γ : Ctx2) (r r' : Row2) : Bool :=
  r.tailLeB r' && r'.fields.all fun (l, t) => match r.lookup l with | some s => R.le Γ s t | none => false

/-- Rows from lower and upper bounds, by interpolation. -/
def solveI (R : Fns) (Δ : Ctx2) (ks : List Kind2) (probs : List Prob) (ts : Option (Nat → Ty)) :
    Option ((Nat → Ty) × (Nat → Tail2)) :=
  let up := collectAll ks.length (probFuel probs) false probs
  let lo := collectAll ks.length (probFuel probs) true probs
  ((List.range ks.length).mapM fun i => match (ks[i]? : Option Kind2) with
    | some (.row K) => rowOf (fun l => R.interp K.lv Δ Δ (boundsOf lo i l) (boundsOf up i l)) i up
    | _ => some (.var 0)).map fun (rs : List Tail2) => (ts.getD fun _ => .int, fun i => rs.getD i (.var 0))

/-- Witnesses for a binder list: its types and its rows. -/
abbrev Wit := (Nat → Ty) × (Nat → Tail2)

/-- The two agree on the first `n` binders. -/
def sameWit (n : Nat) (w w' : Wit) : Bool :=
  (List.range n).all fun i => decide (w.1 i = w'.1 i) &&
    decide (Sig2.str (.tail (w.2 i)) = Sig2.str (.tail (w'.2 i)))

def Kind2.isRow : Kind2 → Bool | .row _ => true | .ty => false

/-- A tail moved out of `d` binders it does not mention. -/
def unshiftT? (d : Nat) (t : Tail2) : Option Tail2 :=
  if Sig2.str (.tail ((t.rename (· - d)).rename (· + d))) = Sig2.str (.tail t) then
    some (t.rename (· - d)) else none

/-- The argument's own rows: the exact remainder without what the parameter must lack. Its level may be
too high, so it is no candidate; it tells which types a result can hide. -/
def ownRows (Δ : Ctx2) (ks : List Kind2) (rs : Nat → Tail2) (i : Nat) : Tail2 :=
  match ks[i]? with
  | some (.row K) => .nest (Row2.ofFlat ((rs i).fields.filter fun p => p.1 ∉ K.lacks)
      ((rs i).tailVar.filter fun π => Δ.lacksB π K.lacks))
  | _ => .var 0

/-- Rows for the binders of an abstract result: nothing is demanded of a record tail, and a row
component is as found. -/
def hidRows (ky : List Kind2) (C' : Sig2) (rs : Nat → Tail2) (i : Nat) : Tail2 :=
  match ky[i]? with
  | some (.row _) => match (C'.rowRoot i).bind fun p => C'.lookupPath p with
    | some (Sig2.rcomp _) => rs i
    | _ => .nest .nil
  | _ => .var 0

/-- Rows from given bounds: `up` above, `lo` below. -/
def solveB (R : Fns) (Δ : Ctx2) (ks : List Kind2) (up lo : Bounds) :
    Option ((Nat → Ty) × (Nat → Tail2)) :=
  ((List.range ks.length).mapM fun i => match (ks[i]? : Option Kind2) with
    | some (.row K) => rowOf (fun l => R.interp K.lv Δ Δ (boundsOf lo i l) (boundsOf up i l)) i up
    | _ => some (.var 0)).map fun (rs : List Tail2) => (fun _ => .int, fun i => rs.getD i (.var 0))

/-- The bounds on hidden rows, in terms of what is known. Those that mention the parameters `0 … n-1` (whose types
are `ts`) are left out, except that a bound by a parameter itself is replaced by the bounds `par` of that
parameter. -/
def ground (n : Nat) (ts : Nat → Ty) (par b : Bounds) : Bounds :=
  ((b.1.filterMap fun (i, l, U) => if U.rowFv.all (n ≤ ·) then
      some (i, l, U.subst (Subst2.inst n 0 ts fun _ => .nest .nil)) else none) ++
    b.2.flatMap fun (i, k) => (par.1.filter (·.1 == k)).map fun e => (i, e.2),
   (b.2.filterMap fun (i, k) => if n ≤ k then some (i, k - n) else none) ++
    b.2.flatMap fun (i, k) => (par.2.filter (·.1 == k)).map fun e => (i, e.2))

/-- Rows that stand for the hidden ones in a demand: the `k`-th bound of each field. -/
def standIn (ky : List Kind2) (C' : Sig2) (rs : Nat → Tail2) (b : Bounds) (k : Nat) (i : Nat) : Tail2 :=
  match hidRows ky C' rs i with
  | .nest .nil =>
    let ls := ((b.1.filter (·.1 == i)).map (·.2.1)).eraseDups
    .nest (Row2.ofFlat (ls.filterMap fun l =>
      let us := boundsOf b i l
      (us[k]?.orElse fun _ => us.head?).map (l, ·)) ((b.2.find? (·.1 == i)).map (·.2)))
  | t => t

/-- How many stand-ins cover all the bounds. -/
def standIns (b : Bounds) : Nat := (b.1.map fun (i, l, _) => (boundsOf b i l).length).foldl max 1

/-- A hidden row that the result also uses inside a functor stands between the argument's rows and what that
functor accepts. So a demand on a parameter may come from there: above, the hidden row is replaced by its
upper bounds, and below, by its lower ones. A hidden row may also link two parameters, `ρ₀ ≤ ρ' ≤ ρ₁`. So the
bounds of the parameters are found in rounds, one more than there are parameters. -/
def solveHid (R : Fns) (Δ : Ctx2) (ks ky : List Kind2) (ts tv : Nat → Ty) (rv : Nat → Tail2) (C C' : Sig2)
    (dom : Prob) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  let hp : List Prob := [(.ex [] C', .ex [] C, false)]
  let bounds := fun (flip : Bool) =>
    let hid := collectAll ky.length (probFuel hp) flip hp
    (List.range (ks.length + 1)).foldl (init := (([], []) : Bounds)) fun par _ =>
      let b := ground ks.length ts par hid
      let b := (b.1.eraseDups, b.2.eraseDups)
      let ps := dom :: (List.range (standIns b)).map fun k =>
        ((.ex [] C, .ex [] (C'.subst (Subst2.inst ky.length 0 tv (standIn ky C' rv b k))), true) : Prob)
      collectAll ks.length (probFuel ps) flip ps
  solveB R Δ ks (bounds false) (bounds true)

/-- Whether the result demands something of its hidden rows. -/
def demands (ky : List Kind2) (C C' : Sig2) : Bool :=
  let hp : List Prob := [(.ex [] C', .ex [] C, false)]
  let b := collectAll ky.length (probFuel hp) false hp
  !(b.1.isEmpty && b.2.isEmpty)

/-- The interpolated candidate for (fct). With an abstract result `∃ky. C'`, a demand on a row may
mention `ky`. Type components are equal along subtyping, so the types behind `ky` are those of the
argument's own fields: they are looked up first (`w`), and the demands are taken from `C'` with them.
All is done under the binders `kx` of the left result, which the rows cannot mention. -/
def solveF (R : Fns) (Δ : Ctx2) (ks ks' : List Kind2) (s : Sig2) (x : ASig2) (s' : Sig2) (x' : ASig2)
    (w₀ : Option Wit) : Option Wit :=
  match x, x' with
  | .ex kx C, .ex ky C' =>
    let n := ks.length; let m := ks'.length; let a := kx.length; let b := ky.length
    let C₁ := C.rename fun i => if i < a then i + n else if i < a + n then i - a else i + m
    let C'₁ := C'.rename (Ren.lift (· + a) b)
    let hid := w₀.bind fun w =>
      wits ky (C₁.subst (Subst2.inst n 0 (fun i => (w.1 i).shift a)
        fun i => (ownRows Δ ks w.2 i).shift a)) C'₁
    match hid with
    | none => solveI R Δ ks (fctProbs ks ks' s x s' x') (w₀.map fun (w : Wit) => w.1)
    | some v =>
      let C₂ := C'₁.subst (Subst2.inst b 0 v.1 (hidRows ky C'₁ v.2))
      let dom : Prob := (.ex [] (s.rename (Ren.lift (· + (a + m)) n)), .ex [] (s'.rename (· + a)), false)
      (if demands ky C₁ C'₁ then
          solveHid R (kx ++ Δ) ks ky (fun i => ((w₀.map fun (w : Wit) => w.1).getD (fun _ => .int) i).shift a)
            v.1 v.2 C₁ C'₁ dom
        else solveI R (kx ++ Δ) ks [(.ex [] C₁, .ex [] C₂, true), dom] none).bind
        fun r => ((List.range n).mapM fun i => match (ks[i]? : Option Kind2) with
            | some (.row _) => unshiftT? a (r.2 i)
            | _ => some (.var 0)).map fun (rs : List Tail2) =>
          ((w₀.map fun (w : Wit) => w.1).getD fun _ => .int, fun i => rs.getD i (.var 0))

/-- The first candidate that `p` accepts: the exact witness `w₀`, the solver's (D8 or the generator),
the interpolated one. A candidate that repeats one already refused is skipped, and nothing is
interpolated when there is no row to solve for: otherwise refusing nested functors takes time
exponential in their depth. An interpolated witness must be well-kinded and well-formed, so that a
coercion exists. -/
def firstOk (itp : Option Wit → Option Wit) (Δ : Ctx2) (ks : List Kind2) (w₀ : Option Wit)
    (probs : List Prob) (p : Wit → Bool) : Option Wit :=
  match w₀.filter p with
  | some w => some w
  | none =>
  let sol := complSolver maxLv Δ ks probs
  match sol.filter fun w => !(w₀.any (sameWit ks.length w)) && p w with
  | some w => some w
  | none =>
    if !ks.any Kind2.isRow then none else
    (itp (w₀.orElse fun _ => sol)).filter fun w =>
      witOkB Δ ks w.1 w.2 && !(w₀.any (sameWit ks.length w)) && !(sol.any (sameWit ks.length w)) && p w

/-- Domain and codomain of the result, under `m` binders already in Δ. `ub`: the upper bounds there. -/
def fctUnder (R : Fns) (n : Nat) (Δ Λ : Ctx2) (m : Nat) (as : List Sig2) (ub : List (Sig2 × ASig2))
    (k : Sig2 → ASig2 → Option Sig2) : Option Sig2 := do
  -- instantiate each lower bound against all upper bounds at once
  let inst ← as.mapM fun
    | .fct ks s x =>
      let sΔ := s.rename (Ren.lift (· + m) ks.length)
      let xΔ := x.rename (Ren.lift (· + m) ks.length)
      let good := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
        let σ := Subst2.inst ks.length 0 w.1 w.2
        witFitsB Δ ks w.2 && ub.all fun (d, c) => R.le Δ d (sΔ.subst σ) && R.leA Δ (xΔ.subst σ) c
      let c1 := ub.filterMap fun (d, _) => wits ks d sΔ
      let probs := ub.flatMap fun (d, c) => [(xΔ, c, true), (.ex [] sΔ, .ex [] d, false)]
      let c2 := (d8Solver 40 Δ ks probs).toList
      let c3 := ub.filterMap fun (d, c) => genSolver 40 Δ ks [(xΔ, c, true), (.ex [] sΔ, .ex [] d, false)]
      let ws := c1 ++ c2 ++ c3
      let nl : (Nat → Ty) × (Nat → Tail2) := ((ws.head?.map (·.1)).getD fun _ => .int, fun _ => .nest .nil)
      let ws := ws ++ ws.map (fun w => (w.1, fun i => cutTail Λ n (w.2 i))) ++ [nl]
      let gs := ws.filter good
      if gs.isEmpty then none else some (gs.map fun w =>
        let σ := Subst2.inst ks.length 0 w.1 w.2; (sΔ.subst σ, xΔ.subst σ))
    | _ => none
  -- try the combinations (one choice per lower bound)
  let combos := inst.foldr (fun cs acc => cs.flatMap fun c => acc.map (c :: ·)) [[]]
  combos.findSome? fun cb => do
    let d ← R.interp n Δ Λ (ub.map (·.1)) (cb.map (·.1))
    let c ← R.interpA n Δ Λ (cb.map (·.2)) (ub.map (·.2))
    k d c

/-- A functor with its row binders' levels lowered to fit under `n`. -/
def lowered (n : Nat) : Sig2 → Option Sig2
  | .fct ks s x => if n > 0 || Kind2.allTy ks then
      some (.fct (ks.map fun k => match k with | .row K => .row ⟨K.lacks, min K.lv (n - 1)⟩ | k => k) s x)
    else none
  | _ => none

/-- `∀k. d → c` for the binders and domain of the upper bound `b`, where `c` is the least upper bound
of what the lower bounds `as` return at `d`. -/
def resultsAt (R : Fns) (Γ : Ctx2) (as : List Sig2) (b : Sig2) : Option Sig2 :=
  match b with
  | .fct k d _ => do
    let Δ := k ++ Γ
    let cs : List ASig2 ← as.mapM fun
      | .fct ks s x =>
        let sΔ := s.rename (Ren.lift (· + k.length) ks.length)
        let xΔ := x.rename (Ren.lift (· + k.length) ks.length)
        (wits ks d sΔ).bind fun w =>
          -- the largest rows that fit: the remainder without what the parameter lacks or is too high
          let rs := fun i => match ks[i]? with
            | some (.row K) => cutTail Δ K.lv (ownRows Δ ks w.2 i)
            | _ => w.2 i
          let σ := Subst2.inst ks.length 0 w.1 rs
          if witFitsB Δ ks rs && R.le Δ d (sΔ.subst σ) then some (xΔ.subst σ) else none
      | _ => none
    match cs with
    | [] => none
    | [c] => some (.fct k d c)
    | ASig2.ex [] c :: rest =>
      (rest.foldlM (init := c) fun (acc : Sig2) (x : ASig2) => match x with
        | ASig2.ex [] c' => lubS (acc.ssz + c'.ssz) acc c'
        | _ => none).map fun c => .fct k d (.ex [] c)
    | _ => none
  | _ => none

/-- `w ≤ b` for functors with the same binders and domain: the results are compared. -/
def sameDomLe (R : Fns) (Γ : Ctx2) (w b : Sig2) : Bool :=
  match w, b with
  | .fct k _ c, .fct _ _ c' => R.leA (k ++ Γ) c c'
  | _, _ => false

/-- The checker, with rows by interpolation when the exact and D8 candidates fail. -/
def leS {K : Nat} (m₀ : LV K) (rec : ∀ mm : LV K, LexF (K + 2) mm.v m₀.v → Fns) (Γ : Ctx2) (s t : Sig2) : Bool :=
  if s = t then true else
  let mm : LV K := ⟨muS maxLv K s t 1⟩
  if hm : LexF (K + 2) mm.v m₀.v then
  let R := rec mm hm
  match s, t with
  | .str r, .str r' => leR R Γ r r'
  | .rcomp r, .rcomp r' => leR R Γ r r' && leR R Γ r' r
  | .sig x, .sig y => R.leA Γ x y && R.leA Γ y x
  | .fct ks s₀ x, .fct ks' s' x' =>
    let Δ := ks' ++ Γ
    let try_ := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
      let σ := Subst2.inst ks.length ks'.length w.1 w.2
      witFitsB Δ ks w.2 && R.le Δ s' (s₀.subst σ) && R.leA Δ (x.subst σ) x'
    (firstOk (solveF R Δ ks ks' s₀ x s' x') Δ ks (wits ks s' s₀) (fctProbs ks ks' s₀ x s' x') try_).isSome
  | _, _ => false
  else false

def leAS {K : Nat} (m₀ : LV K) (rec : ∀ mm : LV K, LexF (K + 2) mm.v m₀.v → Fns) (Γ : Ctx2) (x y : ASig2) : Bool :=
  if beqA x y then true else
  let mm : LV K := ⟨muA maxLv K x y⟩
  if hm : LexF (K + 2) mm.v m₀.v then
  let R := rec mm hm
  match x, y with
  | .ex ks s, .ex ks' s' =>
    let Δ := ks ++ Γ
    (firstOk (fun w => solveI R Δ ks' (exProbs ks ks' s s') (w.map (·.1))) Δ ks' (wits ks' s s')
        (exProbs ks ks' s s') fun w =>
      witFitsB Δ ks' w.2 && R.le Δ s (s'.subst (Subst2.inst ks'.length ks.length w.1 w.2))).isSome
  else false

/-- Bounds without binders: the canonical interpolant (`InterpMono.lean`), when its level is low
enough. -/
def monoMid (low : Sig2 → Bool) (as bs : List Sig2) : Option Sig2 :=
  if !as.isEmpty && !bs.isEmpty && as.all Sig2.monoB && bs.all Sig2.monoB && low (midL as bs) then
    some (midL as bs) else none

/-- Drop each element that is `imp`lied by another one. -/
def prune (imp : Sig2 → Sig2 → Bool) (l : List Sig2) : List Sig2 :=
  l.foldl (init := []) fun kept a =>
    if kept.any (imp a) then kept else kept.filter (fun k => !imp k a) ++ [a]

/-- Something above all `as` and below all `bs`, of level at most `n` in Λ; `as` nonempty or `bs` nonempty. -/
def interpS {K : Nat} (m₀ : LV K) (rec : ∀ mm : LV K, LexF (K + 2) mm.v m₀.v → Fns) (le₀ : Ctx2 → Sig2 → Sig2 → Bool) (n : Nat) (Γ Λ : Ctx2) (as bs : List Sig2) : Option Sig2 :=
  match monoMid (lv Λ n) as bs with
  | some w => some w
  | none =>
  -- a bound on both sides: the answer is equivalent to it
  match as.find? (· ∈ bs) with
  | some c => [c, c.nf].find? fun w => lv Λ n w && as.all (fun a => a == c || le₀ Γ a c) &&
      bs.all fun b => b == c || le₀ Γ c b
  | none =>
  let mm := meas K (as ++ bs) 2
  if hm : LexF (K + 2) mm.v m₀.v then
  let R := rec mm hm
  -- no answer exists unless every lower bound is below every upper one
  if !(as.all fun a => bs.all fun b => R.le Γ a b) then none else
  let ok := fun w => lv Λ n w && as.all (R.le Γ · w) && bs.all (R.le Γ w ·)
  match (bs ++ as).find? ok with
  | some w => some w
  | none =>
  match ((bs ++ as).map Sig2.nf).find? ok with
  | some w => some w
  | none =>
  -- a bound implied by another one is dropped
  let as₁ := prune (R.le Γ) as
  let bs₁ := prune (fun b b' => R.le Γ b' b) bs
  if as₁.length + bs₁.length < as.length + bs.length then R.interp n Γ Λ as₁ bs₁ else
  match as, bs with
  | .str _ :: _, .str _ :: _ => do
      let ra ← as.mapM fun | .str r => some r | _ => none
      let rb ← bs.mapM fun | .str r => some r | _ => none
      let ls := (rb.flatMap Row2.labels).eraseDups
      let fs ← ls.mapM fun l => do
        let lo ← ra.mapM (·.lookup l)
        let w ← R.interp n Γ Λ lo (rb.filterMap (·.lookup l)); return (l, w)
      let w := Sig2.str (Row2.ofFlat fs (rb.findSome? Row2.tailVar))
      if lv Λ n w then some w else none
  | .fct ks s x :: as', .fct ks' s' x' :: bs' =>
      -- (1) keep the binders of the upper bounds, if they agree and are low
      let same := bs'.all fun | .fct k _ _ => k == ks' | _ => false
      let r1 := if same && kindsLtB ks' n then do
          let Δ := ks' ++ Γ
          let ub := (s', x') :: bs'.filterMap fun | .fct _ s x => some (s, x) | _ => none
          fctUnder R n Δ (ks' ++ Λ) ks'.length (.fct ks s x :: as') ub fun d c => some (.fct ks' d c)
        else none
      -- a binder may no longer occur: then the result is ill-formed, and the next case is tried
      match r1.filter (fun w => lv Λ n w && w.wfB Γ) with
      | some w => some w
      | none =>
      -- (2) eliminate them: all upper bounds in one joint context, a monomorphic result
      let blocks := (.fct ks' s' x' :: bs').filterMap fun | .fct k s x => some (k, s, x) | _ => none
      let tot := (blocks.map (·.1.length)).sum
      let kall := blocks.flatMap (·.1)
      let r2 := fctUnder R n (kall ++ Γ) (raise n kall ++ Λ) tot (.fct ks s x :: as') (placeBlocks tot 0 blocks)
        fun d c => do return .fct [] (← d.unshift? tot) (← unshiftA? tot c)
      match r2.filter (fun w => lv Λ n w && w.wfB Γ) with
      | some w => some w
      | none =>
      -- (5) keep the binders and domain of one bound, a lower one's at lowered levels, and take the
      -- lower bounds' results there. Such a `w` is above the lower bounds by construction. That is not
      -- checked again: the measure would refuse (`Id@1 ≤ Id@0` has one more binder of level 0)
      let low := fun w => lv Λ n w && w.wfB Γ
      let five := (bs.zipIdx.findSome? fun (b, i) => (resultsAt R Γ as b).bind fun w =>
          [w, coarsen n Λ w].find? fun w => low w && sameDomLe R Γ w b &&
            bs.zipIdx.all fun (b', i') => i' == i || R.le Γ w b').orElse fun _ =>
        (as.filterMap (lowered n)).findSome? fun a => (resultsAt R Γ as a).bind fun w =>
          [w, coarsen n Λ w].find? fun w => low w && bs.all (R.le Γ w ·)
      match five with
      | some w => some w
      | none =>
      -- (3) keep the lower bound's binder, its levels lowered to fit, and coarsen what is too high
      if as'.isEmpty && (n > 0 || Kind2.allTy ks) then
        let ks₀ := ks.map fun k => match k with | .row K => .row ⟨K.lacks, min K.lv (n - 1)⟩ | k => k
        let w := Sig2.fct ks₀ s (coarsenA n (ks₀ ++ Λ) x)
        if lv Λ n w && bs.all (R.le Γ w ·) then some w else
        -- (4) also name, in place of each row, the fields too high for it that every bound provides
        let insts := bs.filterMap fun
          | .fct k s' x' =>
            let sΔ := s.rename (Ren.lift (· + k.length) ks.length)
            let xΔ := x.rename (Ren.lift (· + k.length) ks.length)
            ((wits ks s' sΔ).toList ++ (genSolver 40 (k ++ Γ) ks [(xΔ, x', true), (.ex [] sΔ, .ex [] s', false)]).toList).head?.map
              fun w => (k.length, w)
          | _ => none
        if insts.length != bs.length then none else
        let named : Nat → List (Label × Sig2) := fun i => match insts with
          | [] => []
          | (d, w) :: rest => ((w.2 i).fields.filterMap fun (p : Label × Sig2) =>
              -- the field's type: above what every bound provides, below what every result demands
              match (Sig2.unshift? d p.2), rest.mapM (fun ((d', w') : Nat × (Nat → Ty) × (Nat → Tail2)) =>
                  ((w'.2 i).fields.lookup p.1).bind (Sig2.unshift? d')) with
              | some t, some ts =>
                let lo := t :: ts
                let up := bs.filterMap fun
                  | .fct k _ (.ex k' (.str r')) => (r'.lookup p.1).bind (Sig2.unshift? (k.length + k'.length))
                  | _ => none
                if lo.all (lv Λ (n - 1)) then none else
                ((R.interp n Γ Λ lo up).orElse fun _ => R.interp n Γ Λ lo []).map (p.1, ·)
              | _, _ => none)
        let ks₁ := ks₀.mapIdx fun i k => match k with
          | .row K => .row ⟨K.lacks ++ (named i).map Prod.fst, K.lv⟩ | k => k
        let σ := Subst2.inst ks.length ks.length Ty.var fun i =>
          .nest (Row2.ofFlat ((named i).map fun (p : Label × Sig2) => (p.1, p.2.rename (· + ks.length))) (some i))
        let σ : Subst2 := ⟨σ.ty, fun i => if i < ks.length ∧ (named i).isEmpty then .var i else σ.row i⟩
        let w := Sig2.fct ks₁ (s.subst σ) (coarsenA n (ks₁ ++ Λ) (x.subst σ))
        if lv Λ n w && w.wfB Γ && bs.all (R.le Γ w ·) then some w else none
      else none
  | _, _ => none
  else none

/-- The same for abstract signatures. -/
def interpAS {K : Nat} (m₀ : LV K) (rec : ∀ mm : LV K, LexF (K + 2) mm.v m₀.v → Fns) (n : Nat) (Γ Λ : Ctx2) (as bs : List ASig2) : Option ASig2 :=
  let mm := meas K ((as ++ bs).map Sig2.sig) 2
  if hm : LexF (K + 2) mm.v m₀.v then
  let R := rec mm hm
  if !(as.all fun a => bs.all fun b => R.leA Γ a b) then none else
  let ok := fun (w : ASig2) => w.lvLeB Λ n && as.all (R.leA Γ · w) && bs.all (R.leA Γ w ·)
  match (bs ++ as ++ (bs ++ as).map ASig2.nf).find? ok with
  | some w => some w
  | none =>
  match as, bs with
  | [.ex ks s], .ex ks' s' :: bs' =>
      -- under the lower bound's binders, against the instantiated upper bounds
      let go := fun (keep : Bool) => do
        let Δ := ks ++ Γ
        let Λ' := (if keep then ks else raise n ks) ++ Λ
        let ub ← (.ex ks' s' :: bs').mapM fun
          | .ex k t =>
            let tΔ := t.rename (Ren.lift (· + ks.length) k.length)
            let good := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
              witFitsB Δ k w.2 && R.le Δ s (tΔ.subst (Subst2.inst k.length 0 w.1 w.2))
            let ws := (wits k s tΔ).toList ++ (genSolver 40 Δ k [(.ex [] tΔ, .ex [] s, false)]).toList
            (ws.find? good).map fun w => tΔ.subst (Subst2.inst k.length 0 w.1 w.2)
        let w ← R.interp n Δ Λ' [s] ub
        if keep then some (.ex ks w) else (w.unshift? ks.length).map (.ex [])
      match ((if kindsLtB ks n then go true else none).filter ok).orElse fun _ => (go false).filter ok with
      | some w => some w
      | none =>
        -- keep the upper bound's binders and coarsen nothing: its own body, if some field is too high
        none
  | _, _ => none
  else none

/-- **The recursion**: the functions at `m₀` call those at smaller measures only. -/
def fns {K : Nat} (m₀ : LV K) : Fns :=
  { le := leS m₀ fun mm _ => fns mm
    leA := leAS m₀ fun mm _ => fns mm
    interp := interpS m₀ (fun mm _ => fns mm) (leS m₀ fun mm _ => fns mm)
    interpA := interpAS m₀ fun mm _ => fns mm }
termination_by m₀
decreasing_by all_goals assumption

/-- The checker, from the inputs' own measure. -/
def leT (Γ : Ctx2) (a b : Sig2) : Bool :=
  let K := max (a.tl maxLv) (b.tl maxLv)
  (fns (K := K) ⟨muS maxLv K a b 2⟩).le Γ a b

/-! ## Soundness -/

theorem beqA_eq {x y : ASig2} (h : beqA x y = true) : x = y := by
  simpa [beqA] using h

theorem leR_sound {R : Fns} {Γ : Ctx2} (ih : ∀ s t, R.le Γ s t = true → Sub2 Γ s t) {r r' : Row2}
    (h : leR R Γ r r' = true) : Sub2 Γ (.str r) (.str r') := by
  simp only [leR, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨n, g⟩ := FSubH.of_all (Γ := Γ) (r := r) r'.fields (fun p hp => by
    have := h.2 p hp
    split at this
    · rename_i s₁ hl; exact ⟨s₁, List.mem_of_lookup hl, ih _ _ this⟩
    · cases this)
  exact ⟨n + 1, .str g (Row2.tailLeB_sound h.1)⟩

/-- What `firstOk` returns was accepted, and where it comes from. -/
theorem firstOk_spec {R : Option Wit → Option Wit} {Δ : Ctx2} {ks : List Kind2} {w₀ : Option Wit} {probs : List Prob}
    {p : Wit → Bool} {w : Wit} (h : firstOk R Δ ks w₀ probs p = some w) :
    p w = true ∧ (w₀ = some w ∨ complSolver maxLv Δ ks probs = some w ∨ witOkB Δ ks w.1 w.2 = true) := by
  unfold firstOk at h
  split at h
  · rename_i w' hw
    cases h
    obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.mp hw
    exact ⟨h₂, .inl h₁⟩
  · simp only at h
    split at h
    · rename_i w' hw
      cases h
      obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.mp hw
      simp only [Bool.and_eq_true] at h₂
      exact ⟨h₂.2, .inr (.inl h₁)⟩
    · split at h
      · cases h
      · obtain ⟨-, h₂⟩ := Option.filter_eq_some_iff.mp h
        simp only [Bool.and_eq_true] at h₂
        exact ⟨h₂.2, .inr (.inr h₂.1.1.1)⟩

/-- An accepted exact or solver's witness is enough. -/
theorem firstOk_of {R : Option Wit → Option Wit} {Δ : Ctx2} {ks : List Kind2} {w₀ : Option Wit} {probs : List Prob}
    {p : Wit → Bool} (hp : ∀ w w', sameWit ks.length w w' = true → p w = p w') {w : Wit}
    (h : w₀ = some w ∨ complSolver maxLv Δ ks probs = some w) (hw : p w = true) :
    (firstOk R Δ ks w₀ probs p).isSome := by
  unfold firstOk
  split
  · rfl
  · rename_i hn
    have h₀ : ∀ w', w₀ = some w' → p w' = false := fun w' e => by
      rw [e] at hn
      cases hq : p w' with
      | false => rfl
      | true => simp [Option.filter, hq] at hn
    rcases h with h | h
    · rw [h₀ w h] at hw; cases hw
    · have hs : w₀.any (sameWit ks.length w) = false := by
        cases w₀ with
        | none => rfl
        | some w' =>
          cases hq : sameWit ks.length w w' with
          | false => simpa using hq
          | true => rw [hp _ _ hq, h₀ w' rfl] at hw; cases hw
      simp only [h, Option.filter, hs, hw, Bool.not_false, Bool.and_self, ite_true]
      rfl

theorem sameWit_eq {n : Nat} {w w' : Wit} (h : sameWit n w w' = true) {i : Nat} (hi : i < n) :
    w.1 i = w'.1 i ∧ w.2 i = w'.2 i := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa using this

theorem sameWit_inst {n m : Nat} {w w' : Wit} (h : sameWit n w w' = true) :
    Subst2.inst n m w.1 w.2 = Subst2.inst n m w'.1 w'.2 := by
  simp only [Subst2.inst, Subst2.mk.injEq]
  constructor <;> funext i <;> split
  · rename_i hi; exact (sameWit_eq h hi).1
  · rfl
  · rename_i hi; exact (sameWit_eq h hi).2
  · rfl

theorem sameWit_fits {Δ : Ctx2} {ks : List Kind2} {w w' : Wit}
    (h : sameWit ks.length w w' = true) : witFitsB Δ ks w.2 = witFitsB Δ ks w'.2 := by
  rw [Bool.eq_iff_iff]
  simp only [witFitsB, List.all_eq_true, List.mem_range]
  constructor <;> intro H i hi <;> have := H i hi <;> have e := (sameWit_eq h hi).2
  · rw [← e]; exact this
  · rw [e]; exact this

/-- **What the checker accepts holds in the specification**, whatever rows it tries. -/
theorem fns_sound {K : Nat} : ∀ m₀ : LV K,
    (∀ Γ s t, (fns m₀).le Γ s t = true → Sub2 Γ s t) ∧
      ∀ Γ x y, (fns m₀).leA Γ x y = true → ASub2 Γ x y := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun Γ s t h => ?_, fun Γ x y h => ?_⟩
  · rw [fns] at h
    simp only [leS] at h
    split at h
    · rename_i e; exact e ▸ Sub2.refl Γ s
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, ihA⟩ := ih ⟨muS maxLv K s t 1⟩ hm
    split at h
    · exact leR_sound (ihS Γ) h
    · simp only [Bool.and_eq_true] at h
      exact Sub2.rcomp_of (leR_sound (ihS Γ) h.1) (leR_sound (ihS Γ) h.2)
    · simp only [Bool.and_eq_true] at h
      exact Sub2.sig_of (ihA _ _ _ h.1) (ihA _ _ _ h.2)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      have hw := (firstOk_spec hw).1
      simp only [Bool.and_eq_true] at hw
      exact Sub2.fct_of _ _ (witFitsB_sound hw.1.1) (ihS _ _ _ hw.1.2) (ihA _ _ _ hw.2)
    · cases h
  · rw [fns] at h
    simp only [leAS] at h
    split at h
    · rename_i e; exact beqA_eq e ▸ ASub2.refl Γ x
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, -⟩ := ih ⟨muA maxLv K x y⟩ hm
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    have hw := (firstOk_spec hw).1
    simp only [Bool.and_eq_true] at hw
    exact ASub2.ex_of _ _ (witFitsB_sound hw.1) (ihS _ _ _ hw.2)

theorem leT_sound {Γ : Ctx2} {a b : Sig2} (h : leT Γ a b = true) : Sub2 Γ a b :=
  (fns_sound _).1 Γ a b h

/-! ## It accepts everything the checker without interpolation does -/

theorem lexF_trans : ∀ {N : Nat} {u v w : Nat → Nat}, LexF N u v → LexF N v w → LexF N u w
  | 0, _, _, _, h, h' => Nat.lt_trans h h'
  | N + 1, _, _, _, h, h' => by
      rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
      · exact .inl (Nat.lt_trans h h')
      · exact .inl (e' ▸ h)
      · exact .inl (e ▸ h')
      · exact .inr ⟨e.trans e', lexF_trans h h'⟩

theorem leR_of {K : Nat} {Γ : Ctx2} {r r' : Row2} {mm : LV K}
    (hm : LexF (K + 2) (muR maxLv K r r') mm.v)
    (ih : ∀ (m₀ : LV K) s t, LexF (K + 2) (muS maxLv K s t 1) m₀.v →
      LexF (K + 2) (muS maxLv K s t 1) (muR maxLv K r r') →
      subTW maxLv (complSolver maxLv) K Γ s t = true → (fns m₀).le Γ s t = true)
    (h : recTW maxLv (complSolver maxLv) K Γ r r' = true) : leR (fns mm) Γ r r' = true := by
  rw [recTW] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  simp only [leR, Bool.and_eq_true, List.all_eq_true]
  refine ⟨h.1, fun p hp => ?_⟩
  have := h.2 ⟨p, hp⟩ (List.mem_attach _ _)
  simp only at this
  split at this
  · rename_i s₁ hl
    have hd := dec_field (lvl := maxLv) (K := K) hl hp
    rw [hl]
    exact ih mm _ _ (lexF_trans hd hm) hd this
  · cases this

/-- The exact candidate and the solver's are among the new checker's. -/
theorem fns_of_subTW {K : Nat} : ∀ m : LV K,
    (∀ Γ s t, m.v = muS maxLv K s t 1 → subTW maxLv (complSolver maxLv) K Γ s t = true →
      ∀ m₀ : LV K, LexF (K + 2) m.v m₀.v → (fns m₀).le Γ s t = true) ∧
    (∀ Γ x y, m.v = muA maxLv K x y → asubTW maxLv (complSolver maxLv) K Γ x y = true →
      ∀ m₀ : LV K, LexF (K + 2) m.v m₀.v → (fns m₀).leA Γ x y = true) := by
  intro m
  induction m using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m ih =>
  have ihS : ∀ Γ s t, LexF (K + 2) (muS maxLv K s t 1) m.v →
      subTW maxLv (complSolver maxLv) K Γ s t = true → ∀ m₀ : LV K,
      LexF (K + 2) (muS maxLv K s t 1) m₀.v → (fns m₀).le Γ s t = true :=
    fun Γ s t hd h m₀ hm => (ih ⟨muS maxLv K s t 1⟩ hd).1 Γ s t rfl h m₀ hm
  have ihA : ∀ Γ x y, LexF (K + 2) (muA maxLv K x y) m.v →
      asubTW maxLv (complSolver maxLv) K Γ x y = true → ∀ m₀ : LV K,
      LexF (K + 2) (muA maxLv K x y) m₀.v → (fns m₀).leA Γ x y = true :=
    fun Γ x y hd h m₀ hm => (ih ⟨muA maxLv K x y⟩ hd).2 Γ x y rfl h m₀ hm
  refine ⟨fun Γ s t hv h m₀ hm => ?_, fun Γ x y hv h m₀ hm => ?_⟩
  · rw [hv] at hm ihS ihA
    rw [subTW] at h
    split at h
    case isFalse => cases h
    rename_i hK
    rw [fns]; simp only [leS]
    split
    · rfl
    rename_i hne
    simp only [hne, ite_false] at h
    split at h
    · exact leR_of (mm := ⟨_⟩) (dec_str _ _)
        (fun m₀ s t h₁ h₂ h₃ => ihS _ s t (lexF_trans h₂ (dec_str _ _)) h₃ m₀ h₁) h
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨leR_of (mm := ⟨_⟩) (dec_rcomp₁ _ _)
          (fun m₀ s t h₁ h₂ h₃ => ihS _ s t (lexF_trans h₂ (dec_rcomp₁ _ _)) h₃ m₀ h₁) h.1,
        leR_of (mm := ⟨_⟩) (dec_rcomp₂ _ _)
          (fun m₀ s t h₁ h₂ h₃ => ihS _ s t (lexF_trans h₂ (dec_rcomp₂ _ _)) h₃ m₀ h₁) h.2⟩
    · simp only [Bool.and_eq_true] at h ⊢
      exact ⟨ihA _ _ _ (dec_sig₁ _ _) h.1 ⟨_⟩ (dec_sig₁ _ _),
        ihA _ _ _ (dec_sig₂ _ _) h.2 ⟨_⟩ (dec_sig₂ _ _)⟩
    · rename_i ks s₀ x ks' s' x' hK
      -- an accepted candidate is accepted
      let R := fns (⟨muS maxLv K (.fct ks s₀ x) (.fct ks' s' x') 1⟩ : LV K)
      have key : ∀ w : (Nat → Ty) × (Nat → Tail2),
          (wits ks s' s₀ = some w ∨
            complSolver maxLv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') = some w) →
          (if _ : lvlWitsB maxLv ks w.2 = true then
            witFitsB (ks' ++ Γ) ks w.2 &&
              subTW maxLv (complSolver maxLv) K (ks' ++ Γ) s'
                (s₀.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
              asubTW maxLv (complSolver maxLv) K (ks' ++ Γ)
                (x.subst (Subst2.inst ks.length ks'.length w.1 w.2)) x'
            else false) = true →
          (firstOk (solveF R (ks' ++ Γ) ks ks' s₀ x s' x') (ks' ++ Γ) ks (wits ks s' s₀) (fctProbs ks ks' s₀ x s' x') fun w =>
            witFitsB (ks' ++ Γ) ks w.2 &&
              R.le (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
              R.leA (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length w.1 w.2)) x').isSome := fun w hc hw => by
        split at hw
        case isFalse => cases hw
        rename_i hl
        simp only [Bool.and_eq_true] at hw
        refine firstOk_of (fun w w' e => by simp only [sameWit_inst e, sameWit_fits e]) hc ?_
        simp only [Bool.and_eq_true]
        exact ⟨⟨hw.1.1, ihS _ _ _ (dec_fct_dom hl hK.2) hw.1.2 ⟨_⟩ (dec_fct_dom hl hK.2)⟩,
          ihA _ _ _ (dec_fct_cod hl hK.2) hw.2 ⟨_⟩ (dec_fct_cod hl hK.2)⟩
      split at h
      · rename_i ts rs hw
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact key (ts, rs) (.inl hw) h
        · split at h
          · rename_i ts' rs' hs; exact key (ts', rs') (.inr hs) h
          · cases h
      · split at h
        · rename_i ts' rs' hs; exact key (ts', rs') (.inr hs) h
        · cases h
    · cases h
  · rw [hv] at hm ihS
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    rw [asubTW] at h
    split at h
    case isFalse => cases h
    rename_i hK
    rw [fns]; simp only [leAS]
    split
    · rfl
    let R := fns (⟨muA maxLv K (.ex ks s) (.ex ks' s')⟩ : LV K)
    have key : ∀ w : (Nat → Ty) × (Nat → Tail2),
        (wits ks' s s' = some w ∨
          complSolver maxLv (ks ++ Γ) ks' (exProbs ks ks' s s') = some w) →
        (if _ : lvlWitsB maxLv ks' w.2 = true then
          witFitsB (ks ++ Γ) ks' w.2 && subTW maxLv (complSolver maxLv) K (ks ++ Γ) s
            (s'.subst (Subst2.inst ks'.length ks.length w.1 w.2))
          else false) = true →
        (firstOk (fun w => solveI R (ks ++ Γ) ks' (exProbs ks ks' s s') (w.map (·.1))) (ks ++ Γ) ks'
          (wits ks' s s') (exProbs ks ks' s s') fun w =>
          witFitsB (ks ++ Γ) ks' w.2 &&
            R.le (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length w.1 w.2))).isSome := fun w hc hw => by
      split at hw
      case isFalse => cases hw
      rename_i hl
      simp only [Bool.and_eq_true] at hw
      refine firstOk_of (fun w w' e => by simp only [sameWit_inst e, sameWit_fits e]) hc ?_
      simp only [Bool.and_eq_true]
      exact ⟨hw.1, ihS _ _ _ (dec_ex hl hK) hw.2 ⟨_⟩ (dec_ex hl hK)⟩
    split at h
    · rename_i ts rs hw
      simp only [Bool.or_eq_true] at h
      rcases h with h | h
      · exact key (ts, rs) (.inl hw) h
      · split at h
        · rename_i ts' rs' hs; exact key (ts', rs') (.inr hs) h
        · cases h
    · split at h
      · rename_i ts' rs' hs; exact key (ts', rs') (.inr hs) h
      · cases h

/-- **Everything the checker without interpolation (`subTD`) accepts is accepted.** -/
theorem leT_of_subTD {Γ : Ctx2} {a b : Sig2} (h : subTD maxLv (complSolver maxLv) Γ a b = true) :
    leT Γ a b = true := by
  let K := max (a.tl maxLv) (b.tl maxLv)
  have h' : subTW maxLv (complSolver maxLv) K Γ a b = true := h
  have hm : LexF (K + 2) (muS maxLv K a b 1) (muS maxLv K a b 2) :=
    mvec_tag (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.lt_succ_self 1)
  exact (fns_of_subTW (⟨muS maxLv K a b 1⟩ : LV K)).1 Γ a b rfl h' ⟨muS maxLv K a b 2⟩ hm

/-- So it is complete for exact subtyping. -/
theorem leT_complete {Γ : Ctx2} {n : Nat} {a b : Sig2} (d : SubXH Γ n a b) (ak : a.WK Γ)
    (aw : a.WF Γ) (bk : b.WK Γ) (bw : b.WF Γ) : leT Γ a b = true :=
  leT_of_subTD (subTD_complete_all _ d.strat ak aw bk bw)

end Interp
