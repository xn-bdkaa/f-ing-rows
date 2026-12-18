import RowModules.Match2
import RowModules.NormalForm2

/-!
# The D8 solver: row witnesses from their bounds (spec §3, "Solving the bounds")

1. **Collect.** Walk each problem `(a, b, pos)` in parallel, flipping `pos` in functor domains,
   and in both directions inside row components and `[= Ξ]` (they ask for subtyping both ways).
   At a pair of records where `a ≤ b` (`pos`) and `a`'s tail is a flexible row ρ:
   * each label that `b` names and `a` does not must come from ρ, and `b`'s component is an
     **upper bound** `U(ρ, l)`;
   * a rigid tail of `b` is **required**.
2. **Solve.** `r_ρ := {l : ⊓ U(ρ, l) | l with an upper bound, ..π if required}`; two different
   required tails, or a missing glb, give no witness.

`⊓`/`⊔` are as in the spec (records: union/intersection of labels; monomorphic functors:
`∀.D₁ → C₁ ⊓ ∀.D₂ → C₂ = ∀.(D₁ ⊔ D₂) → (C₁ ⊓ C₂)`). Polymorphic functors, `[= Ξ]` and row
components have a glb (and lub) only when their normal forms are equal (`NormalForm2.lean`), as
in the prototype.

**de Bruijn.** The flexible rows are the binders being instantiated, at the top of `a`'s
context; under `d` further binders on `a`'s side, row `j` is index `j + d`. Bounds come from
`b`'s side and are moved out of its binders; a bound that mentions a variable bound inside is
dropped.

The solver is not verified: the checker of `Match2.lean` checks whatever it proposes. M4 (it
finds a witness whenever one exists, given the glbs) is tested, not proved, as in the spec.
-/

namespace RowModules

/-- Move `s` out of `d` binders, if it does not mention them. -/
def Sig2.unshift? (d : Nat) (s : Sig2) : Option Sig2 :=
  if s.fvs.all (d ≤ ·) then some (s.rename (· - d)) else none

/-- Labels of `fs` not among `ls`. -/
def fieldsNotIn (fs : List (Label × Sig2)) (ls : List Label) : List (Label × Sig2) :=
  fs.filter fun p => p.1 ∉ ls

mutual
  /-- Greatest lower bound, if any. -/
  def glbS : Nat → Ctx2 → Sig2 → Sig2 → Option Sig2
    | 0, _, _, _ => none
    | f + 1, Γ, s₁, s₂ =>
      match s₁, s₂ with
      | .val t₁, .val t₂ => if t₁ = t₂ then some s₁ else none
      | .typ t₁, .typ t₂ => if t₁ = t₂ then some s₁ else none
      | .fct [] d₁ (.ex [] c₁), .fct [] d₂ (.ex [] c₂) =>
        (glbS f Γ c₁ c₂).map fun c => .fct [] ((lubS f d₁ d₂).getD (.str .nil)) (.ex [] c)
      | .fct .., .fct .. => if s₁.nf = s₂.nf then some s₁ else none
      | .sig _, .sig _ => if s₁.nf = s₂.nf then some s₁ else none
      | .rcomp _, .rcomp _ => if s₁.nf = s₂.nf then some s₁ else none
      | .str r₁, .str r₂ =>
        let f₁ := r₁.fields
        let f₂ := r₂.fields
        let k₁ := (fieldsNotIn f₁ r₂.labels).map Prod.fst
        let k₂ := (fieldsNotIn f₂ r₁.labels).map Prod.fst
        let tail : Option (Option Nat) := match r₁.tailVar, r₂.tailVar with
          | none, none => some none
          | some a, some b => if a = b ∧ Γ.lacksB a (k₁ ++ k₂) then some (some a) else none
          | some a, none => if Γ.lacksB a k₂ then some (some a) else none
          | none, some b => if Γ.lacksB b k₁ then some (some b) else none
        match tail, f₁.mapM (fun p => match f₂.lookup p.1 with
            | some c₂ => (glbS f Γ p.2 c₂).map (p.1, ·)
            | none => some p) with
        | some t, some fs => some (.str (Row2.ofFlat (fs ++ fieldsNotIn f₂ r₁.labels) t))
        | _, _ => none
      | _, _ => none
  /-- Least upper bound, if any; records always have one. As in the prototype, functor domains'
  glbs are taken in the empty context. -/
  def lubS : Nat → Sig2 → Sig2 → Option Sig2
    | 0, _, _ => none
    | f + 1, s₁, s₂ =>
      match s₁, s₂ with
      | .val t₁, .val t₂ => if t₁ = t₂ then some s₁ else none
      | .typ t₁, .typ t₂ => if t₁ = t₂ then some s₁ else none
      | .fct [] d₁ (.ex [] c₁), .fct [] d₂ (.ex [] c₂) =>
        match glbS f [] d₁ d₂, lubS f c₁ c₂ with
        | some d, some c => some (.fct [] d (.ex [] c))
        | _, _ => none
      | .fct .., .fct .. => if s₁.nf = s₂.nf then some s₁ else none
      | .sig _, .sig _ => if s₁.nf = s₂.nf then some s₁ else none
      | .rcomp _, .rcomp _ => if s₁.nf = s₂.nf then some s₁ else none
      | .str r₁, .str r₂ =>
        let fs := r₁.fields.filterMap fun p =>
          (r₂.lookup p.1).bind fun c₂ => (lubS f p.2 c₂).map (p.1, ·)
        some (.str (Row2.ofFlat fs (if r₁.tailVar = r₂.tailVar then r₁.tailVar else none)))
      | _, _ => none
end

/-- Upper bounds `(ρ, l, U)` and required tails `(ρ, π)`. -/
abbrev Bounds := List (Nat × Label × Sig2) × List (Nat × Nat)

mutual
  /-- Collect bounds on the flexible rows `0 … n-1` (at depth `da` on `a`'s side) from `a`
  against `b` (at depth `db`). -/
  def collectS (n : Nat) : Nat → Nat → Nat → Bool → Sig2 → Sig2 → Bounds
    | 0, _, _, _, _, _ => ([], [])
    | f + 1, da, db, pos, a, b =>
      match a, b with
      | .fct ka sa xa, .fct kb sb xb =>
        let (u₁, t₁) := collectS n f (da + ka.length) (db + kb.length) (!pos) sa sb
        let (u₂, t₂) := collectA n f (da + ka.length) (db + kb.length) pos xa xb
        (u₁ ++ u₂, t₁ ++ t₂)
      | .str ra, .str rb =>
        let here : Bounds := match ra.tailVar with
          | some j =>
            if pos && da ≤ j && j < da + n then
              ((fieldsNotIn rb.fields ra.labels).filterMap fun p =>
                  (p.2.unshift? db).map fun u => (j - da, p.1, u),
               match rb.tailVar with
               | some k => if db ≤ k then [(j - da, k - db)] else []
               | none => [])
            else ([], [])
          | none => ([], [])
        rb.fields.foldl (init := here) fun acc p =>
          match ra.lookup p.1 with
          | some ca =>
            let (u, t) := collectS n f da db pos ca p.2
            (acc.1 ++ u, acc.2 ++ t)
          | none => acc
      -- invariant components ask for subtyping both ways: collect in both directions
      -- (2026-12-19, found by the M4 probe)
      | .rcomp ra, .rcomp rb =>
        let (u₁, t₁) := collectS n f da db pos (.str ra) (.str rb)
        let (u₂, t₂) := collectS n f da db (!pos) (.str ra) (.str rb)
        (u₁ ++ u₂, t₁ ++ t₂)
      | .sig xa, .sig xb =>
        let (u₁, t₁) := collectA n f da db pos xa xb
        let (u₂, t₂) := collectA n f da db (!pos) xa xb
        (u₁ ++ u₂, t₁ ++ t₂)
      | _, _ => ([], [])
  def collectA (n : Nat) : Nat → Nat → Nat → Bool → ASig2 → ASig2 → Bounds
    | 0, _, _, _, _, _ => ([], [])
    | f + 1, da, db, pos, .ex ka sa, .ex kb sb =>
      collectS n f (da + ka.length) (db + kb.length) pos sa sb
end

/-- The glb of a non-empty list. -/
def glbList (f : Nat) (Γ : Ctx2) : List Sig2 → Option Sig2
  | [] => none
  | c :: cs => cs.foldlM (init := c) fun acc u => glbS f Γ acc u

/-- The witness of row `j` from its bounds. -/
def solveRow (f : Nat) (Γ : Ctx2) (j : Nat) (b : Bounds) : Option Tail2 := do
  let mine := b.1.filter (·.1 == j)
  let labels := (mine.map (·.2.1)).eraseDups
  let fs ← labels.mapM fun l => (glbList f Γ ((mine.filter (·.2.1 == l)).map (·.2.2))).map (l, ·)
  match ((b.2.filter (·.1 == j)).map (·.2)).eraseDups with
  | [] => some (.nest (Row2.ofFlat fs none))
  | [π] => some (.nest (Row2.ofFlat fs (some π)))
  | _ => none

/-- The D8 solver (option 1″). -/
def d8Solver : Solver := fun f Γ ks probs =>
  let n := ks.length
  let b : Bounds := probs.foldl (init := ([], [])) fun acc (a, b, pos) =>
    let (u, t) := collectA n f 0 0 pos a b
    (acc.1 ++ u, acc.2 ++ t)
  let rsL := (List.range n).mapM fun i =>
    match (ks[i]? : Option Kind2) with
    | some (Kind2.row _) => solveRow f Γ i b
    | _ => some (.var 0)
  -- types: the exact witnesses, when the problem has them
  let tys : Nat → Ty := match probs with
    | [(.ex [] tgt, .ex [] src, false)] => ((wits ks src tgt).map (·.1)).getD fun _ => .int
    | [(_, _, true), (.ex [] s, .ex [] s', false)] => ((wits ks s' s).map (·.1)).getD fun _ => .int
    | _ => fun _ => .int
  rsL.map fun rsL => (tys, fun i => rsL.getD i (.var 0))

/-- Algorithmic subtyping as decided: exact remainder first, then D8's solver. Sound by
`subA_sound`. -/
def sub2? (f : Nat) (Γ : Ctx2) (s t : Sig2) : Bool := subA d8Solver f Γ s t

theorem sub2?_sound {f : Nat} {Γ : Ctx2} {s t : Sig2} (h : sub2? f Γ s t = true) : Sub2 Γ s t :=
  subA_sound d8Solver f Γ s t h

end RowModules
