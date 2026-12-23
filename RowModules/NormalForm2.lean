import RowModules.Match2

/-!
# Normal form with rows (spec §5.3)

`nf` generalizes Layer 1's `ASig.nf` (`Rows.lean`). It works bottom-up; at every level:

1. **Flatten** rows: a record's row is rebuilt from its flat view, so `..(r)` disappears.
2. **Collapse inert rows.** A row variable bound by `∃ks` whose every occurrence is a tail at a
   positive position, or bound by `∀ks` in `∀ks. Σ → Ξ` whose every occurrence is a tail at a
   positive position of Σ or a negative position of Ξ, is replaced by `∅` (the substitution
   maps it to `..(∅)`, which flattening removes). Such a variable is unobservable:
   `∃ρ.{a, ..ρ}` and `{a}` are subtypes of each other.
3. **Collect garbage:** binders that no longer occur are dropped.
4. **Sort** rows by label.
5. **Order binders.** Types first (rooted ones in traversal order, then by occurrence, as in
   Layer 1), then rows (component roots, then tail roots, then by occurrence).
6. **Constraints:** each row binder's label set is sorted, without duplicates.
7. **Rename canonically:** the binder list is the order of step 5, and the body is renamed by
   `canon2`, which sends the `k`-th kept variable to `k`, a dropped row variable to `..(∅)`, a
   dropped type variable to `int` (it does not occur), and moves outer variables down.

Steps 2, 3, 5 and 7 are one substitution, `canon2 n order`, followed by flattening.

**Polarity** (`Sig2.pol P d`): every tail occurrence of a variable in `P` is at a position of
direction `d`. Functor domains flip the direction; inside `[= Ξ]` and `[= r]` both directions
are required, so no occurrence is allowed there. `NormalForm2Equiv.lean` shows that collapsing
under `pol P true` is a subtyping `s ≤ s[∅/P]`, and under `pol P false` its converse.

The inert set is computed per variable and then checked as a whole (the check always holds; it
saves proving that polarity is closed under unions).
-/

namespace RowModules

/-! ## Sorting -/

/-- Insert a field before the first label that is not smaller (stable, keeps duplicates). -/
def insertField (l : Label) (s : Sig2) : List (Label × Sig2) → List (Label × Sig2)
  | [] => [(l, s)]
  | (k, t) :: fs => if l ≤ k then (l, s) :: (k, t) :: fs else (k, t) :: insertField l s fs

/-- Insert a label into a sorted list without duplicates. -/
def insertLabel (l : Label) : List Label → List Label
  | [] => [l]
  | k :: ls => if l = k then k :: ls else if l < k then l :: k :: ls else k :: insertLabel l ls

/-- Sorted, without duplicates. -/
def sortLabels (L : List Label) : List Label := L.foldr insertLabel []

/-- Step 6: a row binder's label set, sorted and without duplicates. -/
def Kind2.norm : Kind2 → Kind2
  | .ty => .ty
  | .row L => .row ⟨sortLabels L.lacks, L.lv⟩

/-! ## Flattening -/

mutual
  /-- Rebuild every row from its flat view, recursively. -/
  def Sig2.flatten : Sig2 → Sig2
    | .val t => .val t
    | .typ t => .typ t
    | .sig x => .sig x.flatten
    | .str r => .str (Row2.ofFlat r.flatFields r.tailVar)
    | .rcomp r => .rcomp (Row2.ofFlat r.flatFields r.tailVar)
    | .fct ks s x => .fct ks s.flatten x.flatten
  def ASig2.flatten : ASig2 → ASig2
    | .ex ks s => .ex ks s.flatten
  /-- The flat view's fields, each flattened. -/
  def Row2.flatFields : Row2 → List (Label × Sig2)
    | .nil => []
    | .cons l s r => (l, s.flatten) :: r.flatFields
    | .tail t => t.flatFields
  def Tail2.flatFields : Tail2 → List (Label × Sig2)
    | .var _ => []
    | .nest r => r.flatFields
end

/-! ## Free variables by kind -/

mutual
  /-- Free variables occurring in core types. -/
  def Sig2.tyFv : Sig2 → List Nat
    | .val t => t.fvs
    | .typ t => t.fvs
    | .sig x => x.tyFv
    | .str r => r.tyFv
    | .rcomp r => r.tyFv
    | .fct ks s x => unbind2 ks.length (s.tyFv ++ x.tyFv)
  def ASig2.tyFv : ASig2 → List Nat
    | .ex ks s => unbind2 ks.length s.tyFv
  def Row2.tyFv : Row2 → List Nat
    | .nil => []
    | .cons _ s r => s.tyFv ++ r.tyFv
    | .tail t => t.tyFv
  def Tail2.tyFv : Tail2 → List Nat
    | .var _ => []
    | .nest r => r.tyFv
end

mutual
  /-- Free variables occurring as tails. -/
  def Sig2.rowFv : Sig2 → List Nat
    | .val _ => []
    | .typ _ => []
    | .sig x => x.rowFv
    | .str r => r.rowFv
    | .rcomp r => r.rowFv
    | .fct ks s x => unbind2 ks.length (s.rowFv ++ x.rowFv)
  def ASig2.rowFv : ASig2 → List Nat
    | .ex ks s => unbind2 ks.length s.rowFv
  def Row2.rowFv : Row2 → List Nat
    | .nil => []
    | .cons _ s r => s.rowFv ++ r.rowFv
    | .tail t => t.rowFv
  def Tail2.rowFv : Tail2 → List Nat
    | .var j => [j]
    | .nest r => r.rowFv
end

/-! ## Roots, in traversal order (not entering `[= Ξ]` or functors) -/

mutual
  /-- Type roots `[= α]`. -/
  def Sig2.tyRoots : Sig2 → List Nat
    | .typ (.var i) => [i]
    | .str r => r.tyRoots
    | _ => []
  def Row2.tyRoots : Row2 → List Nat
    | .nil => []
    | .cons _ s r => s.tyRoots ++ r.tyRoots
    | .tail t => t.tyRoots
  def Tail2.tyRoots : Tail2 → List Nat
    | .var _ => []
    | .nest r => r.tyRoots
end

mutual
  /-- Component roots `[= {.., ..ρ}]`. -/
  def Sig2.compRoots : Sig2 → List Nat
    | .rcomp r => r.tailVar.toList
    | .str r => r.compRoots
    | _ => []
  def Row2.compRoots : Row2 → List Nat
    | .nil => []
    | .cons _ s r => s.compRoots ++ r.compRoots
    | .tail t => t.compRoots
  def Tail2.compRoots : Tail2 → List Nat
    | .var _ => []
    | .nest r => r.compRoots
end

mutual
  /-- Tail roots: a record's own tail, then those of its fields. -/
  def Sig2.tailRoots : Sig2 → List Nat
    | .str r => r.tailVar.toList ++ r.tailRoots
    | _ => []
  def Row2.tailRoots : Row2 → List Nat
    | .nil => []
    | .cons _ s r => s.tailRoots ++ r.tailRoots
    | .tail t => t.tailRoots
  def Tail2.tailRoots : Tail2 → List Nat
    | .var _ => []
    | .nest r => r.tailRoots
end

/-! ## Polarity of tail occurrences -/

/-- The predicate under `k` more binders. -/
def liftP (k : Nat) (P : Nat → Bool) : Nat → Bool := fun i => if i < k then false else P (i - k)

mutual
  /-- Every tail occurrence of a variable in `P` is at a position of direction `d`. -/
  def Sig2.pol (P : Nat → Bool) (d : Bool) : Sig2 → Bool
    | .val _ => true
    | .typ _ => true
    | .sig x => x.pol P true && x.pol P false
    | .str r => r.pol P d
    | .rcomp r => r.pol P true && r.pol P false
    | .fct ks s x => s.pol (liftP ks.length P) (!d) && x.pol (liftP ks.length P) d
  def ASig2.pol (P : Nat → Bool) (d : Bool) : ASig2 → Bool
    | .ex ks s => s.pol (liftP ks.length P) d
  def Row2.pol (P : Nat → Bool) (d : Bool) : Row2 → Bool
    | .nil => true
    | .cons _ s r => s.pol P d && r.pol P d
    | .tail t => t.pol P d
  def Tail2.pol (P : Nat → Bool) (d : Bool) : Tail2 → Bool
    | .var j => d || !P j
    | .nest r => r.pol P d
end

/-! ## Inert rows, order, canonical renaming -/

/-- A candidate binder: a row variable that does not occur in a core type. -/
def rowCand (ks : List Kind2) (tys : List Nat) (i : Nat) : Bool :=
  (match ks[i]? with | some (.row _) => true | _ => false) && !tys.contains i

/-- Candidates for inert row binders of `∃ks. Σ`: only positive tail occurrences. -/
def inertCandEx (ks : List Kind2) (s : Sig2) : List Nat :=
  (List.range ks.length).filter fun i => rowCand ks s.tyFv i && s.pol (· == i) true

/-- Inert row binders of `∃ks. Σ`. -/
def inertEx (ks : List Kind2) (s : Sig2) : List Nat :=
  if s.pol ((inertCandEx ks s).contains ·) true then inertCandEx ks s else []

/-- Candidates for inert row binders of `∀ks. Σ → Ξ`: tail occurrences positive in Σ, negative
in Ξ. -/
def inertCandFct (ks : List Kind2) (s : Sig2) (x : ASig2) : List Nat :=
  (List.range ks.length).filter fun i =>
    rowCand ks (s.tyFv ++ x.tyFv) i && s.pol (· == i) true && x.pol (· == i) false

/-- Inert row binders of `∀ks. Σ → Ξ`. -/
def inertFct (ks : List Kind2) (s : Sig2) (x : ASig2) : List Nat :=
  if s.pol ((inertCandFct ks s x).contains ·) true && x.pol ((inertCandFct ks s x).contains ·) false
  then inertCandFct ks s x else []

/-- The kept binders below `n`, in order: those of `tys` (types), then `rows`, minus `I`. -/
def nfOrder (n : Nat) (I tys rows : List Nat) : List Nat :=
  dedupNat ((tys ++ rows).filter fun i => decide (i < n) && !I.contains i)

/-- The canonical renaming of a binder of arity `n` keeping `order`. -/
def canon2 (n : Nat) (order : List Nat) : Subst2 where
  ty := fun i => if i < n then (match order.idxOf? i with | some k => .var k | none => .int)
    else .var (i - n + order.length)
  row := fun i => if i < n then (match order.idxOf? i with | some k => .var k | none => .nest .nil)
    else .var (i - n + order.length)

/-- The new binder list. -/
def nfKinds (ks : List Kind2) (order : List Nat) : List Kind2 :=
  order.map fun i => (ks.getD i .ty).norm

/-- `∃ks. Σ`, with Σ already normal. -/
def ASig2.nfEx (ks : List Kind2) (s : Sig2) : ASig2 :=
  let order := nfOrder ks.length (inertEx ks s)
    (s.tyRoots ++ s.tyFv) (s.compRoots ++ s.tailRoots ++ s.rowFv)
  .ex (nfKinds ks order) (s.subst (canon2 ks.length order)).flatten

/-- `∀ks. Σ → Ξ`, with Σ and Ξ already normal. -/
def Sig2.nfFct (ks : List Kind2) (s : Sig2) (x : ASig2) : Sig2 :=
  let order := nfOrder ks.length (inertFct ks s x)
    (s.tyRoots ++ s.tyFv ++ x.tyFv) (s.compRoots ++ s.tailRoots ++ s.rowFv ++ x.rowFv)
  .fct (nfKinds ks order) (s.subst (canon2 ks.length order)).flatten
    (x.subst (canon2 ks.length order)).flatten

/-! ## The normal form -/

mutual
  def Sig2.nf : Sig2 → Sig2
    | .val t => .val t
    | .typ t => .typ t
    | .sig x => .sig x.nf
    | .str r => .str (Row2.ofFlat r.nfFields r.tailVar)
    | .rcomp r => .rcomp (Row2.ofFlat r.nfFields r.tailVar)
    | .fct ks s x => Sig2.nfFct ks s.nf x.nf
  def ASig2.nf : ASig2 → ASig2
    | .ex ks s => ASig2.nfEx ks s.nf
  /-- The flat view's fields, normalised and sorted by label. -/
  def Row2.nfFields : Row2 → List (Label × Sig2)
    | .nil => []
    | .cons l s r => insertField l s.nf r.nfFields
    | .tail t => t.nfFields
  def Tail2.nfFields : Tail2 → List (Label × Sig2)
    | .var _ => []
    | .nest r => r.nfFields
end

end RowModules
