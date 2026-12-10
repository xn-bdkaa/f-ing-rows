import RowModules.Sub

/-!
# Layer 1 row operations on semantic signatures (formal, executable)

Implements `docs/layer1-spec.md` §2–§3 and `where type` on the de Bruijn syntax of `Syntax`.

* The operations return **raw** results (no normal form). `nf` (§5) is a separate function,
  used for printing and comparison. The theorems of `Layer1Facts` are about the raw operations.
  "nf preserves meaning" is property N1, proved later.
* Definedness is reported with `Option` (`none` = the spec's error cases).
* Join (§4) is not here yet (step 4b).

**Prefix convention.** Combining `∃ n₁. Σ₁` and `∃ n₂. Σ₂` gives `∃ (n₁ + n₂)`, with Σ₂'s
variables at indices `0 … n₂-1` and Σ₁'s at `n₂ … n₁+n₂-1`. So Σ₁ is shifted by `n₂` entirely,
and Σ₂ keeps its bound indices and shifts its outer ones by `n₁`.
-/

namespace RowModules

/-! ## Substitutions used by the operations -/

namespace Subst

/-- Shift every index by `k`. -/
def shiftBy (k : Nat) : Subst := fun i => .var (i + k)

/-- Keep the `n` bound indices, shift outer ones by `k`. -/
def liftShift (n k : Nat) : Subst := fun i => if i < n then .var i else .var (i + k)

end Subst

/-! ## Rows -/

namespace Fields

def toList : Fields → List (Label × Sig)
  | .nil => []
  | .cons l s r => (l, s) :: r.toList

/-- Drop every field whose label is in `L`. -/
def removeAll (L : List Label) : Fields → Fields
  | .nil => .nil
  | .cons l s r => if l ∈ L then r.removeAll L else .cons l s (r.removeAll L)

/-- Replace the (first) field labelled `l`. -/
def update (l : Label) (s' : Sig) : Fields → Fields
  | .nil => .nil
  | .cons k s r => if k = l then .cons k s' r else .cons k s (r.update l s')

def disjoint (r₁ r₂ : Fields) : Bool := r₁.labels.all (· ∉ r₂.labels)

/-- Left-biased override `r₁ // r₂`: all of r₁, plus r₂'s fields not in r₁. -/
def override (r₁ r₂ : Fields) : Fields := r₁.append (r₂.removeAll r₁.labels)

end Fields

/-! ## Paths -/

def Sig.lookupPath : List Label → Sig → Option Sig
  | [], s => some s
  | l :: p, .str r => (r.lookup l).bind (Sig.lookupPath p)
  | _ :: _, _ => none

/-- Remove the component at a path (`remove_p`, spec §2). -/
def Sig.removePath : List Label → Sig → Option Sig
  | [l], .str r => if l ∈ r.labels then some (.str (r.removeAll [l])) else none
  | l :: p@(_ :: _), .str r =>
      match r.lookup l with
      | some s => (s.removePath p).map fun s' => .str (r.update l s')
      | none => none
  | _, _ => none

/-! ## Operations on abstract signatures (spec §3, raw) -/

namespace ASig

def body : ASig → Sig
  | .ex _ s => s

def arity : ASig → Nat
  | .ex n _ => n

/-- `S₁ + S₂`: defined iff both are structures with disjoint labels. -/
def ext : ASig → ASig → Option ASig
  | .ex n₁ (.str r₁), .ex n₂ (.str r₂) =>
      if r₁.disjoint r₂ then
        some (.ex (n₁ + n₂) (.str ((r₁.subst (Subst.shiftBy n₂)).append
                                    (r₂.subst (Subst.liftShift n₂ n₁)))))
      else none
  | _, _ => none

/-- `S − p`. -/
def remove (p : List Label) : ASig → Option ASig
  | .ex n s => (s.removePath p).map (.ex n)

/-- `S₁ \\ S₂`: drop S₂'s top-level labels from S₁ (S₂'s prefix is discarded). -/
def diff : ASig → ASig → Option ASig
  | .ex n (.str r₁), .ex _ (.str r₂) => some (.ex n (.str (r₁.removeAll r₂.labels)))
  | _, _ => none

/-- `S₁ // S₂`: left-biased override. -/
def override : ASig → ASig → Option ASig
  | .ex n₁ (.str r₁), .ex n₂ (.str r₂) =>
      some (.ex (n₁ + n₂) (.str (Fields.override (r₁.subst (Subst.shiftBy n₂))
                                                  (r₂.subst (Subst.liftShift n₂ n₁)))))
  | _, _ => none

/-- `where type p = τ`: the component at p must be `[= var k]` with k bound by the prefix.
Instantiates k with τ (given in the outer context) and drops it from the prefix. -/
def whereType (p : List Label) (τ : Ty) : ASig → Option ASig
  | .ex n s =>
      match s.lookupPath p with
      | some (.typ (.var k)) =>
          if k < n then
            some (.ex (n - 1) (s.subst fun i =>
              if i < k then .var i
              else if i = k then τ.shift (n - 1)
              else .var (i - 1)))
          else none
      | _ => none

end ASig

/-! ## Normal form (spec §5): sort fields, collect garbage, order the prefix -/

namespace Fields

/-- Insert a field into a label-sorted row (stable). -/
def insertSorted (l : Label) (s : Sig) : Fields → Fields
  | .nil => .cons l s .nil
  | .cons k t r => if l ≤ k then .cons l s (.cons k t r) else .cons k t (r.insertSorted l s)

end Fields

/-- Free indices, adjusted under binders, in left-to-right order of occurrence. -/
def Ty.fv : Ty → List Nat
  | .var i => [i]
  | .int => []
  | .base _ => []
  | .arr a b => a.fv ++ b.fv

mutual
  def Sig.fv : Sig → List Nat
    | .val t => t.fv
    | .typ t => t.fv
    | .sig x => x.fv
    | .str r => r.fv
    | .fct n s x => (s.fv ++ x.fv).filterMap fun i => if i < n then none else some (i - n)
  def ASig.fv : ASig → List Nat
    | .ex n s => s.fv.filterMap fun i => if i < n then none else some (i - n)
  def Fields.fv : Fields → List Nat
    | .nil => []
    | .cons _ s r => s.fv ++ r.fv
end

mutual
  /-- Indices `i` with a root `[= var i]`, in traversal order (not entering binders). -/
  def Sig.roots : Sig → List Nat
    | .typ (.var i) => [i]
    | .str r => r.roots
    | _ => []
  def Fields.roots : Fields → List Nat
    | .nil => []
    | .cons _ s r => s.roots ++ r.roots
end

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (dedupNat xs).filter (· ≠ x)

/-- The canonical renaming of a binder of arity `n` whose used variables, in canonical order,
are `order`: the `k`-th used variable becomes `k`, outer variables move down past the dropped
ones. -/
def canon (n : Nat) (order : List Nat) : Subst :=
  fun i => if i < n then .var ((order.idxOf? i).getD 0) else .var (i - n + order.length)

mutual
  /-- Sort every row by label, recursively, normalising nested abstract signatures and the
  `∀` binders of functors. -/
  def Sig.sorted : Sig → Sig
    | .val t => .val t
    | .typ t => .typ t
    | .sig x => .sig x.nf
    | .str r => .str r.sorted
    | .fct n s x =>
        let s' := s.sorted
        let x' := x.nf
        -- the same rule as for `∃`: variables rooted in the domain, then by first occurrence
        -- in the domain, then in the codomain; unused ones are dropped
        let order := dedupNat ((s'.roots ++ s'.fv ++ x'.fv).filter (· < n))
        .fct order.length (s'.subst (canon n order)) (x'.subst (canon n order))
  def Fields.sorted : Fields → Fields
    | .nil => .nil
    | .cons l s r => r.sorted.insertSorted l s.sorted
  /-- `nf (∃ n. Σ)`: sort, then keep only the used bound variables, ordered by first rooted
  occurrence, then by first occurrence. -/
  def ASig.nf : ASig → ASig
    | .ex n s =>
        let s' := s.sorted
        let order := dedupNat ((s'.roots ++ s'.fv).filter (· < n))
        .ex order.length (s'.subst (canon n order))
end

end RowModules
