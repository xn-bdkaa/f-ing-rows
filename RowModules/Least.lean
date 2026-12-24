import RowModules.InterpRows

/-!
# The least rows that solve a problem (2026-12-24)

Several unknown rows, also on both sides of `≤`: the parameters of a functor and what its result hides. Start with
empty rows; collect the bounds with the current rows in place of the unknown ones; give each row the fields its upper
bounds demand; repeat until nothing is added.
-/

namespace RowModules

set_option wf.preprocess false in
/-- What the bounds `as` below and `bs` above demand, and no more: a record has the fields of the upper bounds, a
functor swaps the bounds of its domain. One of the lists may be empty. Where neither is, this is `midL`. -/
def lst (as bs : List Sig2) : Sig2 :=
  match _ : as ++ bs with
  | [] => .str .nil
  | .str _ :: _ =>
    .str (Row2.ofFlat
      ((bs.flatMap Sig2.labs).eraseDups.attach.map fun l =>
        (l.1, lst (as.filterMap (·.fld l.1)) (bs.filterMap (·.fld l.1))))
      (bs.findSome? Sig2.tail?))
  | .fct [] _ (.ex [] _) :: _ =>
    .fct [] (lst (bs.filterMap Sig2.dom?) (as.filterMap Sig2.dom?))
      (.ex [] (lst (as.filterMap Sig2.cod?) (bs.filterMap Sig2.cod?)))
  | a :: _ => a
termination_by szL as + szL bs
decreasing_by
  all_goals
    have hne : as ++ bs ≠ [] := by simp_all
    have key : ∀ g : Sig2 → Option Sig2, (∀ s c, g s = some c → c.ssz < s.ssz) →
        szL (as.filterMap g) + szL (bs.filterMap g) < szL as + szL bs := fun g hg => by
      by_cases ha : as = []
      · have hb : bs ≠ [] := by rintro rfl; exact hne (by simp [ha])
        have := (szL_filterMap hg bs).2 hb; have := (szL_filterMap hg as).1; omega
      · exact szL_step hg ha
  · exact key _ fun _ _ => fld_lt
  · have := key Sig2.dom? fun _ _ => dom_lt; omega
  · exact key Sig2.cod? fun _ _ => cod_lt

/-- Known types and rows for `n` binders. -/
abbrev Rows := Nat → Tail2

/-- One round: the bounds of each row, the current rows in place of the unknown ones on the other side. A constraint
`(a, b)` is `a ≤ b`; both sides may mention the `n` unknown rows. -/
def consAt (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (rs : Rows) : List Con :=
  cs.flatMap fun (a, b) => [(a, b.subst (Subst2.inst n 0 ts rs), true), (b, a.subst (Subst2.inst n 0 ts rs), false)]

def rowStep (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (rs : Rows) : Option (List Tail2) :=
  let ps := (consAt n ts cs rs).map Con.prob
  let up := collectAll n (probFuel ps) false ps
  let lo := collectAll n (probFuel ps) true ps
  (List.range n).mapM fun j => rowOf (fun l => some (lst (boundsOf lo j l) (boundsOf up j l))) j up

def ofList (l : List Tail2) : Rows := fun i => l.getD i (.nest .nil)

mutual
  /-- Size, tails included. -/
  def Sig2.wt : Sig2 → Nat
    | .val _ | .typ _ => 1
    | .sig x => x.wt + 1
    | .str r => r.wt + 1
    | .rcomp r => r.wt + 1
    | .fct _ s x => s.wt + x.wt + 1
  def ASig2.wt : ASig2 → Nat
    | .ex _ s => s.wt + 1
  def Row2.wt : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.wt + r.wt + 1
    | .tail t => t.wt
  def Tail2.wt : Tail2 → Nat
    | .var _ => 1
    | .nest r => r.wt
end

def wts (l : List Tail2) : Nat := (l.map Tail2.wt).sum

/-- Rounds from the rows `l`. They only grow, so they are done when the size stays the same. Rows larger than `cap`
are given up: a problem without solution can demand ever larger ones. -/
def rounds (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (cap : Nat) : Nat → List Tail2 → Option (List Tail2)
  | 0, _ => none
  | f + 1, l => if wts l > cap then none else (rowStep n ts cs (ofList l)).bind fun l' =>
      if wts l' ≤ wts l then some l' else rounds n ts cs cap f l'

/-- The least rows solving `cs`, if they are not larger than `cap`. -/
def solveLeast (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (cap : Nat) : Option (List Tail2) :=
  rounds n ts cs cap (cap + 1) (List.replicate n (.nest .nil))

end RowModules
