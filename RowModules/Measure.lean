import RowModules.Match2

/-!
# Counting binder nodes and size

Measures for the termination of the stratified checker (`StratRowsMeasure.lean`): binder nodes
(`bn`: functors, `[= Ξ]`, `∃`), size (`ssz`), and whether a binder list binds a row (`hasRow`).
Substituting *small* rows, without binder nodes, adds none (`Sig2.bn_subst`).
-/

namespace RowModules

/-! ## Binder nodes and size -/

mutual
  /-- Binder nodes: functors, `[= Ξ]` components and `∃`. -/
  def Sig2.bn : Sig2 → Nat
    | .val _ => 0
    | .typ _ => 0
    | .sig x => x.bn + 1
    | .str r => r.bn
    | .rcomp r => r.bn
    | .fct _ s x => s.bn + x.bn + 1
  def ASig2.bn : ASig2 → Nat
    | .ex _ s => s.bn + 1
  def Row2.bn : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.bn + r.bn
    | .tail t => t.bn
  def Tail2.bn : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.bn
end

mutual
  def Sig2.ssz : Sig2 → Nat
    | .val _ => 1
    | .typ _ => 1
    | .sig x => x.ssz + 1
    | .str r => r.ssz + 1
    | .rcomp r => r.ssz + 1
    | .fct _ s x => s.ssz + x.ssz + 1
  def ASig2.ssz : ASig2 → Nat
    | .ex _ s => s.ssz + 1
  def Row2.ssz : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.ssz + r.ssz + 1
    | .tail t => t.ssz
  def Tail2.ssz : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.ssz + 1
end

/-- A small row: no binder node anywhere among its fields. -/
def Tail2.Small (t : Tail2) : Prop := t.bn = 0

mutual
  theorem Sig2.bn_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).bn = s.bn
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.rename, Sig2.bn, ASig2.bn_rename f x]
    | .str r => by simp [Sig2.rename, Sig2.bn, Row2.bn_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.bn, Row2.bn_rename f r]
    | .fct ks s x => by
        simp [Sig2.rename, Sig2.bn, Sig2.bn_rename _ s, ASig2.bn_rename _ x]
  theorem ASig2.bn_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).bn = x.bn
    | .ex ks s => by simp [ASig2.rename, ASig2.bn, Sig2.bn_rename _ s]
  theorem Row2.bn_rename (f : Nat → Nat) : ∀ r : Row2, (r.rename f).bn = r.bn
    | .nil => rfl
    | .cons _ s r => by simp [Row2.rename, Row2.bn, Sig2.bn_rename f s, Row2.bn_rename f r]
    | .tail t => by simp [Row2.rename, Row2.bn, Tail2.bn_rename f t]
  theorem Tail2.bn_rename (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).bn = t.bn
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.bn, Row2.bn_rename f r]
end

/-- Every row a substitution maps to is small. -/
def Subst2.SmallRows (σ : Subst2) : Prop := ∀ i, (σ.row i).bn = 0

theorem Subst2.SmallRows.lift {σ : Subst2} (h : σ.SmallRows) (n : Nat) : (σ.lift n).SmallRows := by
  intro i
  simp only [Subst2.lift]
  split
  · rfl
  · simp only [Tail2.shift, Tail2.bn_rename]; exact h _

mutual
  /-- Substituting small rows adds no binder node. -/
  theorem Sig2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ s : Sig2, (s.subst σ).bn = s.bn
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.subst, Sig2.bn, ASig2.bn_subst h x]
    | .str r => by simp [Sig2.subst, Sig2.bn, Row2.bn_subst h r]
    | .rcomp r => by simp [Sig2.subst, Sig2.bn, Row2.bn_subst h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.bn, Sig2.bn_subst (h.lift _) s, ASig2.bn_subst (h.lift _) x]
  theorem ASig2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ x : ASig2, (x.subst σ).bn = x.bn
    | .ex ks s => by simp [ASig2.subst, ASig2.bn, Sig2.bn_subst (h.lift _) s]
  theorem Row2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ r : Row2, (r.subst σ).bn = r.bn
    | .nil => rfl
    | .cons _ s r => by simp [Row2.subst, Row2.bn, Sig2.bn_subst h s, Row2.bn_subst h r]
    | .tail t => by simp [Row2.subst, Row2.bn, Tail2.bn_subst h t]
  theorem Tail2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ t : Tail2, (t.subst σ).bn = t.bn
    | .var j => by simp [Tail2.subst, Tail2.bn, h j]
    | .nest r => by simp [Tail2.subst, Tail2.bn, Row2.bn_subst h r]
end

/-! ## Fields and binder lists -/

mutual
  theorem Row2.fields_bound : ∀ r : Row2, ∀ p ∈ r.fields, p.2.bn ≤ r.bn ∧ p.2.ssz + 1 ≤ r.ssz
    | .nil, p, h => by simp [Row2.fields] at h
    | .cons l s r, p, h => by
        simp only [Row2.fields, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [Row2.bn, Row2.ssz]; omega
        · have := Row2.fields_bound r p h
          simp only [Row2.bn, Row2.ssz]; omega
    | .tail t, p, h => by
        have := Tail2.fields_bound t p h
        simpa [Row2.bn, Row2.ssz] using this
  theorem Tail2.fields_bound : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.bn ≤ t.bn ∧ p.2.ssz + 1 ≤ t.ssz
    | .var _, p, h => by simp [Tail2.fields] at h
    | .nest r, p, h => by
        have := Row2.fields_bound r p h
        simp only [Tail2.fields] at h
        simp only [Tail2.bn, Tail2.ssz]; omega
end

/-- Some binder of `ks` is a row binder. -/
def hasRow (ks : List Kind2) : Bool := ks.any fun k => match k with | .row _ => true | _ => false

end RowModules
