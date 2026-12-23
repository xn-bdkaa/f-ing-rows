import RowModules.Join2bFuel

/-!
# Rémy's row unification is complete (J4 2b, step b)

The solver (`solveRowsB`) works on rows `(fs ; t)` of the solver's context. A *sharing*
instantiation σ maps them into some Δ so that the two sides of every equation have the same
*flat view* (decided 2026-12-12): the same tail and, up to order, the same fields, each compared
by its flat-sorted form (`Sig2.flatSort`, equality up to field order and tail nesting).

This file proves that the solver succeeds on such equations, and that σ, extended on the fresh
rows, respects every binding it makes.

* `flatI σ a`, `tailI σ a`: the flat view of the row `a` under σ; `viewI` with flat-sorted fields.
* `ViewEq σ a b`: equal flat views. `NdI σ a`: the flat view has no repeated label (also in the
  rows reachable through its fields), as in any well-formed instance.
* `Resp σ φ`: σ agrees with every binding `ρ ↦ (K ; t)`.
* A size (`Sig2.sz`) that flat-sorting keeps and substitution can only grow: a sharing σ never
  meets the occurs check.
-/

namespace RowModules

/-! ## Size -/

mutual
  def Sig2.sz : Sig2 → Nat
    | .val _ => 1
    | .typ _ => 1
    | .sig x => x.sz + 1
    | .str r => r.sz + 1
    | .rcomp r => r.sz + 1
    | .fct _ s x => s.sz + x.sz + 1
  def ASig2.sz : ASig2 → Nat
    | .ex _ s => s.sz + 1
  def Row2.sz : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.sz + r.sz + 1
    | .tail t => t.sz
  def Tail2.sz : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.sz
end

/-- The size of a field list. -/
def fieldsSz (fs : List (Label × Sig2)) : Nat := (fs.map fun p => p.2.sz + 1).sum

theorem fieldsSz_append (a b : List (Label × Sig2)) : fieldsSz (a ++ b) = fieldsSz a + fieldsSz b := by
  simp [fieldsSz]

theorem fieldsSz_perm {a b : List (Label × Sig2)} (h : a.Perm b) : fieldsSz a = fieldsSz b := by
  simp only [fieldsSz]; exact (h.map _).sum_nat

theorem le_fieldsSz : ∀ {fs : List (Label × Sig2)} {p : Label × Sig2}, p ∈ fs →
    p.2.sz + 1 ≤ fieldsSz fs
  | [], _, h => by simp at h
  | q :: fs, p, h => by
      simp only [fieldsSz, List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := le_fieldsSz h; simp only [fieldsSz] at this; omega

mutual
  theorem Row2.sz_eq : ∀ r : Row2, r.sz = fieldsSz r.fields
    | .nil => rfl
    | .cons l s r => by
        simp only [Row2.sz, Row2.fields, fieldsSz, List.map_cons, List.sum_cons]
        rw [Row2.sz_eq r]; simp only [fieldsSz]; omega
    | .tail t => Tail2.sz_eq t
  theorem Tail2.sz_eq : ∀ t : Tail2, t.sz = fieldsSz t.fields
    | .var _ => rfl
    | .nest r => Row2.sz_eq r
end

theorem Row2.sz_ofFlat (fs : List (Label × Sig2)) (t : Option Nat) :
    (Row2.ofFlat fs t).sz = fieldsSz fs := by
  rw [Row2.sz_eq, Row2.ofFlat_fields]

mutual
  theorem Sig2.sz_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).sz = s.sz
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.rename, Sig2.sz, ASig2.sz_rename f x]
    | .str r => by simp [Sig2.rename, Sig2.sz, Row2.sz_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.sz, Row2.sz_rename f r]
    | .fct ks s x => by
        simp [Sig2.rename, Sig2.sz, Sig2.sz_rename _ s, ASig2.sz_rename _ x]
  theorem ASig2.sz_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).sz = x.sz
    | .ex ks s => by simp [ASig2.rename, ASig2.sz, Sig2.sz_rename _ s]
  theorem Row2.sz_rename (f : Nat → Nat) : ∀ r : Row2, (r.rename f).sz = r.sz
    | .nil => rfl
    | .cons l s r => by simp [Row2.rename, Row2.sz, Sig2.sz_rename f s, Row2.sz_rename f r]
    | .tail t => by simp [Row2.rename, Row2.sz, Tail2.sz_rename f t]
  theorem Tail2.sz_rename (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).sz = t.sz
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.sz, Row2.sz_rename f r]
end

theorem sortF_perm : ∀ fs : List (Label × Sig2), (sortF fs).Perm fs
  | [] => List.Perm.refl _
  | p :: fs => by
      simp only [sortF, List.foldr_cons]
      exact (insertField_perm p.1 p.2 _).trans ((sortF_perm fs).cons p)

mutual
  theorem Sig2.sz_flatSort : ∀ s : Sig2, s.flatSort.sz = s.sz
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.flatSort, Sig2.sz, ASig2.sz_flatSort x]
    | .str r => by
        simp only [Sig2.flatSort, Sig2.sz, Row2.sz_ofFlat, fieldsSz_perm (sortF_perm _),
          Row2.fsFields_sz r]
    | .rcomp r => by
        simp only [Sig2.flatSort, Sig2.sz, Row2.sz_ofFlat, fieldsSz_perm (sortF_perm _),
          Row2.fsFields_sz r]
    | .fct ks s x => by simp [Sig2.flatSort, Sig2.sz, Sig2.sz_flatSort s, ASig2.sz_flatSort x]
  theorem ASig2.sz_flatSort : ∀ x : ASig2, x.flatSort.sz = x.sz
    | .ex ks s => by simp [ASig2.flatSort, ASig2.sz, Sig2.sz_flatSort s]
  theorem Row2.fsFields_sz : ∀ r : Row2, fieldsSz r.fsFields = r.sz
    | .nil => rfl
    | .cons l s r => by
        simp only [Row2.fsFields, Row2.sz, fieldsSz, List.map_cons, List.sum_cons]
        have := Row2.fsFields_sz r
        simp only [fieldsSz] at this
        rw [this, Sig2.sz_flatSort s]; omega
    | .tail t => by simp only [Row2.fsFields, Row2.sz]; exact Tail2.fsFields_sz t
  theorem Tail2.fsFields_sz : ∀ t : Tail2, fieldsSz t.fsFields = t.sz
    | .var _ => rfl
    | .nest r => by simp only [Tail2.fsFields, Tail2.sz]; exact Row2.fsFields_sz r
end

mutual
  /-- A row variable's image sits inside the substituted signature. -/
  theorem Sig2.sz_subst_ge (σ : Subst2) : ∀ (s : Sig2) (j : Nat), j ∈ s.rowFv →
      (σ.row j).sz + 1 ≤ (s.subst σ).sz
    | .val _, _, h => by simp [Sig2.rowFv] at h
    | .typ _, _, h => by simp [Sig2.rowFv] at h
    | .sig x, j, h => by
        have := ASig2.sz_subst_ge σ x j h
        simp only [Sig2.subst, Sig2.sz]; omega
    | .str r, j, h => by
        have := Row2.sz_subst_ge σ r j h
        simp only [Sig2.subst, Sig2.sz]; omega
    | .rcomp r, j, h => by
        have := Row2.sz_subst_ge σ r j h
        simp only [Sig2.subst, Sig2.sz]; omega
    | .fct ks s x, j, h => by
        simp only [Sig2.rowFv, mem_unbind2_iff, List.mem_append] at h
        have e : ((σ.lift ks.length).row (j + ks.length)).sz = (σ.row j).sz := by
          simp only [Subst2.lift, show ¬ (j + ks.length < ks.length) by omega, ite_false,
            Nat.add_sub_cancel, Tail2.shift, Tail2.sz_rename]
        simp only [Sig2.subst, Sig2.sz]
        rcases h with h | h
        · have := Sig2.sz_subst_ge (σ.lift ks.length) s _ h; omega
        · have := ASig2.sz_subst_ge (σ.lift ks.length) x _ h; omega
  theorem ASig2.sz_subst_ge (σ : Subst2) : ∀ (x : ASig2) (j : Nat), j ∈ x.rowFv →
      (σ.row j).sz + 1 ≤ (x.subst σ).sz
    | .ex ks s, j, h => by
        simp only [ASig2.rowFv, mem_unbind2_iff] at h
        have e : ((σ.lift ks.length).row (j + ks.length)).sz = (σ.row j).sz := by
          simp only [Subst2.lift, show ¬ (j + ks.length < ks.length) by omega, ite_false,
            Nat.add_sub_cancel, Tail2.shift, Tail2.sz_rename]
        have := Sig2.sz_subst_ge (σ.lift ks.length) s _ h
        simp only [ASig2.subst, ASig2.sz]; omega
  theorem Row2.sz_subst_ge (σ : Subst2) : ∀ (r : Row2) (j : Nat), j ∈ r.rowFv →
      (σ.row j).sz ≤ (r.subst σ).sz
    | .nil, _, h => by simp [Row2.rowFv] at h
    | .cons _ s r, j, h => by
        simp only [Row2.rowFv, List.mem_append] at h
        simp only [Row2.subst, Row2.sz]
        rcases h with h | h
        · have := Sig2.sz_subst_ge σ s j h; omega
        · have := Row2.sz_subst_ge σ r j h; omega
    | .tail t, j, h => by
        simp only [Row2.rowFv] at h
        simp only [Row2.subst, Row2.sz]
        exact Tail2.sz_subst_ge σ t j h
  theorem Tail2.sz_subst_ge (σ : Subst2) : ∀ (t : Tail2) (j : Nat), j ∈ t.rowFv →
      (σ.row j).sz ≤ (t.subst σ).sz
    | .var k, j, h => by
        simp only [Tail2.rowFv, List.mem_singleton] at h
        subst h; exact Nat.le_refl _
    | .nest r, j, h => by
        simp only [Tail2.rowFv] at h
        simp only [Tail2.subst, Tail2.sz]
        exact Row2.sz_subst_ge σ r j h
end

/-! ## Flat views under σ -/

/-- A row `(fs ; t)` and its flat fields under σ. -/
abbrev FRow := List (Label × Sig2) × Option Nat

def flatI (σ : Subst2) (a : FRow) : List (Label × Sig2) :=
  a.1.map (fun p => (p.1, p.2.subst σ)) ++ (match a.2 with | some j => (σ.row j).fields | none => [])

def tailI (σ : Subst2) (a : FRow) : Option Nat := a.2.bind fun j => (σ.row j).tailVar

def viewI (σ : Subst2) (a : FRow) : List (Label × Sig2) :=
  (flatI σ a).map fun p => (p.1, p.2.flatSort)

/-- Equal flat views. -/
def ViewEq (σ : Subst2) (a b : FRow) : Prop :=
  tailI σ a = tailI σ b ∧ ∀ p, p ∈ viewI σ a ↔ p ∈ viewI σ b

mutual
  /-- Every row of a signature, also under binders. -/
  def Sig2.allRows : Sig2 → List Row2
    | .val _ => []
    | .typ _ => []
    | .sig x => x.allRows
    | .str r => r :: r.allRowsF
    | .rcomp r => r :: r.allRowsF
    | .fct _ s x => s.allRows ++ x.allRows
  def ASig2.allRows : ASig2 → List Row2
    | .ex _ s => s.allRows
  def Row2.allRowsF : Row2 → List Row2
    | .nil => []
    | .cons _ s r => s.allRows ++ r.allRowsF
    | .tail (.var _) => []
    | .tail (.nest r) => r.allRowsF
end

theorem Row2.allRows_fields : ∀ (r : Row2) (p : Label × Sig2), p ∈ r.fields →
    ∀ x ∈ p.2.allRows, x ∈ r.allRowsF
  | .nil, _, h, _, _ => by simp [Row2.fields] at h
  | .cons l s r, p, h, x, hx => by
      simp only [Row2.fields, List.mem_cons] at h
      simp only [Row2.allRowsF, List.mem_append]
      rcases h with rfl | h
      · exact .inl hx
      · exact .inr (Row2.allRows_fields r p h x hx)
  | .tail (.var _), _, h, _, _ => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), p, h, x, hx => by
      simp only [Row2.fields, Tail2.fields] at h
      simp only [Row2.allRowsF]
      exact Row2.allRows_fields r p h x hx

/-- No repeated labels in any row of a signature (as in any well-formed one). -/
def LNd (s : Sig2) : Prop := ∀ r ∈ s.allRows, (r.fields.map Prod.fst).Nodup

/-- The flat view has no repeated label, nor have the rows reachable through its fields. -/
def NdI (σ : Subst2) (a : FRow) : Prop :=
  ((flatI σ a).map Prod.fst).Nodup ∧ ∀ p ∈ flatI σ a, LNd p.2

/-- σ agrees with every binding (and the bound row's view has no repeated label). -/
def Resp (σ : Subst2) (φ : RBind) : Prop :=
  ∀ x ∈ φ, ViewEq σ ([], some x.1) x.2 ∧ NdI σ x.2 ∧ NdI σ ([], some x.1)

theorem ViewEq.refl (σ : Subst2) (a : FRow) : ViewEq σ a a := ⟨rfl, fun _ => Iff.rfl⟩

theorem ViewEq.symm {σ : Subst2} {a b : FRow} (h : ViewEq σ a b) : ViewEq σ b a :=
  ⟨h.1.symm, fun p => (h.2 p).symm⟩

theorem ViewEq.trans {σ : Subst2} {a b c : FRow} (h : ViewEq σ a b) (h' : ViewEq σ b c) :
    ViewEq σ a c := ⟨h.1.trans h'.1, fun p => (h.2 p).trans (h'.2 p)⟩

theorem flatI_prefix (σ : Subst2) (fs : List (Label × Sig2)) (a : FRow) :
    flatI σ (fs ++ a.1, a.2) = fs.map (fun p => (p.1, p.2.subst σ)) ++ flatI σ a := by
  simp [flatI]

theorem flatI_var (σ : Subst2) (v : Nat) : flatI σ ([], some v) = (σ.row v).fields := by
  simp [flatI]

theorem tailI_var (σ : Subst2) (v : Nat) : tailI σ ([], some v) = (σ.row v).tailVar := rfl

theorem viewI_prefix (σ : Subst2) (fs : List (Label × Sig2)) (a : FRow) :
    viewI σ (fs ++ a.1, a.2) = viewI σ (fs, none) ++ viewI σ a := by
  simp [viewI, flatI]

/-- Equal flat views stay equal under a common prefix. -/
theorem ViewEq.prefix {σ : Subst2} {a b : FRow} (fs : List (Label × Sig2)) (h : ViewEq σ a b) :
    ViewEq σ (fs ++ a.1, a.2) (fs ++ b.1, b.2) :=
  ⟨by simpa [tailI] using h.1, fun p => by
    simp only [viewI_prefix, List.mem_append]; exact or_congr Iff.rfl (h.2 p)⟩

theorem mem_labels_viewI {σ : Subst2} {a : FRow} {l : Label} :
    l ∈ (viewI σ a).map Prod.fst ↔ l ∈ (flatI σ a).map Prod.fst := by
  simp [viewI]

/-- Equal flat views have the same labels. -/
theorem ViewEq.labels {σ : Subst2} {a b : FRow} (h : ViewEq σ a b) (l : Label) :
    l ∈ (flatI σ a).map Prod.fst ↔ l ∈ (flatI σ b).map Prod.fst := by
  rw [← mem_labels_viewI, ← mem_labels_viewI]
  simp only [List.mem_map]
  exact ⟨fun ⟨p, hp, e⟩ => ⟨p, (h.2 p).mp hp, e⟩, fun ⟨p, hp, e⟩ => ⟨p, (h.2 p).mpr hp, e⟩⟩

/-- A key appears once in a list without repeated keys. -/
theorem key_unique {α β : Type} : ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
    ∀ {k : α} {x y : β}, (k, x) ∈ l → (k, y) ∈ l → x = y
  | [], _, _, _, _, h, _ => by simp at h
  | (k', z) :: l, hn, k, x, y, hx, hy => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
      rcases List.mem_cons.mp hx with ex | hx' <;> rcases List.mem_cons.mp hy with ey | hy'
      · simp only [Prod.mk.injEq] at ex ey; rw [ex.2, ey.2]
      · simp only [Prod.mk.injEq] at ex
        exact absurd ⟨(k, y), hy', ex.1 ▸ rfl⟩ hn.1
      · simp only [Prod.mk.injEq] at ey
        exact absurd ⟨(k, x), hx', ey.1 ▸ rfl⟩ hn.1
      · exact key_unique hn.2 hx' hy'

theorem mem_viewI {σ : Subst2} {a : FRow} {p : Label × Sig2} :
    p ∈ viewI σ a ↔ ∃ x, (p.1, x) ∈ flatI σ a ∧ x.flatSort = p.2 := by
  simp only [viewI, List.mem_map]
  constructor
  · rintro ⟨⟨l, x⟩, h, rfl⟩; exact ⟨x, h, rfl⟩
  · rintro ⟨x, h, e⟩; exact ⟨(p.1, x), h, by rw [e]⟩

/-- The component of label `l` on the other side of equal flat views. -/
theorem ViewEq.comp {σ : Subst2} {a b : FRow} (h : ViewEq σ a b) {l : Label} {x : Sig2}
    (hx : (l, x) ∈ flatI σ a) : ∃ y, (l, y) ∈ flatI σ b ∧ y.flatSort = x.flatSort := by
  have := (h.2 (l, x.flatSort)).mp (mem_viewI.mpr ⟨x, hx, rfl⟩)
  exact mem_viewI.mp this

/-! ## Resolving keeps the flat view -/

theorem NdI.disjoint {σ : Subst2} {a : FRow} (h : NdI σ a) {l : Label}
    (h₁ : l ∈ a.1.map Prod.fst) (h₂ : l ∈ (match a.2 with | some j => (σ.row j).fields | none => []).map Prod.fst) :
    False := by
  have := h.1
  simp only [flatI, List.map_append, List.map_map] at this
  have hd := (List.nodup_append.mp this).2.2
  have h₁' : l ∈ a.1.map (Prod.fst ∘ fun p => (p.1, p.2.subst σ)) := by simpa using h₁
  exact hd l h₁' l h₂ rfl

theorem resolveR_agree {σ : Subst2} {φ : RBind} (hφ : Resp σ φ) :
    ∀ (k : Nat) (fs : List (Label × Sig2)) (t : Option Nat), NdI σ (fs, t) →
      ViewEq σ (fs, t) (resolveR φ k fs t) ∧ NdI σ (resolveR φ k fs t)
  | 0, fs, t, h => ⟨ViewEq.refl _ _, h⟩
  | _ + 1, fs, none, h => ⟨ViewEq.refl _ _, h⟩
  | k + 1, fs, some v, h => by
      simp only [resolveR]
      split
      · rename_i fs' t' hl
        obtain ⟨ha, hn, -⟩ := hφ _ (mem_of_lookup_eq_some hl)
        -- (fs ; v) agrees with (fs ++ fs' ; t')
        have e₁ : ViewEq σ (fs, some v) (fs ++ fs', t') := by
          have := ViewEq.prefix fs ha
          simpa using this
        have n₁ : NdI σ (fs ++ fs', t') := by
          refine ⟨?_, fun p hp => ?_⟩
          · rw [flatI_prefix σ fs (fs', t'), List.map_append, List.nodup_append]
            have h0 := h.1
            simp only [flatI, List.map_append] at h0
            refine ⟨(List.nodup_append.mp h0).1, hn.1, fun l hl l' hl' e => ?_⟩
            subst e
            have := (ha.labels l).mpr hl'
            rw [flatI_var] at this
            exact NdI.disjoint h (by simpa using hl) (by simpa using this)
          · rw [flatI_prefix σ fs (fs', t'), List.mem_append] at hp
            rcases hp with hp | hp
            · exact h.2 p (by simp only [flatI, List.mem_append]; exact .inl hp)
            · exact hn.2 p hp
        obtain ⟨e₂, n₂⟩ := resolveR_agree hφ k (fs ++ fs') t' n₁
        exact ⟨e₁.trans e₂, n₂⟩
      · exact ⟨ViewEq.refl _ _, h⟩

theorem resolve_agree {σ : Subst2} {φ : RBind} (hφ : Resp σ φ) {a : FRow} (h : NdI σ a) :
    ViewEq σ a (φ.resolve a.1 a.2) ∧ NdI σ (φ.resolve a.1 a.2) :=
  resolveR_agree hφ _ a.1 a.2 h

/-! ## One unification step -/

/-- The fields a tail contributes under σ. -/
def tailF (σ : Subst2) : Option Nat → List (Label × Sig2)
  | some j => (σ.row j).fields
  | none => []

theorem flatI_eq (σ : Subst2) (f : List (Label × Sig2)) (t : Option Nat) :
    flatI σ (f, t) = f.map (fun p => (p.1, p.2.subst σ)) ++ tailF σ t := by
  cases t <;> rfl

theorem mem_substF {σ : Subst2} {f : List (Label × Sig2)} {l : Label} {y : Sig2} :
    (l, y) ∈ f.map (fun p => (p.1, p.2.subst σ)) ↔ ∃ x, (l, x) ∈ f ∧ x.subst σ = y := by
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨l', x⟩, h, rfl, rfl⟩; exact ⟨x, h, rfl⟩
  · rintro ⟨x, h, rfl⟩; exact ⟨(l, x), h, rfl, rfl⟩

theorem labels_substF {σ : Subst2} {f : List (Label × Sig2)} :
    (f.map (fun p => (p.1, p.2.subst σ))).map Prod.fst = f.map Prod.fst := by
  simp

/-- A label of the explicit part is not in the tail part. -/
theorem NdI.not_tail {σ : Subst2} {f : List (Label × Sig2)} {t : Option Nat} (h : NdI σ (f, t))
    {l : Label} (h₁ : l ∈ f.map Prod.fst) (h₂ : l ∈ (tailF σ t).map Prod.fst) : False := by
  have := h.1
  rw [flatI_eq, List.map_append, labels_substF, List.nodup_append] at this
  exact this.2.2 l h₁ l h₂ rfl

theorem mem_flatI_labels {σ : Subst2} {f : List (Label × Sig2)} {t : Option Nat} {l : Label} :
    l ∈ (flatI σ (f, t)).map Prod.fst ↔ l ∈ f.map Prod.fst ∨ l ∈ (tailF σ t).map Prod.fst := by
  rw [flatI_eq, List.map_append, labels_substF, List.mem_append]

/-- On equal flat views, a field at a label the other side does not list explicitly sits in the
other side's tail. -/
theorem ViewEq.to_tail {σ : Subst2} {f g : List (Label × Sig2)} {t t' : Option Nat}
    (h : ViewEq σ (f, t) (g, t')) {l : Label} {x : Sig2} (hx : (l, x) ∈ flatI σ (f, t))
    (hl : l ∉ g.map Prod.fst) : ∃ y, (l, y) ∈ tailF σ t' ∧ y.flatSort = x.flatSort := by
  obtain ⟨y, hy, e⟩ := h.comp hx
  rw [flatI_eq, List.mem_append] at hy
  rcases hy with hy | hy
  · obtain ⟨z, hz, _⟩ := mem_substF.mp hy
    exact absurd (List.mem_map.mpr ⟨(l, z), hz, rfl⟩) hl
  · exact ⟨y, hy, e⟩

/-- The occurs check never fires on a sharing σ: a row cannot contain itself. -/
theorem ViewEq.no_occurs {σ : Subst2} {f g : List (Label × Sig2)} {v : Nat} {t : Option Nat}
    (h : ViewEq σ (g, t) (f, some v)) {p : Label × Sig2} (hp : p ∈ g)
    (hl : p.1 ∉ f.map Prod.fst) (hv : v ∈ p.2.rowFv) : False := by
  have hx : (p.1, p.2.subst σ) ∈ flatI σ (g, t) := by
    rw [flatI_eq]; exact List.mem_append_left _ (mem_substF.mpr ⟨p.2, hp, rfl⟩)
  obtain ⟨y, hy, e⟩ := h.to_tail hx hl
  have h₁ := le_fieldsSz hy
  simp only [tailF] at h₁
  rw [← Tail2.sz_eq] at h₁
  have h₂ := Sig2.sz_subst_ge σ p.2 v hv
  have h₃ := congrArg Sig2.sz e
  rw [Sig2.sz_flatSort, Sig2.sz_flatSort] at h₃
  omega

/-- A side whose tail adds no field (closed, or rigid) lists every label of the other side. -/
theorem ViewEq.no_extra {σ : Subst2} {f g : List (Label × Sig2)} {t t' : Option Nat}
    (h : ViewEq σ (g, t) (f, t')) (ht' : tailF σ t' = []) {p : Label × Sig2} (hp : p ∈ g)
    (hl : p.1 ∉ f.map Prod.fst) : False := by
  have hx : (p.1, p.2.subst σ) ∈ flatI σ (g, t) := by
    rw [flatI_eq]; exact List.mem_append_left _ (mem_substF.mpr ⟨p.2, hp, rfl⟩)
  obtain ⟨y, hy, _⟩ := h.to_tail hx hl
  rw [ht'] at hy; simp at hy

/-- Binding a flexible tail `v` to the other side's extra fields and tail. -/
theorem ViewEq.bind {σ : Subst2} {f g : List (Label × Sig2)} {v : Nat} {t : Option Nat}
    (h : ViewEq σ (f, some v) (g, t)) (n₁ : NdI σ (f, some v)) (n₂ : NdI σ (g, t))
    (hsub : ∀ p ∈ f, p.1 ∈ g.map Prod.fst) :
    ViewEq σ ([], some v) (g.filter (fun p => p.1 ∉ f.map Prod.fst), t) ∧
      NdI σ (g.filter (fun p => p.1 ∉ f.map Prod.fst), t) := by
  have hsl : (flatI σ (g.filter (fun p => p.1 ∉ f.map Prod.fst), t)).Sublist (flatI σ (g, t)) := by
    rw [flatI_eq, flatI_eq]
    exact ((List.filter_sublist).map _).append (List.Sublist.refl _)
  refine ⟨⟨by simpa [tailI] using h.1, fun p => ?_⟩, ?_, fun q hq => n₂.2 q (hsl.subset hq)⟩
  · rw [mem_viewI, mem_viewI, flatI_var]
    constructor
    · rintro ⟨x, hx, ex⟩
      have hx' : (p.1, x) ∈ flatI σ (f, some v) := by
        rw [flatI_eq]; exact List.mem_append_right _ hx
      obtain ⟨y, hy, e⟩ := h.comp hx'
      refine ⟨y, ?_, e.trans ex⟩
      rw [flatI_eq, List.mem_append] at hy ⊢
      rcases hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := mem_substF.mp hy
        refine .inl (mem_substF.mpr ⟨z, List.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩)
        simp only [decide_eq_true_eq]
        intro hl
        exact n₁.not_tail hl (List.mem_map.mpr ⟨(p.1, x), hx, rfl⟩)
      · exact .inr hy
    · rintro ⟨x, hx, ex⟩
      have hx' : (p.1, x) ∈ flatI σ (g, t) := hsl.subset hx
      obtain ⟨y, hy, e⟩ := h.symm.comp hx'
      refine ⟨y, ?_, e.trans ex⟩
      rw [flatI_eq, List.mem_append] at hy
      rcases hy with hy | hy
      · exfalso
        obtain ⟨z, hz, rfl⟩ := mem_substF.mp hy
        rw [flatI_eq, List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨z', hz', _⟩ := mem_substF.mp hx
          have := (List.mem_filter.mp hz').2
          simp only [decide_eq_true_eq] at this
          exact this (List.mem_map.mpr ⟨(p.1, z), hz, rfl⟩)
        · exact n₂.not_tail (hsub _ hz) (List.mem_map.mpr ⟨(p.1, x), hx, rfl⟩)
      · simpa [tailF] using hy
  · exact (hsl.map Prod.fst).nodup n₂.1

/-- Flat-sorted fields. -/
def viewL (fs : List (Label × Sig2)) : List (Label × Sig2) := fs.map fun p => (p.1, p.2.flatSort)

theorem mem_viewL {fs : List (Label × Sig2)} {p : Label × Sig2} :
    p ∈ viewL fs ↔ ∃ x, (p.1, x) ∈ fs ∧ x.flatSort = p.2 := by
  simp only [viewL, List.mem_map]
  constructor
  · rintro ⟨⟨l, x⟩, h, rfl⟩; exact ⟨x, h, rfl⟩
  · rintro ⟨x, h, e⟩; exact ⟨(p.1, x), h, by rw [e]⟩

theorem NdI.explicit {σ : Subst2} {f : List (Label × Sig2)} {t : Option Nat} (h : NdI σ (f, t)) :
    (f.map Prod.fst).Nodup := by
  have := h.1
  rw [flatI_eq, List.map_append, labels_substF] at this
  exact (List.nodup_append.mp this).1

theorem NdI.tail {σ : Subst2} {f : List (Label × Sig2)} {t : Option Nat} (h : NdI σ (f, t)) :
    ((tailF σ t).map Prod.fst).Nodup := by
  have := h.1
  rw [flatI_eq, List.map_append] at this
  exact (List.nodup_append.mp this).2.1

theorem mem_flatI_explicit {σ : Subst2} {f : List (Label × Sig2)} {t : Option Nat} {p : Label × Sig2}
    (h : p ∈ f) : (p.1, p.2.subst σ) ∈ flatI σ (f, t) := by
  rw [flatI_eq]; exact List.mem_append_left _ (mem_substF.mpr ⟨p.2, h, rfl⟩)

theorem mem_flatI_tail {σ : Subst2} {f : List (Label × Sig2)} {t : Option Nat} {p : Label × Sig2}
    (h : p ∈ tailF σ t) : p ∈ flatI σ (f, t) := by
  rw [flatI_eq]; exact List.mem_append_right _ h

theorem NdI.var {σ : Subst2} {f : List (Label × Sig2)} {v : Nat} (h : NdI σ (f, some v)) :
    NdI σ ([], some v) := by
  refine ⟨?_, fun p hp => h.2 p (mem_flatI_tail (by rw [flatI_var] at hp; exact hp))⟩
  rw [flatI_var]; exact h.tail

/-- Two flexible tails with extra fields on both sides: σ(v) and σ(w) split into the other side's
extra fields and a common remainder `R`, the image of the fresh row. -/
theorem ViewEq.split {σ : Subst2} {f g : List (Label × Sig2)} {v w : Nat}
    (h : ViewEq σ (f, some v) (g, some w)) (n₁ : NdI σ (f, some v)) (n₂ : NdI σ (g, some w)) :
    let R := (σ.row v).fields.filter (fun p => p.1 ∉ g.map Prod.fst)
    let d₁ := f.filter (fun p => p.1 ∉ g.map Prod.fst)
    let d₂ := g.filter (fun p => p.1 ∉ f.map Prod.fst)
    (∀ p, p ∈ viewL (σ.row v).fields ↔ p ∈ viewL (d₂.map (fun p => (p.1, p.2.subst σ)) ++ R)) ∧
    (∀ p, p ∈ viewL (σ.row w).fields ↔ p ∈ viewL (d₁.map (fun p => (p.1, p.2.subst σ)) ++ R)) ∧
    ((d₂.map (fun p => (p.1, p.2.subst σ)) ++ R).map Prod.fst).Nodup ∧
    ((d₁.map (fun p => (p.1, p.2.subst σ)) ++ R).map Prod.fst).Nodup ∧
    (∀ q ∈ d₂.map (fun p => (p.1, p.2.subst σ)) ++ R, LNd q.2) ∧
    (∀ q ∈ d₁.map (fun p => (p.1, p.2.subst σ)) ++ R, LNd q.2) := by
  intro R d₁ d₂
  have tv : tailF σ (some v) = (σ.row v).fields := rfl
  have tw : tailF σ (some w) = (σ.row w).fields := rfl
  have hR : ∀ {q}, q ∈ R ↔ q ∈ (σ.row v).fields ∧ q.1 ∉ g.map Prod.fst := by
    intro q; simp [R, List.mem_filter]
  have hd₁ : ∀ {q}, q ∈ d₁ ↔ q ∈ f ∧ q.1 ∉ g.map Prod.fst := by
    intro q; simp [d₁, List.mem_filter]
  have hd₂ : ∀ {q}, q ∈ d₂ ↔ q ∈ g ∧ q.1 ∉ f.map Prod.fst := by
    intro q; simp [d₂, List.mem_filter]
  have lab : ∀ {L : List (Label × Sig2)} {q : Label × Sig2}, q ∈ L → q.1 ∈ L.map Prod.fst :=
    fun hq => List.mem_map.mpr ⟨_, hq, rfl⟩
  refine ⟨fun p => ?_, fun p => ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [mem_viewL, mem_viewL]
    constructor
    · rintro ⟨x, hx, ex⟩
      by_cases hl : p.1 ∈ g.map Prod.fst
      · obtain ⟨y, hy, e⟩ := h.comp (mem_flatI_tail (f := f) (by rw [tv]; exact hx))
        rw [flatI_eq, List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := mem_substF.mp hy
          refine ⟨z.subst σ, List.mem_append_left _ (mem_substF.mpr ⟨z, hd₂.mpr ⟨hz, ?_⟩, rfl⟩),
            e.trans ex⟩
          intro hf; exact n₁.not_tail hf (by rw [tv]; exact List.mem_map.mpr ⟨_, hx, rfl⟩)
        · exact absurd (lab hy) (fun h' => n₂.not_tail hl h')
      · exact ⟨x, List.mem_append_right _ (hR.mpr ⟨hx, hl⟩), ex⟩
    · rintro ⟨x, hx, ex⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := mem_substF.mp hx
        obtain ⟨hzg, hzf⟩ := hd₂.mp hz
        obtain ⟨y, hy, e⟩ := h.symm.to_tail (mem_flatI_explicit (t := some w) hzg) hzf
        exact ⟨y, hy, e.trans ex⟩
      · exact ⟨x, (hR.mp hx).1, ex⟩
  · rw [mem_viewL, mem_viewL]
    constructor
    · rintro ⟨x, hx, ex⟩
      have hxg : (p.1, x) ∈ flatI σ (g, some w) := mem_flatI_tail (by rw [tw]; exact hx)
      have hng : p.1 ∉ g.map Prod.fst := fun hg => n₂.not_tail hg (by rw [tw]; exact List.mem_map.mpr ⟨_, hx, rfl⟩)
      by_cases hl : p.1 ∈ f.map Prod.fst
      · obtain ⟨y, hy, e⟩ := h.symm.comp hxg
        rw [flatI_eq, List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨z, hz, rfl⟩ := mem_substF.mp hy
          exact ⟨z.subst σ, List.mem_append_left _ (mem_substF.mpr ⟨z, hd₁.mpr ⟨hz, hng⟩, rfl⟩),
            e.trans ex⟩
        · exact absurd (lab hy) (fun h' => n₁.not_tail hl h')
      · obtain ⟨y, hy, e⟩ := h.symm.to_tail hxg hl
        exact ⟨y, List.mem_append_right _ (hR.mpr ⟨hy, hng⟩), e.trans ex⟩
    · rintro ⟨x, hx, ex⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨z, hz, rfl⟩ := mem_substF.mp hx
        obtain ⟨hzf, hzg⟩ := hd₁.mp hz
        obtain ⟨y, hy, e⟩ := h.to_tail (mem_flatI_explicit (t := some v) hzf) hzg
        exact ⟨y, hy, e.trans ex⟩
      · obtain ⟨hxv, hxg⟩ := hR.mp hx
        obtain ⟨y, hy, e⟩ := h.to_tail (mem_flatI_tail (f := f) (by rw [tv]; exact hxv)) hxg
        exact ⟨y, hy, e.trans ex⟩
  · rw [List.map_append, labels_substF, List.nodup_append]
    refine ⟨(List.filter_sublist.map Prod.fst).nodup n₂.explicit,
      (List.filter_sublist.map Prod.fst).nodup n₁.tail, fun l hl l' hl' e => ?_⟩
    subst e
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨q', hq', e⟩ := List.mem_map.mp hl
    exact (hR.mp hq).2 (e ▸ lab (hd₂.mp hq').1)
  · rw [List.map_append, labels_substF, List.nodup_append]
    refine ⟨(List.filter_sublist.map Prod.fst).nodup n₁.explicit,
      (List.filter_sublist.map Prod.fst).nodup n₁.tail, fun l hl l' hl' e => ?_⟩
    subst e
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨q', hq', e⟩ := List.mem_map.mp hl
    exact n₁.not_tail (e ▸ lab (hd₁.mp hq').1) (by rw [tv]; exact lab (hR.mp hq).1)
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨z, hz, e⟩ := mem_substF.mp (show (q.1, q.2) ∈ _ from hq)
      rw [← e]; exact n₂.2 _ (mem_flatI_explicit (hd₂.mp hz).1)
    · exact n₁.2 q (mem_flatI_tail (by rw [tv]; exact (hR.mp hq).1))
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨z, hz, e⟩ := mem_substF.mp (show (q.1, q.2) ∈ _ from hq)
      rw [← e]; exact n₁.2 _ (mem_flatI_explicit (hd₁.mp hz).1)
    · exact n₁.2 q (mem_flatI_tail (by rw [tv]; exact (hR.mp hq).1))

/-! ## Fresh rows -/

/-- σ with row `c` set to `X`. -/
def Subst2.setRow (σ : Subst2) (c : Nat) (X : Tail2) : Subst2 :=
  ⟨σ.ty, fun j => if j = c then X else σ.row j⟩

/-- Row variables of the fields are below `c`. -/
def FreshF (c : Nat) (fs : List (Label × Sig2)) : Prop := ∀ p ∈ fs, ∀ j ∈ p.2.rowFv, j < c

def FreshR (c : Nat) (a : FRow) : Prop := FreshF c a.1 ∧ ∀ j ∈ a.2, j < c

def FreshB (c : Nat) (φ : RBind) : Prop := ∀ x ∈ φ, x.1 < c ∧ FreshR c x.2

/-- σ' is σ below `c`. -/
def Below (c : Nat) (σ σ' : Subst2) : Prop := σ'.ty = σ.ty ∧ ∀ j < c, σ'.row j = σ.row j

theorem Below.refl (c : Nat) (σ : Subst2) : Below c σ σ := ⟨rfl, fun _ _ => rfl⟩

theorem Below.trans {c c' : Nat} {σ σ' σ'' : Subst2} (h : Below c σ σ') (h' : Below c' σ' σ'')
    (hc : c ≤ c') : Below c σ σ'' :=
  ⟨h'.1.trans h.1, fun j hj => (h'.2 j (by omega)).trans (h.2 j hj)⟩

/-- `X`'s flat view is part of `Y`'s, without repeated labels, with the same tail. -/
def SubRowT (X Y : Tail2) : Prop :=
  (∀ l ∈ X.labels, l ∈ Y.labels) ∧ X.labels.Nodup ∧ X.tailVar = Y.tailVar ∧
    ∀ p ∈ X.fields, p ∈ Y.fields

theorem SubRowT.trans {X Y Z : Tail2} (h : SubRowT X Y) (h' : SubRowT Y Z) : SubRowT X Z :=
  ⟨fun l hl => h'.1 l (h.1 l hl), h.2.1, h.2.2.1.trans h'.2.2.1,
    fun p hp => h'.2.2.2 p (h.2.2.2 p hp)⟩

/-- The fresh rows `[c, c')` are, under σ, parts of flexible rows below `c`. -/
def FreshSub (flex : Nat → Bool) (c c' : Nat) (σ : Subst2) : Prop :=
  ∀ j, c ≤ j → j < c' → ∃ v < c, flex v = true ∧ SubRowT (σ.row j) (σ.row v)

theorem FreshSub.refl {flex : Nat → Bool} {c : Nat} {σ : Subst2} : FreshSub flex c c σ :=
  fun _ h h' => absurd h' (by omega)

theorem FreshSub.trans {flex : Nat → Bool} {c c' c'' : Nat} {σ' σ'' : Subst2}
    (h : FreshSub flex c c' σ') (hb : Below c' σ' σ'') (h' : FreshSub flex c' c'' σ'')
    (hc : c ≤ c') : FreshSub flex c c'' σ'' := by
  intro j hj hj'
  by_cases hjc : j < c'
  · obtain ⟨v, hv, fv, sv⟩ := h j hj hjc
    exact ⟨v, hv, fv, by rw [hb.2 j hjc, hb.2 v (by omega)]; exact sv⟩
  · obtain ⟨v, hv, fv, sv⟩ := h' j (by omega) hj'
    by_cases hvc : v < c
    · exact ⟨v, hvc, fv, sv⟩
    · obtain ⟨u, hu, fu, su⟩ := h v (by omega) hv
      exact ⟨u, hu, fu, sv.trans (by rw [hb.2 v hv, hb.2 u (by omega)]; exact su)⟩

theorem SubRowT.filter (Y : Tail2) (P : Label × Sig2 → Bool) (hnd : Y.labels.Nodup) :
    SubRowT (.nest (Row2.ofFlat (Y.fields.filter P) Y.tailVar)) Y := by
  simp only [SubRowT, Tail2.labels, Tail2.fields, Row2.ofFlat_fields, Tail2.tailVar,
    Row2.ofFlat_tailVar]
  refine ⟨fun l hl => ?_, ((List.filter_sublist).map Prod.fst).nodup hnd, trivial,
    fun p hp => (List.mem_filter.mp hp).1⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, rfl⟩

theorem FreshF.mono {c c' : Nat} {fs : List (Label × Sig2)} (h : FreshF c fs) (hc : c ≤ c') :
    FreshF c' fs := fun p hp j hj => Nat.lt_of_lt_of_le (h p hp j hj) hc

theorem FreshR.mono {c c' : Nat} {a : FRow} (h : FreshR c a) (hc : c ≤ c') : FreshR c' a :=
  ⟨h.1.mono hc, fun j hj => Nat.lt_of_lt_of_le (h.2 j hj) hc⟩

theorem FreshB.mono {c c' : Nat} {φ : RBind} (h : FreshB c φ) (hc : c ≤ c') : FreshB c' φ :=
  fun x hx => ⟨Nat.lt_of_lt_of_le (h x hx).1 hc, (h x hx).2.mono hc⟩

theorem Sig2.subst_below {c : Nat} {σ σ' : Subst2} (h : Below c σ σ') (s : Sig2)
    (hs : ∀ j ∈ s.rowFv, j < c) : s.subst σ' = s.subst σ :=
  Sig2.subst_ext_fv s (fun i _ => by rw [h.1]) (fun j hj => h.2 j (hs j hj))

theorem flatI_below {c : Nat} {σ σ' : Subst2} (h : Below c σ σ') {a : FRow} (ha : FreshR c a) :
    flatI σ' a = flatI σ a ∧ tailI σ' a = tailI σ a := by
  obtain ⟨fs, t⟩ := a
  refine ⟨?_, ?_⟩
  · rw [flatI_eq, flatI_eq]
    congr 1
    · exact List.map_congr_left (fun p hp => by rw [Sig2.subst_below h p.2 (ha.1 p hp)])
    · cases t with
      | none => rfl
      | some j => simp only [tailF]; rw [h.2 j (ha.2 j rfl)]
  · cases t with
    | none => rfl
    | some j => simp only [tailI, Option.bind_some]; rw [h.2 j (ha.2 j rfl)]

theorem viewI_below {c : Nat} {σ σ' : Subst2} (h : Below c σ σ') {a : FRow} (ha : FreshR c a) :
    viewI σ' a = viewI σ a := by
  simp only [viewI, (flatI_below h ha).1]

theorem ViewEq.below {c : Nat} {σ σ' : Subst2} (h : Below c σ σ') {a b : FRow} (ha : FreshR c a)
    (hb : FreshR c b) (e : ViewEq σ a b) : ViewEq σ' a b :=
  ⟨by rw [(flatI_below h ha).2, (flatI_below h hb).2]; exact e.1,
    fun p => by rw [viewI_below h ha, viewI_below h hb]; exact e.2 p⟩

theorem NdI.below {c : Nat} {σ σ' : Subst2} (h : Below c σ σ') {a : FRow} (ha : FreshR c a)
    (n : NdI σ a) : NdI σ' a := by
  simp only [NdI, (flatI_below h ha).1]; exact n

theorem Resp.below {c : Nat} {σ σ' : Subst2} (h : Below c σ σ') {φ : RBind} (hf : FreshB c φ)
    (r : Resp σ φ) : Resp σ' φ := fun x hx =>
  ⟨(r x hx).1.below h ⟨fun _ hp => by simp at hp, fun j hj => by
      simp only [Option.mem_def, Option.some.injEq] at hj; subst hj; exact (hf x hx).1⟩ (hf x hx).2,
    (r x hx).2.1.below h (hf x hx).2, (r x hx).2.2.below h ⟨fun _ hp => by simp at hp,
      fun j hj => by simp only [Option.mem_def, Option.some.injEq] at hj; subst hj; exact (hf x hx).1⟩⟩

theorem resolveR_fresh {c : Nat} {φ : RBind} (hφ : FreshB c φ) :
    ∀ (k : Nat) (fs : List (Label × Sig2)) (t : Option Nat), FreshR c (fs, t) →
      FreshR c (resolveR φ k fs t)
  | 0, _, _, h => h
  | _ + 1, _, none, h => h
  | k + 1, fs, some v, h => by
      simp only [resolveR]
      split
      · rename_i fs' t' hl
        have hb := (hφ _ (mem_of_lookup_eq_some hl)).2
        refine resolveR_fresh hφ k _ _ ⟨fun p hp => ?_, hb.2⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact h.1 p hp
        · exact hb.1 p hp
      · exact h

/-! ## One step of unification succeeds -/

/-- What the step guarantees about a component pair: equal flat views, no repeated labels, and
fresh. -/
def PairOk (σ : Subst2) (c : Nat) (q : Sig2 × Sig2) : Prop :=
  (q.1.subst σ).flatSort = (q.2.subst σ).flatSort ∧ LNd (q.1.subst σ) ∧ LNd (q.2.subst σ) ∧
    (∀ j ∈ q.1.rowFv, j < c) ∧ (∀ j ∈ q.2.rowFv, j < c)

theorem pairs_ok {σ : Subst2} {c : Nat} {f₁ f₂ : List (Label × Sig2)} {t₁ t₂ : Option Nat}
    (ag : ViewEq σ (f₁, t₁) (f₂, t₂)) (n₂ : NdI σ (f₂, t₂)) (n₁ : NdI σ (f₁, t₁))
    (fr₁ : FreshF c f₁) (fr₂ : FreshF c f₂) :
    ∀ q ∈ f₁.filterMap (fun (x : Label × Sig2) => (f₂.lookup x.1).map (x.2, ·)), PairOk σ c q := by
  intro q hq
  obtain ⟨⟨l, s₁⟩, hm, he⟩ := List.mem_filterMap.mp hq
  cases hl : f₂.lookup l with
  | none => simp [hl] at he
  | some s₂ =>
    simp only [hl, Option.map_some, Option.some.injEq] at he
    subst he
    have hm₂ := mem_of_lookup_eq_some hl
    have h1 : (l, s₁.subst σ) ∈ flatI σ (f₁, t₁) := mem_flatI_explicit (p := (l, s₁)) hm
    have h2 : (l, s₂.subst σ) ∈ flatI σ (f₂, t₂) := mem_flatI_explicit (p := (l, s₂)) hm₂
    obtain ⟨y, hy, e⟩ := ag.comp h1
    have := key_unique n₂.1 hy h2
    rw [this] at e
    exact ⟨e.symm, n₁.2 _ h1, n₂.2 _ h2, fr₁ _ hm, fr₂ _ hm₂⟩

theorem Below.setRow (c : Nat) (σ : Subst2) (X : Tail2) : Below c σ (σ.setRow c X) :=
  ⟨rfl, fun j hj => by simp [Subst2.setRow, show j ≠ c by omega]⟩

theorem flatI_setRow {σ : Subst2} {c : Nat} {R : List (Label × Sig2)} {τ : Option Nat}
    {d : List (Label × Sig2)} (hd : FreshF c d) :
    flatI (σ.setRow c (.nest (Row2.ofFlat R τ))) (d, some c) =
        d.map (fun p => (p.1, p.2.subst σ)) ++ R ∧
      tailI (σ.setRow c (.nest (Row2.ofFlat R τ))) (d, some c) = τ := by
  refine ⟨?_, ?_⟩
  · rw [flatI_eq]
    congr 1
    · exact List.map_congr_left (fun p hp => by
        rw [Sig2.subst_below (Below.setRow c σ _) p.2 (hd p hp)])
    · simp [tailF, Subst2.setRow, Tail2.fields, Row2.ofFlat_fields]
  · simp [tailI, Subst2.setRow, Tail2.tailVar, Row2.ofFlat_tailVar]

theorem filter_nil_of {f g : List (Label × Sig2)} (h : ∀ p ∈ f, p.1 ∈ g.map Prod.fst) :
    f.filter (fun p => p.1 ∉ g.map Prod.fst) = [] :=
  List.filter_eq_nil_iff.mpr fun p hp => by simpa using h p hp

theorem mem_of_filter_nil {f g : List (Label × Sig2)}
    (h : f.filter (fun p => p.1 ∉ g.map Prod.fst) = []) : ∀ p ∈ f, p.1 ∈ g.map Prod.fst := by
  intro p hp
  have := List.filter_eq_nil_iff.mp h p hp
  simpa using this

theorem FreshF.filter {c : Nat} {f : List (Label × Sig2)} (h : FreshF c f) (P : Label × Sig2 → Bool) :
    FreshF c (f.filter P) := fun p hp => h p (List.mem_filter.mp hp).1

theorem any_occurs_false {σ : Subst2} {f g : List (Label × Sig2)} {v : Nat} {t : Option Nat}
    (h : ViewEq σ (g, t) (f, some v)) :
    ((g.filter (fun p => p.1 ∉ f.map Prod.fst)).any fun p => decide (v ∈ p.2.rowFv)) = false := by
  rw [List.any_eq_false]
  intro p hp hv
  simp only [decide_eq_true_eq] at hv
  obtain ⟨hpg, hpf⟩ := List.mem_filter.mp hp
  simp only [decide_eq_true_eq] at hpf
  exact h.no_occurs hpg hpf hv

/-- **One step of Rémy's unification succeeds on a sharing σ**, and σ (changed only on the
fresh row) respects the new bindings. Rigid rows go to distinct row variables. -/
theorem unifyRowsB_complete {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {c : Nat} {a b : FRow}
    (hrig : ∀ k, flex k = false → ∃ j, σ.row k = .var j)
    (hinj : ∀ k k', flex k = false → flex k' = false → σ.row k = σ.row k' → k = k')
    (hφ : Resp σ φ) (fφ : FreshB c φ) (fa : FreshR c a) (fb : FreshR c b)
    (na : NdI σ a) (nb : NdI σ b) (hab : ViewEq σ a b) :
    ∃ φ' ps c', unifyRowsB flex φ c a b = some (φ', ps, c') ∧ c ≤ c' ∧
      ∃ σ', Below c σ σ' ∧ Resp σ' φ' ∧ FreshB c' φ' ∧ (∀ q ∈ ps, PairOk σ c q) ∧
        FreshSub flex c c' σ' := by
  obtain ⟨A₁, N₁⟩ := resolve_agree hφ na
  obtain ⟨A₂, N₂⟩ := resolve_agree hφ nb
  have F₁ : FreshR c (φ.resolve a.1 a.2) := resolveR_fresh fφ _ a.1 a.2 fa
  have F₂ : FreshR c (φ.resolve b.1 b.2) := resolveR_fresh fφ _ b.1 b.2 fb
  have ag₀ := A₁.symm.trans (hab.trans A₂)
  simp only [unifyRowsB]
  generalize φ.resolve a.1 a.2 = R₁ at *
  generalize φ.resolve b.1 b.2 = R₂ at *
  obtain ⟨f₁, t₁⟩ := R₁
  obtain ⟨f₂, t₂⟩ := R₂
  have ag : ViewEq σ (f₁, t₁) (f₂, t₂) := ag₀
  have hp := pairs_ok ag N₂ N₁ F₁.1 F₂.1
  simp only
  have lab : ∀ {L : List (Label × Sig2)} {q : Label × Sig2}, q ∈ L → q.1 ∈ L.map Prod.fst :=
    fun hq => List.mem_map.mpr ⟨_, hq, rfl⟩
  by_cases e : t₁ = t₂
  · subst e
    have hd₁ : f₁.filter (fun p => p.1 ∉ f₂.map Prod.fst) = [] := filter_nil_of fun p hp => by
      rcases mem_flatI_labels.mp ((ag.labels p.1).mp
        (mem_flatI_labels.mpr (.inl (lab hp)))) with h | h
      · exact h
      · exact absurd h (fun h' => N₁.not_tail (lab hp) h')
    have hd₂ : f₂.filter (fun p => p.1 ∉ f₁.map Prod.fst) = [] := filter_nil_of fun p hp => by
      rcases mem_flatI_labels.mp ((ag.labels p.1).mpr
        (mem_flatI_labels.mpr (.inl (lab hp)))) with h | h
      · exact h
      · exact absurd h (fun h' => N₂.not_tail (lab hp) h')
    simp only [beq_self_eq_true, ite_true, hd₁, hd₂, List.isEmpty_nil, Bool.and_self]
    exact ⟨_, _, _, rfl, Nat.le_refl _, σ, Below.refl _ _, hφ, fφ, hp, FreshSub.refl⟩
  · have be : (t₁ == t₂) = false := by simpa using e
    simp only [be, Bool.false_eq_true, ite_false]
    cases t₁ with
    | none =>
      cases t₂ with
      | none => exact absurd rfl e
      | some w =>
        cases hw : flex w
        · obtain ⟨j, hj⟩ := hrig w hw
          have := ag.1
          simp [tailI, hj, Tail2.tailVar] at this
        · have hd₂ : f₂.filter (fun p => p.1 ∉ f₁.map Prod.fst) = [] := filter_nil_of fun p hp => 
            Classical.byContradiction fun hn => ag.symm.no_extra rfl hp hn
          have hocc := any_occurs_false (v := w) ag
          simp only [hw, hd₂, List.isEmpty_nil, ite_true, hocc, Option.getD_some, Bool.false_or,
            reduceCtorEq, beq_iff_eq, Bool.false_eq_true, ite_false]
          obtain ⟨b₁, b₂⟩ := ag.symm.bind N₂ N₁ (mem_of_filter_nil hd₂)
          refine ⟨_, _, _, rfl, Nat.le_refl _, σ, Below.refl _ _, fun x hx => ?_,
            fun x hx => ?_, hp, FreshSub.refl⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨b₁, b₂, N₂.var⟩
            · exact hφ x hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨F₂.2 w rfl, F₁.1.filter _, fun j hj => by simp at hj⟩
            · exact fφ x hx
    | some v =>
      cases hv : flex v
      · -- a rigid left tail
        obtain ⟨j, hj⟩ := hrig v hv
        cases t₂ with
        | none =>
          have := ag.1
          simp [tailI, hj, Tail2.tailVar] at this
        | some w =>
          cases hw : flex w
          · obtain ⟨j', hj'⟩ := hrig w hw
            have := ag.1
            simp only [tailI, Option.bind_some, hj, hj', Tail2.tailVar, Option.some.injEq] at this
            subst this
            exact absurd (congrArg some (hinj v w hv hw (hj.trans hj'.symm))) e
          · have hd₂ : f₂.filter (fun p => p.1 ∉ f₁.map Prod.fst) = [] := filter_nil_of fun p hp => 
              Classical.byContradiction fun hn => ag.symm.no_extra (by simp [tailF, hj, Tail2.fields]) hp hn
            have hocc := any_occurs_false (v := w) ag
            have hne : (some v == some w) = false := by simpa using e
            simp only [hw, hv, hd₂, List.isEmpty_nil, ite_true, hocc, Option.getD_some,
              Bool.false_or, hne, Bool.false_eq_true, ite_false]
            obtain ⟨b₁, b₂⟩ := ag.symm.bind N₂ N₁ (mem_of_filter_nil hd₂)
            refine ⟨_, _, _, rfl, Nat.le_refl _, σ, Below.refl _ _, fun x hx => ?_,
              fun x hx => ?_, hp, FreshSub.refl⟩
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨b₁, b₂, N₂.var⟩
              · exact hφ x hx
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨F₂.2 w rfl, F₁.1.filter _, F₁.2⟩
              · exact fφ x hx
      · -- a flexible left tail
        by_cases hd₁ : f₁.filter (fun p => p.1 ∉ f₂.map Prod.fst) = []
        · have hocc := any_occurs_false (v := v) ag.symm
          have hne : (t₂ == some v) = false := by rw [beq_eq_false_iff_ne]; exact fun h => e h.symm
          simp only [hv, hd₁, List.isEmpty_nil, ite_true, hocc, Option.getD_some,
            Bool.false_or, hne, Bool.false_eq_true, ite_false]
          obtain ⟨b₁, b₂⟩ := ag.bind N₁ N₂ (mem_of_filter_nil hd₁)
          refine ⟨_, _, _, rfl, Nat.le_refl _, σ, Below.refl _ _, fun x hx => ?_,
            fun x hx => ?_, hp, FreshSub.refl⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨b₁, b₂, N₁.var⟩
            · exact hφ x hx
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨F₁.2 v rfl, F₂.1.filter _, F₂.2⟩
            · exact fφ x hx
        · have hne₁ : (f₁.filter (fun p => p.1 ∉ f₂.map Prod.fst)).isEmpty = false := by
            simpa [List.isEmpty_iff] using hd₁
          obtain ⟨p, hp₁⟩ := List.exists_mem_of_ne_nil _ hd₁
          obtain ⟨hpf, hpg⟩ := List.mem_filter.mp hp₁
          simp only [decide_eq_true_eq] at hpg
          cases t₂ with
          | none => exact absurd (ag.no_extra rfl hpf hpg) id
          | some w =>
            cases hw : flex w
            · obtain ⟨j, hj⟩ := hrig w hw
              exact absurd (ag.no_extra (by simp [tailF, hj, Tail2.fields]) hpf hpg) id
            · -- both flexible, extra fields on both sides: a fresh row
              have vc : v < c := F₁.2 v rfl
              have wc : w < c := F₂.2 w rfl
              have hocc₁ := any_occurs_false (v := v) ag.symm
              have hocc₂ := any_occurs_false (v := w) ag
              have nc₁ : (some c == some v) = false := by simp; omega
              have nc₂ : (some c == some w) = false := by simp; omega
              simp only [hv, hw, hne₁, Bool.false_eq_true, ite_false, ite_true, hocc₁, hocc₂,
                Option.getD_some, Bool.false_or, nc₁, nc₂]
              obtain ⟨s₁, s₂, d₂n, d₁n, l₂, l₁⟩ := ViewEq.split ag N₁ N₂
              have fd₁ := F₁.1.filter (fun p => decide (p.1 ∉ f₂.map Prod.fst))
              have fd₂ := F₂.1.filter (fun p => decide (p.1 ∉ f₁.map Prod.fst))
              refine ⟨_, _, _, rfl, Nat.le_succ _,
                σ.setRow c (.nest (Row2.ofFlat ((σ.row v).fields.filter
                  (fun p => p.1 ∉ f₂.map Prod.fst)) (σ.row v).tailVar)),
                Below.setRow _ _ _, fun x hx => ?_, fun x hx => ?_, hp, ?_⟩
              · have bw : (σ.setRow c (.nest (Row2.ofFlat ((σ.row v).fields.filter
                    (fun p => p.1 ∉ f₂.map Prod.fst)) (σ.row v).tailVar))).row w = σ.row w := by
                  simp [Subst2.setRow, show w ≠ c by omega]
                have bv : (σ.setRow c (.nest (Row2.ofFlat ((σ.row v).fields.filter
                    (fun p => p.1 ∉ f₂.map Prod.fst)) (σ.row v).tailVar))).row v = σ.row v := by
                  simp [Subst2.setRow, show v ≠ c by omega]
                rcases List.mem_cons.mp hx with rfl | hx
                · obtain ⟨e₁, e₂⟩ := flatI_setRow (σ := σ) (τ := (σ.row v).tailVar) fd₁
                  refine ⟨⟨?_, fun p => ?_⟩, ⟨?_, ?_⟩, ?_⟩
                  · rw [tailI_var, e₂, bw]; exact ag.1.symm
                  · simp only [viewI, flatI_var, bw, e₁]; exact s₂ p
                  · rw [e₁]; exact d₁n
                  · rw [e₁]; exact l₁
                  · simp only [NdI, flatI_var, bw]; simpa only [NdI, flatI_var] using N₂.var
                rcases List.mem_cons.mp hx with rfl | hx
                · obtain ⟨e₁, e₂⟩ := flatI_setRow (σ := σ) (τ := (σ.row v).tailVar) fd₂
                  refine ⟨⟨?_, fun p => ?_⟩, ⟨?_, ?_⟩, ?_⟩
                  · rw [tailI_var, e₂, bv]
                  · simp only [viewI, flatI_var, bv, e₁]; exact s₁ p
                  · rw [e₁]; exact d₂n
                  · rw [e₁]; exact l₂
                  · simp only [NdI, flatI_var, bv]; simpa only [NdI, flatI_var] using N₁.var
                · exact Resp.below (Below.setRow _ _ _) fφ hφ x hx
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨by omega, fd₁.mono (Nat.le_succ _), fun j hj => by
                    simp only [Option.mem_def, Option.some.injEq] at hj; omega⟩
                rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨by omega, fd₂.mono (Nat.le_succ _), fun j hj => by
                    simp only [Option.mem_def, Option.some.injEq] at hj; omega⟩
                · exact ⟨Nat.lt_of_lt_of_le (fφ x hx).1 (Nat.le_succ _), (fφ x hx).2.mono (Nat.le_succ _)⟩
              · intro j hj hj'
                obtain rfl : j = c := by omega
                refine ⟨v, vc, hv, ?_⟩
                simp only [Subst2.setRow, ite_true, show v ≠ j by omega, ite_false]
                exact SubRowT.filter _ _ (by have := N₁.tail; simpa [tailF, Tail2.labels] using this)

/-! ## From component pairs to row equations -/

mutual
  theorem Row2.fsFields_eq : ∀ r : Row2, r.fsFields = viewL r.fields
    | .nil => rfl
    | .cons l s r => by simp [Row2.fsFields, Row2.fields, viewL, Row2.fsFields_eq r]
    | .tail t => by simp only [Row2.fsFields, Row2.fields]; exact Tail2.fsFields_eq t
  theorem Tail2.fsFields_eq : ∀ t : Tail2, t.fsFields = viewL t.fields
    | .var _ => rfl
    | .nest r => by simp only [Tail2.fsFields, Tail2.fields]; exact Row2.fsFields_eq r
end

theorem Row2.subst_flatI (σ : Subst2) (r : Row2) :
    (r.subst σ).fields = flatI σ (r.fields, r.tailVar) ∧
      (r.subst σ).tailVar = tailI σ (r.fields, r.tailVar) := by
  refine ⟨?_, Row2.subst_tailVar σ r⟩
  rw [Row2.subst_fields, flatI_eq]
  cases r.tailVar <;> rfl

mutual
  theorem Row2.rowFv_fields : ∀ (r : Row2) (p : Label × Sig2), p ∈ r.fields →
      ∀ j ∈ p.2.rowFv, j ∈ r.rowFv
    | .nil, _, h, _, _ => by simp [Row2.fields] at h
    | .cons l s r, p, h, j, hj => by
        simp only [Row2.fields, List.mem_cons] at h
        simp only [Row2.rowFv, List.mem_append]
        rcases h with rfl | h
        · exact .inl hj
        · exact .inr (Row2.rowFv_fields r p h j hj)
    | .tail t, p, h, j, hj => by
        simp only [Row2.fields] at h
        simp only [Row2.rowFv]
        exact Tail2.rowFv_fields t p h j hj
  theorem Tail2.rowFv_fields : ∀ (t : Tail2) (p : Label × Sig2), p ∈ t.fields →
      ∀ j ∈ p.2.rowFv, j ∈ t.rowFv
    | .var _, _, h, _, _ => by simp [Tail2.fields] at h
    | .nest r, p, h, j, hj => by
        simp only [Tail2.fields] at h
        simp only [Tail2.rowFv]
        exact Row2.rowFv_fields r p h j hj
end

mutual
  theorem Row2.tailVar_rowFv : ∀ (r : Row2) (j : Nat), r.tailVar = some j → j ∈ r.rowFv
    | .nil, _, h => by simp [Row2.tailVar] at h
    | .cons _ s r, j, h => by
        simp only [Row2.tailVar] at h
        simp only [Row2.rowFv, List.mem_append]
        exact .inr (Row2.tailVar_rowFv r j h)
    | .tail t, j, h => by
        simp only [Row2.tailVar] at h
        simp only [Row2.rowFv]
        exact Tail2.tailVar_rowFv t j h
  theorem Tail2.tailVar_rowFv : ∀ (t : Tail2) (j : Nat), t.tailVar = some j → j ∈ t.rowFv
    | .var k, j, h => by
        simp only [Tail2.tailVar, Option.some.injEq] at h
        subst h; simp [Tail2.rowFv]
    | .nest r, j, h => by
        simp only [Tail2.tailVar] at h
        simp only [Tail2.rowFv]
        exact Row2.tailVar_rowFv r j h
end

theorem Row2.freshR {c : Nat} {r : Row2} (h : ∀ j ∈ r.rowFv, j < c) :
    FreshR c (r.fields, r.tailVar) :=
  ⟨fun p hp j hj => h j (Row2.rowFv_fields r p hp j hj),
    fun j hj => h j (Row2.tailVar_rowFv r j hj)⟩

theorem Row2.ndI_of_lnd {σ : Subst2} {r : Row2} (h : LNd (Sig2.str (r.subst σ))) :
    NdI σ (r.fields, r.tailVar) := by
  have e := (Row2.subst_flatI σ r).1
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← e]; exact h _ (by simp [Sig2.allRows])
  · rw [← e] at hp
    intro x hx
    exact h x (by simp only [Sig2.allRows, List.mem_cons]
                  exact .inr (Row2.allRows_fields _ p hp x hx))

theorem Row2.ofFlat_inj {fs fs' : List (Label × Sig2)} {t t' : Option Nat}
    (h : Row2.ofFlat fs t = Row2.ofFlat fs' t') : fs = fs' ∧ t = t' := by
  have a := congrArg Row2.fields h
  have b := congrArg Row2.tailVar h
  rw [Row2.ofFlat_fields, Row2.ofFlat_fields] at a
  rw [Row2.ofFlat_tailVar, Row2.ofFlat_tailVar] at b
  exact ⟨a, b⟩

/-- Records (or row components) with equal flat-sorted forms have equal flat views. -/
theorem Row2.viewEq_of_flatSort {σ : Subst2} {r₁ r₂ : Row2}
    (h : Row2.ofFlat (sortF (r₁.subst σ).fsFields) (r₁.subst σ).tailVar =
      Row2.ofFlat (sortF (r₂.subst σ).fsFields) (r₂.subst σ).tailVar) :
    ViewEq σ (r₁.fields, r₁.tailVar) (r₂.fields, r₂.tailVar) := by
  obtain ⟨a, b⟩ := Row2.ofFlat_inj h
  obtain ⟨e₁, t₁⟩ := Row2.subst_flatI σ r₁
  obtain ⟨e₂, t₂⟩ := Row2.subst_flatI σ r₂
  refine ⟨by rw [← t₁, ← t₂]; exact b, fun p => ?_⟩
  have m₁ := (sortF_perm (r₁.subst σ).fsFields).mem_iff (a := p)
  have m₂ := (sortF_perm (r₂.subst σ).fsFields).mem_iff (a := p)
  rw [a, m₂, Row2.fsFields_eq, Row2.fsFields_eq, e₁, e₂] at m₁
  exact m₁.symm

/-- A row equation the solver holds: equal flat views, no repeated labels, fresh. -/
def EqOk (σ : Subst2) (c : Nat) (e : Row2 × Row2) : Prop :=
  ViewEq σ (e.1.fields, e.1.tailVar) (e.2.fields, e.2.tailVar) ∧
    NdI σ (e.1.fields, e.1.tailVar) ∧ NdI σ (e.2.fields, e.2.tailVar) ∧
    FreshR c (e.1.fields, e.1.tailVar) ∧ FreshR c (e.2.fields, e.2.tailVar)

/-- A request `ρ ≐ (K ; t)` the solver holds. -/
def ReqOk (σ : Subst2) (c : Nat) (x : Nat × List (Label × Sig2) × Option Nat) : Prop :=
  ViewEq σ ([], some x.1) x.2 ∧ NdI σ ([], some x.1) ∧ NdI σ x.2 ∧
    FreshR c ([], some x.1) ∧ FreshR c x.2

/-- Component pairs, each with equal flat views. -/
def GenOk (σ : Subst2) (c : Nat) (P : List (Sig2 × Sig2)) : Prop := ∀ q ∈ P, PairOk σ c q

theorem EqOk.below {c c' : Nat} {σ σ' : Subst2} (h : Below c σ σ') (hc : c ≤ c') {e : Row2 × Row2}
    (o : EqOk σ c e) : EqOk σ' c' e :=
  ⟨o.1.below h o.2.2.2.1 o.2.2.2.2, o.2.1.below h o.2.2.2.1, o.2.2.1.below h o.2.2.2.2,
    o.2.2.2.1.mono hc, o.2.2.2.2.mono hc⟩

theorem ReqOk.below {c c' : Nat} {σ σ' : Subst2} (h : Below c σ σ') (hc : c ≤ c')
    {x : Nat × List (Label × Sig2) × Option Nat} (o : ReqOk σ c x) : ReqOk σ' c' x :=
  ⟨o.1.below h o.2.2.2.1 o.2.2.2.2, o.2.1.below h o.2.2.2.1, o.2.2.1.below h o.2.2.2.2,
    o.2.2.2.1.mono hc, o.2.2.2.2.mono hc⟩

theorem PairOk.below {c c' : Nat} {σ σ' : Subst2} (h : Below c σ σ') (hc : c ≤ c')
    {q : Sig2 × Sig2} (o : PairOk σ c q) : PairOk σ' c' q := by
  obtain ⟨e, l₁, l₂, f₁, f₂⟩ := o
  have a₁ := Sig2.subst_below h q.1 f₁
  have a₂ := Sig2.subst_below h q.2 f₂
  refine ⟨by rw [a₁, a₂]; exact e, by rw [a₁]; exact l₁, by rw [a₂]; exact l₂, fun j hj => Nat.lt_of_lt_of_le (f₁ j hj) hc,
    fun j hj => Nat.lt_of_lt_of_le (f₂ j hj) hc⟩

theorem GenOk.below {c c' : Nat} {σ σ' : Subst2} (h : Below c σ σ') (hc : c ≤ c')
    {E : List (Sig2 × Sig2)} (o : GenOk σ c E) : GenOk σ' c' E := fun q hq => (o q hq).below h hc

theorem GenOk.append {σ : Subst2} {c : Nat} {E E' : List (Sig2 × Sig2)} (h : GenOk σ c E)
    (h' : GenOk σ c E') : GenOk σ c (E ++ E') := fun e he =>
  (List.mem_append.mp he).elim (h e) (h' e)

theorem pairWork_ok {σ : Subst2} {c : Nat} : ∀ {ps : List (Sig2 × Sig2)},
    (∀ q ∈ ps, PairOk σ c q) →
      (∀ e ∈ (pairWork ps).1, EqOk σ c e) ∧ GenOk σ c (pairWork ps).2
  | [], _ => ⟨fun e he => by simp [pairWork] at he, fun e he => by simp [pairWork] at he⟩
  | (a, b) :: ps, h => by
      obtain ⟨ih₁, ih₂⟩ := pairWork_ok (ps := ps) (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have hab := h (a, b) List.mem_cons_self
      obtain ⟨e, l₁, l₂, f₁, f₂⟩ := hab
      simp only [pairWork]
      split
      · rename_i r₁ r₂
        refine ⟨fun x hx => ?_, ih₂⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [Sig2.subst, Sig2.flatSort, Sig2.str.injEq] at e
          exact ⟨Row2.viewEq_of_flatSort e, Row2.ndI_of_lnd l₁, Row2.ndI_of_lnd l₂,
            Row2.freshR f₁, Row2.freshR f₂⟩
        · exact ih₁ x hx
      · rename_i r₁ r₂
        refine ⟨fun x hx => ?_, ih₂⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [Sig2.subst, Sig2.flatSort, Sig2.rcomp.injEq] at e
          have lr : ∀ r : Row2, LNd (Sig2.rcomp r) → LNd (Sig2.str r) := fun r h x hx =>
            h x (by simpa [Sig2.allRows] using hx)
          exact ⟨Row2.viewEq_of_flatSort e, Row2.ndI_of_lnd (lr _ l₁), Row2.ndI_of_lnd (lr _ l₂),
            Row2.freshR f₁, Row2.freshR f₂⟩
        · exact ih₁ x hx
      · refine ⟨ih₁, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨e, l₁, l₂, f₁, f₂⟩
        · exact ih₂ x hx

/-! ## The solver succeeds -/

/-- Rigid rows go to distinct row variables. -/
structure RigidOk (flex : Nat → Bool) (σ : Subst2) : Prop where
  var : ∀ k, flex k = false → ∃ j, σ.row k = .var j
  inj : ∀ k k', flex k = false → flex k' = false → σ.row k = σ.row k' → k = k'

theorem RigidOk.below {flex : Nat → Bool} {c : Nat} {σ σ' : Subst2} (h : RigidOk flex σ)
    (hb : Below c σ σ') (hfl : ∀ k, c ≤ k → flex k = true) : RigidOk flex σ' := by
  have e : ∀ k, flex k = false → σ'.row k = σ.row k := fun k hk =>
    hb.2 k (Nat.lt_of_not_le fun hc => by rw [hfl k hc] at hk; cases hk)
  exact ⟨fun k hk => e k hk ▸ h.var k hk,
    fun k k' hk hk' he => h.inj k k' hk hk' (by rw [← e k hk, ← e k' hk']; exact he)⟩

/-- **The row solver succeeds on a sharing σ** (with fuel above the measure): it returns
bindings that σ, extended on the fresh rows, respects, and type equations that σ's component
pairs generate. -/
theorem solveRowsB_complete {Rows : List Row2} {flex : Nat → Bool} :
    ∀ (f : Nat) (σ : Subst2) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2)),
      RigidOk flex σ → (∀ k, c ≤ k → flex k = true) →
      SolveInv Rows φ Q D A → solveMeasure Rows D A < f →
      Resp σ φ → FreshB c φ → (∀ e ∈ Q, EqOk σ c e) → (∀ x ∈ A, ReqOk σ c x) → GenOk σ c E →
      ∃ φ' E' c', solveRowsB flex f φ c Q D A E = some (φ', E', c') ∧ c ≤ c' ∧
        ∃ σ', Below c σ σ' ∧ Resp σ' φ' ∧ FreshB c' φ' ∧ GenOk σ' c' E' ∧ FreshSub flex c c' σ'
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, σ, φ, c, (r₁, r₂) :: Q, D, A, E, hr, hfl, hi, hf, hφ, fφ, hQ, hA, hE => by
      simp only [solveRowsB]
      obtain ⟨ag, n₁, n₂, fr₁, fr₂⟩ := hQ (r₁, r₂) List.mem_cons_self
      obtain ⟨φ', ps, c', hu, hc, σ', hb, hφ', fφ', hps, hfs⟩ :=
        unifyRowsB_complete hr.var hr.inj hφ fφ fr₁ fr₂ n₁ n₂ ag
      rw [hu]
      simp only
      obtain ⟨hi', hm⟩ := hi.stepQ hu
      obtain ⟨pQ, pE⟩ := pairWork_ok hps
      obtain ⟨φ'', E'', c'', h, hc', σ'', hb', r'', f'', g'', hfs'⟩ :=
        solveRowsB_complete f σ' φ' c' _ _ A _ (hr.below hb hfl)
          (fun k hk => hfl k (by omega)) hi' (by omega) hφ' fφ'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact (pQ e he).below hb hc
            · exact (hQ e (List.mem_cons_of_mem _ he)).below hb hc)
          (fun x hx => (hA x hx).below hb hc)
          ((hE.below hb hc).append (pE.below hb hc))
      exact ⟨φ'', E'', c'', h, by omega, σ'', hb.trans hb' hc, r'', f'', g'', hfs.trans hb' hfs' hc⟩
  | f + 1, σ, φ, c, [], D, (v, k, t) :: A, E, hr, hfl, hi, hf, hφ, fφ, hQ, hA, hE => by
      simp only [solveRowsB]
      obtain ⟨ag, n₁, n₂, fr₁, fr₂⟩ := hA (v, k, t) List.mem_cons_self
      obtain ⟨φ', ps, c', hu, hc, σ', hb, hφ', fφ', hps, hfs⟩ :=
        unifyRowsB_complete hr.var hr.inj hφ fφ fr₁ fr₂ n₁ n₂ ag
      rw [hu]
      simp only
      obtain ⟨hi', hm⟩ := hi.stepA hu
      obtain ⟨pQ, pE⟩ := pairWork_ok hps
      obtain ⟨φ'', E'', c'', h, hc', σ'', hb', r'', f'', g'', hfs'⟩ :=
        solveRowsB_complete f σ' φ' c' _ _ A _ (hr.below hb hfl)
          (fun k hk => hfl k (by omega)) hi' (by omega) hφ' fφ'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact (pQ e he).below hb hc
            · simp at he)
          (fun x hx => (hA x (List.mem_cons_of_mem _ hx)).below hb hc)
          ((hE.below hb hc).append (pE.below hb hc))
      exact ⟨φ'', E'', c'', h, by omega, σ'', hb.trans hb' hc, r'', f'', g'', hfs.trans hb' hfs' hc⟩
  | f + 1, σ, φ, c, [], D, [], E, _, _, _, _, hφ, fφ, _, _, hE => by
      simp only [solveRowsB]
      exact ⟨φ, E, c, rfl, Nat.le_refl _, σ, Below.refl _ _, hφ, fφ, hE, FreshSub.refl⟩

/-- **The solver as called by the join succeeds on a sharing σ.** -/
theorem solveRows_complete {flex : Nat → Bool} {σ : Subst2} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (hr : RigidOk flex σ) (hfl : ∀ k, c ≤ k → flex k = true)
    (hQ : ∀ e ∈ Q, EqOk σ c e) (hA : ∀ x ∈ A, ReqOk σ c x) :
    ∃ φ E c', solveRows flex c Q A = some (φ, E, c') ∧ c ≤ c' ∧
      ∃ σ', Below c σ σ' ∧ Resp σ' φ ∧ FreshB c' φ ∧ GenOk σ' c' E ∧ FreshSub flex c c' σ' :=
  solveRowsB_complete _ σ [] c _ [] A [] hr hfl (solverRows_inv Q A)
    (by simp [solveMeasure]) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun e he => by
      rcases pushNew_mem he with he | he
      · exact hQ e he
      · simp at he)
    hA (fun _ h => by simp at h)

end RowModules
