import RowModules.Join2bGen
import RowModules.Sub2Inj

/-!
# Levels under substitution, both ways

* `Sig2.LvLe_vars`: if an instance `s[σ]` has level at most `n`, so has the image of every row
  variable of `s`.
* `Sig2.LvLe_change`: then `s[σ']` has level at most `n` too, whenever each variable whose image
  under σ is at most `n` has such an image under σ'.
* `Sig2.LvLe_flatSort`: the level only depends on the flat-sorted form, so it carries across the
  flat-view equality that defines sharing in the join.
-/

namespace RowModules

/-! ## Renaming, backwards -/

mutual
  theorem Sig2.LvLe_unrename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2},
      (∀ i, (Tail2.var (f i)).LvLe Γ n → (Tail2.var i).LvLe Δ n) →
      ∀ s : Sig2, (s.rename f).LvLe Γ n → s.LvLe Δ n
    | _, _, _, _, .val _, _ => trivial
    | _, _, _, _, .typ _, _ => trivial
    | _, _, _, h, .sig x, hs => ASig2.LvLe_unrename h x hs
    | _, _, _, h, .str r, hs => Row2.LvLe_unrename h r hs
    | _, _, _, h, .rcomp r, hs => Row2.LvLe_unrename h r hs
    | _, _, _, h, .fct ks s x, hs =>
        ⟨hs.1, Sig2.LvLe_unrename (unrename_lift h ks) s hs.2.1,
          ASig2.LvLe_unrename (unrename_lift h ks) x hs.2.2⟩
  theorem ASig2.LvLe_unrename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2},
      (∀ i, (Tail2.var (f i)).LvLe Γ n → (Tail2.var i).LvLe Δ n) →
      ∀ x : ASig2, (x.rename f).LvLe Γ n → x.LvLe Δ n
    | _, _, _, h, .ex ks s, hs => ⟨hs.1, Sig2.LvLe_unrename (unrename_lift h ks) s hs.2⟩
  theorem Row2.LvLe_unrename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2},
      (∀ i, (Tail2.var (f i)).LvLe Γ n → (Tail2.var i).LvLe Δ n) →
      ∀ r : Row2, (r.rename f).LvLe Γ n → r.LvLe Δ n
    | _, _, _, _, .nil, _ => trivial
    | _, _, _, h, .cons _ s r, hs => ⟨Sig2.LvLe_unrename h s hs.1, Row2.LvLe_unrename h r hs.2⟩
    | _, _, _, h, .tail t, hs => Tail2.LvLe_unrename h t hs
  theorem Tail2.LvLe_unrename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2},
      (∀ i, (Tail2.var (f i)).LvLe Γ n → (Tail2.var i).LvLe Δ n) →
      ∀ t : Tail2, (t.rename f).LvLe Γ n → t.LvLe Δ n
    | _, _, _, h, .var j, hs => h j hs
    | _, _, _, h, .nest r, hs => Row2.LvLe_unrename h r hs
  theorem unrename_lift {n : Nat} {f : Nat → Nat} {Δ Γ : Ctx2}
      (h : ∀ i, (Tail2.var (f i)).LvLe Γ n → (Tail2.var i).LvLe Δ n) (ks : List Kind2) (i : Nat)
      (hi : (Tail2.var (Ren.lift f ks.length i)).LvLe (ks ++ Γ) n) :
      (Tail2.var i).LvLe (ks ++ Δ) n := by
    simp only [Tail2.LvLe, Ren.lift] at h hi ⊢
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true] at hi
      rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
    · simp only [hlt, ite_false] at hi
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel] at hi
      rw [List.getElem?_append_right (by omega)]; exact h _ hi
end

theorem Tail2.LvLe_unshift {n : Nat} {Γ : Ctx2} {ks : List Kind2} {t : Tail2}
    (h : (t.shift ks.length).LvLe (ks ++ Γ) n) : t.LvLe Γ n := by
  refine Tail2.LvLe_unrename (fun i hi => ?_) t h
  simp only [Tail2.LvLe] at hi ⊢
  rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel] at hi

/-! ## Instances -/

/-- What `LvLe_change` asks at one variable. -/
theorem change_lift {n : Nat} {σ σ' : Subst2} {Γ Γ' : Ctx2} {rows : List Nat} (ks : List Kind2)
    (h : ∀ j ∈ unbind2 ks.length rows, (σ.row j).LvLe Γ n → (σ'.row j).LvLe Γ' n) :
    ∀ j ∈ rows, ((σ.lift ks.length).row j).LvLe (ks ++ Γ) n →
      ((σ'.lift ks.length).row j).LvLe (ks ++ Γ') n := by
  intro j hj hs
  simp only [Subst2.lift] at hs ⊢
  by_cases hlt : j < ks.length
  · simp only [hlt, ite_true, Tail2.LvLe] at hs ⊢
    rw [List.getElem?_append_left hlt] at hs ⊢; exact hs
  · simp only [hlt, ite_false] at hs ⊢
    exact Tail2.LvLe_rename (Ctx2.RenOk.shift Γ' ks) _
      (h _ (mem_unbind2_iff.mpr (by rwa [Nat.sub_add_cancel (by omega)])) (Tail2.LvLe_unshift hs))

mutual
  theorem Sig2.LvLe_change {n : Nat} : ∀ {σ σ' : Subst2} {Γ Γ' : Ctx2} (s : Sig2),
      (∀ j ∈ s.rowFv, (σ.row j).LvLe Γ n → (σ'.row j).LvLe Γ' n) →
      (s.subst σ).LvLe Γ n → (s.subst σ').LvLe Γ' n
    | _, _, _, _, .val _, _, _ => trivial
    | _, _, _, _, .typ _, _, _ => trivial
    | _, _, _, _, .sig x, h, hs => ASig2.LvLe_change x h hs
    | _, _, _, _, .str r, h, hs => Row2.LvLe_change r h hs
    | _, _, _, _, .rcomp r, h, hs => Row2.LvLe_change r h hs
    | _, _, _, _, .fct ks s x, h, hs =>
        have h' := change_lift ks h
        ⟨hs.1, Sig2.LvLe_change s (fun j hj => h' j (List.mem_append_left _ hj)) hs.2.1,
          ASig2.LvLe_change x (fun j hj => h' j (List.mem_append_right _ hj)) hs.2.2⟩
  theorem ASig2.LvLe_change {n : Nat} : ∀ {σ σ' : Subst2} {Γ Γ' : Ctx2} (x : ASig2),
      (∀ j ∈ x.rowFv, (σ.row j).LvLe Γ n → (σ'.row j).LvLe Γ' n) →
      (x.subst σ).LvLe Γ n → (x.subst σ').LvLe Γ' n
    | _, _, _, _, .ex ks s, h, hs => ⟨hs.1, Sig2.LvLe_change s (change_lift ks h) hs.2⟩
  theorem Row2.LvLe_change {n : Nat} : ∀ {σ σ' : Subst2} {Γ Γ' : Ctx2} (r : Row2),
      (∀ j ∈ r.rowFv, (σ.row j).LvLe Γ n → (σ'.row j).LvLe Γ' n) →
      (r.subst σ).LvLe Γ n → (r.subst σ').LvLe Γ' n
    | _, _, _, _, .nil, _, _ => trivial
    | _, _, _, _, .cons _ s r, h, hs =>
        ⟨Sig2.LvLe_change s (fun j hj => h j (List.mem_append_left _ hj)) hs.1,
          Row2.LvLe_change r (fun j hj => h j (List.mem_append_right _ hj)) hs.2⟩
    | _, _, _, _, .tail t, h, hs => Tail2.LvLe_change t h hs
  theorem Tail2.LvLe_change {n : Nat} : ∀ {σ σ' : Subst2} {Γ Γ' : Ctx2} (t : Tail2),
      (∀ j ∈ t.rowFv, (σ.row j).LvLe Γ n → (σ'.row j).LvLe Γ' n) →
      (t.subst σ).LvLe Γ n → (t.subst σ').LvLe Γ' n
    | _, _, _, _, .var j, h, hs => h j (by simp [Tail2.rowFv]) hs
    | _, _, _, _, .nest r, h, hs => Row2.LvLe_change r h hs
end

theorem vars_lift {n : Nat} {σ : Subst2} {Γ : Ctx2} {rows : List Nat} (ks : List Kind2)
    (h : ∀ j ∈ rows, ((σ.lift ks.length).row j).LvLe (ks ++ Γ) n) :
    ∀ j ∈ unbind2 ks.length rows, (σ.row j).LvLe Γ n := by
  intro j hj
  have := h _ (mem_unbind2_iff.mp hj)
  rw [lift_row_outer] at this
  exact Tail2.LvLe_unshift this

mutual
  theorem Sig2.LvLe_vars {n : Nat} : ∀ {σ : Subst2} {Γ : Ctx2} (s : Sig2),
      (s.subst σ).LvLe Γ n → ∀ j ∈ s.rowFv, (σ.row j).LvLe Γ n
    | _, _, .val _, _, _, hj => by simp [Sig2.rowFv] at hj
    | _, _, .typ _, _, _, hj => by simp [Sig2.rowFv] at hj
    | _, _, .sig x, hs, j, hj => ASig2.LvLe_vars x hs j hj
    | _, _, .str r, hs, j, hj => Row2.LvLe_vars r hs j hj
    | _, _, .rcomp r, hs, j, hj => Row2.LvLe_vars r hs j hj
    | _, _, .fct ks s x, hs, j, hj => by
        refine vars_lift ks (fun j hj => ?_) j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact Sig2.LvLe_vars s hs.2.1 j hj
        · exact ASig2.LvLe_vars x hs.2.2 j hj
  theorem ASig2.LvLe_vars {n : Nat} : ∀ {σ : Subst2} {Γ : Ctx2} (x : ASig2),
      (x.subst σ).LvLe Γ n → ∀ j ∈ x.rowFv, (σ.row j).LvLe Γ n
    | _, _, .ex ks s, hs, j, hj => vars_lift ks (Sig2.LvLe_vars s hs.2) j hj
  theorem Row2.LvLe_vars {n : Nat} : ∀ {σ : Subst2} {Γ : Ctx2} (r : Row2),
      (r.subst σ).LvLe Γ n → ∀ j ∈ r.rowFv, (σ.row j).LvLe Γ n
    | _, _, .nil, _, _, hj => by simp [Row2.rowFv] at hj
    | _, _, .cons _ s r, hs, j, hj => by
        rcases List.mem_append.mp hj with hj | hj
        · exact Sig2.LvLe_vars s hs.1 j hj
        · exact Row2.LvLe_vars r hs.2 j hj
    | _, _, .tail t, hs, j, hj => Tail2.LvLe_vars t hs j hj
  theorem Tail2.LvLe_vars {n : Nat} : ∀ {σ : Subst2} {Γ : Ctx2} (t : Tail2),
      (t.subst σ).LvLe Γ n → ∀ j ∈ t.rowFv, (σ.row j).LvLe Γ n
    | _, _, .var k, hs, j, hj => by
        simp only [Tail2.rowFv, List.mem_singleton] at hj; subst hj; exact hs
    | _, _, .nest r, hs, j, hj => Row2.LvLe_vars r hs j hj
end

/-! ## Levels and flat views -/

mutual
  /-- The level of a row is that of its fields and its tail variable. -/
  theorem Row2.LvLe_iff {n : Nat} {Γ : Ctx2} : ∀ r : Row2, r.LvLe Γ n ↔
      (∀ p ∈ r.fields, p.2.LvLe Γ n) ∧ ∀ j, r.tailVar = some j → (Tail2.var j).LvLe Γ n
    | .nil => by simp [Row2.LvLe, Row2.fields, Row2.tailVar]
    | .cons l s r => by
        simp only [Row2.LvLe, Row2.fields, Row2.tailVar, Row2.LvLe_iff r, List.forall_mem_cons,
          and_assoc]
    | .tail t => Tail2.LvLe_iff t
  theorem Tail2.LvLe_iff {n : Nat} {Γ : Ctx2} : ∀ t : Tail2, t.LvLe Γ n ↔
      (∀ p ∈ t.fields, p.2.LvLe Γ n) ∧ ∀ j, t.tailVar = some j → (Tail2.var j).LvLe Γ n
    | .var j => by simp [Tail2.fields, Tail2.tailVar]
    | .nest r => Row2.LvLe_iff r
end

theorem LvLe_flat_iff {n : Nat} {Γ : Ctx2} {fs : List (Label × Sig2)} {t : Option Nat}
    (ih : ∀ p ∈ fs, p.2.flatSort.LvLe Γ n ↔ p.2.LvLe Γ n) :
    (Row2.ofFlat (sortF (viewL fs)) t).LvLe Γ n ↔
      (∀ p ∈ fs, p.2.LvLe Γ n) ∧ ∀ j, t = some j → (Tail2.var j).LvLe Γ n := by
  rw [Row2.LvLe_iff, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
  refine and_congr ⟨fun h p hp => (ih p hp).mp (h (p.1, p.2.flatSort) ?_), fun h p hp => ?_⟩ Iff.rfl
  · exact (sortF_perm _).mem_iff.mpr (mem_viewL.mpr ⟨p.2, hp, rfl⟩)
  · obtain ⟨x, hx, e⟩ := mem_viewL.mp ((sortF_perm _).mem_iff.mp hp)
    exact e ▸ (ih _ hx).mpr (h _ hx)

mutual
  theorem Sig2.LvLe_flatSort {n : Nat} : ∀ {Γ : Ctx2} (s : Sig2),
      s.flatSort.LvLe Γ n ↔ s.LvLe Γ n
    | _, .val _ => Iff.rfl
    | _, .typ _ => Iff.rfl
    | _, .sig x => ASig2.LvLe_flatSort x
    | _, .str r => by
        simp only [Sig2.flatSort, Sig2.LvLe, Row2.fsFields_eq]
        rw [LvLe_flat_iff (Row2.LvLe_flatSortF r), Row2.LvLe_iff]
    | _, .rcomp r => by
        simp only [Sig2.flatSort, Sig2.LvLe, Row2.fsFields_eq]
        rw [LvLe_flat_iff (Row2.LvLe_flatSortF r), Row2.LvLe_iff]
    | _, .fct ks s x => by
        simp only [Sig2.flatSort, Sig2.LvLe, Sig2.LvLe_flatSort s, ASig2.LvLe_flatSort x]
  theorem ASig2.LvLe_flatSort {n : Nat} : ∀ {Γ : Ctx2} (x : ASig2),
      x.flatSort.LvLe Γ n ↔ x.LvLe Γ n
    | _, .ex ks s => by simp only [ASig2.flatSort, ASig2.LvLe, Sig2.LvLe_flatSort s]
  theorem Row2.LvLe_flatSortF {n : Nat} : ∀ {Γ : Ctx2} (r : Row2),
      ∀ p ∈ r.fields, p.2.flatSort.LvLe Γ n ↔ p.2.LvLe Γ n
    | _, .nil, _, hp => by simp [Row2.fields] at hp
    | _, .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.LvLe_flatSort s
        · exact Row2.LvLe_flatSortF r p hp
    | _, .tail (.var _), _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | _, .tail (.nest r), p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.LvLe_flatSortF r p hp
end

theorem Sig2.LvLe_of_flatSort_eq {n : Nat} {Γ : Ctx2} {a b : Sig2} (e : a.flatSort = b.flatSort)
    (h : a.LvLe Γ n) : b.LvLe Γ n :=
  (Sig2.LvLe_flatSort b).mp (e ▸ (Sig2.LvLe_flatSort a).mpr h)

/-- A part of a row, with the same tail, has at most its level. -/
theorem SubRowT.lvLe {n : Nat} {Γ : Ctx2} {X Y : Tail2} (h : SubRowT X Y) (hY : Y.LvLe Γ n) :
    X.LvLe Γ n := by
  obtain ⟨hf, ht⟩ := (Tail2.LvLe_iff Y).mp hY
  exact (Tail2.LvLe_iff X).mpr ⟨fun p hp => hf p (h.2.2.2 p hp), fun j hj => ht j (h.2.2.1 ▸ hj)⟩

/-! ## The level of a result row -/

/-- `joinLv` is at most the level of every solved row that mentions `i`. -/
theorem joinLv_le {sol : List (Nat × Tail2)} {i n m : Nat} {t : Tail2} (h : (m, t) ∈ sol)
    (hi : i ∈ t.rowFv) : joinLv sol i n ≤ m := by
  induction sol with
  | nil => cases h
  | cons e es ih =>
    simp only [joinLv, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only [hi, ite_true]; omega
    · have := ih h
      split <;> omega

theorem joinLv_le_own {sol : List (Nat × Tail2)} {i n : Nat} : joinLv sol i n ≤ n := by
  induction sol with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [joinLv, List.foldr_cons] at ih ⊢
    split <;> omega

/-- What fits `i`'s own level and every solved row that mentions `i` fits `joinLv`. -/
theorem joinLv_intro {sol : List (Nat × Tail2)} {i n : Nat} {P : Nat → Prop} (own : P n)
    (h : ∀ e ∈ sol, i ∈ e.2.rowFv → P e.1) : P (joinLv sol i n) := by
  induction sol with
  | nil => exact own
  | cons e es ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [joinLv, List.foldr_cons] at ih' ⊢
    split
    · rename_i hi
      revert ih'
      generalize List.foldr _ n es = k
      intro ih'
      rcases Nat.le_total e.1 k with a | a
      · rw [Nat.min_eq_left a]; exact h e List.mem_cons_self hi
      · rw [Nat.min_eq_right a]; exact ih'
    · exact ih'

theorem le_maxLv {ks : List Kind2} {K : RowK} (h : Kind2.row K ∈ ks) : K.lv ≤ maxLv ks := by
  induction ks with
  | nil => cases h
  | cons k ks ih =>
    simp only [maxLv, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only; omega
    · have := ih h
      cases k <;> simp only <;> omega

end RowModules
