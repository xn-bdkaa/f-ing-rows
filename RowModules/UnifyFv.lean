import RowModules.Unify

/-!
# Unifiers invent no variables

Robinson's algorithm only rearranges the equations' own subterms, so a solution's values
mention only variables of the equations (`unifyP_fv`). For equations under binders, the escape
check of `unifyD` excludes the constants standing for bound variables, so the values mention
only free variables of the equations (`unifyD_fv`). Used to show that the joins keep signatures
well-scoped (M1.2).
-/

namespace RowModules

/-- The variables of a list of equations. -/
def EqnVars (E : List Eqn) : List Nat := E.flatMap fun e => e.1.fv ++ e.2.fv

theorem mem_EqnVars {E : List Eqn} {v : Nat} :
    v ∈ EqnVars E ↔ ∃ e ∈ E, v ∈ e.1.fv ∨ v ∈ e.2.fv := by
  simp [EqnVars, List.mem_flatMap]

theorem EqnVars_subst {σ : Subst} {E : List Eqn} {u : Nat} (h : u ∈ EqnVars (Eqn.subst σ E)) :
    ∃ e ∈ E, ∃ w, (w ∈ e.1.fv ∨ w ∈ e.2.fv) ∧ u ∈ (σ w).fv := by
  obtain ⟨e, he, hu⟩ := mem_EqnVars.mp h
  simp only [Eqn.subst, List.mem_map] at he
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
  rcases hu with hu | hu
  · obtain ⟨w, hw, hu⟩ := Ty.fv_subst hu; exact ⟨_, hab, w, .inl hw, hu⟩
  · obtain ⟨w, hw, hu⟩ := Ty.fv_subst hu; exact ⟨_, hab, w, .inr hw, hu⟩

/-- The binding step: `θ = [x ↦ t] ; θ'`. -/
theorem bind_fv {x : Nat} {t : Ty} {E E₀ : List Eqn} {θ' : Subst}
    (ih : ∀ y v, v ∈ (θ' y).fv → v = y ∨ v ∈ EqnVars (Eqn.subst (Subst.single x t) E))
    (ht : ∀ v ∈ t.fv, v ∈ EqnVars E₀) (hE : ∀ v ∈ EqnVars E, v ∈ EqnVars E₀) :
    ∀ i v, v ∈ ((Subst.single x t i).subst θ').fv → v = i ∨ v ∈ EqnVars E₀ := by
  intro i v hv
  obtain ⟨w, hw, hv⟩ := Ty.fv_subst hv
  have hw' : (i = x ∧ w ∈ t.fv) ∨ w = i := by
    simp only [Subst.single] at hw
    split at hw
    · exact .inl ⟨by assumption, hw⟩
    · simp only [Ty.fv, List.mem_singleton] at hw; exact .inr hw
  rcases ih w v hv with rfl | hv
  · rcases hw' with ⟨-, hw⟩ | rfl
    · exact .inr (ht _ hw)
    · exact .inl rfl
  · right
    obtain ⟨e, he, w', hw'', hu⟩ := EqnVars_subst hv
    simp only [Subst.single] at hu
    split at hu
    · exact ht _ hu
    · simp only [Ty.fv, List.mem_singleton] at hu
      subst hu
      exact hE _ (mem_EqnVars.mpr ⟨e, he, hw''⟩)

theorem EqnVars_cons {a b : Ty} {E : List Eqn} {v : Nat} :
    v ∈ EqnVars ((a, b) :: E) ↔ v ∈ a.fv ∨ v ∈ b.fv ∨ v ∈ EqnVars E := by
  simp [EqnVars, or_assoc]

/-- **A solution mentions only the equations' variables** (or leaves a variable alone). -/
theorem unifyP_fv (M : Nat) (p : Nat → Bool) :
    ∀ E θ, unifyP M p E = some θ → ∀ x v, v ∈ (θ x).fv → v = x ∨ v ∈ EqnVars E := by
  intro E
  induction E using unifyP.induct (M := M) (p := p) with
  | case1 =>
      intro θ h x v hv
      simp [unifyP] at h; subst h
      simp only [Ty.fv, List.mem_singleton] at hv; exact .inl hv
  | case2 b E ih =>
      intro θ h x v hv
      rw [unifyP.eq_def] at h; simp only [ite_true] at h
      rcases ih θ h x v hv with h | h
      · exact .inl h
      · exact .inr (EqnVars_cons.mpr (.inr (.inr h)))
  | case3 E x t hxN hx hne =>
      intro θ h
      rw [unifyP.eq_def] at h; simp [hne, hxN, hx] at h
  | case4 E x t hxN hx hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, hxN, hx, ite_false, dite_true, dite_false] at h
      obtain ⟨θ', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact bind_fv (ih θ' h') (fun v hv => EqnVars_cons.mpr (.inr (.inl hv)))
        (fun v hv => EqnVars_cons.mpr (.inr (.inr hv)))
  | case5 E x hxN y hyN hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, hxN, hyN, ite_false, dite_true, dite_false] at h
      obtain ⟨θ', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact bind_fv (ih θ' h')
        (fun v hv => EqnVars_cons.mpr (.inl (by simpa [Ty.fv] using hv)))
        (fun v hv => EqnVars_cons.mpr (.inr (.inr hv)))
  | case6 E x hxN y hyN hne =>
      intro θ h
      rw [unifyP.eq_def] at h; simp [hne, hxN, hyN] at h
  | case7 E x t hxN ht hne =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, hxN, ite_false, dite_false] at h
      cases t with
      | var y => exact absurd rfl (ht y)
      | _ => simp at h
  | case8 E t y ht hyN hy hne =>
      intro θ h
      rw [unifyP.eq_def] at h
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ => simp [hne, hyN, hy] at h
  | case9 E t y ht hyN hy hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ =>
        simp only [hne, hyN, hy, ite_false, dite_true, dite_false] at h
        obtain ⟨θ', h', rfl⟩ := Option.map_eq_some_iff.mp h
        exact bind_fv (ih θ' h') (fun v hv => EqnVars_cons.mpr (.inl hv))
          (fun v hv => EqnVars_cons.mpr (.inr (.inr hv)))
  | case10 E t y ht hyN hne =>
      intro θ h
      rw [unifyP.eq_def] at h
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ => simp [hne, hyN] at h
  | case11 E a₁ a₂ b₁ b₂ hne ih =>
      intro θ h x v hv
      rw [unifyP.eq_def] at h; simp only [hne, ite_false] at h
      rcases ih θ h x v hv with h | h
      · exact .inl h
      · right
        simp only [EqnVars_cons, Ty.fv, List.mem_append] at h ⊢
        rcases h with h | h | h | h | h
        · exact .inl (.inl h)
        · exact .inr (.inl (.inl h))
        · exact .inl (.inr h)
        · exact .inr (.inl (.inr h))
        · exact .inr (.inr h)
  | case12 a b E hne ha hb hab =>
      intro θ h
      exfalso
      rw [unifyP.eq_def] at h
      cases a with
      | var x => exact ha x rfl
      | arr a₁ a₂ =>
          cases b with
          | var y => exact hb y rfl
          | arr b₁ b₂ => exact hab _ _ _ _ rfl rfl
          | _ => simp_all
      | _ =>
          cases b with
          | var y => exact hb y rfl
          | _ => simp_all

/-- The free variables of equations under binders (`i - d` for `i ≥ d` at depth `d`). -/
def DEqnFree (E : List DEqn) (v : Nat) : Prop :=
  ∃ e ∈ E, ∃ i, (i ∈ e.1.fv ∨ i ∈ e.2.1.fv) ∧ e.2.2 ≤ i ∧ v = i - e.2.2

/-- **A solution of equations under binders mentions only their free variables.** -/
theorem unifyD_fv {N : Nat} {E : List DEqn} {θ : Subst} (h : unifyD N E = some θ) :
    ∀ x v, v ∈ (θ x).fv → v = x ∨ DEqnFree E v := by
  simp only [unifyD] at h
  generalize hR : N + 1 + DEqn.bound E = R at h
  cases hu : unify N (E.map fun (a, b, d) => (unl R d a, unl R d b)) with
  | none => simp [hu] at h
  | some θ' =>
    simp only [hu] at h
    split at h
    · rename_i hesc
      cases h
      intro x v hv
      have s := unify_spec N _ θ hu
      by_cases hx : x < N
      · have hlt : v < R := by
          have := List.all_eq_true.mp hesc x (List.mem_range.mpr hx)
          exact of_decide_eq_true (List.all_eq_true.mp this v hv)
        rcases unifyP_fv N (fun _ => true) _ θ hu x v hv with h | h
        · exact .inl h
        · right
          obtain ⟨e', he', hv'⟩ := mem_EqnVars.mp h
          simp only [List.mem_map] at he'
          obtain ⟨e, he, rfl⟩ := he'
          have key : ∀ t : Ty, v ∈ (unl R e.2.2 t).fv → ∃ i ∈ t.fv, e.2.2 ≤ i ∧ v = i - e.2.2 := by
            intro t ht
            obtain ⟨i, hi, hv⟩ := Ty.fv_subst ht
            by_cases hid : i < e.2.2
            · simp only [hid, ite_true, Ty.fv, List.mem_singleton] at hv; omega
            · simp only [hid, ite_false, Ty.fv, List.mem_singleton] at hv
              exact ⟨i, hi, by omega, hv⟩
          rcases hv' with hv' | hv'
          · obtain ⟨i, hi, hd, rfl⟩ := key _ hv'; exact ⟨e, he, i, .inl hi, hd, rfl⟩
          · obtain ⟨i, hi, hd, rfl⟩ := key _ hv'; exact ⟨e, he, i, .inr hi, hd, rfl⟩
      · rw [s.rigid x (by omega)] at hv
        simp only [Ty.fv, List.mem_singleton] at hv
        exact .inl hv
    · cases h

end RowModules
