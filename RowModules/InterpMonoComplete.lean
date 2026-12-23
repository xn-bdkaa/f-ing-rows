import RowModules.InterpAlg

/-!
# The checker is complete without binders (2026-12-23)

On signatures without binders (`Sig2.Mono`, `InterpMono.lean`):
* `leT_iff_mono`: the official checker decides the specification's `Sub2`, not only exact subtyping.
* `leT_trans_mono`: so what it accepts is transitive there.
* `interp_mono`: with one lower and one upper bound, the checker's interpolation finds a signature of
  level at most `n` between them whenever there is one, and what it finds is one.

*Not covered:* that rule (fct) with a row binder passes these bounds to the interpolation. That is the
remaining step to completeness for functors with rows on this fragment.
-/

open RowModules

namespace Interp

/-- Without binders there are no witnesses, so subtyping is exact. -/
theorem exact_of_mono {Γ : Ctx2} : ∀ (N : Nat) {a b : Sig2}, a.ssz + b.ssz ≤ N → a.Mono → b.Mono →
    Sub2 Γ a b → ∃ m, SubXH Γ m a b
  | 0, a, b, hN, _, _, _ => by cases a <;> simp [Sig2.ssz] at hN
  | N + 1, a, b, hN, ha, hb, h => by
    cases ha with
    | val => obtain ⟨_, h⟩ := h; cases h; exact ⟨1, .val⟩
    | typ => obtain ⟨_, h⟩ := h; cases h; exact ⟨1, .typ⟩
    | @str ra na fa =>
      obtain ⟨rb, rfl⟩ : ∃ r, b = .str r := by
        obtain ⟨_, h⟩ := h; cases h <;> exact ⟨_, rfl⟩
      cases hb with
      | str nb fb =>
      obtain ⟨t, f⟩ := Sub2.str_inv' h
      have key : ∀ p ∈ rb.fields, ∃ s₁, ra.lookup p.1 = some s₁ ∧ ∃ m, SubXH Γ m s₁ p.2 := by
        intro p hp
        obtain ⟨s₁, hm, d⟩ := f (l := p.1) (s₂ := p.2) hp
        have b₁ := (Row2.fields_bound ra _ hm).2
        have b₂ := (Row2.fields_bound rb _ hp).2
        simp only [Sig2.ssz] at hN b₁ b₂
        exact ⟨s₁, lookup_of_mem_nodupL na hm,
          exact_of_mono N (by omega) (fa _ hm) (fb _ hp) d⟩
      have all : ∀ fs : List (Label × Sig2), (∀ p ∈ fs, ∃ s₁, ra.lookup p.1 = some s₁ ∧
          ∃ m, SubXH Γ m s₁ p.2) → ∃ m, FSubXH Γ m ra fs := by
        intro fs
        induction fs with
        | nil => exact fun _ => ⟨0, .nil⟩
        | cons p fs ih =>
          intro H
          obtain ⟨s₁, hl, m₁, d⟩ := H p (List.mem_cons_self ..)
          obtain ⟨m₂, g⟩ := ih fun q hq => H q (List.mem_cons_of_mem _ hq)
          exact ⟨max m₁ m₂, .cons hl (SubXH.mono d (by omega)) (FSubXH.mono g (by omega))⟩
      obtain ⟨m, g⟩ := all _ key
      exact ⟨m + 1, .str (Row2.tailLeB_complete t) g⟩
    | @fct s t ms mt =>
      obtain ⟨_, h'⟩ := h
      obtain ⟨_, _, _, rfl, -⟩ := h'.fct_left
      cases hb with
      | @fct s' t' ms' mt' =>
      obtain ⟨ts, rs, -, d, c⟩ := h'.fct_right
      rw [List.length_nil, Sig2.subst_inst00] at d
      rw [List.length_nil, ASig2.subst_inst00] at c
      obtain ⟨_, c⟩ := c
      cases c with
      | ex ts₁ rs₁ _ c =>
      rw [List.length_nil, Sig2.subst_inst00] at c
      simp only [Sig2.ssz, ASig2.ssz] at hN
      obtain ⟨m₁, d⟩ := exact_of_mono N (by omega) ms' ms d
      obtain ⟨m₂, c⟩ := exact_of_mono N (by omega) mt mt' ⟨_, c⟩
      refine ⟨max m₁ m₂ + 1 + 1, .fct (ks := []) (ks' := []) ts rs ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ ?_ ?_⟩
      · rw [List.length_nil, Sig2.subst_inst00]; exact SubXH.mono d (by omega)
      · rw [List.length_nil, ASig2.subst_inst00]
        refine .ex (ks := []) (ks' := []) ts rs ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ ?_
        rw [List.length_nil, Sig2.subst_inst00]; exact SubXH.mono c (by omega)

/-- **Without binders the checker decides the specification's subtyping.** -/
theorem leT_iff_mono {Γ : Ctx2} {a b : Sig2} (ha : a.Mono) (hb : b.Mono) (ak : a.WK Γ) (aw : a.WF Γ)
    (bk : b.WK Γ) (bw : b.WF Γ) : leT Γ a b = true ↔ Sub2 Γ a b :=
  ⟨leT_sound, fun h =>
    have ⟨_, d⟩ := exact_of_mono _ (Nat.le_refl _) ha hb h
    leT_complete d ak aw bk bw⟩

theorem leT_trans_mono {Γ : Ctx2} {a b c : Sig2} (ha : a.Mono) (hc : c.Mono) (ak : a.WK Γ)
    (aw : a.WF Γ) (ck : c.WK Γ) (cw : c.WF Γ) (h₁ : leT Γ a b = true) (h₂ : leT Γ b c = true) :
    leT Γ a c = true :=
  (leT_iff_mono ha hc ak aw ck cw).mpr ((leT_sound h₁).trans (leT_sound h₂))

/-- **The checker's interpolation is complete without binders.** If some signature of level at most
`n` lies between `a` and `b`, it returns one that does. -/
theorem interp_mono {K : Nat} (m₀ : LV K) {Γ : Ctx2} {n : Nat} {a b w : Sig2} (ha : a.Mono)
    (hb : b.Mono) (h₁ : Sub2 Γ a w) (h₂ : Sub2 Γ w b) (hl : w.LvLe Γ n) :
    ∃ v, (fns m₀).interp n Γ Γ [a] [b] = some v ∧ Sub2 Γ a v ∧ Sub2 Γ v b ∧ v.LvLe Γ n := by
  obtain ⟨d₁, d₂, l⟩ := mid_complete ha hb h₁ h₂ hl
  refine ⟨mid a b, ?_, d₁, d₂, l⟩
  rw [fns]
  simp only [interpS, monoMid, ha.monoB, hb.monoB, lv, (Sig2.lvLeB_iff _).mpr l, Bool.and_self, ite_true]

end Interp
