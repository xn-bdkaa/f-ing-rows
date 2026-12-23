import RowModules.InterpAlg

/-!
# The checker is complete without binders (2026-12-23)

On signatures without binders (`Sig2.Mono`, `InterpMono.lean`):
* `leT_iff_mono`: the official checker decides the specification's `Sub2`, not only exact subtyping.
* `leT_trans_mono`: so what it accepts is transitive there.
* `interp_mono`: the checker's interpolation finds a signature of level at most `n` between any number
  of bounds whenever there is one, and what it finds is one.

Functors with row parameters over such signatures are in `InterpFct.lean`.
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

theorem interp_eq_midL {K : Nat} (m₀ : LV K) {Δ : Ctx2} {n : Nat} {as bs : List Sig2} (ha : as ≠ [])
    (hb : bs ≠ []) (ma : ∀ a ∈ as, a.Mono) (mb : ∀ b ∈ bs, b.Mono) (l : (midL as bs).LvLe Δ n) :
    (fns m₀).interp n Δ Δ as bs = some (midL as bs) := by
  have h : monoMid (lv Δ n) as bs = some (midL as bs) := by
    unfold monoMid
    rw [if_pos]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    exact ⟨⟨⟨⟨ha, hb⟩, fun a h => (ma a h).monoB⟩, fun b h => (mb b h).monoB⟩, (Sig2.lvLeB_iff _).mpr l⟩
  rw [fns]
  simp only [interpS, h]

/-- **The checker's interpolation is complete without binders**, for any number of bounds. If some
signature of level at most `n` lies between them, it returns one that does. -/
theorem interp_mono {K : Nat} (m₀ : LV K) {Γ : Ctx2} {n : Nat} {as bs : List Sig2} {w : Sig2}
    (ha : as ≠ []) (hb : bs ≠ []) (ma : ∀ a ∈ as, a.Mono) (mb : ∀ b ∈ bs, b.Mono)
    (h₁ : ∀ a ∈ as, Sub2 Γ a w) (h₂ : ∀ b ∈ bs, Sub2 Γ w b) (hl : w.LvLe Γ n) :
    ∃ v, (fns m₀).interp n Γ Γ as bs = some v ∧ (∀ a ∈ as, Sub2 Γ a v) ∧ (∀ b ∈ bs, Sub2 Γ v b) ∧
      v.LvLe Γ n := by
  obtain ⟨-, d₁, d₂, l, -⟩ := midL_complete ha hb ma mb fun a h b h' => ⟨w, h₁ a h, h₂ b h', hl⟩
  exact ⟨_, interp_eq_midL m₀ ha hb ma mb l, d₁, d₂, l⟩

end Interp
