import RowModules.InterpFct

/-!
# Signatures without binders inside, with row components (2026-12-24)

`MonoR` is `Sig2.Mono` with components `[= r]`, whose rows are of the same kind. Such signatures have no witnesses
inside either, so subtyping between them is exact and the checker decides it (`leT_of_monoR`). Coherence is proved for
them (`CoherenceMono.lean`, `CoherenceRow.lean`), so it covers sealing with a signature that names its hidden row.
-/

open RowModules

namespace Interp

inductive MonoR : Sig2 → Prop
  | val {t} : MonoR (.val t)
  | typ {t} : MonoR (.typ t)
  | str {r : Row2} : r.labels.Nodup → (∀ p ∈ r.fields, MonoR p.2) → MonoR (.str r)
  | rcomp {r : Row2} : MonoR (.str r) → MonoR (.rcomp r)
  | fct {s t} : MonoR s → MonoR t → MonoR (.fct [] s (.ex [] t))

theorem MonoR.of {s : Sig2} (h : s.Mono) : MonoR s := by
  induction h with
  | val => exact .val
  | typ => exact .typ
  | str n _ ih => exact .str n ih
  | fct _ _ h₁ h₂ => exact .fct h₁ h₂

theorem MonoR.rename {s : Sig2} (h : MonoR s) : ∀ g : Nat → Nat, MonoR (s.rename g) := by
  induction h with
  | val => exact fun _ => .val
  | typ => exact fun _ => .typ
  | @str r hn _ ih =>
    intro g
    refine .str (by rw [Row2.rename_labels]; exact hn) fun p hp => ?_
    rw [Row2.rename_fields] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ih q hq g
  | rcomp _ ih => intro g; exact .rcomp (ih g)
  | fct _ _ h₁ h₂ => intro g; exact .fct (h₁ _) (h₂ _)

theorem MonoR.subst {s : Sig2} (h : MonoR s) : ∀ {σ : Subst2} {Δ : Ctx2}, (s.subst σ).WF Δ →
    (∀ i, ∀ p ∈ (σ.row i).fields, MonoR p.2) → MonoR (s.subst σ) := by
  induction h with
  | val => exact fun _ _ => .val
  | typ => exact fun _ _ => .typ
  | @str r _ _ ih =>
    intro σ Δ wf hσ
    refine .str wf.1.1 fun p hp => ?_
    have hw := Row2.WF_of_fields (r := r.subst σ) wf.2.2 p hp
    rw [Row2.subst_fields] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ih q hq hw hσ
    · cases ht : r.tailVar with
      | none => rw [ht] at hp; cases hp
      | some j => rw [ht] at hp; exact hσ j p hp
  | rcomp _ ih => intro σ Δ wf hσ; exact .rcomp (ih (Δ := Δ) wf hσ)
  | @fct s t _ _ h₁ h₂ =>
    intro σ Δ wf hσ
    have e : (Sig2.fct [] s (.ex [] t)).subst σ = .fct [] (s.subst σ) (.ex [] (t.subst σ)) := by
      simp only [Sig2.subst, List.length_nil]
      rw [Sig2.subst_ext (Subst2.lift_zero σ), ASig2.subst_ext (Subst2.lift_zero σ), ex_subst]
    rw [e] at wf ⊢
    exact .fct (h₁ wf.2.1 hσ) (h₂ wf.2.2.2 hσ)

/-- `good_inst`, with row components. -/
theorem good_instR {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (tk : ∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK (ks' ++ Γ))
    (fit : WitLacks (ks' ++ Γ) ks rs)
    (ok : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK (ks' ++ Γ) ∧ (rs i).WF (ks' ++ Γ))
    (fm : ∀ i, ∀ p ∈ (rs i).fields, MonoR p.2) {t : Sig2} (mt : MonoR t) (k : t.WK (ks ++ Γ))
    (w : t.WF (ks ++ Γ)) :
    MonoR (t.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
      (t.subst (Subst2.inst ks.length ks'.length ts rs)).WK (ks' ++ Γ) ∧
      (t.subst (Subst2.inst ks.length ks'.length ts rs)).WF (ks' ++ Γ) := by
  have hok := Subst2.inst_okL (Γ := Γ) (ks' := ks')
    (witWKB_of tk fun i hi L hk => (ok i hi L hk).1) fit (fun i hi L hk => (ok i hi L hk).2)
  have wf := Sig2.WF_subst hok t k w
  refine ⟨mt.subst wf fun i p hp => ?_, Sig2.WK_subst hok t k, wf⟩
  simp only [Subst2.inst] at hp
  split at hp
  · exact fm i p hp
  · simp [Tail2.fields] at hp

theorem rcomp_inv {Γ : Ctx2} {a b : Row2} (h : Sub2 Γ (.rcomp a) (.rcomp b)) :
    Sub2 Γ (.str a) (.str b) ∧ Sub2 Γ (.str b) (.str a) := by
  obtain ⟨_, h⟩ := h
  cases h with
  | refl => exact ⟨Sub2.refl _ _, Sub2.refl _ _⟩
  | rcomp h₁ h₂ => exact ⟨⟨_, h₁⟩, _, h₂⟩

/-- A record comes before the component `[= r]`, which has the same size. -/
def tag : Sig2 → Nat | .str _ => 0 | _ => 1
theorem tag_le (s : Sig2) : tag s ≤ 1 := by cases s <;> simp [tag]
/-- The measure for the inductions below. -/
def msz (a b : Sig2) : Nat := 2 * (a.ssz + b.ssz) + tag a

theorem msz_le (a b : Sig2) : msz a b ≤ 2 * (a.ssz + b.ssz) + 1 := Nat.add_le_add_left (tag_le a) _

/-- Without binders there are no witnesses, so subtyping is exact. -/
theorem exact_of_monoR {Γ : Ctx2} : ∀ (N : Nat) {a b : Sig2}, msz a b ≤ N → MonoR a → MonoR b →
    Sub2 Γ a b → ∃ m, SubXH Γ m a b
  | 0, a, b, hN, _, _, _ => by have := Sig2.ssz_pos a; simp only [msz] at hN; omega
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
        have b₃ := tag_le s₁
        simp only [msz, tag, Sig2.ssz] at hN b₁ b₂
        exact ⟨s₁, lookup_of_mem_nodupL na hm,
          exact_of_monoR N (by simp only [msz]; omega) (fa _ hm) (fb _ hp) d⟩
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
    | @rcomp ra ma =>
      obtain ⟨rb, rfl⟩ : ∃ r, b = .rcomp r := by
        obtain ⟨_, h⟩ := h; cases h <;> exact ⟨_, rfl⟩
      cases hb with
      | rcomp mb =>
      obtain ⟨d₁, d₂⟩ := rcomp_inv h
      simp only [msz, tag, Sig2.ssz] at hN
      obtain ⟨m₁, d₁⟩ := exact_of_monoR N (by simp only [msz, tag, Sig2.ssz]; omega) ma mb d₁
      obtain ⟨m₂, d₂⟩ := exact_of_monoR N (by simp only [msz, tag, Sig2.ssz]; omega) mb ma d₂
      exact ⟨max m₁ m₂ + 1, .rcomp (SubXH.mono d₁ (by omega)) (SubXH.mono d₂ (by omega))⟩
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
      simp only [msz, tag, Sig2.ssz, ASig2.ssz] at hN
      obtain ⟨m₁, d⟩ := exact_of_monoR N (Nat.le_trans (msz_le _ _) (by omega)) ms' ms d
      obtain ⟨m₂, c⟩ := exact_of_monoR N (Nat.le_trans (msz_le _ _) (by omega)) mt mt' ⟨_, c⟩
      refine ⟨max m₁ m₂ + 1 + 1, .fct (ks := []) (ks' := []) ts rs ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ ?_ ?_⟩
      · rw [List.length_nil, Sig2.subst_inst00]; exact SubXH.mono d (by omega)
      · rw [List.length_nil, ASig2.subst_inst00]
        refine .ex (ks := []) (ks' := []) ts rs ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩ ?_
        rw [List.length_nil, Sig2.subst_inst00]; exact SubXH.mono c (by omega)

theorem leT_of_monoR {Γ : Ctx2} {a b : Sig2} (ha : MonoR a) (hb : MonoR b) (ak : a.WK Γ) (aw : a.WF Γ)
    (bk : b.WK Γ) (bw : b.WF Γ) (h : Sub2 Γ a b) : leT Γ a b = true := by
  obtain ⟨_, d⟩ := exact_of_monoR _ (Nat.le_refl _) ha hb h
  exact leT_complete d ak aw bk bw

end Interp
