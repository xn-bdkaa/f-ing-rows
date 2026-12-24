import RowModules.CoherenceRow
import RowModules.SubWSound

/-!
# Coherence for functors with row parameters and an abstract result (2026-12-23)

`fct_coherent_ex`: two instances of a functor `∀ks. s → ∃kx. C`, each sealed to the same result `∃ky. C'`, give
related functors. The rows for `ks` and the rows hidden behind `ky` may both differ.

A result's hidden rows occur in `C'` only as record tails, so a client can do nothing with them, and any two
values may be read as related there (`topR`). It remains to compare the named components. For that, the hidden
rows are forgotten (`fgtS`): this is a conversion to one common signature, `C'` with empty rows (`fgt_conv`), so
`elim_rel` applies, and what is related after forgetting was related before (`fgt_raise`).
-/

namespace RowModules
open ETm Interp

theorem Row2.mem_subst {σ : Subst2} {r : Row2} {l : Label} {s : Sig2} : (l, s) ∈ (r.subst σ).fields ↔
    (∃ s₀, (l, s₀) ∈ r.fields ∧ s = s₀.subst σ) ∨ ∃ z, r.tailVar = some z ∧ (l, s) ∈ (σ.row z).fields := by
  rw [Row2.subst_fields, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨⟨l', s₀⟩, hm, e⟩ := List.mem_map.mp h
      cases e; exact .inl ⟨s₀, hm, rfl⟩
    · cases hz : r.tailVar with
      | none => rw [hz] at h; simp at h
      | some z => rw [hz] at h; exact .inr ⟨z, rfl, h⟩
  · rintro (⟨s₀, hm, rfl⟩ | ⟨z, hz, h⟩)
    · exact .inl (List.mem_map.mpr ⟨_, hm, rfl⟩)
    · right; rw [hz]; exact h

/-! ## Forgetting rows -/

mutual
  /-- `v` of signature `t`, without the values of the row variables below `n`. -/
  def fgtS (n : Nat) : Sig2 → ETm → ETm
    | .str r, v => fgtR n r v
    | .val _, v => v
    | .typ _, v => v
    | .sig _, v => v
    | .rcomp _, v => v
    | .fct _ _ _, v => v
  def fgtR (n : Nat) : Row2 → ETm → ETm
    | .nil, v => v
    | .cons _ s r, v => match v with
      | .rcons l a w => .rcons l (fgtS n s a) (fgtR n r w)
      | v => v
    | .tail t, v => match v with
      | .rcons l a w => .rcons l (fgtT n t a) w
      | v => v
  def fgtT (n : Nat) : Tail2 → ETm → ETm
    | .var j, v => if j < n then .rnil else v
    | .nest r, v => fgtR n r v
end

section Fgt
variable {n m : Nat} {ts : Nat → Ty}

theorem fgt_shape : ∀ {r : Row2} {v : ETm}, r.Shape v →
    (r.subst (Subst2.inst n m ts nilRows)).Shape (fgtR n r v)
  | .nil, _, h => h
  | .cons _ _ r, _, ⟨_, _, e, h⟩ => by subst e; exact ⟨_, _, rfl, fgt_shape (r := r) h⟩
  | .tail (.var j), _, ⟨a, e⟩ => by
      subst e
      simp only [Row2.subst, Tail2.subst, Subst2.inst, fgtR, fgtT]
      by_cases h : j < n
      · simp only [h, ite_true, nilRows]; exact ⟨_, rfl, rfl⟩
      · simp only [h, ite_false]; exact ⟨_, rfl⟩
  | .tail (.nest r), _, ⟨_, e, h⟩ => by subst e; exact ⟨_, rfl, fgt_shape (r := r) h⟩

theorem fgt_access {l : Label} : ∀ {r : Row2} {v : ETm} {p : List Label} {c : Sig2}, r.Shape v →
    tailLabel ∉ r.labels → r.access l = some (p, c) → (fgtR n r v).getP p = (v.getP p).map (fgtS n c)
  | .nil, _, _, _, _, _, h => by simp [Row2.access] at h
  | .cons k s r, _, p, c, ⟨a, w, e, hs⟩, nt, h => by
      subst e
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at nt
      simp only [Row2.access] at h
      split at h
      · rename_i e; subst e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [fgtR, ETm.getP, ETm.get]
      · rename_i hk
        simp only [Ne.symm nt.1, ite_false] at h
        have ih := fgt_access (r := r) hs nt.2 h
        obtain ⟨q, p', rfl, hq⟩ := Row2.access_shape h
        have hq : q ≠ k := by
          rcases hq with rfl | rfl
          · exact fun e => hk e.symm
          · exact nt.1
        simpa [fgtR, ETm.getP, ETm.get, hq] using ih
  | .tail (.var _), _, _, _, _, _, h => by simp [Row2.access] at h
  | .tail (.nest r), _, p, c, ⟨a, e, hs⟩, nt, h => by
      subst e
      simp only [Row2.access, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨p', c', h, rfl, rfl⟩ := h
      have ih := fgt_access (r := r) hs nt h
      simpa [fgtR, fgtT, ETm.getP, ETm.get] using ih

theorem fgt_tail : ∀ {r : Row2} {v : ETm} {p : List Label} {j : Nat}, r.Shape v → tailLabel ∉ r.labels →
    r.tailAccess = some (p, j) → n ≤ j → (fgtR n r v).getP p = v.getP p
  | .nil, _, _, _, _, _, h, _ => by simp [Row2.tailAccess] at h
  | .cons k s r, _, p, j, ⟨a, w, e, hs⟩, nt, h, hj => by
      subst e
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at nt
      simp only [Row2.tailAccess, Ne.symm nt.1, ite_false] at h
      have ih := fgt_tail (r := r) hs nt.2 h hj
      obtain ⟨p', rfl⟩ := Row2.tailAccess_shape h
      simpa [fgtR, ETm.getP, ETm.get, nt.1] using ih
  | .tail (.var i), _, p, j, ⟨a, e⟩, _, h, hj => by
      subst e
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [fgtR, fgtT, Nat.not_lt.mpr hj]
  | .tail (.nest r), _, p, j, ⟨a, e, hs⟩, nt, h, hj => by
      subst e
      simp only [Row2.tailAccess, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
      obtain ⟨p', j', h, rfl, rfl⟩ := h
      have ih := fgt_tail (r := r) hs nt h hj
      simpa [fgtR, fgtT, ETm.getP, ETm.get] using ih
end Fgt

section Positive
variable {β : String → VRel} {Γ : Ctx2} {ks : List Kind2}

/-- Rows occur positively in a first-order signature. -/
theorem V_mono_FO {t : Sig2} (mt : MonoR t) : t.RowFO ks.length → t.WF (ks ++ Γ) → t.WK (ks ++ Γ) →
    ∀ {ρ₁ ρ₂ : REnv},
    (∀ j (hj : j < ks.length) L, ks[j] = .row L → ∀ u u', ρ₁ j u u' → ρ₂ j u u') →
    (∀ i, (∀ (hi : i < ks.length) L, ks[i] ≠ .row L) → ρ₁ i = ρ₂ i) →
    ∀ {v v' : ETm}, t.tr.V β ρ₁ v v' → t.tr.V β ρ₂ v v' := by
  -- a signature without row parameters is read alike
  have flat : ∀ {t : Sig2}, t.WK (ks ++ Γ) → (∀ j ∈ t.rowFv, ks.length ≤ j) → ∀ {ρ₁ ρ₂ : REnv},
      (∀ i, (∀ (hi : i < ks.length) L, ks[i] ≠ .row L) → ρ₁ i = ρ₂ i) → t.tr.V β ρ₁ = t.tr.V β ρ₂ := by
    intro t tk hf ρ₁ ρ₂ h
    let κ : Subst2 := ⟨Ty.var, fun i => if i < ks.length then .nest .nil else .var i⟩
    have hκ : t.subst κ = t := by
      conv => rhs; rw [← Sig2.subst_id t]
      exact Sig2.subst_ext_fv t (fun _ _ => rfl) fun j hj => by
        simp only [κ, Subst2.id, show ¬ j < ks.length from Nat.not_lt.mpr (hf j hj), ite_false]
    have e := Sig2.tr_subst κ t tk
    rw [hκ] at e
    rw [e, V_subst, V_subst]
    congr 1
    funext i
    simp only [Subst2.toF, κ]
    split
    · rename_i L hL
      by_cases hi : i < ks.length
      · simp only [hi, ite_true]; rfl
      · simp only [hi, ite_false]; exact h i fun h' => absurd h' hi
    · rename_i hn
      exact h i fun hi L hL => hn L (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hL])
  induction mt with
  | val => intro _ _ tk _ _ _ h _ _ hv; rwa [← flat tk (fun _ h => by simp [Sig2.rowFv] at h) h]
  | typ => intro _ _ tk _ _ _ h _ _ hv; rwa [← flat tk (fun _ h => by simp [Sig2.rowFv] at h) h]
  | rcomp => intro fo _ tk _ _ _ h _ _ hv; rwa [← flat tk fo h]
  | fct => intro fo _ tk _ _ _ h _ _ hv; rwa [← flat tk fo h]
  | @str r nr _ ih =>
    intro fo tw tk ρ₁ ρ₂ hr h v v' hv
    obtain ⟨s, s'⟩ := V_shape r hv
    refine V_of_fields r s s' nr tw.1.2 (fun l p c hac hm => ?_) fun p j hj => ?_
    · obtain ⟨x, x', hx, hx', hV⟩ := V_path p (Row2.access_tr hac) hv
      exact ⟨x, x', hx, hx', ih _ hm (Row2.RowFO_of_mem (r := r) fo hm) (Row2.WF_of_fields tw.2.2 _ hm)
        (((Row2.WK_iff _ _).mp tk).1 _ hm) hr h hV⟩
    · obtain ⟨x, x', hx, hx', hV⟩ := V_path p (Row2.tailAccess_tr hj) hv
      refine ⟨x, x', hx, hx', ?_⟩
      by_cases hjk : j < ks.length
      · obtain ⟨L, hL⟩ := tail_isRow tw (Row2.tailAccess_tailVar hj) hjk
        exact hr j hjk L hL _ _ hV
      · rw [← h j fun h' => absurd h' hjk]; exact hV

end Positive

section Hide
variable {Δ : Ctx2} {ky kx : List Kind2} {us : Nat → Ty} {vs : Nat → Tail2}

/-- **Forgetting is a conversion.** -/
theorem fgt_conv {t : Sig2} (mt : MonoR t) : t.RowFO ky.length → t.WF (ky ++ Δ) →
    (t.subst (Subst2.inst ky.length kx.length us vs)).WF (kx ++ Δ) →
    MonoR (t.subst (Subst2.inst ky.length kx.length us vs)) →
    Conv (t.subst (Subst2.inst ky.length kx.length us vs)) (t.subst (Subst2.inst ky.length kx.length us nilRows))
      (fun v w => Inh (t.subst (Subst2.inst ky.length kx.length us vs)) v ∧ w = fgtS ky.length t v) := by
  induction mt with
  | val => exact fun _ _ _ _ => .val fun v w h => h.2.symm
  | typ => exact fun _ _ _ _ => .typ fun v w h => h.2.symm
  | rcomp =>
    intro fo _ w m
    rw [inst_rows_out (rs' := vs) (rs := nilRows) fo]
    exact (Conv.refl m w).weaken fun v u h => ⟨h.2.symm, h.1⟩
  | fct =>
    intro fo _ w m
    rw [inst_rows_out (rs' := vs) (rs := nilRows) fo]
    exact (Conv.refl m w).weaken fun v u h => ⟨h.2.symm, h.1⟩
  | @str r nr _ ih =>
    intro fo tw w m
    let σ := Subst2.inst ky.length kx.length us vs
    let σ₀ := Subst2.inst ky.length kx.length us nilRows
    have nd : (r.subst σ).labels.Nodup := w.1.1
    -- a field of the target is a named one
    have named : ∀ p ∈ (r.subst σ₀).fields, ∃ c, (p.1, c) ∈ r.fields ∧ p.2 = c.subst σ₀ := by
      rintro ⟨l, s⟩ hp
      rcases Row2.mem_subst.mp hp with h | ⟨z, -, h⟩
      · exact h
      · simp only [σ₀, Subst2.inst] at h
        split at h <;> simp [nilRows, Tail2.fields, Row2.fields] at h
    have here : ∀ {l c}, (l, c) ∈ r.fields → (r.subst σ).lookup l = some (c.subst σ) := fun {l c} h =>
      Row2.lookup_of_mem nd (Row2.mem_subst.mpr (.inl ⟨c, h, rfl⟩))
    have uniq : ∀ {l c c'}, (l, c) ∈ r.fields → (l, c') ∈ r.fields → c' = c := fun h h' =>
      lookup_det (Row2.lookup_of_mem nr h) h' nr
    refine .str (fun l => ((r.subst σ).lookup l).getD (.val .int))
      (fun l a b => ∀ c, (l, c) ∈ r.fields → Inh (c.subst σ) a ∧ b = fgtS ky.length c a) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨c, hc, -⟩ := named p hp
      show (r.subst σ).lookup p.1 = _
      rw [here hc]; rfl
    · intro p hp
      obtain ⟨c, hc, e⟩ := named p hp
      rw [show ((r.subst σ).lookup p.1).getD (.val .int) = c.subst σ by rw [here hc]; rfl, e]
      refine (ih _ hc (Row2.RowFO_of_mem (r := r) fo hc) (Row2.WF_of_fields tw.2.2 _ hc)
        (Row2.WF_of_fields w.2.2 (p.1, c.subst σ) (Row2.mem_subst.mpr (.inl ⟨c, hc, rfl⟩))) ?_).weaken
        fun a b h => h c hc
      cases m with
      | str _ hm => exact hm (p.1, c.subst σ) (Row2.mem_subst.mpr (.inl ⟨c, hc, rfl⟩))
    · intro p hp
      obtain ⟨c, hc, -⟩ := named p hp
      rw [show ((r.subst σ).lookup p.1).getD (.val .int) = c.subst σ by rw [here hc]; rfl]
      exact fun a ha => ⟨fgtS ky.length c a, fun c' hc' => (uniq hc hc').symm ▸ ⟨ha, rfl⟩⟩
    · show (r.subst σ₀).tailVar = none ∨ (r.subst σ₀).tailVar = (r.subst σ).tailVar
      rw [Row2.subst_tailVar, Row2.subst_tailVar]
      cases r.tailVar with
      | none => exact .inl rfl
      | some j =>
        simp only [Option.bind_some, σ, σ₀, Subst2.inst]
        by_cases h : j < ky.length
        · left; simp [h, nilRows, Tail2.tailVar, Row2.tailVar]
        · right; simp [h]
    · rintro v _ ⟨iv, rfl⟩
      have sv : r.Shape v := Shape_sub σ iv.shape
      refine ⟨fgt_shape sv, fun l q c q' c' a h₁ h₂ ha => ?_, fun j q q' a h₁ h₂ ha => ?_⟩
      · obtain ⟨c₀, hc, -⟩ := named _ (Row2.access_mem h₂)
        obtain ⟨p, hp⟩ := Row2.access_of_lookup r tw.1.2 (Row2.lookup_of_mem nr hc)
        have e₁ := access_named σ hp
        have e₂ := access_named σ₀ hp
        rw [h₁] at e₁; rw [h₂] at e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at e₁ e₂
        obtain ⟨rfl, rfl⟩ := e₁
        obtain ⟨rfl, -⟩ := e₂
        refine ⟨fgtS ky.length c₀ a, ?_, fun c' hc' => (uniq hc hc').symm ▸ ⟨?_, rfl⟩⟩
        · show (fgtR ky.length r v).getP _ = _
          rw [fgt_access sv tw.1.2 hp, ha]; rfl
        · obtain ⟨x, hx, ix⟩ := inh_path iv h₁
          rw [ha] at hx; cases hx; exact ix
      · have hs := tailAccess_sub σ tw.1.2
        have hs₀ := tailAccess_sub σ₀ tw.1.2
        rw [h₁] at hs; rw [h₂] at hs₀
        cases hr : r.tailAccess with
        | none => rw [hr] at hs₀; simp at hs₀
        | some pj =>
          obtain ⟨p, i⟩ := pj
          rw [hr] at hs hs₀
          simp only [σ, σ₀, Subst2.inst] at hs hs₀
          by_cases h : i < ky.length
          · simp [h, nilRows, Tail2.tacc, Row2.tailAccess] at hs₀
          · simp only [h, ite_false, Tail2.tacc, Option.bind_some, Option.map_some, List.append_nil,
              Option.some.injEq, Prod.mk.injEq] at hs hs₀
            show (fgtR ky.length r v).getP _ = _
            rw [hs₀.1, fgt_tail sv tw.1.2 hr (Nat.not_lt.mp h), ← hs.1]; exact ha

/-- The reading of an abstract result's binders: any two values are related at a hidden row. -/
def topR (β : String → VRel) (ρ : REnv) (ks : List Kind2) (us : Nat → Ty) : REnv := fun i => match ks[i]? with
  | some (.row _) => fun u u' => Ev u u ∧ Ev u' u'
  | _ => (us i).toF.V β ρ

theorem topR_row {β : String → VRel} {ρ ρ' : REnv} {j : Nat} (hj : j < ky.length) {L : RowK}
    (hk : ky[j] = .row L) {u u' : ETm} (h : Ev u u) (h' : Ev u' u') :
    REnv.ext ky.length (topR β ρ' ky us) ρ j u u' := by
  have e : REnv.ext ky.length (topR β ρ' ky us) ρ j = fun u u' => Ev u u ∧ Ev u' u' := by
    unfold REnv.ext topR; rw [if_pos hj, List.getElem?_eq_getElem hj, hk]
  rw [e]; exact ⟨h, h'⟩

theorem topR_vals {β : String → VRel} (hβ : ∀ b, (β b).Vals) {ρ : REnv} (hρ : ρ.Vals) :
    (topR β ρ ky us).Vals := by
  intro i
  show VRel.Vals (topR β ρ ky us i)
  unfold topR
  split
  · exact fun _ _ h => h
  · exact fun v w h => V_vals hβ _ hρ h

variable {β : String → VRel} {ρ R' : REnv} {vs₁ vs₂ : Nat → Tail2}

/-- **What is related without the hidden rows is related with them.** -/
theorem fgt_raise (hβ : ∀ b, (β b).Vals) {t : Sig2} (mt : MonoR t) : t.RowFO ky.length → t.WK (ky ++ Δ) →
    t.WF (ky ++ Δ) → ∀ {v v' : ETm}, Inh (t.subst (Subst2.inst ky.length kx.length us vs₁)) v →
    Inh (t.subst (Subst2.inst ky.length kx.length us vs₂)) v' →
    (t.subst (Subst2.inst ky.length kx.length us nilRows)).tr.V β (REnv.ext kx.length R' ρ)
      (fgtS ky.length t v) (fgtS ky.length t v') →
    t.tr.V β (REnv.ext ky.length (topR β (REnv.ext kx.length R' ρ) ky us) ρ) v v' := by
  have flat : ∀ {t : Sig2}, MonoR t → t.RowFO ky.length → t.WK (ky ++ Δ) → t.WF (ky ++ Δ) →
      (∀ j ∈ t.rowFv, ky.length ≤ j) → ∀ {v v' : ETm},
      (t.subst (Subst2.inst ky.length kx.length us nilRows)).tr.V β (REnv.ext kx.length R' ρ) v v' →
      t.tr.V β (REnv.ext ky.length (topR β (REnv.ext kx.length R' ρ) ky us) ρ) v v' := by
    intro t mt fo tk tw hf v v' h
    rw [← V_closed (rs₁ := nilRows) (rs₂ := nilRows) tk hf nilRows] at h
    refine V_mono_FO mt fo tw tk (fun j hj L hL u u' hu => ?_) (fun i hi => ?_) h
    · simp only [REnv.ext, hj, ite_true, parR_row hj hL] at hu
      exact topR_row hj hL hu.1.1 hu.2.1.1
    · simp only [REnv.ext]
      split
      · rename_i h
        simp only [parR, topR, List.getElem?_eq_getElem h]
        cases hk : ky[i] with
        | ty => rfl
        | row L => exact absurd hk (hi h L)
      · rfl
  induction mt with
  | val => exact fun fo tk tw _ _ _ _ h => flat .val fo tk tw (fun _ h => by simp [Sig2.rowFv] at h) h
  | typ => exact fun fo tk tw _ _ _ _ h => flat .typ fo tk tw (fun _ h => by simp [Sig2.rowFv] at h) h
  | rcomp mt => exact fun fo tk tw _ _ _ _ h => flat (.rcomp mt) fo tk tw fo h
  | fct ms mt => exact fun fo tk tw _ _ _ _ h => flat (.fct ms mt) fo tk tw fo h
  | @str r nr _ ih =>
    intro fo tk tw v v' iv iv' h
    have sv : r.Shape v := Shape_sub _ iv.shape
    have sv' : r.Shape v' := Shape_sub _ iv'.shape
    refine V_of_fields r sv sv' nr tw.1.2 (fun l p c hac hm => ?_) fun p j hj => ?_
    · obtain ⟨a, ha, ia⟩ := inh_path iv (access_named _ hac)
      obtain ⟨a', ha', ia'⟩ := inh_path iv' (access_named _ hac)
      obtain ⟨b, b', hb, hb', hV⟩ := V_path p (Row2.access_tr (access_named _ hac)) h
      have e : (fgtR ky.length r v).getP p = some b := hb
      have e' : (fgtR ky.length r v').getP p = some b' := hb'
      rw [fgt_access sv tw.1.2 hac, ha] at e
      rw [fgt_access sv' tw.1.2 hac, ha'] at e'
      cases e; cases e'
      exact ⟨a, a', ha, ha', ih _ hm (Row2.RowFO_of_mem (r := r) fo hm) (((Row2.WK_iff _ _).mp tk).1 _ hm)
        (Row2.WF_of_fields tw.2.2 _ hm) ia ia' hV⟩
    · obtain ⟨a, ha⟩ := shape_tail sv tw.1.2 hj
      obtain ⟨a', ha'⟩ := shape_tail sv' tw.1.2 hj
      refine ⟨a, a', ha, ha', ?_⟩
      by_cases hjk : j < ky.length
      · obtain ⟨L, hL⟩ := tail_isRow tw (Row2.tailAccess_tailVar hj) hjk
        exact topR_row hjk hL (getP_val p iv.val ha) (getP_val p iv'.val ha')
      · have hs := tailAccess_sub (Subst2.inst ky.length kx.length us nilRows) tw.1.2
        rw [hj] at hs
        simp only [Subst2.inst, hjk, ite_false, Tail2.tacc, Option.bind_some, Option.map_some,
          List.append_nil] at hs
        obtain ⟨b, b', hb, hb', hV⟩ := V_path p (Row2.tailAccess_tr hs) h
        have e : (fgtR ky.length r v).getP p = some b := hb
        have e' : (fgtR ky.length r v').getP p = some b' := hb'
        rw [fgt_tail sv tw.1.2 hj (Nat.not_lt.mp hjk), ha] at e
        rw [fgt_tail sv' tw.1.2 hj (Nat.not_lt.mp hjk), ha'] at e'
        cases e; cases e'
        rw [rigid_env (ks' := kx) (R' := R') hjk]; exact hV
end Hide

/-! ## Under the result's binders -/

section Ren
variable (f : Nat → Nat)

theorem access_ren (l : Label) : ∀ r : Row2, (r.rename f).access l = (r.access l).map fun e => (e.1, e.2.rename f)
  | .nil => rfl
  | .cons k c r => by
      simp only [Row2.rename, Row2.access]
      split
      · rfl
      · split
        · rfl
        · exact access_ren l r
  | .tail (.var _) => rfl
  | .tail (.nest r) => by
      simp only [Row2.rename, Tail2.rename, Row2.access, access_ren l r, Option.map_map]; rfl

theorem tailAccess_ren : ∀ r : Row2, (r.rename f).tailAccess = r.tailAccess.map fun e => (e.1, f e.2)
  | .nil => rfl
  | .cons k c r => by
      simp only [Row2.rename, Row2.tailAccess]
      split
      · rfl
      · exact tailAccess_ren r
  | .tail (.var _) => rfl
  | .tail (.nest r) => by
      simp only [Row2.rename, Tail2.rename, Row2.tailAccess, tailAccess_ren r, Option.map_map]; rfl

theorem shape_ren : ∀ {r : Row2} {w : ETm}, r.Shape w → (r.rename f).Shape w
  | .nil, _, h => h
  | .cons _ _ r, _, ⟨a, w, e, h⟩ => ⟨a, w, e, shape_ren (r := r) h⟩
  | .tail (.var _), _, h => h
  | .tail (.nest r), _, ⟨a, e, h⟩ => ⟨a, e, shape_ren (r := r) h⟩

theorem lookup_ren (l : Label) (r : Row2) : (r.rename f).lookup l = (r.lookup l).map (·.rename f) := by
  unfold Row2.lookup
  rw [Row2.rename_fields]
  induction r.fields with
  | nil => rfl
  | cons p fs ih =>
    obtain ⟨k, c⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact ih

/-- Renaming a signature composes its reading. -/
theorem V_renS (β : String → VRel) (ρ : REnv) (s : Sig2) :
    (s.rename f).tr.V β ρ = s.tr.V β fun i => ρ (f i) := by
  rw [Sig2.tr_rename, V_subst]; rfl

theorem shape_unren : ∀ {r : Row2} {w : ETm}, (r.rename f).Shape w → r.Shape w
  | .nil, _, h => h
  | .cons _ _ r, _, ⟨a, w, e, h⟩ => ⟨a, w, e, shape_unren (r := r) h⟩
  | .tail (.var _), _, h => h
  | .tail (.nest r), _, ⟨a, e, h⟩ => ⟨a, e, shape_unren (r := r) h⟩

theorem Inh.ren {s : Sig2} {v : ETm} (h : Inh (s.rename f) v) : Inh s v := by
  have go : ∀ (N : Nat) {s : Sig2} {v : ETm}, s.ssz < N → Inh (s.rename f) v → Inh s v := by
    intro N
    induction N with
    | zero => intro s v h; omega
    | succ N ih =>
      intro s v hN h
      by_cases hs : ∃ r, s = .str r
      · obtain ⟨r, rfl⟩ := hs
        have h : Inh (.str (r.rename f)) v := h
        have F : ∀ l q c, r.access l = some (q, c) → ∃ a, v.getP q = some a ∧ Inh c a := fun l q c hac => by
          obtain ⟨a, ha, ia⟩ := inh_path h (l := l) (q := q) (c := c.rename f) (by rw [access_ren, hac]; rfl)
          have := (Row2.fields_bound r _ (Row2.access_mem hac)).2
          simp only [Sig2.ssz] at hN this
          exact ⟨a, ha, ih (by omega) ia⟩
        refine .str h.val (shape_unren f h.shape) (fun l q c hac => ?_) (fun l q c a hac ha => ?_) fun q j hj =>
          inh_tail h (q := q) (j := f j) (by rw [tailAccess_ren, hj]; rfl)
        · obtain ⟨a, ha, -⟩ := F l q c hac; exact ⟨a, ha⟩
        · obtain ⟨b, hb, ib⟩ := F l q c hac; rw [ha] at hb; cases hb; exact ib
      · refine .leaf (fun r e => hs ⟨r, e⟩) (fun s' x' e => ?_) h.val
        subst e
        cases h with
        | leaf _ h _ => exact h _ _ rfl
  exact go _ (Nat.lt_succ_self _) h

theorem Tot.ren {s : Sig2} {g : Fn} (h : Tot s g) : Tot (s.rename f) g := fun v hv => h v (hv.ren f)

/-- Conversions do not look at variables. -/
theorem Conv.ren {s t : Sig2} {g : Fn} (h : Conv s t g) : Conv (s.rename f) (t.rename f) g := by
  have z : Ren.lift f 0 = f := by funext i; simp [Ren.lift]
  induction h with
  | val e => exact .val e
  | typ e => exact .typ e
  | rcomp _ ta _ tb e ih₁ ih₂ =>
    exact .rcomp ih₁ (ta.ren f) ih₂ (tb.ren f) fun v w k => (e v w k).imp id fun ⟨h, h'⟩ => ⟨by rw [h], h'⟩
  | @fct s x s' x' _ _ _ _ _ td tc e ih₁ ih₂ =>
    simp only [Sig2.rename, ASig2.rename, List.length_nil, z]
    exact .fct ih₁ ih₂ (td.ren f) (tc.ren f) e
  | @str r r' _ cs gl hl hc ht tl e ih =>
    have back : ∀ p ∈ (r'.rename f).fields, ∃ q ∈ r'.fields, p = (q.1, q.2.rename f) := fun p hp => by
      rw [Row2.rename_fields] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, hq, rfl⟩
    refine .str (fun l => (cs l).rename f) gl (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) ?_ fun v w k => ?_
    · obtain ⟨q, hq, rfl⟩ := back p hp
      show (r.rename f).lookup q.1 = _
      rw [lookup_ren, hl q hq]; rfl
    · obtain ⟨q, hq, rfl⟩ := back p hp; exact ih q hq
    · obtain ⟨q, hq, rfl⟩ := back p hp; exact (ht q hq).ren f
    · show (r'.rename f).tailVar = none ∨ (r'.rename f).tailVar = (r.rename f).tailVar
      rw [Row2.rename_tailVar, Row2.rename_tailVar]
      rcases tl with e | e
      · left; rw [e]; rfl
      · right; rw [e]
    · obtain ⟨sh, fl, tf⟩ := e v w k
      refine ⟨shape_ren f sh, fun l q c q' c' a h₁ h₂ ha => ?_, fun j q q' a h₁ h₂ ha => ?_⟩
      · rw [access_ren] at h₁ h₂
        obtain ⟨⟨q₁, c₁⟩, g₁, e₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨⟨q₂, c₂⟩, g₂, e₂⟩ := Option.map_eq_some_iff.mp h₂
        cases e₁; cases e₂
        exact fl _ _ _ _ _ _ g₁ g₂ ha
      · rw [tailAccess_ren] at h₁ h₂
        obtain ⟨⟨q₁, j₁⟩, g₁, e₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨⟨q₂, j₂⟩, g₂, e₂⟩ := Option.map_eq_some_iff.mp h₂
        cases e₁
        simp only [Prod.mk.injEq] at e₂
        obtain ⟨rfl, -⟩ := e₂
        have : j₂ = j₁ := by
          rcases tl with e | e
          · rw [Row2.tailAccess_tailVar g₂] at e; cases e
          · rw [Row2.tailAccess_tailVar g₂, Row2.tailAccess_tailVar g₁] at e; exact Option.some.inj e
        subst this
        exact tf _ _ _ _ g₁ g₂ ha

theorem FromRec.ren {rA : Row2} {w : Tail2} {a u : ETm} (h : FromRec rA w a u) :
    FromRec (rA.rename f) (w.rename f) a u := by
  have ha : ∀ l, (w.rename f).acc l = (w.acc l).map fun e => (e.1, e.2.rename f) := fun l => by
    cases w with | var => rfl | nest r => exact access_ren f l r
  have ht : (w.rename f).tacc = w.tacc.map fun e => (e.1, f e.2) := by
    cases w with | var => rfl | nest r => exact tailAccess_ren f r
  refine ⟨fun l p W hW => ?_, fun p π hπ => ?_⟩
  · rw [ha] at hW
    obtain ⟨⟨p₁, W₁⟩, g, e⟩ := Option.map_eq_some_iff.mp hW
    cases e
    obtain ⟨pA, A, x, b, k, r₁, c, t, hx, hb, hk⟩ := h.1 l _ _ g
    exact ⟨pA, _, x, b, k, by rw [access_ren, r₁]; rfl, c.ren f, t.ren f, hx, hb, hk⟩
  · rw [ht] at hπ
    obtain ⟨⟨p₁, π₁⟩, g, e⟩ := Option.map_eq_some_iff.mp hπ
    cases e
    obtain ⟨pA, x, r₁, hx, hu⟩ := h.2 _ _ g
    exact ⟨pA, x, by rw [tailAccess_ren, r₁]; rfl, hx, hu⟩

end Ren

/-- A reading of a row, under more binders. -/
theorem RowR.weaken {β : String → VRel} {ρ : REnv} {Δ : Ctx2} (kx : List Kind2) (R₀ : REnv) {w₁ w₂ : Tail2}
    {u u' : ETm} (h : RowR β ρ Δ w₁ w₂ u u') :
    RowR β (REnv.ext kx.length R₀ ρ) (kx ++ Δ) (w₁.shift kx.length) (w₂.shift kx.length) u u' := by
  have sh : ∀ {w : Tail2} {u : ETm}, w.Shape u → (w.shift kx.length).Shape u := fun {w u} h => by
    cases w with | var => exact h | nest r => exact shape_ren _ (r := r) h
  obtain ⟨⟨e, s⟩, ⟨e', s'⟩, rA, a, a', wA, hA, f, f'⟩ := h
  refine ⟨⟨e, sh s⟩, ⟨e', sh s'⟩, rA.rename (· + kx.length), a, a',
    Sig2.WF_rename (Ctx2.RenOk.shift Δ kx) (.str rA) wA, ?_, f.ren _, f'.ren _⟩
  have := V_renS (· + kx.length) β (REnv.ext kx.length R₀ ρ) (.str rA)
  simp only [Sig2.rename] at this
  rw [this]
  have e : (fun i => REnv.ext kx.length R₀ ρ (i + kx.length)) = ρ := by
    funext i; simp only [REnv.ext, show ¬ i + kx.length < kx.length by omega, ite_false, Nat.add_sub_cancel]
  rw [e]; exact hA

/-- The functor's result, with the parameters `ks` next to its own binders `kx` and not above them. -/
theorem pull_V {β : String → VRel} {Γ : Ctx2} {ks ks' kx : List Kind2} {ts : Nat → Ty} {rs₁ rs₂ : Nat → Tail2}
    {ρ R' R₀ : REnv} {C : Sig2} (mC : MonoR C) (ck : C.WK (kx ++ (ks ++ Γ))) (cw : C.WF (kx ++ (ks ++ Γ)))
    (fo : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = []) {q q' : ETm}
    (h : C.tr.V β (REnv.ext kx.length R₀ (REnv.ext ks.length
      (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ)) q q') :
    (C.rename (pull kx.length ks.length ks'.length)).tr.V β (REnv.ext ks.length
      (parR β (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ)) (kx ++ (ks' ++ Γ)) ks
        (fun i => (ts i).shift kx.length) (fun i => (rs₁ i).shift kx.length)
        (fun i => (rs₂ i).shift kx.length)) (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ))) q q' := by
  have hπ : Ctx2.RenOk (pull kx.length ks.length ks'.length) (kx ++ (ks ++ Γ)) (ks ++ (kx ++ (ks' ++ Γ))) :=
    pull_renOk
  have key : C.tr.V β (REnv.ext kx.length R₀ (REnv.ext ks.length
      (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂) ρ)) =
      (C.rename (pull kx.length ks.length ks'.length)).tr.V β (REnv.ext ks.length
        (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts rs₁ rs₂)
        (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ))) := by
    rw [V_renS]
    congr 1
    funext i
    simp only [REnv.ext, pull]
    by_cases h₁ : i < kx.length
    · simp only [h₁, ite_true, show ¬ i + ks.length < ks.length by omega, ite_false, Nat.add_sub_cancel]
    · by_cases h₂ : i < kx.length + ks.length
      · simp [h₁, h₂, show i - kx.length < ks.length by omega]
      · simp only [h₁, h₂, ite_false, show ¬ i - kx.length < ks.length by omega,
          show ¬ i + ks'.length < ks.length by omega, show ¬ i + ks'.length - ks.length < kx.length by omega,
          show ¬ i + ks'.length - ks.length - kx.length < ks'.length by omega]
        congr 1; omega
  rw [key] at h
  rcases fo with fo | rfl
  case inr =>
    have e₁ : (fun i => (ts i).shift ([] : List Kind2).length) = ts := by
      funext i; simp only [List.length_nil, Ty.shift, Nat.add_zero]; rw [Ty.rename_eq_subst]; exact Ty.subst_var _
    have e₂ : ∀ rs : Nat → Tail2, (fun i => (rs i).shift ([] : List Kind2).length) = rs := fun rs => by
      funext i
      simp only [List.length_nil, Tail2.shift, Nat.add_zero]; rw [Tail2.rename_eq_subst]; exact Tail2.subst_id _
    rw [e₁, e₂, e₂]
    simp only [List.length_nil, ext_zero, List.nil_append] at h ⊢
    exact h
  refine V_mono_FO (Γ := kx ++ (ks' ++ Γ)) (mC.rename _) fo (Sig2.WF_rename hπ C cw) (Sig2.WK_rename hπ C ck)
    (fun j hj L hL u u' hu => ?_) (fun i hi => ?_) h
  · simp only [REnv.ext, hj, ite_true, parR_row hj hL] at hu ⊢
    exact hu.weaken kx R₀
  · by_cases h : i < ks.length
    · have e : ∀ L, ks[i] ≠ .row L := hi h
      simp only [REnv.ext, h, ite_true, parR, List.getElem?_eq_getElem h]
      cases hk : ks[i] with
      | row L => exact absurd hk (e L)
      | ty =>
        show (ts i).toF.V β _ = ((ts i).rename (· + kx.length)).toF.V β _
        rw [Ty.toF_rename, V_subst]
        congr 1; funext i
        show _ = REnv.ext kx.length R₀ _ (i + kx.length)
        simp only [REnv.ext, show ¬ i + kx.length < kx.length by omega, ite_false, Nat.add_sub_cancel]
    · simp [REnv.ext, h]

/-! ## The theorem -/

theorem RowsOk.shift {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} (h : RowsOk Δ ks ts rs)
    (kx : List Kind2) : RowsOk (kx ++ Δ) ks (fun i => (ts i).shift kx.length) fun i => (rs i).shift kx.length := by
  have r := Ctx2.RenOk.shift Δ kx
  refine ⟨fun i hi hk => Ty.WK_rename r _ (h.tys i hi hk), fun i hi L hk => Tail2.FitsK_rename r (h.fits i hi L hk),
    fun i hi L hk => ⟨Tail2.WK_rename r _ (h.wf i hi L hk).1, Tail2.WF_rename r _ (h.wf i hi L hk).2⟩,
    fun i p hp => ?_⟩
  simp only [Tail2.shift, Tail2.rename_fields] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (h.mono i q hq).rename _

theorem RowsOk.nil {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} (h : RowsOk Δ ks ts rs) :
    RowsOk Δ ks ts nilRows :=
  ⟨h.tys, fun _ _ _ _ => nil_fits _ _, fun _ _ _ _ => ⟨trivial, trivial⟩, fun _ p hp => by
    simp [nilRows, Tail2.fields, Row2.fields] at hp⟩

/-- `c` is the checker's coercion for `∃kx. a ≤ ∃ky. b` that hides `us` and `vs`. When the two are equal it is the
identity, which hides the variables themselves. -/
def Hides (Δ : Ctx2) (kx : List Kind2) (a : Sig2) (ky : List Kind2) (b : Sig2) (us : Nat → Ty)
    (vs : Nat → Tail2) (c : Tm) : Prop :=
  SealInst Δ kx a ky b us vs c ∨ (kx = ky ∧ a = b ∧
    b.subst (Subst2.inst ky.length kx.length us vs) = b ∧ c.erase = .lam (.var 0))

/-- What such a coercion does to packages. -/
theorem Hides.fn {Δ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {us : Nat → Ty} {vs : Nat → Tail2} {c : Tm}
    (h : Hides Δ kx a ky b us vs c) (ma : MonoR a) (ak : a.WK (kx ++ Δ)) (aw : a.WF (kx ++ Δ))
    (d : Sub2 (kx ++ Δ) a (b.subst (Subst2.inst ky.length kx.length us vs)))
    (mb : MonoR (b.subst (Subst2.inst ky.length kx.length us vs)))
    (bk : (b.subst (Subst2.inst ky.length kx.length us vs)).WK (kx ++ Δ))
    (bw : (b.subst (Subst2.inst ky.length kx.length us vs)).WF (kx ++ Δ)) :
    ∃ k : Fn, Conv a (b.subst (Subst2.inst ky.length kx.length us vs)) k ∧ Tot a k ∧
      (∀ γ, c.erase.sub γ = c.erase) ∧ ∀ q e, k q e → Ev (.app c.erase (.pack q)) (.pack e) := by
  rcases h with ⟨_, _, k, hk, r⟩ | ⟨rfl, rfl, e, r⟩
  · obtain ⟨D, T⟩ := cfns_convR _ ma mb ak aw bk bw d hk
    have cl := gen_closed ak bk hk
    refine ⟨_, D, T, fun γ => by rw [r]; simp only [ETm.sub, cl, ETm.up], fun q e ⟨iq, h⟩ => ?_⟩
    rw [r, lam_ev (.pack iq.val)]
    simp only [ETm.sub1, ETm.sub, cl, ETm.cons]
    refine .unpack (.pack iq.val) ?_
    simp only [ETm.sub1, ETm.sub, cl, ETm.cons, ETm.up]
    exact .pack h
  · rw [e]
    refine ⟨_, Conv.refl ma aw, idR_tot _, fun γ => by rw [r]; rfl, fun q e ⟨h, iq⟩ => ?_⟩
    subst h
    rw [r]; exact (id_ev (.pack iq.val)).mpr rfl

/-- `c` is the coercion for `∀ks. s → ∃kx. C ≤ ∀ks'. s' → ∃ky. C'` that instantiates `ks` by `ts` and `rs`, and
hides `us` and `vs`. -/
def FctInstEx (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (kx : List Kind2) (C : Sig2) (ks' : List Kind2) (s' : Sig2)
    (ky : List Kind2) (C' : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) (us : Nat → Ty) (vs : Nat → Tail2)
    (c : Tm) : Prop :=
  ∃ (K : Nat) (m₀ : LV K) (cd cc : Tm),
    (cfns m₀).c (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) = some cd ∧
    Hides (ks' ++ Γ) kx (C.subst ((Subst2.inst ks.length ks'.length ts rs).lift kx.length)) ky C' us vs cc ∧
    c.erase = .lam (.tlam (.lam (.app cc.erase (.app (.tapp (.var 1)) (.app cd.erase (.var 0))))))

/-- **The choice of rows cannot be observed, also when the result is abstract.** Two coercions for
`∀ks. s → ∃kx. C ≤ ∀ks'. s' → ∃ky. C'` take related functors to related functors: they may put different rows for
`ks`, and hide different rows behind `ky`. The types are the same for both, as they are read off the
argument and the result (`TyRooted`). -/
theorem fct_coherent_ex {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {ts us : Nat → Ty}
    {rs₁ rs₂ vs₁ vs₂ : Nat → Tail2} {c₁ c₂ : Tm} (ms : MonoR s) (mC : MonoR C) (ms' : MonoR s') (mC' : MonoR C')
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (fC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (fC' : C'.RowFO ky.length)
    (o₁ : RowsOk (ks' ++ Γ) ks ts rs₁) (o₂ : RowsOk (ks' ++ Γ) ks ts rs₂)
    (p₁ : RowsOk (kx ++ (ks' ++ Γ)) ky us vs₁) (p₂ : RowsOk (kx ++ (ks' ++ Γ)) ky us vs₂)
    (b₁ : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs₁)) ∧
      Sub2 (kx ++ (ks' ++ Γ)) (C.subst ((Subst2.inst ks.length ks'.length ts rs₁).lift kx.length))
        (C'.subst (Subst2.inst ky.length kx.length us vs₁)))
    (b₂ : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs₂)) ∧
      Sub2 (kx ++ (ks' ++ Γ)) (C.subst ((Subst2.inst ks.length ks'.length ts rs₂).lift kx.length))
        (C'.subst (Subst2.inst ky.length kx.length us vs₂)))
    (h₁ : FctInstEx Γ ks s kx C ks' s' ky C' ts rs₁ us vs₁ c₁)
    (h₂ : FctInstEx Γ ks s kx C ks' s' ky C' ts rs₂ us vs₂ c₂)
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : (Sig2.fct ks s (.ex kx C)).tr.V β ρ v v') :
    (Sig2.fct ks' s' (.ex ky C')).tr.E β ρ (.app c₁.erase v) (.app c₂.erase v') := by
  obtain ⟨_, _, d₁, e₁, hd₁, he₁, r₁⟩ := h₁
  obtain ⟨_, _, d₂, e₂, hd₂, he₂, r₂⟩ := h₂
  -- the domain
  obtain ⟨sm₁, sk₁, sw₁⟩ := good_instR o₁.tys o₁.fits.lacks o₁.wf o₁.mono ms fk.1 fw.2.1
  obtain ⟨sm₂, sk₂, sw₂⟩ := good_instR o₂.tys o₂.fits.lacks o₂.wf o₂.mono ms fk.1 fw.2.1
  obtain ⟨D₁, T₁⟩ := cfns_convR _ ms' sm₁ gk.1 gw.2.1 sk₁ sw₁ b₁.1 hd₁
  obtain ⟨D₂, T₂⟩ := cfns_convR _ ms' sm₂ gk.1 gw.2.1 sk₂ sw₂ b₂.1 hd₂
  have kd₁ := gen_closed gk.1 sk₁ hd₁
  have kd₂ := gen_closed gk.1 sk₂ hd₂
  -- the result, with the parameters next to its own binders
  have hπ : Ctx2.RenOk (pull kx.length ks.length ks'.length) (kx ++ (ks ++ Γ)) (ks ++ (kx ++ (ks' ++ Γ))) :=
    pull_renOk
  have ck : C.WK (kx ++ (ks ++ Γ)) := fk.2
  have cw : C.WF (kx ++ (ks ++ Γ)) := fw.2.2.2
  have mD := mC.rename (pull kx.length ks.length ks'.length)
  have dk := Sig2.WK_rename hπ C ck
  have dw := Sig2.WF_rename hπ C cw
  have q₁ := o₁.shift kx
  have q₂ := o₂.shift kx
  have g₁ := good_instR (Γ := kx ++ (ks' ++ Γ)) (ks' := []) q₁.tys q₁.fits.lacks q₁.wf q₁.mono mD dk dw
  have g₂ := good_instR (Γ := kx ++ (ks' ++ Γ)) (ks' := []) q₂.tys q₂.fits.lacks q₂.wf q₂.mono mD dk dw
  have cod₁ := b₁.2
  have cod₂ := b₂.2
  rw [← pull_inst] at he₁ he₂ cod₁ cod₂
  -- the common target, without the hidden rows
  have ck' : C'.WK (ky ++ (ks' ++ Γ)) := gk.2
  have cw' : C'.WF (ky ++ (ks' ++ Γ)) := gw.2.2.2
  obtain ⟨jm₁, jk₁, jw₁⟩ := good_instR p₁.tys p₁.fits.lacks p₁.wf p₁.mono mC' ck' cw'
  obtain ⟨jm₂, jk₂, jw₂⟩ := good_instR p₂.tys p₂.fits.lacks p₂.wf p₂.mono mC' ck' cw'
  obtain ⟨-, -, tw⟩ := good_instR p₁.nil.tys p₁.nil.fits.lacks p₁.nil.wf p₁.nil.mono mC' ck' cw'
  obtain ⟨k₁, E₁, U₁, ke₁, run₁⟩ := he₁.fn g₁.1 g₁.2.1 g₁.2.2 cod₁ jm₁ jk₁ jw₁
  obtain ⟨k₂, E₂, U₂, ke₂, run₂⟩ := he₂.fn g₂.1 g₂.2.1 g₂.2.2 cod₂ jm₂ jk₂ jw₂
  have F₁ := E₁.comp jm₁ (fgt_conv mC' fC' cw' jw₁ jm₁) g₁.2.2 jw₁ tw
  have F₂ := E₂.comp jm₂ (fgt_conv mC' fC' cw' jw₂ jm₂) g₂.2.2 jw₂ tw
  obtain ⟨vv, vv'⟩ := V_vals hβ _ hρ hv
  rw [r₁, r₂]
  refine ⟨_, _, fct_ev kd₁ ke₁ vv, fct_ev kd₂ ke₂ vv', _, _, rfl, rfl, fun R' hR' => ?_⟩
  refine ⟨_, _, .lam, .lam, _, _, rfl, rfl, fun y y' hy => ?_⟩
  have hρ' : (REnv.ext ks'.length R' ρ).Vals := hR'.ext hρ
  obtain ⟨z, iz, hz⟩ := T₁ y (Inh.l hβ hρ' hy)
  obtain ⟨z', iz', hz'⟩ := T₂ y' (Inh.r hβ hρ' hy)
  have hZ := (rel_both hβ hρ hR' o₁.mono o₂.mono (fun i hi L hk => (o₁.wf i hi L hk).2)
    (fun i hi L hk => (o₂.wf i hi L hk).2) ms fk.1 fw.2.1 sw₁ sw₂).1 gw.2.1 D₁ T₁ D₂ T₂ hy ⟨iz, hz⟩ ⟨iz', hz'⟩
  obtain ⟨b, b', rfl, rfl, hb⟩ := hv
  have res : ∀ {r₁ r₂ : Nat → Tail2} {z z' : ETm},
      s.tr.V β (REnv.ext ks.length (parR β (REnv.ext ks'.length R' ρ) (ks' ++ Γ) ks ts r₁ r₂) ρ) z z' →
      ∃ g g' q q', Ev b (.lam g) ∧ Ev b' (.lam g') ∧ Ev (g.sub1 z) (.pack q) ∧ Ev (g'.sub1 z') (.pack q') ∧
        ∃ R₀ : REnv, R₀.Vals ∧ (C.rename (pull kx.length ks.length ks'.length)).tr.V β (REnv.ext ks.length
          (parR β (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ)) (kx ++ (ks' ++ Γ)) ks
            (fun i => (ts i).shift kx.length) (fun i => (r₁ i).shift kx.length)
            (fun i => (r₂ i).shift kx.length)) (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ))) q q' := by
    intro r₁ r₂ z z' hz
    obtain ⟨_, _, f₁, f₂, g, g', rfl, rfl, hg⟩ := hb _ (parR_vals (Δ := ks' ++ Γ) (ks := ks) (ts := ts)
      (rs₁ := r₁) (rs₂ := r₂) hβ hρ')
    obtain ⟨_, _, a₁, a₂, q, q', rfl, rfl, R₀, h₀, hq⟩ := hg z z' hz
    exact ⟨g, g', q, q', f₁, f₂, a₁, a₂, R₀, h₀, pull_V mC ck cw fC hq⟩
  obtain ⟨g, g', q, q', f₁, f₂, a₁, a₂, R₀, h₀, hq⟩ := res hZ
  have hρx : (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ)).Vals := h₀.ext hρ'
  have ez := ext_zero REnv.none (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ))
  have wr₁ := fun i hi L hk => (q₁.wf i hi L hk).2
  have wr₂ := fun i hi L hk => (q₂.wf i hi L hk).2
  obtain ⟨in₁, in₂⟩ := side (ks' := []) (Γ := kx ++ (ks' ++ Γ)) hβ hρx REnv.none_vals wr₁ wr₂ mD dw (q := q) (q' := q')
    (by rw [List.length_nil, ez]; exact hq)
  have step : ∀ {cc cd w y z g q e : ETm}, (∀ γ, cd.sub γ = cd) → (∀ γ, cc.sub γ = cc) →
      Ev (.app cd y) z → Ev w (.lam g) → Ev (g.sub1 z) (.pack q) → Ev q q → Ev (.app cc (.pack q)) (.pack e) →
      Ev ((ETm.app cc (.app (.tapp ((ETm.tlam w).ren (· + 1))) (.app cd (.var 0)))).sub1 y) (.pack e) := by
    intro cc cd w y z g q e hd hc hz hw hg qv he
    refine body_ev hd hc ?_
    cases he with
    | app k₁ k₂ k₃ =>
    cases (Ev.pack qv).det k₂
    exact .app k₁ (.app (.tapp .tlam hw) hz hg) k₃
  obtain ⟨e, he⟩ := U₁ q in₁
  obtain ⟨e', he'⟩ := U₂ q' in₂
  have ie := E₁.inh U₁ g₁.2.2 jw₁ in₁ he
  have ie' := E₂.inh U₂ g₂.2.2 jw₂ in₂ he'
  refine ⟨_, _, step kd₁ ke₁ hz f₁ a₁ in₁.val (run₁ _ _ he), step kd₂ ke₂ hz' f₂ a₂ in₂.val (run₂ _ _ he'), _, _,
    rfl, rfl, topR β (REnv.ext kx.length R₀ (REnv.ext ks'.length R' ρ)) ky us, topR_vals hβ hρx, ?_⟩
  refine fgt_raise hβ mC' fC' ck' cw' ie ie' ?_
  have := (rel_both (ks' := []) (Γ := kx ++ (ks' ++ Γ)) hβ hρx REnv.none_vals q₁.mono q₂.mono wr₁ wr₂ mD dk dw g₁.2.2
    g₂.2.2).2 tw F₁ F₂ (q := q) (q' := q') (by rw [List.length_nil, ez]; exact hq) ⟨e, he, ie, rfl⟩ ⟨e', he', ie', rfl⟩
  rw [List.length_nil, ez] at this
  exact this

/-! ## The checker's own coercions -/

/-- The checker's coercion between abstract signatures hides some types and rows, which fit. -/
theorem cfns_hides {K : Nat} {m₀ : LV K} {Δ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {c : Tm}
    (ak : a.WK (kx ++ Δ)) (aw : a.WF (kx ++ Δ)) (h : (cfns m₀).cA Δ (.ex kx a) (.ex ky b) = some c) :
    ∃ us vs, Hides Δ kx a ky b us vs c ∧ Subst2.WitSpec (kx ++ Δ) ky us vs := by
  rw [cfns] at h
  simp only [cAS] at h
  split at h
  · rename_i e
    have e := beqA_eq e
    simp only [ASig2.ex.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [Option.some.injEq] at h
    exact ⟨Ty.var, Tail2.var, .inr ⟨rfl, rfl, by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id],
      by rw [← h]; rfl⟩, Subst2.WitSpec.self Δ kx⟩
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i us vs hp
  split at h
  case h_2 => cases h
  rename_i k hk
  simp only [Option.some.injEq] at h
  exact ⟨us, vs, .inl ⟨_, _, k, hk, by rw [← h]; rfl⟩,
    (firstOk_good ak aw (Option.filter_eq_some_iff.mp hp).1).spec (witFitsB_sound (pickEx_spec hp).2.1)⟩

/-- **The official coercion between functors is one of those `fct_coherent_ex` compares.** -/
theorem coeT_fctInstEx {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {c : Tm}
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hne : Sig2.fct ks s (.ex kx C) ≠ .fct ks' s' (.ex ky C'))
    (h : coeT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = some c) :
    ∃ ts rs us vs, FctInstEx Γ ks s kx C ks' s' ky C' ts rs us vs c ∧ Subst2.WitSpec (ks' ++ Γ) ks ts rs ∧
      Subst2.WitSpec (kx ++ (ks' ++ Γ)) ky us vs := by
  simp only [coeT] at h
  rw [cfns] at h
  simp only [cS, hne, ite_false] at h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i ts rs hp
  split at h
  case h_2 => cases h
  rename_i cd cc hd hc
  simp only [Option.some.injEq] at h
  have w : Subst2.WitSpec (ks' ++ Γ) ks ts rs :=
    (firstOk_good gk.1 gw.2.1 (Option.filter_eq_some_iff.mp hp).1).spec (witFitsB_sound (pickFct_spec hp).2.1)
  have ck := ASig2.WK_subst w.ok.1 (.ex kx C) fk.2
  have cw := ASig2.WF_subst w.ok.1 (.ex kx C) fk.2 fw.2.2
  obtain ⟨us, vs, hh, w'⟩ := cfns_hides ck cw.2 hc
  exact ⟨ts, rs, us, vs, ⟨_, _, cd, cc, hd, hh, by rw [← h]; rfl⟩, w, w'⟩

/-! ## The checker's own coercions (2026-12-24)

The rows that the checker chooses have no binders inside either (`RowsMono.lean`), so the theorems above are about
its own coercions, with no condition on the rows it finds. -/

theorem RowsOk.of_spec {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (w : Subst2.WitSpec Δ ks ts rs) (m : ∀ i, ∀ p ∈ (rs i).fields, p.2.Mono) : RowsOk Δ ks ts rs :=
  ⟨fun i hi hk => by have := w.1 i hi; rw [hk] at this; exact this, w.2,
    fun i hi L hk => by have := w.1 i hi; rw [hk] at this; exact ⟨this.1, this.2.1⟩, fun i p hp => .of (m i p hp)⟩

theorem cfns_hides_ok {K : Nat} {m₀ : LV K} {Δ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {c : Tm}
    (ma : a.Mono) (mb : b.Mono) (ak : a.WK (kx ++ Δ)) (aw : a.WF (kx ++ Δ)) (bk : b.WK (ky ++ Δ))
    (bw : (ASig2.ex ky b).WF Δ) (ty : TyRooted ky b) (at_ : (ASig2.ex kx a).tl maxLv ≤ K)
    (bt : (ASig2.ex ky b).tl maxLv ≤ K) (hs : ASub2 Δ (.ex kx a) (.ex ky b))
    (h : (cfns m₀).cA Δ (.ex kx a) (.ex ky b) = some c) :
    ∃ us vs, Hides Δ kx a ky b us vs c ∧ RowsOk (kx ++ Δ) ky us vs ∧
      Sub2 (kx ++ Δ) a (b.subst (Subst2.inst ky.length kx.length us vs)) := by
  rw [cfns] at h
  simp only [cAS] at h
  split at h
  · rename_i e
    have e := beqA_eq e
    simp only [ASig2.ex.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [Option.some.injEq] at h
    exact ⟨Ty.var, Tail2.var, .inr ⟨rfl, rfl, by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id],
      by rw [← h]; rfl⟩,
      .of_spec (Subst2.WitSpec.self Δ kx) (fun i p hp => by simp [Tail2.fields] at hp),
      by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact Sub2.refl _ _⟩
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i us vs hp
  split at h
  case h_2 => cases h
  rename_i k hk
  simp only [Option.some.injEq] at h
  have hf := (Option.filter_eq_some_iff.mp hp).1
  exact ⟨us, vs, .inl ⟨_, _, k, hk, by rw [← h]; rfl⟩,
    .of_spec ((firstOk_good ak aw hf).spec (witFitsB_sound (pickEx_spec hp).2.1))
      ((ex_pick rfl ma mb ak aw bk bw ty at_ bt hs).2 _ hf).mono, (fns_sound _).1 _ _ _ (pickEx_spec hp).2.2⟩

/-- **The rows of the official coercion between functors** have no binders inside. So `fct_coherent_ex` compares
it with the coercion for any other choice of such rows. -/
theorem coeT_rowsOk {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {c : Tm}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (hne : Sig2.fct ks s (.ex kx C) ≠ .fct ks' s' (.ex ky C'))
    (h : coeT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = some c) :
    ∃ ts rs us vs, FctInstEx Γ ks s kx C ks' s' ky C' ts rs us vs c ∧ RowsOk (ks' ++ Γ) ks ts rs ∧
      RowsOk (kx ++ (ks' ++ Γ)) ky us vs ∧
      Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
      Sub2 (kx ++ (ks' ++ Γ)) (C.subst ((Subst2.inst ks.length ks'.length ts rs).lift kx.length))
        (C'.subst (Subst2.inst ky.length kx.length us vs)) := by
  simp only [coeT] at h
  rw [cfns] at h
  simp only [cS, hne, ite_false] at h
  split at h
  case isFalse => cases h
  split at h
  · cases h
  rename_i ts rs hp
  split at h
  case h_2 => cases h
  rename_i cd cc hd hc
  simp only [Option.some.injEq] at h
  have hf := (Option.filter_eq_some_iff.mp hp).1
  obtain ⟨-, fit, dom, cod⟩ := pickFct_spec hp
  have w : Subst2.WitSpec (ks' ++ Γ) ks ts rs := (firstOk_good gk.1 gw.2.1 hf).spec (witFitsB_sound fit)
  have hs : Sub2 Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) :=
    Sub2.fct_of ts rs w.2 ((fns_sound _).1 _ _ _ dom) ((fns_sound _).2 _ _ _ cod)
  have rm := (fct_pick rfl hne (Nat.le_max_left _ _) (Nat.le_max_right _ _) ms mC ms' mC' fk fw gk gw hty hC hty'
    fC' hs).2 _ hf
  have ck := ASig2.WK_subst w.ok.1 (.ex kx C) fk.2
  have cw := ASig2.WF_subst w.ok.1 (.ex kx C) fk.2 fw.2.2
  have lvB : lvlWitsB maxLv ks rs = true := lvlWitsB_of_lv w.2 fun i hi hk => by
    rw [show rs i = .var 0 from rm.other i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl
  have cm : (C.subst ((Subst2.inst ks.length ks'.length ts rs).lift kx.length)).Mono := by
    refine Mono_subst mC cw.2 fun i p hp => ?_
    simp only [Subst2.lift, Subst2.inst] at hp
    split at hp
    · simp [Tail2.fields] at hp
    · rw [Tail2.shift, Tail2.rename_fields] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split at hq
      · exact Mono_rename (rm.mono _ q hq) _
      · simp [Tail2.fields] at hq
  have tb := (fct_child_tl (K := max (Sig2.tl maxLv (.fct ks s (.ex kx C))) (Sig2.tl maxLv (.fct ks' s' (.ex ky C'))))
    (ks' := ks') (s₀ := s) (x := .ex kx C) (ts := ts) lvB (Nat.le_max_left _ _)).2
  obtain ⟨us, vs, hh, w', hcod⟩ := cfns_hides_ok cm mC' ck cw.2 gk.2 gw.2.2 hty' tb
    (Nat.le_trans (by simp only [Sig2.tl]; omega) (Nat.le_max_right _ _)) ((fns_sound _).2 _ _ _ cod) hc
  exact ⟨ts, rs, us, vs, ⟨_, _, cd, cc, hd, hh, by rw [← h]; rfl⟩, .of_spec w rm.mono, w', (fns_sound _).1 _ _ _ dom, hcod⟩

/-- **The rows of the official coercion for sealing** have no binders inside. -/
theorem coeAT_rowsOk {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {c : Tm} (ma : a.Mono) (mb : b.Mono)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (ty : TyRooted ky b) (h : coeAT Γ (.ex kx a) (.ex ky b) = some c) :
    ∃ us vs, Hides Γ kx a ky b us vs c ∧ RowsOk (kx ++ Γ) ky us vs ∧
      Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length us vs)) :=
  cfns_hides_ok ma mb ak aw bk bw ty (Nat.le_max_left _ _) (Nat.le_max_right _ _) (coeAT_asub h) h

/-! ### Any other choice

A choice is given by types and rows for the parameters and for what is hidden, as the specification asks. The types
turn out to be the same for all choices. -/

/-- A choice that the specification allows, with rows that have no binders inside, and its coercion. -/
structure Choice (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (kx : List Kind2) (C : Sig2) (ks' : List Kind2) (s' : Sig2)
    (ky : List Kind2) (C' : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) (us : Nat → Ty) (vs : Nat → Tail2)
    (c : Tm) : Prop where
  par : RowsOk (ks' ++ Γ) ks ts rs
  hid : RowsOk (kx ++ (ks' ++ Γ)) ky us vs
  dom : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs))
  cod : Sub2 (kx ++ (ks' ++ Γ)) (C.subst ((Subst2.inst ks.length ks'.length ts rs).lift kx.length))
    (C'.subst (Subst2.inst ky.length kx.length us vs))
  coe : FctInstEx Γ ks s kx C ks' s' ky C' ts rs us vs c

/-- **The types of a choice are found by lookup**, whatever its rows. -/
theorem choice_types {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2}
    (ms : s.Mono) (mC : C.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hty' : TyRooted ky C') {ts : Nat → Ty} {rs : Nat → Tail2} {us : Nat → Ty}
    {vs : Nat → Tail2} (fit : WitFits (ks' ++ Γ) ks rs)
    (hd : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)))
    (hc : Sub2 (kx ++ (ks' ++ Γ)) (C.subst ((Subst2.inst ks.length ks'.length ts rs).lift kx.length))
      (C'.subst (Subst2.inst ky.length kx.length us vs))) :
    ∃ ts₀ rs₀ tv rv, wits ks s' s = some (ts₀, rs₀) ∧
      wits ky ((C.rename (pull kx.length ks.length ks'.length)).subst (Subst2.inst ks.length 0
        (fun i => (ts₀ i).shift kx.length) fun i => (ownRows (ks' ++ Γ) ks rs₀ i).shift kx.length))
        (C'.rename (Ren.lift (· + kx.length) ky.length)) = some (tv, rv) ∧
      (∀ i (hi : i < ks.length), ks[i] = .ty → ts₀ i = ts i) ∧
      ∀ i (hi : i < ky.length), ky[i] = .ty → tv i = us i := by
  let Δ := ks' ++ Γ
  let Δ' := kx ++ Δ
  obtain ⟨ts₀, rs₀, hw₀, hts⟩ := wits_of_sub (m := ks'.length) fw.2.1 fw.1 hty gw.2.1 hd.choose_spec
  have tk := (wits_ok hw₀ gk.1 gw.2.1).1
  let a := kx.length
  let C₁ := C.rename (pull a ks.length ks'.length)
  let C'₁ := C'.rename (Ren.lift (· + a) ky.length)
  let up : (Nat → Tail2) → Nat → Tail2 := fun r i => (r i).shift a
  let upT : (Nat → Ty) → Nat → Ty := fun t i => (t i).shift a
  have hπ : Ctx2.RenOk (pull a ks.length ks'.length) (kx ++ (ks ++ Γ)) (ks ++ Δ') := pull_renOk
  have hsh : Ctx2.RenOk (· + a) Δ Δ' := renOk_shift kx Δ
  have hC' : Ctx2.RenOk (Ren.lift (· + a) ky.length) (ky ++ Δ) (ky ++ Δ') := hsh.lift ky
  have kC₁ := Sig2.WK_rename hπ C fk.2
  have wC₁ := Sig2.WF_rename hπ C fw.2.2.2
  have wC'₁ := Sig2.WF_rename hC' C' gw.2.2.2
  have c₁ : Sub2 Δ' (C₁.subst (Subst2.inst ks.length 0 (upT ts) (up rs)))
      (C'₁.subst (Subst2.inst ky.length 0 us vs)) := by
    rw [pull_inst, Sig2.rename_lift_inst]; exact hc
  let own := ownRows Δ ks rs₀
  have hown := own_ok ms fw.2.1 fw.1 gk.1 gw.2.1 fit hw₀ hd
  have okOwn : (Subst2.inst ks.length 0 (upT ts₀) (up own)).Ok (ks ++ Δ') Δ' :=
    Subst2.inst_okL (Γ := Δ') (ks' := []) (witWKB_of (fun i hi hk => Ty.WK_rename hsh _ (tk i hi hk))
      fun i hi L hk => Tail2.WK_rename hsh _ (hown i hi L hk).2.2.1)
      (fun i hi L hk => Tail2.Fits_rename hsh (hown i hi L hk).2.1)
      fun i hi L hk => Tail2.WF_rename hsh _ (hown i hi L hk).2.2.2
  have wC₀ : (C₁.subst (Subst2.inst ks.length 0 (upT ts₀) (up own))).WF Δ' := Sig2.WF_subst okOwn _ kC₁ wC₁
  have c₀ : PathLe (C₁.subst (Subst2.inst ks.length 0 (upT ts₀) (up own)))
      (C'₁.subst (Subst2.inst ky.length 0 us vs)) := by
    let rsA : Nat → Tail2 := fun j => match ks[j]? with | some (.row _) => rs j | _ => own j
    have ge : ∀ j < ks.length, RowGe Δ' (up own j) (up rsA j) := fun j hj => by
      refine RowGe_shift kx ?_
      simp only [rsA, List.getElem?_eq_getElem hj]
      cases hk : ks[j] with
      | ty => exact RowGe.refl _ _
      | row L => exact (hown j hj L hk).1
    intro p u hu
    refine inst_pathLe (ts := upT ts₀) ge p (Mono_rename mC _) wC₀ ?_ u hu
    rw [(inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (ts' := upT ts₀) (rs := up rs) (rs' := up rsA)
      (fun i hi hk => by simp only [upT, hts i hi hk])
      (fun i hi L hk => by simp only [up, rsA, List.getElem?_eq_getElem hi, hk])).1 C₁ kC₁]
    exact c₁
  obtain ⟨tv, rv, hv, htv⟩ := wits_of_path (m := 0) wC'₁ (Sig2.RootsAll_rename _ gw.2.2.1)
    (hty'.rename_lift _) c₀
  exact ⟨ts₀, rs₀, tv, rv, hw₀, hv, hts, htv⟩

/-- Types matter only where they occur. -/
theorem FctInstEx.types {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {ts ts' us us' : Nat → Ty}
    {rs vs : Nat → Tail2} {c : Tm} (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ)
    (h₁ : ∀ i (hi : i < ks.length), ks[i] = .ty → ts' i = ts i)
    (h₂ : ∀ i (hi : i < ky.length), ky[i] = .ty → us' i = us i)
    (h : FctInstEx Γ ks s kx C ks' s' ky C' ts rs us vs c) : FctInstEx Γ ks s kx C ks' s' ky C' ts' rs us' vs c := by
  obtain ⟨K, m₀, cd, cc, hd, hh, e⟩ := h
  have a₁ := inst_agree (Γ := Γ) (m := ks'.length) (rs := rs) (rs' := rs) h₁ fun _ _ _ _ => rfl
  have a₂ := (inst_agree (Γ := ks' ++ Γ) (m := kx.length) (rs := vs) (rs' := vs) h₂ fun _ _ _ _ => rfl).1 C' gk.2
  have a₃ := a₁.2 (.ex kx C) fk.2
  simp only [ASig2.subst, ASig2.ex.injEq, true_and] at a₃
  refine ⟨K, m₀, cd, cc, by rw [a₁.1 s fk.1]; exact hd, ?_, e⟩
  rw [a₃]
  rcases hh with ⟨K', m', k, hk, r⟩ | ⟨e₁, e₂, e₃, r⟩
  · exact .inl ⟨K', m', k, by rw [a₂]; exact hk, r⟩
  · exact .inr ⟨e₁, e₂, by rw [a₂]; exact e₃, r⟩

/-- **It does not matter which rows are chosen.** The coercions of two choices take related functors to related
functors. -/
theorem choice_coherent {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {ts₁ us₁ ts₂ us₂ : Nat → Ty}
    {rs₁ vs₁ rs₂ vs₂ : Nat → Tail2} {c₁ c₂ : Tm}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (h₁ : Choice Γ ks s kx C ks' s' ky C' ts₁ rs₁ us₁ vs₁ c₁)
    (h₂ : Choice Γ ks s kx C ks' s' ky C' ts₂ rs₂ us₂ vs₂ c₂)
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : (Sig2.fct ks s (.ex kx C)).tr.V β ρ v v') :
    (Sig2.fct ks' s' (.ex ky C')).tr.E β ρ (.app c₁.erase v) (.app c₂.erase v') := by
  obtain ⟨t, r, u, w, a₁, b₁, x₁, y₁⟩ := choice_types ms mC fk fw gk gw hty hty' h₁.par.fits h₁.dom h₁.cod
  obtain ⟨t', r', u', w', a₂, b₂, x₂, y₂⟩ := choice_types ms mC fk fw gk gw hty hty' h₂.par.fits h₂.dom h₂.cod
  rw [a₁] at a₂; cases a₂
  rw [b₁] at b₂; cases b₂
  have e₁ : ∀ i (hi : i < ks.length), ks[i] = .ty → ts₁ i = ts₂ i := fun i hi hk => (x₁ i hi hk).symm.trans (x₂ i hi hk)
  have e₂ : ∀ i (hi : i < ky.length), ky[i] = .ty → us₁ i = us₂ i := fun i hi hk => (y₁ i hi hk).symm.trans (y₂ i hi hk)
  have r₂ := inst_agree (Γ := Γ) (m := ks'.length) (rs := rs₂) (rs' := rs₂) e₁ fun _ _ _ _ => rfl
  have r₃ := (inst_agree (Γ := ks' ++ Γ) (m := kx.length) (rs := vs₂) (rs' := vs₂) e₂ fun _ _ _ _ => rfl).1 C' gk.2
  have r₄ := r₂.2 (.ex kx C) fk.2
  simp only [ASig2.subst, ASig2.ex.injEq, true_and] at r₄
  exact fct_coherent_ex (.of ms) (.of mC) (.of ms') (.of mC') fk fw gk gw hC fC' h₁.par
    ⟨h₁.par.tys, h₂.par.fits, h₂.par.wf, h₂.par.mono⟩ h₁.hid ⟨h₁.hid.tys, h₂.hid.fits, h₂.hid.wf, h₂.hid.mono⟩
    ⟨h₁.dom, h₁.cod⟩ ⟨by rw [r₂.1 s fk.1]; exact h₂.dom, by rw [r₃, r₄]; exact h₂.cod⟩
    h₁.coe (h₂.coe.types fk gk e₁ e₂) hβ hρ hv

/-- **The official coercion is one of the choices.** -/
theorem coeT_choice {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {c : Tm}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (hne : Sig2.fct ks s (.ex kx C) ≠ .fct ks' s' (.ex ky C'))
    (h : coeT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = some c) :
    ∃ ts rs us vs, Choice Γ ks s kx C ks' s' ky C' ts rs us vs c :=
  let ⟨ts, rs, us, vs, i, o, p, d, e⟩ := coeT_rowsOk ms mC ms' mC' fk fw gk gw hty hC hty' fC' hne h
  ⟨ts, rs, us, vs, o, p, d, e, i⟩

/-! ### Equal signatures

Between equal signatures the checker's coercion is the identity. It behaves as the choice of each variable for
itself. -/

/-- The coercion for the choice of each variable for itself. -/
def selfTm (T : FTy) (n : Nat) : Tm :=
  .lam T (.tlam n (.lam T (.app (.lam T (.var 0)) (.app (.tapp (.var 1) []) (.app (.lam T (.var 0)) (.var 0))))))

theorem self_choice {Γ : Ctx2} {ks kx : List Kind2} {s C : Sig2} (T : FTy) :
    Choice Γ ks s kx C ks s kx C Ty.var Tail2.var Ty.var Tail2.var (selfTm T ks.length) := by
  have e₁ : ∀ (n : Nat) (a : Sig2), a.subst (Subst2.inst n n Ty.var Tail2.var) = a := fun n a => by
    rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]
  have e₂ : C.subst ((Subst2.inst ks.length ks.length Ty.var Tail2.var).lift kx.length) = C := by
    rw [Sig2.subst_ext (Subst2.lift_eqv (Subst2.inst_self _) _), Sig2.subst_ext (Subst2.lift_id _), Sig2.subst_id]
  have nf : ∀ i, ∀ p ∈ (Tail2.var i).fields, p.2.Mono := fun i p hp => by simp [Tail2.fields] at hp
  refine ⟨.of_spec (Subst2.WitSpec.self Γ ks) nf, .of_spec (Subst2.WitSpec.self _ kx) nf, by rw [e₁]; exact Sub2.refl _ _,
    by rw [e₁, e₂]; exact Sub2.refl _ _, 0, ⟨fun _ => 0⟩, .lam s.tr (.var 0), .lam s.tr (.var 0), ?_,
    .inr ⟨rfl, e₂, e₁ _ _, rfl⟩, rfl⟩
  rw [e₁, cfns]; simp [cS]

/-- A functor does what its copy with converted argument and result does. -/
theorem self_eta {A B B' : FTy} {T : FTy} {n : Nat} {β : String → VRel} {ρ : REnv} {v v' w : ETm}
    (hv : (FTy.all n (.arr A B)).V β ρ v v') (h : (FTy.all n (.arr A B')).E β ρ (.app (selfTm T n).erase v) w)
    (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) : (FTy.all n (.arr A B')).E β ρ (.app (.lam (.var 0)) v) w := by
  have vv := (V_vals hβ _ hρ hv).1
  obtain ⟨r, r', h₁, h₂, f, f', rfl, rfl, h⟩ := h
  obtain ⟨b, b', rfl, rfl, hb⟩ := hv
  have idc : ∀ γ, (ETm.lam (.var 0)).sub γ = ETm.lam (.var 0) := fun _ => rfl
  have e := h₁.det (fct_ev (cd := .lam (.var 0)) (cc := .lam (.var 0)) idc idc vv)
  cases e
  refine ⟨_, _, (id_ev vv).mpr rfl, h₂, b, f', rfl, rfl, fun R hR => ?_⟩
  obtain ⟨_, _, a₁, a₂, g, g', rfl, rfl, h⟩ := h R hR
  obtain ⟨_, _, b₁, -, k, _, rfl, -, hk⟩ := hb R hR
  cases a₁
  refine ⟨_, _, b₁, a₂, k, g', rfl, rfl, fun y y' hy => ?_⟩
  obtain ⟨q, q', c₁, c₂, hq⟩ := h y y' hy
  have yy := (V_vals hβ _ (hR.ext hρ) hy).1
  refine ⟨q, q', ?_, c₂, hq⟩
  simp only [ETm.sub1, ETm.sub, ETm.cons, ETm.ren_sub, ETm.up] at c₁
  rw [show b.sub (fun i => ETm.var i) = b from ETm.sub_var _] at c₁
  cases c₁ with
  | app l₁ l₂ l₃ =>
  cases l₁
  cases l₂ with
  | app m₁ m₂ m₃ =>
  cases m₁ with
  | tapp n₁ n₂ =>
  cases n₁
  cases b₁.det n₂
  cases (id_ev yy).mp m₂
  obtain ⟨u, _, d₁, -, hu⟩ := hk y y' hy
  cases d₁.det m₃
  cases (V_vals hβ _ (hR.ext hρ) hu).1.det l₃
  exact m₃

/-- **It does not matter which rows the checker finds**: its coercion and that of any choice take related functors to
related functors. -/
theorem coeT_coherent {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {c c' : Tm}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (h : coeT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = some c) {ts us : Nat → Ty} {rs vs : Nat → Tail2}
    (h' : Choice Γ ks s kx C ks' s' ky C' ts rs us vs c')
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : (Sig2.fct ks s (.ex kx C)).tr.V β ρ v v') :
    (Sig2.fct ks' s' (.ex ky C')).tr.E β ρ (.app c.erase v) (.app c'.erase v') := by
  by_cases hne : Sig2.fct ks s (.ex kx C) = .fct ks' s' (.ex ky C')
  · have hc : c = .lam (Sig2.fct ks s (.ex kx C)).tr (.var 0) := by
      simp only [coeT] at h
      rw [cfns] at h
      simp only [cS, hne, ite_true, Option.some.injEq] at h
      rw [← h, hne]
    cases hne
    subst hc
    exact self_eta hv (choice_coherent ms mC ms' mC' fk fw gk gw hty hC hty' fC' (self_choice s.tr) h' hβ hρ hv) hβ hρ
  · obtain ⟨_, _, _, _, i⟩ := coeT_choice ms mC ms' mC' fk fw gk gw hty hC hty' fC' hne h
    exact choice_coherent ms mC ms' mC' fk fw gk gw hty hC hty' fC' i h' hβ hρ hv

theorem SealInst.types {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {ts ts' : Nat → Ty} {rs : Nat → Tail2} {c : Tm}
    (bk : b.WK (ky ++ Γ)) (e : ∀ i (hi : i < ky.length), ky[i] = .ty → ts' i = ts i)
    (h : SealInst Γ kx a ky b ts rs c) : SealInst Γ kx a ky b ts' rs c := by
  obtain ⟨K, m, k, hk, r⟩ := h
  exact ⟨K, m, k, by
    rw [(inst_agree (Γ := Γ) (m := kx.length) (rs := rs) (rs' := rs) e fun _ _ _ _ => rfl).1 b bk]; exact hk, r⟩

/-- Two ways of hiding, one of which may be the identity. -/
theorem hides_coherent {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {c c' : Tm} (ma : MonoR a) (mb : MonoR b)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (ty : TyRooted ky b) {us : Nat → Ty} {vs : Nat → Tail2} (hh : Hides Γ kx a ky b us vs c)
    (o₁ : RowsOk (kx ++ Γ) ky us vs) (d₁ : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length us vs)))
    {ts : Nat → Ty} {rs : Nat → Tail2}
    (o : RowsOk (kx ++ Γ) ky ts rs) (d : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs)))
    (i : SealInst Γ kx a ky b ts rs c') {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals)
    {v v' : ETm} (hv : (ASig2.ex kx a).tr.V β ρ v v') :
    (ASig2.ex ky b).tr.E β ρ (.app c.erase v) (.app c'.erase v') := by
  -- two seals
  have two : ∀ {us vs c₁}, RowsOk (kx ++ Γ) ky us vs →
      Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length us vs)) → SealInst Γ kx a ky b us vs c₁ →
      (ASig2.ex ky b).tr.E β ρ (.app c₁.erase v) (.app c'.erase v') := by
    intro us vs c₁ o₁ d₁ i₁
    obtain ⟨t, r, w, e⟩ := wits_of_sub (m := kx.length) bw.2 bw.1 ty aw d.choose_spec
    obtain ⟨t', r', w', e'⟩ := wits_of_sub (m := kx.length) bw.2 bw.1 ty aw d₁.choose_spec
    rw [w] at w'; cases w'
    have g : ∀ i (hi : i < ky.length), ky[i] = .ty → us i = ts i := fun i hi hk => (e' i hi hk).symm.trans (e i hi hk)
    exact seal_coherent ma mb ak aw bk bw.2 o₁ ⟨o₁.tys, o.fits, o.wf, o.mono⟩ d₁ (by
      rw [(inst_agree (Γ := Γ) (m := kx.length) (rs := rs) (rs' := rs) g fun _ _ _ _ => rfl).1 b bk]; exact d)
      i₁ (i.types bk g) hβ hρ hv
  rcases hh with i₁ | ⟨rfl, rfl, e, r⟩
  · exact two o₁ d₁ i₁
  · -- the identity, against each variable for itself
    have s : SealInst Γ kx a kx a us vs
        (.lam .int (.unpack 0 (.var 0) (.pack [] (.app (.lam a.tr (.var 0)) (.var 0)) .int))) :=
      ⟨0, ⟨fun _ => 0⟩, .lam a.tr (.var 0), by rw [e, cfns]; simp [cS], rfl⟩
    obtain ⟨w, w', h₁, h₂, hw⟩ := two o₁ d₁ s
    have vv := (V_vals hβ _ hρ hv).1
    obtain ⟨q, _, rfl, -, -⟩ := hv
    refine ⟨w, w', ?_, h₂, hw⟩
    rw [r]
    refine (id_ev vv).mpr ?_
    have h₁ := (lam_ev vv).mp h₁
    simp only [ETm.sub1, ETm.sub, ETm.cons, ETm.up] at h₁
    cases h₁ with
    | unpack p₁ p₂ =>
    cases vv.det p₁
    cases p₂ with
    | pack p₂ =>
    cases vv with
    | pack qq =>
    rw [(id_ev qq).mp p₂]

/-- **Sealing: it does not matter which rows the checker hides.** Its coercion and that of any other choice take
related packages to related packages. -/
theorem coeAT_coherent {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {c c' : Tm} (ma : a.Mono) (mb : b.Mono)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (ty : TyRooted ky b) (h : coeAT Γ (.ex kx a) (.ex ky b) = some c) {ts : Nat → Ty} {rs : Nat → Tail2}
    (o : RowsOk (kx ++ Γ) ky ts rs) (d : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs)))
    (i : SealInst Γ kx a ky b ts rs c') {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals)
    {v v' : ETm} (hv : (ASig2.ex kx a).tr.V β ρ v v') :
    (ASig2.ex ky b).tr.E β ρ (.app c.erase v) (.app c'.erase v') :=
  let ⟨_, _, hh, o₁, d₁⟩ := coeAT_rowsOk ma mb ak aw bk bw ty h
  hides_coherent (.of ma) (.of mb) ak aw bk bw ty hh o₁ d₁ o d i hβ hρ hv

/-! ### Signatures that name the row they hide

With a row component in the signature, as `row internal` in `SERVER`, the theorem holds between any two choices
(`hides_coherent`). For the checker's own choice, it must be known that its rows are of the right kind. They are when
the exact remainder will do, since then that is what it takes. -/

theorem MonoR.lookupPath : ∀ (p : List Label) {s u : Sig2}, MonoR s → s.lookupPath p = some u → MonoR u
  | [], _, _, h, e => by simp only [Sig2.lookupPath, Option.some.injEq] at e; exact e ▸ h
  | l :: p, _, u, h, e => by
      cases h with
      | @str r _ f =>
        simp only [Sig2.lookupPath] at e
        split at e
        · rename_i c hc; exact MonoR.lookupPath p (f _ (List.mem_of_lookup hc)) e
        · cases e
      | _ => simp [Sig2.lookupPath] at e

theorem rem_monoR {rs rt : Row2} {w : Tail2} (h : Row2.rem rs rt = some w) (m : MonoR (.str rs)) :
    ∀ p ∈ w.fields, MonoR p.2 := by
  cases m with
  | str _ f =>
  simp only [Row2.rem] at h
  split at h
  · cases h
    intro q hq
    simp only [Tail2.fields, Row2.ofFlat_fields] at hq
    exact f q (List.mem_filter.mp hq).1
  · cases h

theorem wits_monoR {ks : List Kind2} {src tgt : Sig2} {w : Wit} (h : wits ks src tgt = some w) (hs : MonoR src) :
    (∀ i, ∀ p ∈ (w.2 i).fields, MonoR p.2) ∧ ∀ i, (∀ L, ks[i]? ≠ some (.row L)) → w.2 i = .var 0 := by
  have o : ∀ i, (∀ L, ks[i]? ≠ some (.row L)) → w.2 i = .var 0 := by
    simp only [wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨tsL, -, rsL, hrs, rfl⟩ := h
    exact (mapM_slots (g := fun i _ => rowWit src tgt i) hrs).2
  refine ⟨fun i p hp => ?_, o⟩
  by_cases hL : ∃ L, ks[i]? = some (.row L)
  · obtain ⟨L, hL⟩ := hL
    obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hL
    have e := wits_rows (ts := w.1) (rs := w.2) h i hi L hk
    simp only [rowWit, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨p', -, st, -, ss, hss, e⟩ := e
    have m := MonoR.lookupPath p' hs hss
    split at e
    · exact rem_monoR e m p hp
    · cases m with | rcomp m => exact rem_monoR e m p hp
    · cases e
  · rw [o i fun L h => hL ⟨L, h⟩] at hp; simp [Tail2.fields] at hp

/-- **Sealing with a signature that names its hidden rows**: if the exact remainder will do, the checker takes it, and
its coercion agrees with that of any other choice. -/
theorem coeAT_coherent_exact {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {c c' : Tm} (ma : MonoR a) (mb : MonoR b)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (ty : TyRooted ky b) {w : Wit} (hw : wits ky a b = some w) (fw : WitFits (kx ++ Γ) ky w.2)
    (dw : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length w.1 w.2)))
    (h : coeAT Γ (.ex kx a) (.ex ky b) = some c) {ts : Nat → Ty} {rs : Nat → Tail2}
    (o : RowsOk (kx ++ Γ) ky ts rs) (d : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs)))
    (i : SealInst Γ kx a ky b ts rs c') {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals)
    {v v' : ETm} (hv : (ASig2.ex kx a).tr.V β ρ v v') :
    (ASig2.ex ky b).tr.E β ρ (.app c.erase v) (.app c'.erase v') := by
  obtain ⟨wm, wo⟩ := wits_monoR hw ma
  have wok := wits_ok (ts := w.1) (rs := w.2) hw ak aw
  have o₁ : RowsOk (kx ++ Γ) ky w.1 w.2 := ⟨wok.1, fw, wok.2, wm⟩
  have key : ∃ us vs, Hides Γ kx a ky b us vs c ∧ RowsOk (kx ++ Γ) ky us vs ∧
      Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length us vs)) := by
    simp only [coeAT] at h
    rw [cfns] at h
    simp only [cAS] at h
    split at h
    · rename_i e
      have e := beqA_eq e
      simp only [ASig2.ex.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp only [Option.some.injEq] at h
      exact ⟨Ty.var, Tail2.var, .inr ⟨rfl, rfl, by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id],
        by rw [← h]; rfl⟩, .of_spec (Subst2.WitSpec.self Γ kx) (fun i p hp => by simp [Tail2.fields] at hp),
        by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact Sub2.refl _ _⟩
    split at h
    case isFalse => cases h
    split at h
    · cases h
    rename_i us vs hp
    split at h
    case h_2 => cases h
    rename_i k hk
    simp only [Option.some.injEq] at h
    have hf := (Option.filter_eq_some_iff.mp hp).1
    -- the exact remainder passes the checks, and it comes first
    have lvB : lvlWitsB maxLv ky w.2 = true := lvlWitsB_of_lv fw fun i hi hk => by
      rw [wo i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl
    obtain ⟨m₁, k₁, w₁⟩ := good_instR (Γ := Γ) wok.1 fw.lacks wok.2 wm mb bk bw.2
    obtain ⟨n, de⟩ := exact_of_monoR _ (Nat.le_refl _) ma m₁ dw
    have aT : a.tl maxLv ≤ max (ASig2.tl maxLv (.ex kx a)) (ASig2.tl maxLv (.ex ky b)) := by
      simp only [ASig2.tl]; omega
    have dD := dec_ex (K := max (ASig2.tl maxLv (.ex kx a)) (ASig2.tl maxLv (.ex ky b))) (ks := kx) (s := a)
      (ts := w.1) lvB (Nat.le_max_right _ _)
    have le := (fns_of_subTW (⟨muS maxLv _ a (b.subst (Subst2.inst ky.length kx.length w.1 w.2)) 1⟩ : LV _)).1 _ a _ rfl
      ((subTW_exact maxLv _ n).1 _ _ _ de.strat.weak ak aw k₁ w₁ aT (ex_child_tl (ks := kx) (ts := w.1) lvB
        (Nat.le_max_right _ _))) ⟨muA maxLv _ (.ex kx a) (.ex ky b)⟩ dD
    have first : (us, vs) = w := by
      unfold firstOk at hf
      rw [hw] at hf
      simp only [Option.filter, witFitsB_complete fw, le, Bool.and_self, ite_true, Option.some.injEq] at hf
      exact hf.symm
    cases first
    exact ⟨us, vs, .inl ⟨_, _, k, hk, by rw [← h]; rfl⟩, o₁, dw⟩
  obtain ⟨_, _, hh, o₂, d₂⟩ := key
  exact hides_coherent ma mb ak aw bk bw ty hh o₂ d₂ o d i hβ hρ hv

end RowModules
