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
theorem V_mono_FO {t : Sig2} (mt : t.Mono) : t.RowFO ks.length → t.WF (ks ++ Γ) → t.WK (ks ++ Γ) →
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
theorem fgt_conv {t : Sig2} (mt : t.Mono) : t.RowFO ky.length → t.WF (ky ++ Δ) →
    (t.subst (Subst2.inst ky.length kx.length us vs)).WF (kx ++ Δ) →
    (t.subst (Subst2.inst ky.length kx.length us vs)).Mono →
    Conv (t.subst (Subst2.inst ky.length kx.length us vs)) (t.subst (Subst2.inst ky.length kx.length us nilRows))
      (fun v w => Inh (t.subst (Subst2.inst ky.length kx.length us vs)) v ∧ w = fgtS ky.length t v) := by
  induction mt with
  | val => exact fun _ _ _ _ => .val fun v w h => h.2.symm
  | typ => exact fun _ _ _ _ => .typ fun v w h => h.2.symm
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
theorem fgt_raise (hβ : ∀ b, (β b).Vals) {t : Sig2} (mt : t.Mono) : t.RowFO ky.length → t.WK (ky ++ Δ) →
    t.WF (ky ++ Δ) → ∀ {v v' : ETm}, Inh (t.subst (Subst2.inst ky.length kx.length us vs₁)) v →
    Inh (t.subst (Subst2.inst ky.length kx.length us vs₂)) v' →
    (t.subst (Subst2.inst ky.length kx.length us nilRows)).tr.V β (REnv.ext kx.length R' ρ)
      (fgtS ky.length t v) (fgtS ky.length t v') →
    t.tr.V β (REnv.ext ky.length (topR β (REnv.ext kx.length R' ρ) ky us) ρ) v v' := by
  have flat : ∀ {t : Sig2}, t.Mono → t.RowFO ky.length → t.WK (ky ++ Δ) → t.WF (ky ++ Δ) →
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
    {ρ R' R₀ : REnv} {C : Sig2} (mC : C.Mono) (ck : C.WK (kx ++ (ks ++ Γ))) (cw : C.WF (kx ++ (ks ++ Γ)))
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
  refine V_mono_FO (Γ := kx ++ (ks' ++ Γ)) (Mono_rename mC _) fo (Sig2.WF_rename hπ C cw) (Sig2.WK_rename hπ C ck)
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
  exact Mono_rename (h.mono i q hq) _

theorem RowsOk.nil {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} (h : RowsOk Δ ks ts rs) :
    RowsOk Δ ks ts nilRows :=
  ⟨h.tys, fun _ _ _ _ => nil_fits _ _, fun _ _ _ _ => ⟨trivial, trivial⟩, fun _ p hp => by
    simp [nilRows, Tail2.fields, Row2.fields] at hp⟩

/-- `c` is the checker's coercion for `∃kx. a ≤ ∃ky. b` that hides `us` and `vs`. When the two are equal it is the
identity, which hides the variables themselves. -/
def Hides (Δ : Ctx2) (kx : List Kind2) (a : Sig2) (ky : List Kind2) (b : Sig2) (us : Nat → Ty)
    (vs : Nat → Tail2) (c : Tm) : Prop :=
  SealInst Δ kx a ky b us vs c ∨ (kx = ky ∧ a = b ∧ us = Ty.var ∧ vs = Tail2.var ∧ c.erase = .lam (.var 0))

/-- What such a coercion does to packages. -/
theorem Hides.fn {Δ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {us : Nat → Ty} {vs : Nat → Tail2} {c : Tm}
    (h : Hides Δ kx a ky b us vs c) (ma : a.Mono) (ak : a.WK (kx ++ Δ)) (aw : a.WF (kx ++ Δ))
    (mb : (b.subst (Subst2.inst ky.length kx.length us vs)).Mono)
    (bk : (b.subst (Subst2.inst ky.length kx.length us vs)).WK (kx ++ Δ))
    (bw : (b.subst (Subst2.inst ky.length kx.length us vs)).WF (kx ++ Δ)) :
    ∃ k : Fn, Conv a (b.subst (Subst2.inst ky.length kx.length us vs)) k ∧ Tot a k ∧
      (∀ γ, c.erase.sub γ = c.erase) ∧ ∀ q e, k q e → Ev (.app c.erase (.pack q)) (.pack e) := by
  rcases h with ⟨_, _, k, hk, r⟩ | ⟨rfl, rfl, rfl, rfl, r⟩
  · obtain ⟨D, T⟩ := (cfns_conv _).1 ma mb ak aw bk bw hk
    have cl := gen_closed ak bk hk
    refine ⟨_, D, T, fun γ => by rw [r]; simp only [ETm.sub, cl, ETm.up], fun q e ⟨iq, h⟩ => ?_⟩
    rw [r, lam_ev (.pack iq.val)]
    simp only [ETm.sub1, ETm.sub, cl, ETm.cons]
    refine .unpack (.pack iq.val) ?_
    simp only [ETm.sub1, ETm.sub, cl, ETm.cons, ETm.up]
    exact .pack h
  · have e : a.subst (Subst2.inst kx.length kx.length Ty.var Tail2.var) = a := by
      rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]
    rw [e]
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
    {rs₁ rs₂ vs₁ vs₂ : Nat → Tail2} {c₁ c₂ : Tm} (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (fC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (fC' : C'.RowFO ky.length)
    (o₁ : RowsOk (ks' ++ Γ) ks ts rs₁) (o₂ : RowsOk (ks' ++ Γ) ks ts rs₂)
    (p₁ : RowsOk (kx ++ (ks' ++ Γ)) ky us vs₁) (p₂ : RowsOk (kx ++ (ks' ++ Γ)) ky us vs₂)
    (h₁ : FctInstEx Γ ks s kx C ks' s' ky C' ts rs₁ us vs₁ c₁)
    (h₂ : FctInstEx Γ ks s kx C ks' s' ky C' ts rs₂ us vs₂ c₂)
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : (Sig2.fct ks s (.ex kx C)).tr.V β ρ v v') :
    (Sig2.fct ks' s' (.ex ky C')).tr.E β ρ (.app c₁.erase v) (.app c₂.erase v') := by
  obtain ⟨_, _, d₁, e₁, hd₁, he₁, r₁⟩ := h₁
  obtain ⟨_, _, d₂, e₂, hd₂, he₂, r₂⟩ := h₂
  -- the domain
  obtain ⟨sm₁, sk₁, sw₁⟩ := good_inst o₁.tys o₁.fits.lacks o₁.wf o₁.mono ms fk.1 fw.2.1
  obtain ⟨sm₂, sk₂, sw₂⟩ := good_inst o₂.tys o₂.fits.lacks o₂.wf o₂.mono ms fk.1 fw.2.1
  obtain ⟨D₁, T₁⟩ := (cfns_conv _).1 ms' sm₁ gk.1 gw.2.1 sk₁ sw₁ hd₁
  obtain ⟨D₂, T₂⟩ := (cfns_conv _).1 ms' sm₂ gk.1 gw.2.1 sk₂ sw₂ hd₂
  have kd₁ := gen_closed gk.1 sk₁ hd₁
  have kd₂ := gen_closed gk.1 sk₂ hd₂
  -- the result, with the parameters next to its own binders
  have hπ : Ctx2.RenOk (pull kx.length ks.length ks'.length) (kx ++ (ks ++ Γ)) (ks ++ (kx ++ (ks' ++ Γ))) :=
    pull_renOk
  have ck : C.WK (kx ++ (ks ++ Γ)) := fk.2
  have cw : C.WF (kx ++ (ks ++ Γ)) := fw.2.2.2
  have mD := Mono_rename mC (pull kx.length ks.length ks'.length)
  have dk := Sig2.WK_rename hπ C ck
  have dw := Sig2.WF_rename hπ C cw
  have q₁ := o₁.shift kx
  have q₂ := o₂.shift kx
  have g₁ := good_inst (Γ := kx ++ (ks' ++ Γ)) (ks' := []) q₁.tys q₁.fits.lacks q₁.wf q₁.mono mD dk dw
  have g₂ := good_inst (Γ := kx ++ (ks' ++ Γ)) (ks' := []) q₂.tys q₂.fits.lacks q₂.wf q₂.mono mD dk dw
  rw [← pull_inst] at he₁ he₂
  -- the common target, without the hidden rows
  have ck' : C'.WK (ky ++ (ks' ++ Γ)) := gk.2
  have cw' : C'.WF (ky ++ (ks' ++ Γ)) := gw.2.2.2
  obtain ⟨jm₁, jk₁, jw₁⟩ := good_inst p₁.tys p₁.fits.lacks p₁.wf p₁.mono mC' ck' cw'
  obtain ⟨jm₂, jk₂, jw₂⟩ := good_inst p₂.tys p₂.fits.lacks p₂.wf p₂.mono mC' ck' cw'
  obtain ⟨-, -, tw⟩ := good_inst p₁.nil.tys p₁.nil.fits.lacks p₁.nil.wf p₁.nil.mono mC' ck' cw'
  obtain ⟨k₁, E₁, U₁, ke₁, run₁⟩ := he₁.fn g₁.1 g₁.2.1 g₁.2.2 jm₁ jk₁ jw₁
  obtain ⟨k₂, E₂, U₂, ke₂, run₂⟩ := he₂.fn g₂.1 g₂.2.1 g₂.2.2 jm₂ jk₂ jw₂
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
    exact ⟨Ty.var, Tail2.var, .inr ⟨rfl, rfl, rfl, rfl, by rw [← h]; rfl⟩, Subst2.WitSpec.self Δ kx⟩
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

end RowModules
