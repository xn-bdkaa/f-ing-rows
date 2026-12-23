import RowModules.SubXWKind

/-!
# `matchFctG2` is complete (gap 3, step G5)

`matchFctG2` in `ks' ++ Γ` is the generator's functor step for a target without binders (the
target's binders are already in the context). So its completeness is `gSub2_complete` for
`∀ks. Σ₁ → Ξ₁ ≤ ∀[]. Σ' → Ξ'`, where `Σ₁`, `Ξ₁` are the source moved under `ks'` (as
`fctProbs` does); the exact derivation of that problem comes from the original one
(`SubXH.fct_shared`).
-/

namespace RowModules

/-- Moving under `m` binders, then instantiating with no shift, is instantiating with shift `m`. -/
theorem Sig2.rename_lift_inst (k m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (s : Sig2) :
    (s.rename (Ren.lift (· + m) k)).subst (Subst2.inst k 0 ts rs) = s.subst (Subst2.inst k m ts rs) := by
  rw [Sig2.rename_eq_subst, Sig2.subst_comp]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s
  · simp only [Subst2.comp, Subst2.ofRen, Ty.subst, Subst2.inst, Ren.lift]
    split
    · rename_i h; simp
    · rename_i h; rw [if_neg (by omega)]; congr 1; omega
  · simp only [Subst2.comp, Subst2.ofRen, Tail2.subst, Subst2.inst, Ren.lift]
    split
    · rename_i h; simp
    · rename_i h; rw [if_neg (by omega)]; congr 1; omega

theorem ASig2.rename_lift_inst (k m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (x : ASig2) :
    (x.rename (Ren.lift (· + m) k)).subst (Subst2.inst k 0 ts rs) = x.subst (Subst2.inst k m ts rs) := by
  rw [ASig2.rename_eq_subst, ASig2.subst_comp]
  refine ASig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ x
  · simp only [Subst2.comp, Subst2.ofRen, Ty.subst, Subst2.inst, Ren.lift]
    split
    · rename_i h; simp
    · rename_i h; rw [if_neg (by omega)]; congr 1; omega
  · simp only [Subst2.comp, Subst2.ofRen, Tail2.subst, Subst2.inst, Ren.lift]
    split
    · rename_i h; simp
    · rename_i h; rw [if_neg (by omega)]; congr 1; omega

theorem ofRen_lift_rowVar (f : Nat → Nat) (k : Nat) : (Subst2.ofRen (Ren.lift f k)).RowVar :=
  fun j => ⟨_, rfl⟩

theorem ofRen_lift_hits (m k : Nat) {i : Nat} (hi : i < k) (j : Nat) :
    ((Subst2.ofRen (Ren.lift (· + m) k)).row j).tailVar = some i ↔ j = i := by
  simp only [Subst2.ofRen, Tail2.tailVar, Option.some.injEq, Ren.lift]
  split <;> omega

/-- The source of a functor comparison moved under the target's binders: exact witnesses are
unchanged (rows are found by lookup, and the move keeps the binders). -/
theorem ExactWits.shared {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (m : Nat) (h : ExactWits Δ ks src tgt ts rs) :
    ExactWits Δ ks src (tgt.rename (Ren.lift (· + m) ks.length)) ts rs := by
  intro i hi
  have := h i hi
  cases hk : ks[i] with
  | ty => rw [hk] at this; exact this
  | row L =>
    rw [hk] at this
    refine ⟨?_, this.2⟩
    have e := rowWit_subst_rowVar (σ := Subst2.id) (fun j => ⟨j, rfl⟩) (ofRen_lift_rowVar _ _)
      (ofRen_lift_hits m ks.length hi) src tgt
    rw [Sig2.subst_id, ← Sig2.rename_eq_subst, this.1] at e
    rw [e]; simp [Tail2.subst_id]

/-- The functor problem in the target's context: `∀ks. Σ₁ → Ξ₁ ≤ ∀[]. Σ' → Ξ'`. -/
theorem SubXH.fct_shared {Γ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : SubXH Γ n (.fct ks s x) (.fct ks' s' x')) :
    SubXH (ks' ++ Γ) n (.fct ks (s.rename (Ren.lift (· + ks'.length) ks.length))
      (x.rename (Ren.lift (· + ks'.length) ks.length))) (.fct [] s' x') := by
  obtain ⟨m, ts, rs, rfl, hx, d, c⟩ := h.inv_fct
  refine .fct ts rs ⟨hx.wits.shared _, hx.lv⟩ ?_ ?_
  · rw [List.nil_append, List.length_nil, Sig2.rename_lift_inst]; exact d
  · rw [List.nil_append, List.length_nil, ASig2.rename_lift_inst]; exact c


theorem outG_lift0_consts (st : G2) (s : Sig2) :
    (s.subst (outG.lift 0)).subst (st.consts []).2.2 = s.subst outG := by
  rw [G2.consts_subst, Sig2.subst_comp]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s
  · simp [Subst2.comp, Subst2.lift, Subst.lift, outG, instG, Subst2.inst, Ty.shift, Ty.rename,
      Ty.subst]
  · simp [Subst2.comp, Subst2.lift, outG, instG, Subst2.inst, Tail2.shift, Tail2.rename,
      Tail2.subst]

theorem outG_lift0_constsA (st : G2) (x : ASig2) :
    (x.subst (outG.lift 0)).subst (st.consts []).2.2 = x.subst outG := by
  rw [G2.consts_subst, ASig2.subst_comp]
  refine ASig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ x
  · simp [Subst2.comp, Subst2.lift, Subst.lift, outG, instG, Subst2.inst, Ty.shift, Ty.rename,
      Ty.subst]
  · simp [Subst2.comp, Subst2.lift, outG, instG, Subst2.inst, Tail2.shift, Tail2.rename,
      Tail2.subst]

/-- **`matchFctG2` is complete**: if the source functor is an exact subtype of the target, the
generator (on `fctProbs`' problem) finds witnesses. -/
theorem matchFctG2_complete {f n : Nat} {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    {x x' : ASig2} (hd : SubXH Γ n (.fct ks s x) (.fct ks' s' x')) (hn : n ≤ f + 1) :
    (matchFctG2 f (ks' ++ Γ) ks (s.rename (Ren.lift (· + ks'.length) ks.length))
      (x.rename (Ren.lift (· + ks'.length) ks.length)) s' x').isSome := by
  have hd₁ := hd.fct_shared
  generalize s.rename (Ren.lift (· + ks'.length) ks.length) = s₁ at hd₁ ⊢
  generalize x.rename (Ren.lift (· + ks'.length) ks.length) = x₁ at hd₁ ⊢
  generalize ks' ++ Γ = Γ at hd₁ ⊢
  let st₀ : G2 := { next := 0, flex := [], eqs := [] }
  have hs₀ : SPt st₀ Ty.var :=
    ⟨fun _ h => by simp [st₀] at h, fun _ _ => rfl, fun _ h => by simp [st₀] at h,
      fun _ h => by simp [st₀] at h, fun _ h => by simp [st₀] at h⟩
  have h₀ : ScPt Γ [] st₀ Γ (· / 2) gOuter := by
    refine ⟨fun _ h => by simp at h, fun g hg => ?_, fun g g' hg hg' e => ?_, fun v _ => ?_⟩
    · rcases hg with hg | hg
      · simp [kindOfG, hg]
      · simp at hg
    · rcases hg with hg | hg
      · rcases hg' with hg' | hg'
        · omega
        · simp at hg'
      · simp at hg
    · exact ⟨.inl (by simp only [gOuter]; omega), by simp only [gOuter]; omega⟩
  have hodd : ∀ i, (Ty.var : Subst) (gOuter i) = .var (gOuter i) := fun _ => rfl
  have hr := outG_read0 (θ := Ty.var) hodd
  rw [show extR (· / 2) 0 0 = (· / 2) from funext extR_zero] at hr
  have rd : ∀ t : Sig2, (t.subst outG).subst (Jg (· / 2) Ty.var) = t := fun t => by
    rw [Sig2.subst_comp, Sig2.subst_ext hr, Sig2.subst_id]
  have hd' : SubXH Γ n (((Sig2.fct ks s₁ x₁).subst outG).subst (Jg (· / 2) Ty.var))
      (((Sig2.fct [] s' x').subst outG).subst (Jg (· / 2) Ty.var)) := by
    rw [rd, rd]; exact hd₁
  have tyOk : ∀ {t : Sig2}, TyOkG Ty.var [] (t.subst outG).tyFv := fun g hg h hh => by
    simp only [Ty.fvs, List.mem_singleton] at hh; subst hh
    exact .inl (outG0_ty hg)
  have rowOk : ∀ {t : Sig2}, RowOkG [] (t.subst outG).rowFv := fun g hg => .inl (outG0_row hg)
  have bnd : ∀ {t : Sig2}, BndG st₀ (t.subst outG).tyFv := fun g hg => .inl (outG0_ty hg)
  obtain ⟨st, ρ', hgen, hsp, -⟩ := gSub2_complete (f + 1) [] _ _ st₀ Γ (· / 2) gOuter Ty.var n
    hd' hn hs₀ h₀ tyOk tyOk rowOk rowOk bnd bnd
  simp only [Sig2.subst, gSub2] at hgen
  split at hgen
  · cases hgen
  · rename_i st₂ σw hw
    obtain ⟨st₃, h₃, h₄⟩ := Option.bind_eq_some_iff.mp hgen
    simp only [List.length_nil] at hw h₃ h₄
    rw [outG_lift0_consts] at hw h₃
    rw [outG_lift0_constsA] at h₄
    have hw' : st₀.wits Γ [] ks (s'.subst outG) (s₁.subst (outG.lift ks.length)) =
      some (st₂, σw) := hw
    have h₃' : gSub2 Γ f [] (s'.subst outG) ((s₁.subst (outG.lift ks.length)).subst σw) st₂ =
      some st₃ := h₃
    have h₄' : gASub2 Γ f [] ((x₁.subst (outG.lift ks.length)).subst σw) (x'.subst outG) st₃ =
      some st := h₄
    -- the equations have a unifier
    have hrig : RigidInjP (2 * st.next + 2 * Γ.length + 2) st.isFlex ρ' := by
      have nf : ∀ i, ¬ Flex (2 * st.next + 2 * Γ.length + 2) st.isFlex i → ∀ x ∈ st.flex, x.1 ≠ i :=
        fun i hi x hx e => hi ⟨by have := (hsp.bound x hx).2; omega, by
          simp only [G2.isFlex, List.any_eq_true, beq_iff_eq]; exact ⟨x, hx, e⟩⟩
      refine ⟨fun i hi => ⟨i, hsp.fixr i (nf i hi)⟩, fun i i' hi hi' e => ?_⟩
      rw [hsp.fixr i (nf i hi), hsp.fixr i' (nf i' hi')] at e
      exact Ty.var.inj e
    obtain ⟨θ, hθ⟩ := unifyP_complete _ _ ρ' hrig st.eqs hsp.eqs
    have spec := unifyP_spec _ _ _ _ hθ
    -- the escape check passes
    have hesc : (st.flex.all fun (x : Nat × List Nat) =>
        (groundG st.isFlex θ x.1).fv.all fun h => h % 2 = 1 || h ∈ x.2) = true := by
      refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun h hh => ?_
      rw [Ty.fv_eq_fvs] at hh
      simp only [groundG] at hh
      rw [Ty.fvs_subst] at hh
      obtain ⟨h₀, hh₀, hh⟩ := List.mem_flatMap.mp hh
      by_cases hf : st.isFlex h₀ = true
      · simp [hf, Ty.fvs] at hh
      · simp only [hf, Bool.false_eq_true, ite_false, Ty.fvs, List.mem_singleton] at hh
        subst hh
        have hfix : ρ' h = .var h := hsp.fixr h fun y hy e => hf (by
          simp only [G2.isFlex, List.any_eq_true, beq_iff_eq]; exact ⟨y, hy, e⟩)
        have := Ty.mem_fvs_subst_var hfix _ hh₀
        rw [spec.mgu ρ' hsp.eqs] at this
        rcases hsp.flexok x hx h this with h₁ | h₁
        · simp [h₁]
        · simp [h₁]
    simp only [st₀] at hw'
    simp only [matchFctG2, hw', h₃', h₄', hθ, hesc, ite_true, Option.isSome_some]

end RowModules
