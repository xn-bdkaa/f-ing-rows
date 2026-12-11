import RowModules.Source

/-!
# Elaboration soundness, E1 (step 6e)

    elabM Γ M = some (Ξ, e)   ⟹   infer ⟦Γ⟧ e = some ⟦Ξ⟧

for every context `Γ` and module `M` (`elabM_sound`). Signatures need no proof: they produce
no terms, and every coercion between them is well typed by construction (C1, `coe_typed`).
No well-formedness hypothesis is needed either: whenever a check that holds on well-formed
input fails (e.g. a duplicate label), elaboration fails.
-/

namespace RowModules

/-! ## Shifts -/

theorem FTy.shift_shift (a b : Nat) (A : FTy) : (A.shift a).shift b = A.shift (a + b) := by
  simp only [FTy.shift, FTy.subst_comp]
  apply FTy.subst_ext; intro i
  simp [Subst.comp, Subst.shiftBy, Ty.subst]; omega

theorem FTy.shift_ex (k n : Nat) (A : FTy) :
    (FTy.ex n A).shift k = .ex n (A.subst ((Subst.shiftBy k).lift n)) := rfl

theorem FTy.subst_inst_zero (ts : Nat → Ty) (A : FTy) : A.subst (Subst.inst 0 0 ts) = A := by
  rw [FTy.subst_ext (Subst.inst_zero ts), FTy.subst_var]

theorem FTy.subst_inst_self (n : Nat) (A : FTy) : A.subst (Subst.inst n n Ty.var) = A := by
  rw [FTy.subst_ext (Subst.inst_var n), FTy.subst_var]

theorem Fields.tr_shift (k : Nat) (r : Fields) : (r.subst (Subst.shiftBy k)).tr = r.tr.shift k := by
  rw [Fields.tr_subst]; rfl

theorem Subst.shiftBy_lift (a b : Nat) (i : Nat) :
    (Subst.shiftBy a).lift b i = Subst.liftShift b a i := by
  simp only [Subst.lift, Subst.liftShift, Subst.shiftBy]
  split
  · rfl
  · simp [Ty.shift, Ty.rename]; omega

theorem Subst.inst_ofList_range (n : Nat) (ts : Nat → Ty) (i : Nat) :
    Subst.inst n 0 (Subst.ofList ((List.range n).map ts)) i = Subst.inst n 0 ts i := by
  simp only [Subst.inst]
  split
  · rename_i hi; exact Subst.ofList_range n ts hi
  · rfl

/-! ## Contexts and name resolution -/

theorem Env.tr_cons (e : Entry) (Γ : Env) : Env.tr (e :: Γ) = e.sig.tr :: Γ.tr := rfl

theorem Env.tr_shift (n : Nat) (Γ : Env) : (Γ.shift n).tr = FCtx.shift n Γ.tr := by
  simp [Env.tr, Env.shift, FCtx.shift, Sig.tr_shift]

theorem Env.find_typed (x : String) :
    ∀ (Γ : Env) (k : Nat) (t : Tm) (s : Sig) (Δ : List FTy), Δ.length = k →
      Γ.find x k = some (t, s) → Tm.infer (Δ ++ Γ.tr) t = some s.tr
  | [], _, _, _, _, _, h => by simp [Env.find] at h
  | e :: Γ, k, t, s, Δ, hk, h => by
      have hrec : Env.find x Γ (k + 1) = some (t, s) → Tm.infer (Δ ++ Env.tr (e :: Γ)) t = some s.tr := by
        intro h'
        have := Env.find_typed x Γ (k + 1) t s (Δ ++ [e.sig.tr]) (by simp [hk]) h'
        simpa [Env.tr_cons] using this
      have hk' : (Δ ++ Env.tr (e :: Γ))[k]? = some e.sig.tr := by
        rw [Env.tr_cons, List.getElem?_append_right (by omega)]; simp [hk]
      simp only [Env.find] at h
      split at h
      · split at h
        · cases h; exact hk'
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i s₀ hl
            cases h
            rw [hr] at hk'
            exact Tm.infer_proj hk' (by simp [Sig.tr, Fields.tr_lookup, hl])
          · exact hrec h
        · exact hrec h

theorem walkPath_typed {G : List FTy} :
    ∀ (p : SPath) (t : Tm) (s : Sig) (t' : Tm) (s' : Sig),
      Tm.infer G t = some s.tr → walkPath p (t, s) = some (t', s') → Tm.infer G t' = some s'.tr
  | [], t, s, t', s', ht, h => by simp [walkPath] at h; obtain ⟨rfl, rfl⟩ := h; exact ht
  | l :: p, t, .str r, t', s', ht, h => by
      simp only [walkPath] at h
      split at h
      · rename_i s₀ hl
        exact walkPath_typed p _ s₀ t' s' (Tm.infer_proj ht (by simp [Sig.tr, Fields.tr_lookup, hl])) h
      · cases h
  | _ :: _, _, .val _, _, _, _, h | _ :: _, _, .typ _, _, _, _, h
  | _ :: _, _, .sig _, _, _, _, h | _ :: _, _, .fct _ _ _, _, _, _, h => by simp [walkPath] at h

theorem Env.resolve_typed {Γ : Env} {p : SPath} {t : Tm} {s : Sig}
    (h : Γ.resolve p = some (t, s)) : Tm.infer Γ.tr t = some s.tr := by
  cases p with
  | nil => simp [Env.resolve] at h
  | cons x p =>
      simp only [Env.resolve] at h
      cases hf : Γ.find x 0 with
      | none => rw [hf] at h; cases h
      | some ts₀ =>
          obtain ⟨t₀, s₀⟩ := ts₀
          rw [hf] at h
          have h₀ := Env.find_typed x Γ 0 t₀ s₀ [] rfl hf
          exact walkPath_typed p t₀ s₀ t s (by simpa using h₀) h

/-! ## Core expressions -/

theorem elabE_typed : ∀ (Γ : Env) (E : ExpE) (τ : Ty) (t : Tm),
    elabE Γ E = some (τ, t) → Tm.infer Γ.tr t = some τ.toF
  | Γ, .lit _, τ, t, h => by simp [elabE] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | Γ, .path p, τ, t, h => by
      simp only [elabE] at h
      split at h
      · rename_i t₀ τ₀ hr; cases h
        have := Env.resolve_typed hr; simpa [Sig.tr] using this
      · cases h
  | Γ, .lam x T e, τ, t, h => by
      simp only [elabE] at h
      split at h
      · rename_i τ₁ _
        split at h
        · rename_i τ₂ b hb; cases h
          have := elabE_typed _ e τ₂ b hb
          rw [Env.tr_cons] at this
          simpa [Ty.toF, Sig.tr] using Tm.infer_lam this
        · cases h
      · cases h
  | Γ, .app f a, τ, t, h => by
      simp only [elabE] at h
      split at h
      · rename_i τ₁ τ₂ tf τ₁' ta hf ha
        split at h
        · rename_i heq; cases h; subst heq
          have h₁ := elabE_typed Γ f _ _ hf
          have h₂ := elabE_typed Γ a _ _ ha
          exact Tm.infer_app (by simpa [Ty.toF] using h₁) h₂
        · cases h
      · cases h

/-! ## Repacking -/

theorem infer_pack0 {G : List FTy} {t : Tm} {B : FTy} (h : Tm.infer G t = some B) :
    Tm.infer G (.pack [] t B) = some (.ex 0 B) :=
  Tm.infer_pack h (FTy.fsubst_inst_zero _ _).symm

theorem infer_repackId {G : List FTy} {n : Nat} {body : Tm} {R : FTy}
    (h : Tm.infer G body = some R) : Tm.infer G (repackId n body R) = some ((FTy.ex n R).shift n) := by
  have := Tm.infer_packT (ts := idTs n) (B := R.subst ((Subst.shiftBy n).lift n)) h (by
    simp only [idTs, List.length_map, List.length_range]
    rw [FTy.subst_shift_lift_inst, FTy.subst_inst_self])
  rw [show (idTs n).length = n by simp [idTs]] at this
  rw [FTy.shift_ex]; exact this

theorem infer_repack1 {G : List FTy} {a : Nat} {A R : FTy} {e body : Tm}
    (he : Tm.infer G e = some (.ex a A)) (hb : Tm.infer (A :: FCtx.shift a G) body = some R) :
    Tm.infer G (repack1 a e body R) = some (.ex a R) :=
  Tm.infer_unpack he (infer_repackId hb)

theorem infer_repack2 {G : List FTy} {a b : Nat} {A B R : FTy} {e₁ e₂ body : Tm}
    (h₁ : Tm.infer G e₁ = some (.ex a A)) (h₂ : Tm.infer (A :: FCtx.shift a G) e₂ = some (.ex b B))
    (hb : Tm.infer (B :: FCtx.shift b (A :: FCtx.shift a G)) body = some R) :
    Tm.infer G (repack2 a b e₁ e₂ body R) = some (.ex (a + b) R) := by
  have hp := infer_repackId (n := a + b) hb
  rw [← FTy.shift_shift] at hp
  exact Tm.infer_unpack h₁ (Tm.infer_unpack h₂ hp)

theorem infer_under {G : List FTy} {a : Nat} {A T : FTy} {e : Tm} (h : Tm.infer G e = some T) :
    Tm.infer (A :: FCtx.shift a G) (e.under a) = some (T.shift a) :=
  by
    have h' := Tm.infer_tsubst e (Subst.toF (Subst.shiftBy a)) G T h
    have hG : G.map (·.fsubst (Subst.toF (Subst.shiftBy a))) = FCtx.shift a G := by
      simp [FCtx.shift, FTy.shift, FTy.subst_eq_fsubst]
    rw [hG, ← FTy.subst_eq_fsubst] at h'
    exact Tm.infer_wk0 A h'

theorem nfStep_typed {G : List FTy} {x x' : ASig} {e e' : Tm} (he : Tm.infer G e = some x.tr)
    (h : nfStep x e = some (x', e')) : Tm.infer G e' = some x'.tr := by
  simp only [nfStep, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, h⟩ := h
  cases h
  exact Tm.infer_app (coeA_typed _ _ c G hc) he

theorem concatTm_typed {G : List FTy} {srcY rY srcZ rZ : Fields} {body : Tm}
    (hy : Tm.infer G (.var 1) = some srcY.tr) (hz : Tm.infer G (.var 0) = some srcZ.tr)
    (h : concatTm srcY rY srcZ rZ = some body) : Tm.infer G body = some (rY.append rZ).tr := by
  simp only [concatTm] at h
  cases hs : Tm.select srcZ (.var 0) rZ .rnil with
  | none => rw [hs] at h; cases h
  | some tz =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      have htz := Tm.infer_select_nil hz hs
      rw [Fields.tr_append]
      exact Tm.infer_select hy htz rY body h

/-- The two record variables after `unpack ⟨a, y⟩ … unpack ⟨b, z⟩`. -/
theorem infer_vars₂ (G : List FTy) (a b : Nat) (r : Fields) (B : FTy) :
    Tm.infer (B :: FCtx.shift b (r.tr :: FCtx.shift a G)) (.var 1) =
        some (r.subst (Subst.shiftBy b)).tr ∧
      Tm.infer (B :: FCtx.shift b (r.tr :: FCtx.shift a G)) (.var 0) = some B := by
  constructor
  · simp [Tm.infer, FCtx.shift, Fields.tr_shift]
  · rfl

/-! ## E1 -/

mutual
  theorem elabM_sound : ∀ (Γ : Env) (M : ModE) (x : ASig) (e : Tm),
      elabM Γ M = some (x, e) → Tm.infer Γ.tr e = some x.tr
    | Γ, .path p, x, e, h => by
        simp only [elabM, Option.map_eq_some_iff] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := h
        cases h
        exact infer_pack0 (Env.resolve_typed hr)
    | Γ, .struct Bs, x, e, h => by
        simp only [elabM] at h
        exact elabBs_sound Γ 0 .nil _ Bs x e (infer_pack0 rfl) h
    | Γ, .fct X S M, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i n s _
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨xM, eM⟩, hM, h⟩ := h
          cases h
          have ih := elabM_sound _ M xM eM hM
          rw [Env.tr_cons, Env.tr_shift] at ih
          exact infer_pack0 (Tm.infer_tlam (Tm.infer_lam ih))
        · cases h
    | Γ, .app P₁ P₂, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i t₁ n s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts _
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨c, hc, h⟩ := h
            cases h
            have h₁ := Env.resolve_typed hr₁
            have h₂ := Env.resolve_typed hr₂
            have hcT := coe_typed _ _ c Γ.tr hc
            rw [Sig.tr_subst] at hcT
            have hv := Tm.infer_tappT (ts := (List.range n).map ts) h₁ (by simp)
            rw [FTy.subst_ext (Subst.inst_ofList_range n ts)] at hv
            rw [ASig.tr_subst]
            exact Tm.infer_app hv (Tm.infer_app hcT h₂)
          · cases h
        · cases h
    | Γ, .seal M S, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i xM eM y hM _
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨c, hc, h⟩ := h
          cases h
          exact Tm.infer_app (coeA_typed _ _ c _ hc) (elabM_sound Γ M xM eM hM)
        · cases h
    | Γ, .ext M₁ M₂, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i a r₁ e₁ b r₂ e₂ hM₁ hM₂
          split at h
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨body, hb, h⟩ := h
            cases h
            have i₁ := elabM_sound Γ M₁ _ e₁ hM₁
            have i₂ := infer_under (a := a) (A := r₁.tr) (elabM_sound Γ M₂ _ e₂ hM₂)
            simp only [ASig.tr, Sig.tr, FTy.shift_ex] at i₁ i₂
            rw [← Fields.tr_subst, Fields.subst_ext (Subst.shiftBy_lift a b)] at i₂
            obtain ⟨hy, hz⟩ := infer_vars₂ Γ.tr a b r₁ (r₂.subst (Subst.liftShift b a)).tr
            exact infer_repack2 i₁ i₂ (concatTm_typed hy hz hb)
          · cases h
        · cases h
    | Γ, .remove M p, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i a s eM hM
          split at h
          · rename_i s' t hs ht
            have i := elabM_sound Γ M _ eM hM
            simp only [ASig.tr] at i
            have hv : Tm.infer (s.tr :: FCtx.shift a Γ.tr) (.var 0) = some s.tr := rfl
            have hbT := Tm.infer_removePath p s (.var 0) s' t hv hs ht
            exact nfStep_typed (infer_repack1 i hbT) h
          · cases h
        · cases h
    | Γ, .over M₁ M₂, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i a r₁ e₁ b r₂ e₂ hM₁ hM₂
          split at h
          · rename_i body hb
            have i₁ := elabM_sound Γ M₁ _ e₁ hM₁
            have i₂ := infer_under (a := a) (A := r₁.tr) (elabM_sound Γ M₂ _ e₂ hM₂)
            simp only [ASig.tr, Sig.tr, FTy.shift_ex] at i₁ i₂
            rw [← Fields.tr_subst, Fields.subst_ext (Subst.shiftBy_lift a b)] at i₂
            obtain ⟨hy, hz⟩ := infer_vars₂ Γ.tr a b r₁ (r₂.subst (Subst.liftShift b a)).tr
            exact nfStep_typed (infer_repack2 i₁ i₂ (concatTm_typed hy hz hb)) h
          · cases h
        · cases h
    | Γ, .with_ M Bs, x, e, h => by
        simp only [elabM] at h
        split at h
        · rename_i a r eM hM
          split at h
          · rename_i x' e' hBs
            have i := elabM_sound Γ M _ eM hM
            exact nfStep_typed (elabBs_sound Γ a r eM Bs x' e' i hBs) h
          · cases h
        · cases h

  theorem elabB_sound : ∀ (Γ : Env) (B : BindE) (x : ASig) (e : Tm),
      elabB Γ B = some (x, e) → Tm.infer Γ.tr e = some x.tr
    | Γ, .val l E, x, e, h => by
        simp only [elabB, Option.map_eq_some_iff] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := h
        cases h
        exact infer_pack0 (Tm.infer_rcons (elabE_typed Γ E τ t hE) rfl)
    | Γ, .typ l T, x, e, h => by
        simp only [elabB, Option.map_eq_some_iff] at h
        obtain ⟨τ, _, h⟩ := h
        cases h
        exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
    | Γ, .module l M, x, e, h => by
        simp only [elabB] at h
        split at h
        · rename_i a s eM hM
          cases h
          have i := elabM_sound Γ M _ eM hM
          exact infer_repack1 i (Tm.infer_rcons rfl rfl)
        · cases h
    | Γ, .sig l S, x, e, h => by
        simp only [elabB, Option.map_eq_some_iff] at h
        obtain ⟨y, _, h⟩ := h
        cases h
        exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
    | Γ, .include M, x, e, h => by
        simp only [elabB] at h
        exact elabM_sound Γ M x e h

  theorem elabBs_sound : ∀ (Γ : Env) (a : Nat) (r : Fields) (e₀ : Tm) (Bs : Binds) (x : ASig) (e : Tm),
      Tm.infer Γ.tr e₀ = some (ASig.ex a (.str r)).tr →
      elabBs Γ a r e₀ Bs = some (x, e) → Tm.infer Γ.tr e = some x.tr
    | Γ, a, r, e₀, .nil, x, e, h₀, h => by
        simp only [elabBs] at h; cases h; exact h₀
    | Γ, a, r, e₀, .cons B Bs, x, e, h₀, h => by
        simp only [elabBs] at h
        split at h
        · rename_i b rB eB hB
          split at h
          · rename_i body hb
            have iB := elabB_sound _ B _ eB hB
            rw [Env.tr_cons, Env.tr_shift] at iB
            simp only [ASig.tr, Sig.tr] at h₀ iB
            obtain ⟨hy, hz⟩ := infer_vars₂ Γ.tr a b r rB.tr
            have hbT := concatTm_typed hy hz hb
            exact elabBs_sound Γ (a + b) _ _ Bs x e (infer_repack2 h₀ iB hbT) h
          · cases h
        · cases h
end

/-- **E1** for closed modules. -/
theorem elab_sound {M : ModE} {x : ASig} {e : Tm} (h : elabM [] M = some (x, e)) :
    Tm.infer [] e = some x.tr :=
  elabM_sound [] M x e h

end RowModules
