import RowModules.Source2

/-!
# E2: elaboration soundness with rows (kernel E2a)

    elabM2 C M = some (Ξ, e)   ⟹   infer ⟦C.env⟧ e = some ⟦Ξ⟧

for every context and module of the kernel (`elabM2_sound`). As for E1, no well-formedness
hypothesis is needed: the checks elaboration makes (well-kinded signatures before a coercion, the
field checks of record selection) are enough. Generalizes Layer 1's `ElabSound.lean`.
-/

namespace RowModules

/-! ## Shifts and contexts -/

theorem Sig2.tr_shift (k : Nat) (s : Sig2) : (s.rename (· + k)).tr = s.tr.shift k := by
  rw [Sig2.tr_rename, FTy.shift_eq_fsubst]

theorem Env2.tr_shift (n : Nat) (E : Env2) : (E.shift n).tr = FCtx.shift n E.tr := by
  simp [Env2.tr, Env2.shift, FCtx.shift, Sig2.tr_shift]

theorem Env2.tr_cons (e : Entry2) (E : Env2) : Env2.tr (e :: E) = e.sig.tr :: E.tr := rfl

theorem Cx.bind_tr (C : Cx) (ks : List Kind2) (ns : List (Option String)) :
    (C.bind ks ns).env.tr = FCtx.shift ks.length C.env.tr := Env2.tr_shift _ _

theorem Row2.ofFlat_rename (f : Nat → Nat) : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).rename f = Row2.ofFlat (fs.map fun p => (p.1, p.2.rename f)) (t.map f)
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp [Row2.ofFlat, Row2.rename, Row2.ofFlat_rename f fs t]

/-- A closed flat record translates to the record of its fields. -/
def FTy.recOf (fs : List (Label × Sig2)) (T : FTy) : FTy :=
  fs.foldr (fun p T => .rcons p.1 p.2.tr T) T

theorem Row2.ofFlat_tr_none : ∀ fs : List (Label × Sig2),
    (Row2.ofFlat fs none).tr = FTy.recOf fs .rnil
  | [] => rfl
  | (l, s) :: fs => by
      have ih := Row2.ofFlat_tr_none fs
      simp only [Row2.ofFlat, Row2.tr, FTy.recOf, List.foldr_cons] at ih ⊢
      rw [ih]

theorem FTy.recOf_append (fs gs : List (Label × Sig2)) (T : FTy) :
    FTy.recOf (fs ++ gs) T = FTy.recOf fs (FTy.recOf gs T) := by
  simp [FTy.recOf, List.foldr_append]

theorem closedRec_tr (fs : List (Label × Sig2)) : (closedRec fs).tr = FTy.recOf fs .rnil := by
  simp [closedRec, Sig2.tr, Row2.ofFlat_tr_none]

theorem FCtx.shift_shift (a b : Nat) (G : List FTy) :
    FCtx.shift b (FCtx.shift a G) = FCtx.shift (a + b) G := by
  simp [FCtx.shift, FTy.shift_shift]

/-! ## Name resolution -/

theorem walkPath2_typed {G : List FTy} :
    ∀ (p : SPath) (t : Tm) (s : Sig2) (t' : Tm) (s' : Sig2),
      Tm.infer G t = some s.tr → walkPath2 p (t, s) = some (t', s') → Tm.infer G t' = some s'.tr
  | [], t, s, t', s', ht, h => by
      simp only [walkPath2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ht
  | l :: p, t, .str r, t', s', ht, h => by
      simp only [walkPath2] at h
      split at h
      · rename_i q c hac
        exact walkPath2_typed p _ c t' s' (Tm.infer_projs q ht (Row2.access_tr hac)) h
      · cases h
  | _ :: _, _, .val _, _, _, _, h | _ :: _, _, .typ _, _, _, _, h
  | _ :: _, _, .sig _, _, _, _, h | _ :: _, _, .rcomp _, _, _, _, h
  | _ :: _, _, .fct _ _ _, _, _, _, h => by simp [walkPath2] at h

theorem Env2.find_typed (x : String) :
    ∀ (E : Env2) (k : Nat) (t : Tm) (s : Sig2) (Δ : List FTy), Δ.length = k →
      E.find x k = some (t, s) → Tm.infer (Δ ++ E.tr) t = some s.tr
  | [], _, _, _, _, _, h => by simp [Env2.find] at h
  | e :: E, k, t, s, Δ, hk, h => by
      have hrec : Env2.find x E (k + 1) = some (t, s) →
          Tm.infer (Δ ++ Env2.tr (e :: E)) t = some s.tr := by
        intro h'
        have := Env2.find_typed x E (k + 1) t s (Δ ++ [e.sig.tr]) (by simp [hk]) h'
        simpa [Env2.tr_cons] using this
      have hk' : (Δ ++ Env2.tr (e :: E))[k]? = some e.sig.tr := by
        rw [Env2.tr_cons, List.getElem?_append_right (by omega)]; simp [hk]
      simp only [Env2.find] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact hk'
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i q c hac
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [hr] at hk'
            exact Tm.infer_projs q hk' (Row2.access_tr hac)
          · exact hrec h
        · exact hrec h

theorem Env2.resolve_typed {E : Env2} {p : SPath} {t : Tm} {s : Sig2}
    (h : E.resolve p = some (t, s)) : Tm.infer E.tr t = some s.tr := by
  cases p with
  | nil => simp [Env2.resolve] at h
  | cons x p =>
      simp only [Env2.resolve, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t₀, s₀⟩, hf, h⟩ := h
      have h₀ := Env2.find_typed x E 0 t₀ s₀ [] rfl hf
      exact walkPath2_typed p t₀ s₀ t s (by simpa using h₀) h

/-! ## Core expressions -/

theorem elabE2_typed : ∀ (E : Env2) (X : ExpE) (τ : Ty) (t : Tm),
    elabE2 E X = some (τ, t) → Tm.infer E.tr t = some τ.toF
  | E, .lit _, τ, t, h => by simp [elabE2] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | E, .path p, τ, t, h => by
      simp only [elabE2] at h
      split at h
      · rename_i t₀ τ₀ hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [Sig2.tr] using Env2.resolve_typed hr
      · cases h
  | E, .lam x T e, τ, t, h => by
      simp only [elabE2] at h
      split at h
      · rename_i τ₁ _
        split at h
        · rename_i τ₂ b hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := elabE2_typed _ e τ₂ b hb
          rw [Env2.tr_cons] at this
          simpa [Ty.toF, Sig2.tr] using Tm.infer_lam this
        · cases h
      · cases h
  | E, .app f a, τ, t, h => by
      simp only [elabE2] at h
      split at h
      · rename_i τ₁ τ₂ tf τ₁' ta hf ha
        split at h
        · rename_i heq
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          subst heq
          have h₁ := elabE2_typed E f _ _ hf
          have h₂ := elabE2_typed E a _ _ ha
          exact Tm.infer_app (by simpa [Ty.toF] using h₁) h₂
        · cases h
      · cases h

/-! ## Records from projections -/

theorem Tm.infer_selectR {G : List FTy} {src : Row2} {y tail : Tm} {T : FTy}
    (hy : Tm.infer G y = some src.tr) (ht : Tm.infer G tail = some T) :
    ∀ (fs : List (Label × Sig2)) (t : Tm), Tm.selectR src y fs tail = some t →
      Tm.infer G t = some (FTy.recOf fs T)
  | [], t, h => by simp only [Tm.selectR, Option.some.injEq] at h; subst h; exact ht
  | (l, c) :: fs, t, h => by
      simp only [Tm.selectR] at h
      split at h
      · rename_i q c' hac
        split at h
        · rename_i hc
          subst hc
          obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
          exact Tm.infer_rcons (Tm.infer_projs q hy (Row2.access_tr hac))
            (Tm.infer_selectR hy ht fs t' ht')
        · cases h
      · cases h

/-! ## Instantiation at application (outer context unshifted) -/

theorem FTy.subst_shift0_lift (n : Nat) (A : FTy) : A.subst ((Subst.shiftBy 0).lift n) = A := by
  rw [FTy.subst_ext (σ := (Subst.shiftBy 0).lift n) (τ := Ty.var) (fun i => by
    simp only [Subst.lift, Subst.shiftBy]; split
    · rfl
    · simp [Ty.shift, Ty.rename]; omega), FTy.subst_var]

/-! ## E2 -/

mutual
  theorem elabM2_sound : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm),
      elabM2 C M = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, .path p, x, e, h => by
        simp only [elabM2, Option.map_eq_some_iff] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [ASig2.tr] using infer_pack0 (Env2.resolve_typed hr)
    | C, .struct Bs, x, e, h => by
        simp only [elabM2] at h
        exact elabBs2_sound C [] [] _ Bs x e (infer_pack0 rfl) h
    | C, .fct rows X S M, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s _
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨x₀, e₀⟩, hm, h⟩ := h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have he := elabM2_sound _ M x₀ e₀ hm
            simp only [Cx.push, Env2.tr_cons, Cx.bind_tr, FCtx.shift_shift] at he
            have hb := Tm.infer_tlam (n := (ks ++ rowKinds rows).length)
              (Γ := C.env.tr) (Tm.infer_lam (by
                rw [List.length_append, Nat.add_comm]; exact he))
            simpa [ASig2.tr, Sig2.tr] using infer_pack0 hb
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts rs hm
            split at h
            · rename_i hwk
              simp only [Bool.and_eq_true] at hwk
              obtain ⟨⟨⟨hs₂, hs⟩, hx⟩, hw⟩ := hwk
              obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hk := Subst2.inst_kok (ks' := []) (Γ := C.kinds) (by simpa using hw)
              have hsk := Sig2.wkB_sound _ hs
              have hxk := ASig2.wkB_sound _ hx
              have h₁ := Env2.resolve_typed hr₁
              have h₂ := Env2.resolve_typed hr₂
              have hcd := coe2_typed d8Solver elabFuel C.kinds s₂ _ c C.env.tr
                (Sig2.wkB_sound _ hs₂) (by simpa using Sig2.WK_substK hk s hsk) hc
              have ht := Tm.infer_tapp (ts := Subst2.witTys ks ts rs) (e := t₁)
                (B := FTy.arr s.tr x₀.tr) h₁ (Subst2.witTys_length ks ts rs)
              have e₁ := Subst2.tapp_inst_tr ks C.kinds 0 ts rs (FTy.arr s.tr x₀.tr)
              rw [FTy.subst_shift0_lift] at e₁
              rw [e₁] at ht
              simp only [FTy.fsubst] at ht
              rw [← Sig2.tr_subst _ s hsk, ← ASig2.tr_subst _ x₀ hxk] at ht
              exact Tm.infer_app ht (Tm.infer_app hcd h₂)
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i x₀ e₀ y hm hs
          split at h
          · rename_i hwk
            simp only [Bool.and_eq_true] at hwk
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact Tm.infer_app (coeA2_typed d8Solver elabFuel C.kinds x₀ _ c C.env.tr
              (ASig2.wkB_sound _ hwk.1) (ASig2.wkB_sound _ hwk.2) hc) (elabM2_sound C M x₀ e₀ hm)
          · cases h
        · cases h
  theorem elabB2_sound : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm),
      elabB2 C B = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, .val l X, x, e, h => by
        simp only [elabB2, Option.map_eq_some_iff] at h
        obtain ⟨⟨τ, t⟩, ht, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := elabE2_typed _ X τ t ht
        simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
          List.foldr_nil, Sig2.tr]
        exact infer_pack0 (Tm.infer_rcons this rfl)
    | C, .typ l T, x, e, h => by
        simp only [elabB2, Option.map_eq_some_iff] at h
        obtain ⟨τ, _, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
          List.foldr_nil, Sig2.tr]
        exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
    | C, .module l M, x, e, h => by
        simp only [elabB2] at h
        split at h
        · rename_i ks s e₀ hm
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have he := elabM2_sound C M _ e₀ hm
          simp only [ASig2.tr] at he
          simp only [ASig2.tr, closedRec_tr, FTy.recOf, List.foldr_cons, List.foldr_nil]
          exact infer_repack1 he (Tm.infer_rcons rfl rfl)
        · cases h
    | C, .sig l S, x, e, h => by
        simp only [elabB2, Option.map_eq_some_iff] at h
        obtain ⟨y, _, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
          List.foldr_nil, Sig2.tr]
        exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
    | C, .include M, x, e, h => by
        simp only [elabB2] at h
        exact elabM2_sound C M x e h
  theorem elabBs2_sound : ∀ (C : Cx) (ks : List Kind2) (fs : List (Label × Sig2)) (e₀ : Tm)
      (Bs : Binds2) (x : ASig2) (e : Tm),
      Tm.infer C.env.tr e₀ = some (ASig2.ex ks (closedRec fs)).tr →
      elabBs2 C ks fs e₀ Bs = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, ks, fs, e₀, .nil, x, e, h₀, h => by
        simp only [elabBs2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact h₀
    | C, ks, fs, e₀, .cons B Bs, x, e, h₀, h => by
        simp only [elabBs2] at h
        split at h
        · rename_i kb rB eB hb
          split at h
          · rename_i hcl
            split at h
            · rename_i body hbody
              have hB := elabB2_sound _ B _ eB hb
              simp only [Cx.push, Env2.tr_cons, Cx.bind_tr, ASig2.tr, Sig2.tr] at hB
              simp only [ASig2.tr] at h₀
              obtain ⟨tz, hz, hy⟩ := Option.bind_eq_some_iff.mp hbody
              -- the two record variables
              have h1 : Tm.infer (rB.tr :: FCtx.shift kb.length ((closedRec fs).tr ::
                  FCtx.shift ks.length C.env.tr)) (.var 1) =
                  some (Row2.ofFlat (fs.map fun p => (p.1, p.2.rename (· + kb.length))) none).tr := by
                have : (closedRec fs).tr.shift kb.length =
                    (Row2.ofFlat (fs.map fun p => (p.1, p.2.rename (· + kb.length))) none).tr := by
                  rw [← Sig2.tr_shift]
                  simp [closedRec, Sig2.rename, Row2.ofFlat_rename, Sig2.tr]
                simp [Tm.infer, FCtx.shift, this]
              have h0 : Tm.infer (rB.tr :: FCtx.shift kb.length ((closedRec fs).tr ::
                  FCtx.shift ks.length C.env.tr)) (.var 0) = some rB.tr := rfl
              have htz := Tm.infer_selectR h0 rfl _ tz hz
              have hbt := Tm.infer_selectR h1 htz _ body hy
              rw [← FTy.recOf_append, ← closedRec_tr] at hbt
              have he' := infer_repack2 h₀ hB hbt
              refine elabBs2_sound C (kb ++ ks) _ _ Bs x e ?_ h
              simp only [ASig2.tr, List.length_append]
              rw [Nat.add_comm]; exact he'
            · cases h
          · cases h
        · cases h
end

end RowModules
