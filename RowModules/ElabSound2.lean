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

theorem Tm.infer_buildR {G : List FTy} {ovr : List (Label × Tm × Sig2)} {srcs : List (Tm × Row2)}
    (hs : ∀ p ∈ srcs, Tm.infer G p.1 = some p.2.tr)
    (ho : ∀ q ∈ ovr, Tm.infer G q.2.1 = some q.2.2.tr) :
    ∀ (R : Row2) (t : Tm), Tm.buildR ovr srcs R = some t → Tm.infer G t = some R.tr
  | .nil, t, h => by simp only [Tm.buildR, Option.some.injEq] at h; subst h; rfl
  | .cons l c rest, t, h => by
      simp only [Tm.buildR] at h
      split at h
      · rename_i t₁ tr hf hr
        simp only [Option.some.injEq] at h
        subst h
        refine Tm.infer_rcons ?_ (Tm.infer_buildR hs ho rest tr hr)
        cases hq : ovr.find? (fun x => decide (x.1 = l)) with
        | some q =>
            obtain ⟨l', t', c'⟩ := q
            simp only [hq] at hf
            split at hf
            · rename_i hc
              simp only [Option.some.injEq] at hf
              subst hf; subst hc
              exact ho _ (List.mem_of_find?_eq_some hq)
            · cases hf
        | none =>
            simp only [hq] at hf
            obtain ⟨⟨y, r⟩, hm, hf2⟩ := List.exists_of_findSome?_eq_some hf
            split at hf2
            · rename_i q c' hac
              split at hf2
              · rename_i hc
                subst hc
                simp only [Option.some.injEq] at hf2
                rw [← hf2]
                exact Tm.infer_projs q (hs _ hm) (Row2.access_tr hac)
              · cases hf2
            · cases hf2
      · cases h
  | .tail (.var j), t, h => by
      simp only [Tm.buildR] at h
      obtain ⟨⟨y, r⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some h
      split at hf
      · rename_i q j' hta
        split at hf
        · rename_i hj
          subst hj
          simp only [Option.some.injEq] at hf
          subst hf
          exact Tm.infer_rcons (Tm.infer_projs q (hs _ hm) (Row2.tailAccess_tr hta)) rfl
        · cases hf
      · cases hf
  | .tail (.nest r), t, h => by
      simp only [Tm.buildR] at h
      obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
      exact Tm.infer_rcons (Tm.infer_buildR hs ho r t' ht') rfl

theorem Tm.removePath2_typed {G : List FTy} : ∀ (p : SPath) (s : Sig2) (y t : Tm) (s' : Sig2),
    Tm.infer G y = some s.tr → Tm.removePath2 p s y = some (t, s') → Tm.infer G t = some s'.tr
  | [l], .str r, y, t, s', hy, h => by
      simp only [Tm.removePath2, Option.map_eq_some_iff] at h
      obtain ⟨t₀, ht₀, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Tm.infer_buildR (by simpa [Sig2.tr] using hy) (by simp) _ _ ht₀
  | l :: k :: p, .str r, y, t, s', hy, h => by
      simp only [Tm.removePath2] at h
      split at h
      · rename_i q c hac
        split at h
        · rename_i t₁ c' h₁
          have ht₁ := Tm.removePath2_typed (k :: p) c _ t₁ c'
            (Tm.infer_projs q hy (Row2.access_tr hac)) h₁
          obtain ⟨t₀, ht₀, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Tm.infer_buildR (by simpa [Sig2.tr] using hy) (by simpa using ht₁) _ _ ht₀
        · cases h
      · cases h
  | [], _, _, _, _, _, h | _ :: _, .val _, _, _, _, _, h | _ :: _, .typ _, _, _, _, _, h
  | _ :: _, .sig _, _, _, _, _, h | _ :: _, .rcomp _, _, _, _, _, h
  | _ :: _, .fct _ _ _, _, _, _, _, h => by simp [Tm.removePath2] at h

theorem ASig2.left_tr (b : Nat) (r : Row2) : (ASig2.left b r).tr = r.tr.shift b := by
  have := Sig2.tr_shift b (.str r)
  simpa [Sig2.rename, Sig2.tr, ASig2.left] using this

theorem ASig2.right_tr (a b : Nat) (r : Row2) :
    (ASig2.right a b r).tr = r.tr.subst ((Subst.shiftBy a).lift b) := by
  rw [ASig2.right, Row2.tr_rename, FTy.subst_eq_fsubst]
  apply FTy.fsubst_ext; intro i
  simp only [Subst.toF, Subst.shiftBy_lift, Subst.liftShift, Ren.lift]
  split <;> simp [Ty.toF] <;> omega

/-! ## Instantiation at application (outer context unshifted) -/

theorem FTy.subst_shift0_lift (n : Nat) (A : FTy) : A.subst ((Subst.shiftBy 0).lift n) = A := by
  rw [FTy.subst_ext (σ := (Subst.shiftBy 0).lift n) (τ := Ty.var) (fun i => by
    simp only [Subst.lift, Subst.shiftBy]; split
    · rfl
    · simp [Ty.shift, Ty.rename]; omega), FTy.subst_var]

/-- The term of `M₁ + M₂` and `M₁ // M₂`: unpack both, build the result record from the two
operands (moved into the combined context), repack. -/
theorem infer_combine {G : List FTy} {ks₁ ks₂ ks : List Kind2} {r₁ r₂ R : Row2} {e₁ e₂ body : Tm}
    (h₁ : Tm.infer G e₁ = some (.ex ks₁.length r₁.tr))
    (h₂ : Tm.infer G e₂ = some (.ex ks₂.length r₂.tr))
    (hl : ks.length = ks₁.length + ks₂.length)
    (hb : Tm.buildR [] [(.var 1, ASig2.left ks₂.length r₁),
      (.var 0, ASig2.right ks₁.length ks₂.length r₂)] R = some body) :
    Tm.infer G (repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body R.tr) =
      some (ASig2.ex ks (.str R)).tr := by
  have h₂' := infer_under (A := r₁.tr) (a := ks₁.length) h₂
  rw [FTy.shift_ex, ← ASig2.right_tr] at h₂'
  have hbt := Tm.infer_buildR
    (G := (ASig2.right ks₁.length ks₂.length r₂).tr :: FCtx.shift ks₂.length
      (r₁.tr :: FCtx.shift ks₁.length G)) (ovr := []) (by
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · simp [Tm.infer, FCtx.shift, ASig2.left_tr]
      · rfl) (by simp) R body hb
  have := infer_repack2 h₁ h₂' hbt
  simp only [ASig2.tr, Sig2.tr, hl]; exact this

/-! ## E2 -/


/-- Finishing a module operation keeps the term typed at the (collected) signature. -/
theorem mem_order_idx {l : List Nat} (hnd : l.Nodup) {i : Nat} (hi : i ∈ l) :
    ∃ k, k < l.length ∧ l.idxOf? i = some k ∧ l.getD k 0 = i := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
  have e : l.getD k 0 = l[k] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  refine ⟨k, hk, ?_, e⟩
  rw [← e]; exact idxOf?_getD_nodup hnd hk

/-- Instantiating `gc`'s renamed body with the kept binders gives the body back. -/
theorem gc_inst_eq (ks : List Kind2) (s : Sig2) (kt : Bool) :
    (s.subst (canon2 ks.length (gcOrder ks s kt))).subst
      (Subst2.inst (nfKinds ks (gcOrder ks s kt)).length ks.length
        (fun k => .var ((gcOrder ks s kt).getD k 0))
        (fun k => .var ((gcOrder ks s kt).getD k 0))) = s := by
  have hnd : (gcOrder ks s kt).Nodup := (List.nodup_range).filter _
  rw [Sig2.subst_comp]
  refine (Sig2.subst_ext_fv (τ := Subst2.id) s (fun i hi => ?_) (fun i hi => ?_)).trans
    (Sig2.subst_id s)
  · simp only [Subst2.comp, canon2, Subst2.id]
    by_cases hlt : i < ks.length
    · have hm : i ∈ gcOrder ks s kt := mem_gcOrder.mpr ⟨hlt, .inr (.inl hi)⟩
      obtain ⟨k, hk, hidx, hget⟩ := mem_order_idx hnd hm
      simp only [hlt, ite_true, hidx, Ty.subst, Subst2.inst, nfKinds_length, hk, hget]
    · simp only [hlt, ite_false, Ty.subst, Subst2.inst, nfKinds_length]
      rw [if_neg (by omega)]; congr 1; omega
  · simp only [Subst2.comp, canon2, Subst2.id]
    by_cases hlt : i < ks.length
    · have hm : i ∈ gcOrder ks s kt := mem_gcOrder.mpr ⟨hlt, .inr (.inr hi)⟩
      obtain ⟨k, hk, hidx, hget⟩ := mem_order_idx hnd hm
      simp only [hlt, ite_true, hidx, Tail2.subst, Subst2.inst, nfKinds_length, hk, hget]
    · simp only [hlt, ite_false, Tail2.subst, Subst2.inst, nfKinds_length]
      rw [if_neg (by omega)]; congr 1; omega

/-- The kept binders, as witnesses, have their kinds. -/
theorem gc_witWKB {Γ : Ctx2} (ks : List Kind2) (s : Sig2) (kt : Bool) :
    witWKB (ks ++ Γ) (nfKinds ks (gcOrder ks s kt)) (fun k => .var ((gcOrder ks s kt).getD k 0))
      (fun k => .var ((gcOrder ks s kt).getD k 0)) = true := by
  generalize hord : gcOrder ks s kt = order
  let ks' := nfKinds ks order
  let w : Nat → Ty := fun k => .var (order.getD k 0)
  let wr : Nat → Tail2 := fun k => .var (order.getD k 0)
  show witWKB (ks ++ Γ) ks' w wr = true
  refine List.all_eq_true.mpr (fun k hk => ?_)
  have hk' : k < order.length := by
    have := List.mem_range.mp hk; simpa [ks', nfKinds_length] using this
  have hkd := nfKinds_getElem? (ks := ks) hk'
  have hm : order.getD k 0 ∈ order := by simp [List.getElem?_eq_getElem hk']
  simp only [ks', w, wr]
  rw [hkd]
  generalize order.getD k 0 = i at hm
  have hlt : i < ks.length := by
    have hm' : i ∈ gcOrder ks s kt := by rw [hord]; exact hm
    exact (mem_gcOrder.mp hm').1
  have hget : (ks ++ Γ)[i]? = some ks[i] := by
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  have e : ks.getD i .ty = ks[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [e]
  cases hk₀ : ks[i] with
  | ty => simp [Kind2.norm, Ty.wkB, hget, hk₀]
  | row L => simp [Kind2.norm, Tail2.wkB, hget, hk₀]

/-- **The repacking coercion is well-typed.** -/
theorem gcCoe_typed {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {kt : Bool} (Γt : List FTy)
    (hs : s.WK (ks ++ Γ)) :
    Tm.infer Γt (gcCoe kt ks s) = some (.arr (ASig2.ex ks s).tr
      (ASig2.ex (nfKinds ks (gcOrder ks s kt))
        (s.subst (canon2 ks.length (gcOrder ks s kt)))).tr) := by
  have hnd : (gcOrder ks s kt).Nodup := (List.nodup_range).filter _
  generalize hord : gcOrder ks s kt = order at hnd
  let ks' := nfKinds ks order
  let w : Nat → Ty := fun k => .var (order.getD k 0)
  let wr : Nat → Tail2 := fun k => .var (order.getD k 0)
  let s' := s.subst (canon2 ks.length order)
  have hy : s'.WK (ks' ++ Γ) := by
    have := Sig2.WK_subst (canon2_ok (ks := ks) (order := order) (Γ := Γ)) s hs
    exact this
  have hwk : witWKB (ks ++ Γ) ks' w wr = true := by
    have := gc_witWKB (Γ := Γ) ks s kt
    rw [hord] at this
    exact this
  have hk := Subst2.inst_kok (Γ := Γ) hwk
  have E : s'.subst (Subst2.inst ks'.length ks.length w wr) = s := by
    have := gc_inst_eq ks s kt
    rw [hord] at this
    exact this
  obtain ⟨Γ', hΓ'⟩ : ∃ Γ', Γ' = s.tr :: FCtx.shift ks.length ((ASig2.ex ks s).tr :: Γt) :=
    ⟨_, rfl⟩
  have h0 : Tm.infer Γ' (.var 0) =
      some (s'.tr.fsubst ((Subst2.inst ks'.length ks.length w wr).toF (ks' ++ Γ))) := by
    rw [← Sig2.tr_subst _ s' hy, E, hΓ']; rfl
  have hp' := Tm.infer_pack (ts := Subst2.witTys ks' w wr)
    (B := s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)) h0
    (by rw [Subst2.witTys_length, Subst2.tapp_inst_tr ks' Γ])
  rw [Subst2.witTys_length] at hp'
  rw [hΓ'] at hp'
  have hu := Tm.infer_unpack (C := (ASig2.ex ks' s').tr) (n := ks.length) (B := s.tr)
    (Γ := (ASig2.ex ks s).tr :: Γt) (e₁ := .var 0) rfl hp'
  subst hord
  exact Tm.infer_lam hu

/-- `close` either keeps `∃ks. Σ` or is `gc`'s renaming. -/
theorem close_cases {ks ks' : List Kind2} {s s' : Sig2} {kt : Bool}
    (h : ASig2.close ks s kt = some (.ex ks' s')) :
    (ks' = ks ∧ s' = s) ∨
      (ks' = nfKinds ks (gcOrder ks s kt) ∧ s' = s.subst (canon2 ks.length (gcOrder ks s kt))) := by
  unfold ASig2.close ASig2.gc at h
  by_cases hc : (gcOrder ks s kt).length = ks.length
  · rw [if_pos hc] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq, ASig2.ex.injEq] at h; exact .inl ⟨h.1.symm, h.2.symm⟩
    · cases h
  · rw [if_neg hc] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq, ASig2.ex.injEq] at h; exact .inr ⟨h.1.symm, h.2.symm⟩
    · cases h

theorem finishM_sound {kt : Bool} {C : Cx} {x y : ASig2} {e e' : Tm}
    (h : finishM kt C x e = some (y, e'))
    (he : Tm.infer C.env.tr e = some x.tr) :
    Tm.infer C.env.tr e' = some y.tr := by
  obtain ⟨ks, s⟩ := x
  simp only [finishM] at h
  split at h
  · rename_i ks' s' hc
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he
    · rename_i hne
      split at h
      · rename_i hwk
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases close_cases hc with h' | ⟨rfl, rfl⟩
        · exact absurd h' hne
        · exact Tm.infer_app (gcCoe_typed C.env.tr (ASig2.wkB_sound _ hwk)) he
      · cases h
  · cases h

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
        obtain ⟨⟨x₀, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        exact finishM_sound h (elabBs2_sound C [] .nil _ Bs x₀ e₀ (infer_pack0 rfl) hb)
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
              obtain ⟨⟨⟨⟨⟨hs₂, hs⟩, hx⟩, hw⟩, -⟩, -⟩ := hwk
              obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hk := Subst2.inst_kok (ks' := []) (Γ := C.kinds) (by simpa using hw)
              have hsk := Sig2.wkB_sound _ hs
              have hxk := ASig2.wkB_sound _ hx
              have h₁ := Env2.resolve_typed hr₁
              have h₂ := Env2.resolve_typed hr₂
              have hcd := coe2_typed genSolver C.fuel C.kinds s₂ _ c C.env.tr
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
            exact Tm.infer_app (coeA2_typed genSolver C.fuel C.kinds x₀ _ c C.env.tr
              (ASig2.wkB_sound _ hwk.1) (ASig2.wkB_sound _ hwk.2) hc) (elabM2_sound C M x₀ e₀ hm)
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ hm₁ hm₂
          split at h
          · rename_i ks R _
            split at h
            · rename_i hl
              obtain ⟨body, hb, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact infer_combine (by simpa [ASig2.tr, Sig2.tr] using elabM2_sound C M₁ _ e₁ hm₁)
                (by simpa [ASig2.tr, Sig2.tr] using elabM2_sound C M₂ _ e₂ hm₂) hl hb
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ hm₁ hm₂
          split at h
          · rename_i ks R _
            split at h
            · rename_i hl
              obtain ⟨body, hb, h⟩ := Option.bind_eq_some_iff.mp h
              exact finishM_sound h (infer_combine
                (by simpa [ASig2.tr, Sig2.tr] using elabM2_sound C M₁ _ e₁ hm₁)
                (by simpa [ASig2.tr, Sig2.tr] using elabM2_sound C M₂ _ e₂ hm₂) hl hb)
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s e₀ hm
          split at h
          · rename_i s' t s'' _ hrp
            split at h
            · rename_i hc
              subst hc
              have he := elabM2_sound C M _ e₀ hm
              simp only [ASig2.tr] at he
              exact finishM_sound h (by
                simp only [ASig2.tr]
                exact infer_repack1 he (Tm.removePath2_typed p s _ t _ rfl hrp))
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks r e₀ hm
          obtain ⟨⟨x₁, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          exact finishM_sound h (elabBs2_sound C ks r e₀ Bs x₁ e₁ (elabM2_sound C M _ e₀ hm) hb)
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
          split at h
          · cases h
          rename_i ha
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
    | C, .row l S, x, e, h => by
        simp only [elabB2] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
            List.foldr_nil, Sig2.tr]
          exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
        · cases h
  theorem elabBs2_sound : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e₀ : Tm)
      (Bs : Binds2) (x : ASig2) (e : Tm),
      Tm.infer C.env.tr e₀ = some (ASig2.ex ks (.str cur)).tr →
      elabBs2 C ks cur e₀ Bs = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, ks, cur, e₀, .nil, x, e, h₀, h => by
        simp only [elabBs2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact h₀
    | C, ks, cur, e₀, .cons B Bs, x, e, h₀, h => by
        simp only [elabBs2] at h
        split at h
        · rename_i kb rB eB hb
          split at h
          · rename_i R _
            split at h
            · rename_i body hbody
              have hB := elabB2_sound _ B _ eB hb
              simp only [Cx.push, Env2.tr_cons, Cx.bind_tr, ASig2.tr, Sig2.tr] at hB
              simp only [ASig2.tr, Sig2.tr] at h₀
              have hbt := Tm.infer_buildR
                (G := rB.tr :: FCtx.shift kb.length (cur.tr :: FCtx.shift ks.length C.env.tr))
                (ovr := []) (by
                  intro p hp
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
                  rcases hp with rfl | rfl
                  · rfl
                  · have := ASig2.left_tr kb.length cur
                    simp only [ASig2.left] at this
                    simp [Tm.infer, FCtx.shift, this]) (by simp) R body hbody
              have he' := infer_repack2 h₀ hB hbt
              refine elabBs2_sound C (kb ++ ks) R _ Bs x e ?_ h
              simp only [ASig2.tr, Sig2.tr, List.length_append]
              rw [Nat.add_comm]; exact he'
            · cases h
          · cases h
        · cases h

end

end RowModules
