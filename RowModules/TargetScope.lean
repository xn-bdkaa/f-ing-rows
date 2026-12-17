import RowModules.Coerce2

/-!
# Kinding in the target: well-scoped types and terms (M1.2)

`Tm.infer` does not check type-variable scoping: an out-of-scope type variable behaves as an
opaque constant, which type safety does not mind (`TargetSafety.lean`). This file states
scoping separately (user decision 2026-12-17, option (b)) and proves that what the elaborator
builds respects it.

* `FTy.WS k T`: every free type variable of `T` is `< k`; `Tm.WS k e`: every type annotation
  of `e` (λ-annotations, type arguments, package witnesses and annotations) is well-scoped, at
  `k` plus the type binders above it.
* `Sig2.WS_tr`: the translation of a well-kinded signature is well-scoped (rows are type
  variables of the same index space).
* `witTys_WS`: witnesses that pass `witWKB` translate to well-scoped types.
* `coe2_ws`, `coeA2_ws`: coercions between well-kinded signatures are well-scoped, so every
  witness the checker's solver contributes (D8 or unification) is in scope.
-/

namespace RowModules

/-! ## The judgements -/

/-- Every free type variable is `< k`. -/
def FTy.WS (k : Nat) : FTy → Prop
  | .var i => i < k
  | .int => True
  | .base _ => True
  | .arr a b => a.WS k ∧ b.WS k
  | .all n a => a.WS (k + n)
  | .ex n a => a.WS (k + n)
  | .rnil => True
  | .rcons _ a r => a.WS k ∧ r.WS k

/-- Every type annotation is well-scoped, under the type binders above it. -/
def Tm.WS (k : Nat) : Tm → Prop
  | .var _ => True
  | .lit _ => True
  | .lam a e => a.WS k ∧ e.WS k
  | .app f e => f.WS k ∧ e.WS k
  | .tlam n e => e.WS (k + n)
  | .tapp e ts => e.WS k ∧ ∀ t ∈ ts, t.WS k
  | .pack ts e b => (∀ t ∈ ts, t.WS k) ∧ e.WS k ∧ b.WS (k + ts.length)
  | .unpack n e₁ e₂ => e₁.WS k ∧ e₂.WS (k + n)
  | .rnil => True
  | .rcons _ e r => e.WS k ∧ r.WS k
  | .proj e _ => e.WS k

theorem FTy.WS_mono : ∀ {k k' : Nat} (a : FTy), k ≤ k' → a.WS k → a.WS k'
  | _, _, .var _, hk, h => by simp only [FTy.WS] at *; omega
  | _, _, .int, _, _ => trivial
  | _, _, .base _, _, _ => trivial
  | _, _, .arr a b, hk, h => ⟨FTy.WS_mono a hk h.1, FTy.WS_mono b hk h.2⟩
  | _, _, .all n a, hk, h => FTy.WS_mono (k := _ + n) a (by omega) h
  | _, _, .ex n a, hk, h => FTy.WS_mono (k := _ + n) a (by omega) h
  | _, _, .rnil, _, _ => trivial
  | _, _, .rcons _ a r, hk, h => ⟨FTy.WS_mono a hk h.1, FTy.WS_mono r hk h.2⟩

/-! ## Core types and substitution -/

theorem Ty.WS_toF {Γ : Ctx2} : ∀ t : Ty, t.WK Γ → t.toF.WS Γ.length
  | .var i, h => by
      simp only [Ty.WK] at h
      simp only [Ty.toF, FTy.WS]
      exact (List.getElem?_eq_some_iff.mp h).1
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, h => ⟨Ty.WS_toF a h.1, Ty.WS_toF b h.2⟩

theorem Ty.WS_toF_shift {k : Nat} (n : Nat) : ∀ t : Ty, t.toF.WS k → (t.shift n).toF.WS (k + n)
  | .var i, h => by simp only [Ty.toF, FTy.WS, Ty.shift, Ty.rename] at h ⊢; omega
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, h => ⟨Ty.WS_toF_shift n a h.1, Ty.WS_toF_shift n b h.2⟩

/-- Substitution by core types maps well-scoped types to well-scoped types. -/
theorem FTy.WS_subst : ∀ {k k' : Nat} {σ : Subst} (a : FTy), (∀ i < k, (σ i).toF.WS k') →
    a.WS k → (a.subst σ).WS k'
  | _, _, _, .var i, hσ, h => hσ i h
  | _, _, _, .int, _, _ => trivial
  | _, _, _, .base _, _, _ => trivial
  | _, _, _, .arr a b, hσ, h => ⟨FTy.WS_subst a hσ h.1, FTy.WS_subst b hσ h.2⟩
  | k, k', σ, .all n a, hσ, h => FTy.WS_subst (k := k + n) a (fun i hi => by
      simp only [Subst.lift]
      by_cases hn : i < n
      · simp only [hn, ite_true, Ty.toF, FTy.WS]; omega
      · simp only [hn, ite_false]; exact Ty.WS_toF_shift n _ (hσ _ (by omega))) h
  | k, k', σ, .ex n a, hσ, h => FTy.WS_subst (k := k + n) a (fun i hi => by
      simp only [Subst.lift]
      by_cases hn : i < n
      · simp only [hn, ite_true, Ty.toF, FTy.WS]; omega
      · simp only [hn, ite_false]; exact Ty.WS_toF_shift n _ (hσ _ (by omega))) h
  | _, _, _, .rnil, _, _ => trivial
  | _, _, _, .rcons _ a r, hσ, h => ⟨FTy.WS_subst a hσ h.1, FTy.WS_subst r hσ h.2⟩

/-- Shifting the outer variables past `k` new binders, under `n` binders. -/
theorem FTy.WS_shift_lift {m n : Nat} (k : Nat) (a : FTy) (h : a.WS (n + m)) :
    (a.subst ((Subst.shiftBy k).lift n)).WS (n + m + k) :=
  FTy.WS_subst a (fun i hi => by
    simp only [Subst.lift]
    by_cases hn : i < n
    · simp only [hn, ite_true, Ty.toF, FTy.WS]; omega
    · simp only [hn, ite_false, Subst.shiftBy, Ty.shift, Ty.rename, Ty.toF, FTy.WS]; omega) h

/-! ## Translations of well-kinded signatures -/

mutual
  theorem Sig2.WS_tr {Γ : Ctx2} : ∀ s : Sig2, s.WK Γ → s.tr.WS Γ.length
    | .val t, h => Ty.WS_toF t h
    | .typ t, h => ⟨Ty.WS_toF t h, trivial⟩
    | .sig x, h => ⟨ASig2.WS_tr x h, trivial⟩
    | .str r, h => Row2.WS_tr r h
    | .rcomp r, h => ⟨Row2.WS_tr r h, trivial⟩
    | .fct ks s x, h => by
        have h₁ := Sig2.WS_tr s h.1
        have h₂ := ASig2.WS_tr x h.2
        simp only [List.length_append] at h₁ h₂
        show FTy.WS (Γ.length + ks.length) (.arr s.tr x.tr)
        rw [Nat.add_comm]; exact ⟨h₁, h₂⟩
  theorem ASig2.WS_tr {Γ : Ctx2} : ∀ x : ASig2, x.WK Γ → x.tr.WS Γ.length
    | .ex ks s, h => by
        have h₁ := Sig2.WS_tr s h
        simp only [List.length_append] at h₁
        show FTy.WS (Γ.length + ks.length) s.tr
        rw [Nat.add_comm]; exact h₁
  theorem Row2.WS_tr {Γ : Ctx2} : ∀ r : Row2, r.WK Γ → r.tr.WS Γ.length
    | .nil, _ => trivial
    | .cons _ s r, h => ⟨Sig2.WS_tr s h.1, Row2.WS_tr r h.2⟩
    | .tail t, h => ⟨Tail2.WS_tr t h, trivial⟩
  theorem Tail2.WS_tr {Γ : Ctx2} : ∀ t : Tail2, t.WK Γ → t.tr.WS Γ.length
    | .var j, h => by
        obtain ⟨L, hL⟩ := h
        exact (List.getElem?_eq_some_iff.mp hL).1
    | .nest r, h => Row2.WS_tr r h
end

/-- Witnesses that pass the kind check translate to well-scoped types. -/
theorem witTys_WS {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : witWKB Γ ks ts rs = true) : ∀ t ∈ Subst2.witTys ks ts rs, t.WS Γ.length := by
  intro t ht
  simp only [Subst2.witTys, List.mem_map, List.mem_range] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Subst2.instF]
  rw [List.getElem?_eq_getElem hi] at this ⊢
  cases hk : ks[i] with
  | ty => rw [hk] at this; exact Ty.WS_toF _ (Ty.wkB_sound _ this)
  | row L => rw [hk] at this; exact Tail2.WS_tr _ (Tail2.wkB_sound _ this)

theorem Tm.WS_projs {k : Nat} : ∀ (p : List Label) {e : Tm}, e.WS k → (e.projs p).WS k
  | [], _, h => h
  | _ :: p, _, h => Tm.WS_projs p (e := .proj _ _) h

/-! ## Coercions are well-scoped -/

mutual
  theorem coe2_ws (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2) (e : Tm),
      s.WK Γ → t.WK Γ → coe2 sv f Γ s t = some e → e.WS Γ.length
    | 0, _, _, _, _, _, _, h => by simp [coe2] at h
    | f + 1, Γ, s, t, e, hs, ht, h => by
        unfold coe2 at h
        by_cases hst : s = t
        · simp only [hst, ite_true, Option.some.injEq] at h
          subst h; subst hst
          exact ⟨Sig2.WS_tr s hs, trivial⟩
        · simp only [hst, ite_false] at h
          split at h
          · rename_i r r'
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
            exact ⟨Sig2.WS_tr _ hs, coeR_ws sv f Γ r r' b hs ht hb⟩
          · simp only [Option.some.injEq] at h; subst h
            exact ⟨Sig2.WS_tr _ hs, Sig2.WS_tr (.rcomp _) ht |>.1, trivial⟩
          · simp only [Option.some.injEq] at h; subst h
            exact ⟨Sig2.WS_tr _ hs, Sig2.WS_tr (.sig _) ht |>.1, trivial⟩
          · rename_i ks s₀ x ks' s' x'
            split at h
            · simp at h
            · rename_i ts rs hp
              split at h
              · rename_i cd cc hcd hcc
                simp only [Option.some.injEq] at h
                subst h
                have hw := pickFct_wk hp
                have hk := Subst2.inst_kok hw
                obtain ⟨hs₀, hx⟩ := hs
                obtain ⟨hs', hx'⟩ := ht
                have h1 := coe2_ws sv f _ _ _ cd hs' (Sig2.WK_substK hk s₀ hs₀) hcd
                have h2 := coeA2_ws sv f _ _ _ cc (ASig2.WK_substK hk x hx) hx' hcc
                have hw' := witTys_WS hw
                have h0 := Sig2.WS_tr s' hs'
                simp only [List.length_append] at h1 h2 hw' h0
                refine ⟨Sig2.WS_tr (Γ := Γ) (.fct ks s₀ x) ⟨hs₀, hx⟩, ?_⟩
                show Tm.WS (Γ.length + ks'.length) _
                rw [Nat.add_comm]
                exact ⟨h0, h2, ⟨⟨trivial, hw'⟩, h1, trivial⟩⟩
              · simp at h
          · simp at h
  termination_by f => (f, 0, 0)
  theorem coeR_ws (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2) (e : Tm),
      r.WK Γ → r'.WK Γ → coeR sv f Γ r r' = some e → e.WS Γ.length
    | _, _, _, .nil, e, _, _, h => by
        simp only [coeR, Option.some.injEq] at h; subst h; trivial
    | f, Γ, r, .cons l c' rest, e, hr, hr', h => by
        simp only [coeR] at h
        split at h
        · simp at h
        · rename_i p c hac
          split at h
          · rename_i k t hk ht
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨⟨coe2_ws sv f Γ c c' k (Row2.access_WK hr hac) hr'.1 hk,
              Tm.WS_projs p (e := .var 0) trivial⟩, coeR_ws sv f Γ r rest t hr hr'.2 ht⟩
          · simp at h
    | _, _, r, .tail (.var j), e, _, _, h => by
        simp only [coeR] at h
        split at h
        · rename_i p j' hta
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨Tm.WS_projs p (e := .var 0) trivial, trivial⟩
          · simp at h
        · simp at h
    | f, Γ, r, .tail (.nest r''), e, hr, hr', h => by
        simp only [coeR] at h
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨coeR_ws sv f Γ r r'' t hr hr' ht, trivial⟩
  termination_by f _ _ r' => (f, 1, sizeOf r')
  theorem coeA2_ws (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2) (e : Tm),
      x.WK Γ → y.WK Γ → coeA2 sv f Γ x y = some e → e.WS Γ.length
    | 0, _, _, _, _, _, _, h => by simp [coeA2] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', e, hx, hy, h => by
        simp only [coeA2] at h
        split at h
        · simp at h
        · rename_i ts rs hp
          split at h
          · rename_i c hc
            simp only [Option.some.injEq] at h
            subst h
            have hw := pickEx_wk hp
            have hk := Subst2.inst_kok hw
            have h1 := coe2_ws sv f _ _ _ c hx (Sig2.WK_substK hk s' hy) hc
            have hw' := witTys_WS hw
            have hs' := Sig2.WS_tr s' hy
            simp only [List.length_append] at h1 hw' hs'
            refine ⟨ASig2.WS_tr (Γ := Γ) (.ex ks s) hx, trivial, ?_⟩
            show Tm.WS (Γ.length + ks.length) _
            rw [Nat.add_comm Γ.length]
            refine ⟨hw', ⟨h1, trivial⟩, ?_⟩
            rw [Subst2.witTys_length]
            have := FTy.WS_shift_lift (n := ks'.length) (m := Γ.length) ks.length s'.tr hs'
            refine FTy.WS_mono _ (by omega) this
          · simp at h
  termination_by f => (f, 0, 0)
end

end RowModules
