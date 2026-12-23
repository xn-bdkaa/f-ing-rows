import RowModules.SubXHErase

/-!
# The generator is sound for exact subtyping (gap 3, step G2)

`gSub2`'s derivations have exact row witnesses (`rowWit`, kept under the read-back renaming,
`rowWit_subst_rowVar`) and fields found by lookup, so they are `SubXW` derivations, not only
`Sub2` ones. Mirrors `Match2GenSound.lean`.
-/

namespace RowModules

theorem FSubXW.of_all {Δ : Ctx2} {r : Row2} : ∀ (fs : List (Label × Sig2)),
    (∀ q ∈ fs, ∃ s₀, r.lookup q.1 = some s₀ ∧ ∃ n, SubXW Δ n s₀ q.2) → ∃ n, FSubXW Δ n r fs
  | [], _ => ⟨0, .nil⟩
  | (l, s₂) :: fs, h => by
      obtain ⟨s₀, hl, n₁, d⟩ := h (l, s₂) List.mem_cons_self
      obtain ⟨n₂, g⟩ := FSubXW.of_all fs (fun q hq => h q (List.mem_cons_of_mem _ hq))
      exact ⟨max n₁ n₂, .cons hl (d.mono (by omega)) (g.mono (by omega))⟩

theorem Row2.tailLeB_subst_rowVar {σ : Subst2} (hσ : σ.RowVar) {r r' : Row2}
    (h : r.tailLeB r' = true) : (r.subst σ).tailLeB (r'.subst σ) = true := by
  simp only [Row2.tailLeB, Row2.tailVar_subst_rowVar hσ, Bool.or_eq_true, beq_iff_eq] at h ⊢
  rcases h with h | h
  · left
    cases e : r'.tailVar with
    | none => rfl
    | some j => rw [e] at h; cases h
  · right; rw [h]

theorem Subst2.RowVar.lift_hits {A : Subst2} (hA : A.RowVar) {k i : Nat} (hi : i < k) (j : Nat) :
    ((A.lift k).row j).tailVar = some i ↔ j = i := by
  simp only [Subst2.lift]
  split
  · simp [Tail2.tailVar]
  · obtain ⟨m, e⟩ := hA (j - k)
    simp only [e, Tail2.shift, Tail2.rename, Tail2.tailVar, Option.some.injEq]; omega

/-- Witnesses read off by `G2.wits` are exact for the read-back signatures. -/
theorem exactW_of_wits {ks : List Kind2} {src tgt : Sig2} {σw J A : Subst2} {Δ : Ctx2}
    (hrw : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit src tgt i = some (σw.row i))
    (hty : ∀ i (hi : i < ks.length), ks[i] = .ty → σw.row i = .nest .nil)
    (hint : ∀ i (hi : i < ks.length), ks[i] ≠ .ty → σw.ty i = .int)
    (hJ : J.RowVar) (hA : A.RowVar) (fits : WitLacks Δ ks (fun i => (σw.row i).subst J)) :
    ExactWitsW ks (src.subst J) (tgt.subst (A.lift ks.length)) (fun i => (σw.ty i).subst J.ty)
      (fun i => (σw.row i).subst J) Δ := by
  intro i hi
  cases hk : ks[i] with
  | ty => show (σw.row i).subst J = _; rw [hty i hi hk]; rfl
  | row L =>
    refine ⟨?_, by show (σw.ty i).subst J.ty = _; rw [hint i hi (by rw [hk]; simp)]; rfl,
      fits i hi L hk⟩
    rw [rowWit_subst_rowVar hJ (hA.lift _) (hA.lift_hits hi) src tgt, hrw i hi L hk]; rfl

section Main

variable {Γ : Ctx2} {F : G2} {θ : Subst}

mutual
  theorem gSub2_soundX (hF : Fin2 F θ) :
      ∀ (f : Nat) (sc : Scope) (s t : Sig2) (st st' : G2) (Δ : Ctx2) (ρ : Nat → Nat),
        gSub2 Γ f sc s t st = some st' → G2.Ext st' F → Pt Γ F sc st Δ ρ →
        TyOkG θ sc s.tyFv → TyOkG θ sc t.tyFv → RowOkG sc s.rowFv → RowOkG sc t.rowFv →
        ∃ n, SubXW Δ n (s.subst (Jg ρ θ)) (t.subst (Jg ρ θ))
    | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [gSub2] at h
    | f + 1, sc, s, t, st, st', Δ, ρ, h, he, hp, ts, tt, rs, rt => by
      cases s <;> cases t <;> simp only [gSub2, reduceCtorEq] at h
      · rename_i a b
        simp only [Option.some.injEq] at h; subst h
        have e := hF.eqs _ (he.eqs _ List.mem_cons_self)
        show ∃ n, SubXW Δ n (.val (a.subst (Jg ρ θ).ty)) (.val (b.subst (Jg ρ θ).ty))
        rw [Jg_tysubst, Jg_tysubst, e]; exact ⟨1, .val⟩
      · rename_i a b
        simp only [Option.some.injEq] at h; subst h
        have e := hF.eqs _ (he.eqs _ List.mem_cons_self)
        show ∃ n, SubXW Δ n (.typ (a.subst (Jg ρ θ).ty)) (.typ (b.subst (Jg ρ θ).ty))
        rw [Jg_tysubst, Jg_tysubst, e]; exact ⟨1, .typ⟩
      · rename_i x y
        obtain ⟨st₂, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
        have e₄ := gASub2_ext f sc y x st₂ st' h₄
        have e₃ := gASub2_ext f sc x y st st₂ h₃
        obtain ⟨n₁, a⟩ := gASub2_soundX hF f sc x y st st₂ Δ ρ h₃ (e₄.trans he) hp ts tt rs rt
        obtain ⟨n₂, b⟩ := gASub2_soundX hF f sc y x st₂ st' Δ ρ h₄ he
          (hp.mono e₃ (e₄.trans he)) tt ts rt rs
        exact ⟨max n₁ n₂ + 1, .sig (a.mono (by omega)) (b.mono (by omega))⟩
      · exact gRec2_soundX hF f sc _ _ st st' Δ ρ h he hp ts tt rs rt
      · rename_i r r'
        obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        have e₁ := gRec2_ext f sc r r' st st₁ h₁
        have e₂ := gRec2_ext f sc r' r st₁ st' h₂
        obtain ⟨n₁, a⟩ := gRec2_soundX hF f sc r r' st st₁ Δ ρ h₁ (e₂.trans he) hp ts tt rs rt
        obtain ⟨n₂, b⟩ := gRec2_soundX hF f sc r' r st₁ st' Δ ρ h₂ he
          (hp.mono e₁ (e₂.trans he)) tt ts rt rs
        exact ⟨max n₁ n₂ + 1, .rcomp (a.mono (by omega)) (b.mono (by omega))⟩
      · rename_i ks s₀ x ks' s' x'
        split at h
        · cases h
        · rename_i st₂ σw hw
          obtain ⟨st₃, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
          have e₄ := gASub2_ext f _ _ _ st₃ st' h₄
          have e₃ := gSub2_ext f _ _ _ st₂ st₃ h₃
          have he₂ : G2.Ext st₂ F := e₃.trans (e₄.trans he)
          have hp' := hp.step hw he₂
          obtain ⟨-, -, -, -, hint, hout, hrw, hty8, hrout⟩ := G2.wits_spec hw
          -- the four instantiated signatures are in scope
          have t₁ : TyOkG θ ((st.consts ks').1 ++ sc) (s'.subst (st.consts ks').2.2).tyFv :=
            fun g hg => step_tyOk_const hp' hF (TyOkG.unbind_left tt) (Sig2.mem_tyFv_subst _ _ _ hg)
          have r₁ : RowOkG ((st.consts ks').1 ++ sc) (s'.subst (st.consts ks').2.2).rowFv :=
            fun g hg => step_rowOk_const (RowOkG.unbind_left rt) (Sig2.mem_rowFv_subst _ _ _ hg)
          have t₂ : TyOkG θ ((st.consts ks').1 ++ sc) (s₀.subst σw).tyFv :=
            fun g hg => step_tyOk_wit hF hw he₂ (TyOkG.unbind_left ts) t₁ (Sig2.mem_tyFv_subst _ _ _ hg)
          have r₂ : RowOkG ((st.consts ks').1 ++ sc) (s₀.subst σw).rowFv :=
            fun g hg => step_rowOk_wit hw (RowOkG.unbind_left rs) r₁ (Sig2.mem_rowFv_subst _ _ _ hg)
          have t₃ : TyOkG θ ((st.consts ks').1 ++ sc) (x.subst σw).tyFv :=
            fun g hg => step_tyOk_wit hF hw he₂ (TyOkG.unbind_right ts) t₁ (ASig2.mem_tyFv_subst _ _ _ hg)
          have r₃ : RowOkG ((st.consts ks').1 ++ sc) (x.subst σw).rowFv :=
            fun g hg => step_rowOk_wit hw (RowOkG.unbind_right rs) r₁ (ASig2.mem_rowFv_subst _ _ _ hg)
          have t₄ : TyOkG θ ((st.consts ks').1 ++ sc) (x'.subst (st.consts ks').2.2).tyFv :=
            fun g hg => step_tyOk_const hp' hF (TyOkG.unbind_right tt) (ASig2.mem_tyFv_subst _ _ _ hg)
          have r₄ : RowOkG ((st.consts ks').1 ++ sc) (x'.subst (st.consts ks').2.2).rowFv :=
            fun g hg => step_rowOk_const (RowOkG.unbind_right rt) (ASig2.mem_rowFv_subst _ _ _ hg)
          obtain ⟨n₁, d⟩ := gSub2_soundX hF f _ _ _ st₂ st₃ _ _ h₃ (e₄.trans he) hp' t₁ t₂ r₁ r₂
          obtain ⟨n₂, c⟩ := gASub2_soundX hF f _ _ _ st₃ st' _ _ h₄ he (hp'.mono e₃ (e₄.trans he))
            t₃ t₄ r₃ r₄
          have fix := step_fix hp' hF
          rw [G2.consts_subst] at d c
          rw [const_sig fix s' (OldTy.of_ok hp (TyOkG.unbind_left tt))
              (OldRow.of_ok hp (RowOkG.unbind_left rt)),
            wit_sig hout hrout s₀ (OldTy.of_ok hp (TyOkG.unbind_left ts))
              (OldRow.of_ok hp (RowOkG.unbind_left rs))] at d
          rw [const_asig fix x' (OldTy.of_ok hp (TyOkG.unbind_right tt))
              (OldRow.of_ok hp (RowOkG.unbind_right rt)),
            wit_asig hout hrout x (OldTy.of_ok hp (TyOkG.unbind_right ts))
              (OldRow.of_ok hp (RowOkG.unbind_right rs))] at c
          have ex := exactW_of_wits (fun i hi L hk => (hrw i hi L hk).1) hty8 hint
            (Jg_rowVar (extR ρ st.next ks'.length) θ) (Jg_rowVar ρ θ) (step_fits hp' hw)
          rw [G2.consts_subst, const_sig fix s' (OldTy.of_ok hp (TyOkG.unbind_left tt))
              (OldRow.of_ok hp (RowOkG.unbind_left rt))] at ex
          exact ⟨max n₁ n₂ + 1, .fct _ _ ex (d.mono (by omega)) (c.mono (by omega))⟩
  theorem gASub2_soundX (hF : Fin2 F θ) :
      ∀ (f : Nat) (sc : Scope) (x y : ASig2) (st st' : G2) (Δ : Ctx2) (ρ : Nat → Nat),
        gASub2 Γ f sc x y st = some st' → G2.Ext st' F → Pt Γ F sc st Δ ρ →
        TyOkG θ sc x.tyFv → TyOkG θ sc y.tyFv → RowOkG sc x.rowFv → RowOkG sc y.rowFv →
        ∃ n, ASubXW Δ n (x.subst (Jg ρ θ)) (y.subst (Jg ρ θ))
    | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [gASub2] at h
    | f + 1, sc, .ex ks s, .ex ks' s', st, st', Δ, ρ, h, he, hp, ts, tt, rs, rt => by
      simp only [gASub2] at h
      split at h
      · cases h
      · rename_i st₂ σw hw
        have he₂ : G2.Ext st₂ F := (gSub2_ext f _ _ _ _ _ h).trans he
        have hp' := hp.step hw he₂
        obtain ⟨-, -, -, -, hint, hout, hrw, hty8, hrout⟩ := G2.wits_spec hw
        have t₁ : TyOkG θ ((st.consts ks).1 ++ sc) (s.subst (st.consts ks).2.2).tyFv :=
          fun g hg => step_tyOk_const hp' hF ts (Sig2.mem_tyFv_subst _ _ _ hg)
        have r₁ : RowOkG ((st.consts ks).1 ++ sc) (s.subst (st.consts ks).2.2).rowFv :=
          fun g hg => step_rowOk_const rs (Sig2.mem_rowFv_subst _ _ _ hg)
        have t₂ : TyOkG θ ((st.consts ks).1 ++ sc) (s'.subst σw).tyFv :=
          fun g hg => step_tyOk_wit hF hw he₂ tt t₁ (Sig2.mem_tyFv_subst _ _ _ hg)
        have r₂ : RowOkG ((st.consts ks).1 ++ sc) (s'.subst σw).rowFv :=
          fun g hg => step_rowOk_wit hw rt r₁ (Sig2.mem_rowFv_subst _ _ _ hg)
        obtain ⟨n, d⟩ := gSub2_soundX hF f _ _ _ st₂ st' _ _ h he hp' t₁ t₂ r₁ r₂
        rw [G2.consts_subst, const_sig (step_fix hp' hF) s (OldTy.of_ok hp ts) (OldRow.of_ok hp rs),
          wit_sig hout hrout s' (OldTy.of_ok hp tt) (OldRow.of_ok hp rt)] at d
        have ex := exactW_of_wits (fun i hi L hk => (hrw i hi L hk).1) hty8 hint
          (Jg_rowVar (extR ρ st.next ks.length) θ) (Jg_rowVar ρ θ) (step_fits hp' hw)
        rw [G2.consts_subst, const_sig (step_fix hp' hF) s (OldTy.of_ok hp ts)
          (OldRow.of_ok hp rs)] at ex
        exact ⟨n + 1, .ex _ _ ex d⟩
  theorem gRec2_soundX (hF : Fin2 F θ) :
      ∀ (f : Nat) (sc : Scope) (r r' : Row2) (st st' : G2) (Δ : Ctx2) (ρ : Nat → Nat),
        gRec2 Γ f sc r r' st = some st' → G2.Ext st' F → Pt Γ F sc st Δ ρ →
        TyOkG θ sc r.tyFv → TyOkG θ sc r'.tyFv → RowOkG sc r.rowFv → RowOkG sc r'.rowFv →
        ∃ n, SubXW Δ n (Sig2.str (r.subst (Jg ρ θ))) (Sig2.str (r'.subst (Jg ρ θ)))
    | f, sc, r, r', st, st', Δ, ρ, h, he, hp, ts, tt, rs, rt => by
      simp only [gRec2] at h
      split at h
      · rename_i htl
        have spec := gRec2_fold_spec (fun s t st st' h => gSub2_ext f sc s t st st' h) _ st st' h
        have fld : ∀ p ∈ r'.fields, ∃ s₀, r.lookup p.1 = some s₀ ∧
            ∃ n, SubXW Δ n (s₀.subst (Jg ρ θ)) (p.2.subst (Jg ρ θ)) := by
          intro p hp₀
          obtain ⟨s₀, sa, sb, hl, hc, ea, eb⟩ := spec ⟨p, hp₀⟩ (List.mem_attach _ _)
          have hm := List.mem_of_lookup hl
          have tyR : ∀ q ∈ r.fields, TyOkG θ sc q.2.tyFv := fun q hq g hg =>
            ts g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨q, hq, hg⟩)
          have tyR' : ∀ q ∈ r'.fields, TyOkG θ sc q.2.tyFv := fun q hq g hg =>
            tt g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨q, hq, hg⟩)
          exact ⟨s₀, hl, gSub2_soundX hF f sc s₀ p.2 sa sb Δ ρ hc (eb.trans he)
            (hp.mono ea ((gSub2_ext f sc _ _ _ _ hc).trans (eb.trans he)))
            (tyR _ hm) (tyR' _ hp₀) (fun g hg => rs g (Row2.rowFv_fields r _ hm g hg))
            (fun g hg => rt g (Row2.rowFv_fields r' _ hp₀ g hg))⟩
        obtain ⟨n, g⟩ := FSubXW.of_all (Δ := Δ) (r := r.subst (Jg ρ θ)) (r'.subst (Jg ρ θ)).fields
          (by
            intro q hq
            rw [Row2.subst_fields] at hq
            rcases List.mem_append.mp hq with hq | hq
            · obtain ⟨p, hp₀, rfl⟩ := List.mem_map.mp hq
              obtain ⟨s₀, hl, hsub⟩ := fld p hp₀
              exact ⟨s₀.subst (Jg ρ θ), Row2.lookup_subst (Jg ρ θ) hl, hsub⟩
            · cases e : r'.tailVar with
              | none => rw [e] at hq; cases hq
              | some j => rw [e] at hq; simp [Jg_row, Tail2.fields] at hq)
        exact ⟨n + 1, .str (Row2.tailLeB_subst_rowVar (Jg_rowVar ρ θ) htl) g⟩
      · cases h
end


end Main

/-! ## The matchers -/

theorem matchG2_soundX {f : Nat} {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : matchG2 f Γ (.ex ks s) (.ex ks' s') = some (ts, rs)) :
    ExactWitsW ks' s s' ts rs (ks ++ Γ) ∧
      ∃ n, SubXW (ks ++ Γ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) := by
  simp only [matchG2] at h
  let st₀ : G2 := { next := 0, flex := [], eqs := [] }
  generalize hsrc : (s.subst (outG.lift ks.length)).subst (st₀.consts ks).2.2 = src at h
  generalize htgt : s'.subst (outG.lift ks'.length) = tgt at h
  split at h
  · cases h
  · rename_i st₂ σw hw
    split at h
    · cases h
    · rename_i st hg
      split at h
      · cases h
      · rename_i θ hθ
        split at h
        · rename_i hesc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          let θ' := groundG st.isFlex θ
          have spec := unifyP_spec _ _ _ _ hθ
          have e₂ : G2.Ext st₂ st := gSub2_ext _ _ _ _ _ _ hg
          have e₀ : G2.Ext st₀ st := (G2.consts_ext st₀ ks).trans ((G2.wits_ext hw).trans e₂)
          -- the final facts
          have hF : Fin2 st θ' := by
            refine ⟨fun e he => ?_, fun g hg' => ?_, fun x hx h' hh => ?_, fun x hx => ?_⟩
            · have g : ∀ a : Ty, a.subst θ' =
                  (a.subst θ).subst (fun h => if st.isFlex h then .int else .var h) :=
                fun a => (Ty.subst_comp _ _ a).symm
              rw [g, g, spec.sound e he]
            · have : st.isFlex g = false := by
                simp only [G2.isFlex, List.any_eq_false, beq_iff_eq]
                exact fun x hx e => hg' x hx e
              show (θ g).subst (fun h => if st.isFlex h then .int else .var h) = _
              rw [spec.rigid g (by simp [Flex, this])]
              simp [Ty.subst, this]
            · have := List.all_eq_true.mp hesc x hx
              simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
              exact this h' (by rw [Ty.fv_eq_fvs]; exact hh)
            · rcases e₀.fresh x hx with h₀ | ⟨-, -, h₀⟩
              · simp [st₀] at h₀
              · exact h₀
          have hodd : ∀ i, θ' (gOuter i) = .var (gOuter i) := fun i =>
            hF.fix _ fun x hx e => by have := hF.even x hx; simp only [gOuter] at e; omega
          -- the base point and the first binder
          have hp₀ : Pt Γ st [] st₀ Γ (· / 2) := by
            refine ⟨e₀, fun x hx => by simp [st₀] at hx, fun x hx => by simp at hx,
              fun g K hK => ?_⟩
            simp only [kindOfG] at hK
            split at hK
            · exact hK
            · simp at hK
          rw [← List.append_nil (st₀.consts ks).1] at hw hg
          have hp := hp₀.step hw e₂
          obtain ⟨-, -, -, -, hint, hout, hrw, hty8, hrout⟩ := G2.wits_spec hw
          have hfix := step_fix hp hF
          -- in scope
          have ok₀ : TyOkG θ' [] (unbind2 ks.length (s.subst (outG.lift ks.length)).tyFv) :=
            fun g hg' h' hh => by
              have hgo := outG_ty hg'
              rw [hp₀.fix hF (.inl hgo)] at hh
              simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
          have rok₀ : RowOkG [] (unbind2 ks.length (s.subst (outG.lift ks.length)).rowFv) :=
            fun g hg' => .inl (outG_row hg')
          have ok₁ : TyOkG θ' [] (unbind2 ks'.length tgt.tyFv) := fun g hg' h' hh => by
            rw [← htgt] at hg'
            have hgo := outG_ty hg'
            rw [hp₀.fix hF (.inl hgo)] at hh
            simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
          have rok₁ : RowOkG [] (unbind2 ks'.length tgt.rowFv) := fun g hg' =>
            .inl (outG_row (htgt ▸ hg'))
          have tS : TyOkG θ' ((st₀.consts ks).1 ++ []) src.tyFv := fun g hg' => by
            rw [← hsrc] at hg'
            exact step_tyOk_const hp hF ok₀ (Sig2.mem_tyFv_subst _ _ _ hg')
          have rS : RowOkG ((st₀.consts ks).1 ++ []) src.rowFv := fun g hg' => by
            rw [← hsrc] at hg'
            exact step_rowOk_const rok₀ (Sig2.mem_rowFv_subst _ _ _ hg')
          have tT : TyOkG θ' ((st₀.consts ks).1 ++ []) (tgt.subst σw).tyFv := fun g hg' =>
            step_tyOk_wit hF hw e₂ ok₁ tS (Sig2.mem_tyFv_subst _ _ _ hg')
          have rT : RowOkG ((st₀.consts ks).1 ++ []) (tgt.subst σw).rowFv := fun g hg' =>
            step_rowOk_wit hw rok₁ rS (Sig2.mem_rowFv_subst _ _ _ hg')
          have main := gSub2_soundX hF f _ src (tgt.subst σw) st₂ st _ _ hg (.refl _) hp tS tT rS rT
          -- read back
          have eS : src.subst (Jg (extR (· / 2) st₀.next ks.length) θ') = s := by
            rw [← hsrc, G2.consts_subst, const_sig hfix _ (OldTy.of_ok hp₀ ok₀)
              (OldRow.of_ok hp₀ rok₀), Sig2.subst_comp, Sig2.subst_ext (outG_read hodd _),
              Sig2.subst_id]
          have eT : (tgt.subst σw).subst (Jg (extR (· / 2) st₀.next ks.length) θ') =
              s'.subst (Subst2.inst ks'.length ks.length
                (fun i => (σw.ty i).subst (Jg (extR (· / 2) st₀.next ks.length) θ').ty)
                (fun i => (σw.row i).subst (Jg (extR (· / 2) st₀.next ks.length) θ'))) := by
            rw [wit_sig hout hrout tgt (OldTy.of_ok hp₀ ok₁) (OldRow.of_ok hp₀ rok₁), ← htgt,
              Sig2.subst_comp (outG.lift _), Sig2.subst_ext (outG_read hodd _), Sig2.subst_id]
          have ex := exactW_of_wits (fun i hi L hk => (hrw i hi L hk).1) hty8 hint
            (Jg_rowVar (extR (· / 2) st₀.next ks.length) θ') (Jg_rowVar (· / 2) θ')
            (step_fits (θ := θ') hp hw)
          have eT' : tgt.subst ((Jg (· / 2) θ').lift ks'.length) = s' := by
            rw [← htgt, Sig2.subst_comp (outG.lift _), Sig2.subst_ext (outG_read hodd _),
              Sig2.subst_id]
          rw [eS, eT'] at ex
          rw [eS, eT] at main
          have hb : (st₀.next = 0) := rfl
          rw [hb, ← backG_eq] at main
          rw [hb, ← backG_eq] at ex
          exact ⟨ex, main⟩
        · cases h


theorem outG0_ty {g : Nat} {s : Sig2} (h : g ∈ (s.subst outG).tyFv) : g % 2 = 1 := by
  rcases Sig2.mem_tyFv_subst _ _ _ h with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · simp only [outG, Ty.fvs, List.mem_singleton, gOuter] at hj; omega
  · simp [outG, Tail2.tyFv] at hj

theorem outG0_row {g : Nat} {s : Sig2} (h : g ∈ (s.subst outG).rowFv) : g % 2 = 1 := by
  obtain ⟨j, -, hj⟩ := Sig2.mem_rowFv_subst _ _ _ h
  simp only [outG, Tail2.rowFv, List.mem_singleton, gOuter] at hj; omega

theorem outG0_tyA {g : Nat} {x : ASig2} (h : g ∈ (x.subst outG).tyFv) : g % 2 = 1 := by
  rcases ASig2.mem_tyFv_subst _ _ _ h with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · simp only [outG, Ty.fvs, List.mem_singleton, gOuter] at hj; omega
  · simp [outG, Tail2.tyFv] at hj

theorem outG0_rowA {g : Nat} {x : ASig2} (h : g ∈ (x.subst outG).rowFv) : g % 2 = 1 := by
  obtain ⟨j, -, hj⟩ := ASig2.mem_rowFv_subst _ _ _ h
  simp only [outG, Tail2.rowFv, List.mem_singleton, gOuter] at hj; omega

theorem outG_tyA {n g : Nat} {x : ASig2} (h : g ∈ unbind2 n (x.subst (outG.lift n)).tyFv) :
    g % 2 = 1 := by
  rcases ASig2.mem_tyFv_subst _ _ _ (mem_unbind2_iff.mp h) with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · simp only [Subst2.lift, Subst.lift, outG] at hj
    split at hj
    · simp only [Ty.fvs, List.mem_singleton] at hj; omega
    · simp only [Ty.shift, Ty.rename, Ty.fvs, List.mem_singleton, gOuter] at hj; omega
  · simp only [Subst2.lift, outG] at hj
    split at hj <;> simp [Tail2.tyFv, Tail2.shift, Tail2.rename] at hj

theorem outG_rowA {n g : Nat} {x : ASig2} (h : g ∈ unbind2 n (x.subst (outG.lift n)).rowFv) :
    g % 2 = 1 := by
  obtain ⟨j, -, hj⟩ := ASig2.mem_rowFv_subst _ _ _ (mem_unbind2_iff.mp h)
  simp only [Subst2.lift, outG] at hj
  split at hj
  · simp only [Tail2.rowFv, List.mem_singleton] at hj; omega
  · simp only [Tail2.shift, Tail2.rename, Tail2.rowFv, List.mem_singleton, gOuter] at hj; omega

theorem extR_zero (g : Nat) : extR (· / 2) 0 0 g = g / 2 := by
  unfold extR; rw [if_neg (by omega)]; rfl

/-- The outer context in global form, read back with no new constants, is itself. -/
theorem outG_read0 {θ : Subst} (hodd : ∀ i, θ (gOuter i) = .var (gOuter i)) :
    (outG.comp (Jg (extR (· / 2) 0 0) θ)).Eqv Subst2.id := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Subst2.comp, outG, Ty.subst, Jg_ty, Subst2.id]; rw [hodd]
    simp only [Ty.subst, extR_zero, gOuter]; congr 1; omega
  · simp only [Subst2.comp, outG, Tail2.subst, Jg_row, Subst2.id, extR_zero, gOuter]; congr 1
    omega

/-- **`matchFctG2` is sound for exact subtyping**: its witnesses are exact and pass both checks
of functor subtyping. -/
theorem matchFctG2_soundX {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s s' : Sig2} {x x' : ASig2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : matchFctG2 f Γ ks s x s' x' = some (ts, rs)) :
    ExactWitsW ks s' s ts rs Γ ∧
      (∃ n, SubXW Γ n s' (s.subst (Subst2.inst ks.length 0 ts rs))) ∧
      ∃ n, ASubXW Γ n (x.subst (Subst2.inst ks.length 0 ts rs)) x' := by
  simp only [matchFctG2] at h
  let st₀ : G2 := { next := 0, flex := [], eqs := [] }
  generalize hsrc : s'.subst outG = src at h
  generalize htgt : s.subst (outG.lift ks.length) = tgt at h
  split at h
  · cases h
  · rename_i st₂ σw hw
    split at h
    · cases h
    · rename_i st₃ hg
      split at h
      · cases h
      · rename_i st hc
        split at h
        · cases h
        · rename_i θ hθ
          split at h
          · rename_i hesc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            let θ' := groundG st.isFlex θ
            have spec := unifyP_spec _ _ _ _ hθ
            have e₃ : G2.Ext st₃ st := gASub2_ext _ _ _ _ _ _ hc
            have e₂ : G2.Ext st₂ st₃ := gSub2_ext _ _ _ _ _ _ hg
            have e₀ : G2.Ext st₀ st := (G2.wits_ext hw).trans (e₂.trans e₃)
            have hF : Fin2 st θ' := by
              refine ⟨fun e he => ?_, fun g hg' => ?_, fun x hx h' hh => ?_, fun x hx => ?_⟩
              · have g : ∀ a : Ty, a.subst θ' =
                    (a.subst θ).subst (fun h => if st.isFlex h then .int else .var h) :=
                  fun a => (Ty.subst_comp _ _ a).symm
                rw [g, g, spec.sound e he]
              · have : st.isFlex g = false := by
                  simp only [G2.isFlex, List.any_eq_false, beq_iff_eq]
                  exact fun x hx e => hg' x hx e
                show (θ g).subst (fun h => if st.isFlex h then .int else .var h) = _
                rw [spec.rigid g (by simp [Flex, this])]
                simp [Ty.subst, this]
              · have := List.all_eq_true.mp hesc x hx
                simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
                exact this h' (by rw [Ty.fv_eq_fvs]; exact hh)
              · rcases e₀.fresh x hx with h₀ | ⟨-, -, h₀⟩
                · simp [st₀] at h₀
                · exact h₀
            have hodd : ∀ i, θ' (gOuter i) = .var (gOuter i) := fun i =>
              hF.fix _ fun x hx e => by have := hF.even x hx; simp only [gOuter] at e; omega
            have hp₀ : Pt Γ st [] st₀ Γ (· / 2) := by
              refine ⟨e₀, fun x hx => by simp [st₀] at hx, fun x hx => by simp at hx,
                fun g K hK => ?_⟩
              simp only [kindOfG] at hK
              split at hK
              · exact hK
              · simp at hK
            have hw' : (st₀.consts []).2.1.wits Γ ((st₀.consts []).1 ++ []) ks src tgt =
                some (st₂, σw) := hw
            have hp := hp₀.step hw' (e₂.trans e₃)
            have hp' : Pt Γ st [] st₂ Γ (extR (· / 2) 0 0) := hp
            obtain ⟨-, -, -, -, hint, hout, hrw, hty8, hrout⟩ := G2.wits_spec hw
            -- in scope
            have tS : TyOkG θ' [] src.tyFv := fun g hg' h' hh => by
              rw [← hsrc] at hg'
              have hgo := outG0_ty hg'
              rw [hp₀.fix hF (.inl hgo)] at hh
              simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
            have rS : RowOkG [] src.rowFv := fun g hg' => .inl (outG0_row (hsrc ▸ hg'))
            have ok₁ : TyOkG θ' [] (unbind2 ks.length tgt.tyFv) := fun g hg' h' hh => by
              rw [← htgt] at hg'
              have hgo := outG_ty hg'
              rw [hp₀.fix hF (.inl hgo)] at hh
              simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
            have rok₁ : RowOkG [] (unbind2 ks.length tgt.rowFv) := fun g hg' =>
              .inl (outG_row (htgt ▸ hg'))
            have okx : TyOkG θ' [] (unbind2 ks.length (x.subst (outG.lift ks.length)).tyFv) :=
              fun g hg' h' hh => by
                have hgo := outG_tyA hg'
                rw [hp₀.fix hF (.inl hgo)] at hh
                simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
            have rokx : RowOkG [] (unbind2 ks.length (x.subst (outG.lift ks.length)).rowFv) :=
              fun g hg' => .inl (outG_rowA hg')
            have tX' : TyOkG θ' [] (x'.subst outG).tyFv := fun g hg' h' hh => by
              have hgo := outG0_tyA hg'
              rw [hp₀.fix hF (.inl hgo)] at hh
              simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
            have rX' : RowOkG [] (x'.subst outG).rowFv := fun g hg' => .inl (outG0_rowA hg')
            have tT : TyOkG θ' [] (tgt.subst σw).tyFv := fun g hg' =>
              step_tyOk_wit hF hw' (e₂.trans e₃) ok₁ tS (Sig2.mem_tyFv_subst _ _ _ hg')
            have rT : RowOkG [] (tgt.subst σw).rowFv := fun g hg' =>
              step_rowOk_wit hw' rok₁ rS (Sig2.mem_rowFv_subst _ _ _ hg')
            have tX : TyOkG θ' [] ((x.subst (outG.lift ks.length)).subst σw).tyFv := fun g hg' =>
              step_tyOk_wit hF hw' (e₂.trans e₃) okx tS (ASig2.mem_tyFv_subst _ _ _ hg')
            have rX : RowOkG [] ((x.subst (outG.lift ks.length)).subst σw).rowFv := fun g hg' =>
              step_rowOk_wit hw' rokx rS (ASig2.mem_rowFv_subst _ _ _ hg')
            have main₁ := gSub2_soundX hF f [] src (tgt.subst σw) st₂ st₃ Γ _ hg e₃ hp' tS tT rS rT
            have main₂ := gASub2_soundX hF f [] _ _ st₃ st Γ _ hc (.refl _) (hp'.mono e₂ e₃)
              tX tX' rX rX'
            have ex := exactW_of_wits (fun i hi L hk => (hrw i hi L hk).1) hty8 hint
              (Jg_rowVar (extR (· / 2) 0 0) θ') (Jg_rowVar (· / 2) θ') (step_fits (θ := θ') hp hw')
            -- read back
            have eS : src.subst (Jg (extR (· / 2) 0 0) θ') = s' := by
              rw [← hsrc, Sig2.subst_comp, Sig2.subst_ext (outG_read0 hodd), Sig2.subst_id]
            have eX' : (x'.subst outG).subst (Jg (extR (· / 2) 0 0) θ') = x' := by
              rw [ASig2.subst_comp, ASig2.subst_ext (outG_read0 hodd), ASig2.subst_id]
            have eT' : tgt.subst ((Jg (· / 2) θ').lift ks.length) = s := by
              rw [← htgt, Sig2.subst_comp (outG.lift _), Sig2.subst_ext (outG_read hodd _),
                Sig2.subst_id]
            have eX₀ : (x.subst (outG.lift ks.length)).subst ((Jg (· / 2) θ').lift ks.length) = x := by
              rw [ASig2.subst_comp (outG.lift _), ASig2.subst_ext (outG_read hodd _), ASig2.subst_id]
            have eT := wit_sig (ρ := (· / 2)) (b := 0) (n := 0) hout hrout tgt
              (OldTy.of_ok hp₀ ok₁) (OldRow.of_ok hp₀ rok₁)
            have eX := wit_asig (ρ := (· / 2)) (b := 0) (n := 0) hout hrout
              (x.subst (outG.lift ks.length)) (OldTy.of_ok hp₀ okx) (OldRow.of_ok hp₀ rokx)
            rw [eT', ← backG_eq] at eT
            rw [eX₀, ← backG_eq] at eX
            rw [eS, eT', ← backG_eq] at ex
            rw [← backG_eq] at main₁ main₂ eS eX'
            rw [eS, eT] at main₁
            rw [eX, eX'] at main₂
            exact ⟨ex, main₁, main₂⟩
          · cases h

end RowModules
