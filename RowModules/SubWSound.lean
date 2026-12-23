import RowModules.SubW
import RowModules.Official
import RowModules.InterpAlg
import RowModules.InterpFct
import RowModules.UndecidableSpec

/-!
# The checker and the elaborator are sound for the specification's subtyping (2026-12-23)

For well-formed signatures, what the official checker accepts is in `SubW` (`Interp.leT_soundW`): the types and
rows it chooses are well-kinded and well-formed. So the elaborator is sound for the declarative rules with
`SubW` (`elabMD_declW`).

Completeness carries over, since `SubW` is contained in `Sub2`. Hence on the fragment where the checker is
complete the two relations agree (`Interp.sub2_iff_subW_fct`).

Without levels, `SubW` is the relation proved undecidable in `UndecidableSpec.lean`: `SubW.unlevelled`.
-/

namespace RowModules

/-- The declarative rules' relation, with well-formed witnesses. -/
def wfRel : SubRel where
  sub := SubW
  asub := ASubW

end RowModules

namespace Interp

open RowModules

theorem WitGood.spec {Δ : Ctx2} {ks : List Kind2} {w : Wit} (g : WitGood Δ ks w) (f : WitFits Δ ks w.2) :
    Subst2.WitSpec Δ ks w.1 w.2 := by
  refine ⟨fun i hi => ?_, f⟩
  split
  · rename_i hk; exact g.1 i hi hk
  · rename_i L hk; exact ⟨(g.2 i hi L hk).1, (g.2 i hi L hk).2, (f i hi L hk).1⟩

theorem leR_soundW {R : Fns} {Γ : Ctx2} {r r' : Row2} (rk : (Sig2.str r).WK Γ) (rw' : (Sig2.str r).WF Γ)
    (sk : (Sig2.str r').WK Γ) (sw : (Sig2.str r').WF Γ)
    (ih : ∀ s t : Sig2, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → R.le Γ s t = true → SubW Γ s t)
    (h : leR R Γ r r' = true) : SubW Γ (.str r) (.str r') := by
  obtain ⟨t, f⟩ := leR_spec h
  refine .str_of t fun p hp => ?_
  obtain ⟨s₁, hl, hle⟩ := f p hp
  have hm := List.mem_of_lookup hl
  exact ⟨s₁, hm, ih _ _ (((Row2.WK_iff r Γ).mp rk).1 _ hm) (Row2.WF_of_fields rw'.2.2 _ hm)
    (((Row2.WK_iff r' Γ).mp sk).1 p hp) (Row2.WF_of_fields sw.2.2 p hp) hle⟩

theorem fns_soundW {K : Nat} : ∀ m₀ : LV K,
    (∀ Γ (s t : Sig2), s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → (fns m₀).le Γ s t = true → SubW Γ s t) ∧
      ∀ Γ (x y : ASig2), x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → (fns m₀).leA Γ x y = true → ASubW Γ x y := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun Γ s t sk sw tk tw h => ?_, fun Γ x y xk xw yk yw h => ?_⟩
  · rw [fns] at h
    simp only [leS] at h
    split at h
    · rename_i e; exact e ▸ SubW.refl Γ s
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, ihA⟩ := ih ⟨muS maxLv K s t 1⟩ hm
    split at h
    · exact leR_soundW sk sw tk tw (ihS Γ) h
    · simp only [Bool.and_eq_true] at h
      exact SubW.rcomp_of (leR_soundW sk sw tk tw (ihS Γ) h.1) (leR_soundW tk tw sk sw (ihS Γ) h.2)
    · simp only [Bool.and_eq_true] at h
      exact SubW.sig_of (ihA Γ _ _ sk sw tk tw h.1) (ihA Γ _ _ tk tw sk sw h.2)
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      have gd := firstOk_good tk.1 tw.2.1 hw
      have hc := (firstOk_spec hw).1
      simp only [Bool.and_eq_true] at hc
      have ws := gd.spec (witFitsB_sound hc.1.1)
      have ok := ws.ok.1
      exact SubW.fct_of ws
        (ihS _ _ _ tk.1 tw.2.1 (Sig2.WK_subst ok _ sk.1) (Sig2.WF_subst ok _ sk.1 sw.2.1) hc.1.2)
        (ihA _ _ _ (ASig2.WK_subst ok _ sk.2) (ASig2.WF_subst ok _ sk.2 sw.2.2) tk.2 tw.2.2 hc.2)
    · cases h
  · rw [fns] at h
    simp only [leAS] at h
    split at h
    · rename_i e; exact beqA_eq e ▸ ASubW.refl Γ x
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, -⟩ := ih ⟨muA maxLv K x y⟩ hm
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    have gd := firstOk_good xk xw.2 hw
    have hc := (firstOk_spec hw).1
    simp only [Bool.and_eq_true] at hc
    have ws := gd.spec (witFitsB_sound hc.1)
    have ok := ws.ok.1
    exact ASubW.ex_of ws
      (ihS _ _ _ xk xw.2 (Sig2.WK_subst ok _ yk) (Sig2.WF_subst ok _ yk yw.2) hc.2)

/-- **The checker is sound for the specification**: its witnesses are well-formed. -/
theorem leT_soundW {Γ : Ctx2} {s t : Sig2} (sk : s.WK Γ) (sw : s.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ)
    (h : leT Γ s t = true) : SubW Γ s t := (fns_soundW _).1 Γ s t sk sw tk tw h

theorem leAT_soundW {Γ : Ctx2} {x y : ASig2} (xk : x.WK Γ) (xw : x.WF Γ) (yk : y.WK Γ) (yw : y.WF Γ)
    (h : leAT Γ x y = true) : ASubW Γ x y := (fns_soundW _).2 Γ x y xk xw yk yw h

/-- On functors without inner binders, where the checker is complete, the two relations agree. -/
theorem sub2_iff_subW_fct {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} (ms : s.Mono) (mC : C.Mono)
    (ms' : s'.Mono) (mC' : C'.Mono) (ak : (Sig2.fct ks s (.ex kx C)).WK Γ) (aw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (bk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (bw : (Sig2.fct ks' s' (.ex ky C')).WF Γ) (tr : TyRooted ks s)
    (fo : s.RowFO ks.length) (fo' : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length)
    (tr' : TyRooted ky C') (fo'' : C'.RowFO ky.length) :
    Sub2 Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) ↔
      SubW Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) :=
  ⟨fun h => leT_soundW ak aw bk bw (leT_fct_complete ms mC ms' mC' ak aw bk bw tr fo fo' tr' fo'' h), SubW.sub2⟩

end Interp

namespace RowModules

/-- Sound for `SubW` on well-formed signatures. -/
structure SubAlg.SoundW (A : SubAlg) : Prop where
  app : ∀ {Γ : Ctx2} {s t : Sig2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2},
    A.matchApp Γ s ks t = some (ts, rs) → s.WK Γ → s.WF Γ →
    (t.subst (Subst2.inst ks.length 0 ts rs)).WK Γ → (t.subst (Subst2.inst ks.length 0 ts rs)).WF Γ →
    SubW Γ s (t.subst (Subst2.inst ks.length 0 ts rs))
  sealing : ∀ {Γ : Ctx2} {x y : ASig2} {c : Tm}, A.coeA Γ x y = some c → x.WK Γ → x.WF Γ → y.WK Γ →
    y.WF Γ → ASubW Γ x y

theorem _root_.Interp.alg_soundW : Interp.alg.SoundW where
  app h k w k' w' := Interp.leT_soundW k w k' w' (Interp.matchApp_check h).2
  sealing h k w k' w' := Interp.leAT_soundW k w k' w' (Interp.coeAT_leAT h)

section
variable {A : SubAlg} (hA : A.SoundW)
include hA

mutual
  theorem elabMD_declW : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm),
      CxOk C → elabMD A C M = some (x, e) → DeclM wfRel C M x
    | C, .path p, x, e, hC, h => by
        simp only [elabMD] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .path hr
    | C, .struct Bs, x, e, hC, h => by
        simp only [elabMD] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        exact .struct (elabBsD_declW _ _ _ _ _ _ _ hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h)) hb) (finishM_close h)
    | C, .fct rows X S M, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i ks s hS
          obtain ⟨⟨x₀, e₀⟩, hM, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · rename_i hr
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
            have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s })
              (elabS2_wk _ S _ hC₁.1 hS) (elabS2_wf joinFlexWF _ S _ hC₁ hS).2
            exact .fct hS (elabMD_declW _ _ _ _ hC₂ hM) (Sig2.rootsAllB_sound hr)
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts rs hm
            split at h
            · rename_i hchk
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨⟨⟨⟨⟨hs₂, hs⟩, hx⟩, hw⟩, hd⟩, hex⟩ := hchk
              obtain ⟨c, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              obtain ⟨hfit, -⟩ := A.sound hm
              have fk := Env2.resolve_wk (k := 0) hC.1 hr₁
              have fw := Env2.resolve_wf hC.2 hr₁
              have k₂ := Sig2.wkB_sound _ hs₂
              have w₂ := Env2.resolve_wf hC.2 hr₂
              have hok : Subst2.WitOk C.kinds ks ts rs := fun i hi => by
                split
                · rename_i hk; exact witWKB_ty hw hi hk
                · rename_i L hk
                  have ex := exactRowsB_sound hex hi hk
                  exact ⟨(rowWit_ok ex k₂ w₂).1, (rowWit_ok ex k₂ w₂).2, hfit i hi L hk⟩
              have ok := Subst2.inst_ok hok
              have hsub := hA.app hm k₂ w₂ (Sig2.WK_subst ok s (Sig2.wkB_sound _ hs))
                (Sig2.WF_subst ok s (Sig2.wkB_sound _ hs) fw.2.1)
              refine .app ts rs hr₁ hr₂ (Sig2.wkB_sound _ hs₂) (Sig2.wkB_sound _ hs)
                (ASig2.wkB_sound _ hx) trivial ⟨fun i hi => ?_, hsub⟩ (appDetB_iff.mp hd)
              split
              · rename_i hk; exact witWKB_ty hw hi hk
              · rename_i L hk; exact ⟨exactRowsB_sound hex hi hk, hfit i hi L hk⟩
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i x₀ e₀ y hM hS
          split at h
          · obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact .seal (elabMD_declW _ _ _ _ hC hM) hS (hA.sealing hc (DeclM.ok (elabMD_declW _ _ _ _ hC hM) hC).1
              (DeclM.ok (elabMD_declW _ _ _ _ hC hM) hC).2 (elabS2_wk _ _ _ hC.1 hS) (elabS2_wf joinFlexWF _ _ _ hC hS))
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hext
            split at h
            · obtain ⟨body, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact .ext (elabMD_declW _ _ _ _ hC h₁) (elabMD_declW _ _ _ _ hC h₂) hext
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hov
            split at h
            · obtain ⟨body, _, h⟩ := Option.bind_eq_some_iff.mp h
              refine .over (elabMD_declW _ _ _ _ hC h₁) (elabMD_declW _ _ _ _ hC h₂) ?_
              rw [ASig2.override, ASig2.overrideWith_eq, hov]
              exact finishM_close h
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · rename_i s' t s'' hs' _
            split at h
            · refine .remove (elabMD_declW _ _ _ _ hC hM) ?_
              simp only [ASig2.remove, hs', Option.bind_some]
              exact finishM_close h
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i ks r e₀ hM
          obtain ⟨⟨⟨ks', s'⟩, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          have d := elabMD_declW _ _ _ _ hC hM
          exact .with_ d (elabBsD_declW _ _ _ _ _ _ _ hC (DeclM.ok d hC).1 (DeclM.ok d hC).2.2 hb) (finishM_close h)
        · cases h
  theorem elabBD_declW : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm),
      CxOk C → elabBD A C B = some (x, e) → DeclB wfRel C B x
    | C, .val l E, x, e, hC, h => by
        simp only [elabBD] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .val hE
    | C, .typ l T, x, e, hC, h => by
        simp only [elabBD] at h
        obtain ⟨τ, hT, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .typ hT
    | C, .module l M, x, e, hC, h => by
        simp only [elabBD] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .module (elabMD_declW _ _ _ _ hC hM) (by simpa using ha)
        · cases h
    | C, .sig l S, x, e, hC, h => by
        simp only [elabBD] at h
        obtain ⟨y, hS, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .sig hS
    | C, .include M, x, e, hC, h => by
        simp only [elabBD] at h
        exact .include (elabMD_declW _ _ _ _ hC h)
    | C, .row l S, x, e, hC, h => by
        simp only [elabBD] at h
        split at h
        · rename_i r hS
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .row hS
        · cases h
  theorem elabBsD_declW : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e : Tm) (Bs : Binds2)
      (x : ASig2) (e' : Tm), CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) →
      (Sig2.str cur).WF (ks ++ C.kinds) → elabBsD A C ks cur e Bs = some (x, e') → DeclBs wfRel C ks cur Bs x
    | C, ks, cur, e, .nil, x, e', hC, hk, hw, h => by
        simp only [elabBsD, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .nil
    | C, ks, cur, e, .cons B Bs, x, e', hC, hk, hw, h => by
        simp only [elabBsD] at h
        split at h
        · rename_i kb rB eB hB
          split at h
          · rename_i R hR
            split at h
            · rename_i body _
              have d := elabBD_declW _ _ _ _ (hC.seqCx hk hw) hB
              have hs := seqRow_ok (DeclB.ok d (hC.seqCx hk hw)) hk hw hR
              exact .cons d hR (elabBsD_declW _ _ _ _ _ _ _ hC hs.1 hs.2.1 h)
            · cases h
          · cases h
        · cases h
end

end

/-! ## Without levels -/

mutual
  theorem SubWH.unlevelled : ∀ {Γ : Ctx2} {n : Nat} {a b : Sig2}, SubWH Γ n a b → RowMachine.UH Γ a b
    | _, _, _, _, .refl => .refl
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubWH.unlevelled h₁) (ASubWH.unlevelled h₂)
    | _, _, _, _, .str g t => .str (FSubWH.unlevelled g) t
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubWH.unlevelled h₁) (SubWH.unlevelled h₂)
    | _, _, _, _, .fct ts rs w d c => .fct ts rs w.1 (SubWH.unlevelled d) (ASubWH.unlevelled c)
  theorem ASubWH.unlevelled : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubWH Γ n x y → RowMachine.UA Γ x y
    | _, _, _, _, .ex ts rs w h => .ex ts rs w.1 (SubWH.unlevelled h)
  theorem FSubWH.unlevelled : ∀ {Γ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)}, FSubWH Γ n r fs →
      RowMachine.UF Γ r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hm h g => .cons hm (SubWH.unlevelled h) (FSubWH.unlevelled g)
end

/-- The undecidable relation is `SubW` without `WitFits`, the level check: every use of `SubW` is one of it. -/
theorem SubW.unlevelled {Γ : Ctx2} {a b : Sig2} : SubW Γ a b → RowMachine.UH Γ a b := fun ⟨_, h⟩ => h.unlevelled

/-! ## The official statements -/

/-- **Soundness for the specification**, on well-formed signatures. -/
theorem subtypeB_soundW {Γ : Ctx2} {s t : Sig2} (sk : s.WK Γ) (sw : s.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ)
    (h : subtypeB Γ s t = true) : SubW Γ s t := Interp.leT_soundW sk sw tk tw h

/-- **The elaborator is sound for the declarative rules with the specification's subtyping.** -/
theorem elabModule_declW {f : Nat} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabModule ⟨[], [], [], f⟩ M = some (x, e)) : DeclM wfRel ⟨[], [], [], f⟩ M x :=
  elabMD_declW Interp.alg_soundW _ M x e (by constructor <;> intro _ h <;> cases h) h

/-- Exact subtyping, for which the checker is complete, is within the specification's. -/
theorem SubXH.subW {Γ : Ctx2} {n : Nat} {s t : Sig2} (d : SubXH Γ n s t) (sk : s.WK Γ) (sw : s.WF Γ)
    (tk : t.WK Γ) (tw : t.WF Γ) : SubW Γ s t := subtypeB_soundW sk sw tk tw (subtypeB_complete d sk sw tk tw)

end RowModules
