import RowModules.ElabDComplete
import RowModules.FingSound

/-!
# The official elaborator on row-free programs is F-ing (2026-12-23)

* `SubXH.stratRF`: between row-free signatures, exact subtyping respects any levels, since no
  binder binds a row. So F-ing's subtyping is within the stratified one, and every F-ing program
  elaborates (`elabMD_of_fing`).
* `elabMD_fing`: conversely, what the elaborator accepts, F-ing's rules give. The proof is that of
  `FingSound.lean`, on the fuel-free elaborator.
* `elabMD_iff_fing`: both, with the same signature.
-/

namespace RowModules

theorem LvW.of_allTy {lvl : List Kind2 → Nat} {ks : List Kind2} {rs : Nat → Tail2}
    (h : Kind2.allTy ks = true) : LvW lvl ks rs := fun i hi L hk => by
  rw [Kind2.allTy_spec h i hi] at hk; cases hk

mutual
  /-- Row-free exact subtyping respects any levels. -/
  theorem SubXH.stratRF (lvl : List Kind2 → Nat) : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2},
      SubXH Δ n a b → a.RF → b.RF → SubXHT lvl Δ n a b
    | _, _, _, _, .val, _, _ => .val
    | _, _, _, _, .typ, _, _ => .typ
    | _, _, _, _, .str ht g, ha, hb =>
        .str ht (FSubXH.stratRF lvl g ha (fun p hp => Row2.RF_of_mem hb hp))
    | _, _, _, _, .rcomp _ _, ha, _ => ha.elim
    | _, _, _, _, .sig h₁ h₂, ha, hb => .sig (ASubXH.stratRF lvl h₁ ha hb) (ASubXH.stratRF lvl h₂ hb ha)
    | _, _, _, _, .fct ts rs hw d c, ha, hb =>
        .fct ts rs hw (.of_allTy ha.1) (SubXH.stratRF lvl d hb.2.1 (Sig2.RF_subst _ _ ha.2.1))
          (ASubXH.stratRF lvl c (ASig2.RF_subst _ _ ha.2.2) hb.2.2)
  theorem ASubXH.stratRF (lvl : List Kind2 → Nat) : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2},
      ASubXH Δ n x y → x.RF → y.RF → ASubXHT lvl Δ n x y
    | _, _, _, _, .ex ts rs hw d, ha, hb =>
        .ex ts rs hw (.of_allTy hb.1) (SubXH.stratRF lvl d ha.2 (Sig2.RF_subst _ _ hb.2))
  theorem FSubXH.stratRF (lvl : List Kind2 → Nat) : ∀ {Δ : Ctx2} {n : Nat} {r : Row2}
      {fs : List (Label × Sig2)}, FSubXH Δ n r fs → r.RF → (∀ p ∈ fs, p.2.RF) → FSubXHT lvl Δ n r fs
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .cons hl h g, ha, hf =>
        .cons hl (SubXH.stratRF lvl h (Row2.RF_of_mem ha (List.mem_of_lookup hl))
          (hf _ List.mem_cons_self)) (FSubXH.stratRF lvl g ha (fun p hp => hf p (List.mem_cons_of_mem _ hp)))
end

/-! ## Every F-ing program elaborates -/

theorem sealComplete_rf (lvl : List Kind2 → Nat) :
    SealCompleteFor (stratAlg lvl (complSolver lvl)) rfRel := fun Γ x y xk xw yk yw ⟨⟨n, d⟩, xf, yf, _, _⟩ =>
  sealComplete_strat lvl Γ x y xk xw yk yw ⟨n, d.stratRF lvl xf yf⟩

theorem appComplete_rf (lvl : List Kind2 → Nat) :
    AppCompleteFor (stratAlg lvl (complSolver lvl)) rfRel :=
  fun Γ s₂ ks s x ts rs s₂k s₂w fk fw _ ⟨wo, ⟨n, d⟩, s₂f, sf, _, _⟩ hd =>
    appComplete_strat lvl Γ s₂ ks s x ts rs s₂k s₂w fk fw trivial ⟨wo, n, d.stratRF lvl s₂f sf⟩ hd

/-! ## The checker gives F-ing's subtyping -/

mutual
  theorem subT_fing {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverOk sv) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2), s.WK Γ → s.WF Γ → s.RF →
      t.WK Γ → t.WF Γ → t.RF → subT lvl sv f Γ s t = true → FSub Γ s t
    | 0, _, _, _, _, _, _, _, _, _, h => by simp [subT] at h
    | f + 1, Γ, s, t, sk, sw, sf, tk, tw, tf, h => by
        unfold subT at h
        by_cases e : s = t
        · subst e; exact FSub.refl s sw sf
        · simp only [e, ite_false] at h
          split at h
          · rename_i r r'
            exact recT_fing hsv f Γ r r' sk sw sf tk tw tf h
          · exact sf.elim
          · rename_i x y
            simp only [Bool.and_eq_true] at h
            exact .sig (asubT_fing hsv f Γ x y sk sw sf tk tw tf h.1)
              (asubT_fing hsv f Γ y x tk tw tf sk sw sf h.2)
          · rename_i ks s₀ x ks' s' x'
            have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
                (∀ i (hi : i < ks.length), ks[i] = .ty → (ts' i).WK (ks' ++ Γ)) →
                (lvlWitsB lvl ks rs' && witFitsB (ks' ++ Γ) ks rs' &&
                  subT lvl sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
                  asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x')
                  = true → FSub Γ (.fct ks s₀ x) (.fct ks' s' x') := by
              intro ts' rs' hwk hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨-, hd⟩, hx⟩ := hc
              obtain ⟨e₁, e₂⟩ := RF_subst_rows (ks := ks) (m := ks'.length) (ts := ts') (rs := rs')
                (rs' := noRows)
              rw [e₁ s₀ sf.2.1] at hd
              rw [e₂ x sf.2.2] at hx
              have hw' := allTy_wk sf.1 hwk
              have hok := inst_ok_ty (Γ := Γ) (ks' := ks') sf.1 hw'
              exact .fct ts' hw'
                (subT_fing hsv f _ _ _ tk.1 tw.2.1 tf.2.1 (Sig2.WK_subst hok s₀ sk.1)
                  (Sig2.WF_subst hok s₀ sk.1 sw.2.1) (Sig2.RF_subst _ s₀ sf.2.1) hd)
                (asubT_fing hsv f _ _ _ (ASig2.WK_subst hok x sk.2) (ASig2.WF_subst hok x sk.2 sw.2.2)
                  (ASig2.RF_subst _ x sf.2.2) tk.2 tw.2.2 tf.2.2 hx)
            split at h
            · rename_i ts rs hw
              simp only [Bool.or_eq_true] at h
              rcases h with h | h
              · exact key _ _ (wits_ok hw tk.1 tw.2.1).1 h
              · split at h
                · rename_i ts' rs' hs
                  exact key _ _ (hsv _ _ _ _ _ _ hs).1 h
                · simp at h
            · split at h
              · rename_i ts' rs' hs
                exact key _ _ (hsv _ _ _ _ _ _ hs).1 h
              · simp at h
          · simp at h
  theorem recT_fing {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverOk sv) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2), (Sig2.str r).WK Γ →
      (Sig2.str r).WF Γ → (Sig2.str r).RF → (Sig2.str r').WK Γ → (Sig2.str r').WF Γ →
      (Sig2.str r').RF → recT lvl sv f Γ r r' = true → FSub Γ (.str r) (.str r') := by
    intro f Γ r r' sk sw sf tk tw tf h
    unfold recT at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, hall⟩ := h
    refine .str (FFields.of_all (fun p hp => ?_))
    have := List.all_eq_true.mp hall ⟨p, hp⟩ (List.mem_attach _ _)
    simp only at this
    split at this
    · rename_i s₁ hl
      have hm := List.mem_of_lookup hl
      have o₁ := recFields_of sk sw sf _ hm
      have o₂ := recFields_of tk tw tf _ hp
      exact ⟨s₁, hl, subT_fing hsv f Γ _ _ o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 this⟩
    · simp at this
  theorem asubT_fing {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverOk sv) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2), x.WK Γ → x.WF Γ → x.RF →
      y.WK Γ → y.WF Γ → y.RF → asubT lvl sv f Γ x y = true → FASub Γ x y
    | 0, _, _, _, _, _, _, _, _, _, h => by
        rename_i x y _ _ _ _ _ _
        cases x; cases y; simp [asubT] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', xk, xw, xf, yk, yw, yf, h => by
        unfold asubT at h
        have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
            (∀ i (hi : i < ks'.length), ks'[i] = .ty → (ts' i).WK (ks ++ Γ)) →
            (lvlWitsB lvl ks' rs' && witFitsB (ks ++ Γ) ks' rs' &&
              subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs')))
              = true → FASub Γ (.ex ks s) (.ex ks' s') := by
          intro ts' rs' hwk hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨e₁, -⟩ := RF_subst_rows (ks := ks') (m := ks.length) (ts := ts') (rs := rs')
            (rs' := noRows)
          have hd := hc.2
          rw [e₁ s' yf.2] at hd
          have hw' := allTy_wk yf.1 hwk
          have hok := inst_ok_ty (Γ := Γ) (ks' := ks) yf.1 hw'
          exact .ex ts' hw' (subT_fing hsv f _ _ _ xk xw.2 xf.2 (Sig2.WK_subst hok s' yk)
            (Sig2.WF_subst hok s' yk yw.2) (Sig2.RF_subst _ s' yf.2) hd)
        split at h
        · rename_i ts rs hw
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · exact key _ _ (wits_ok hw xk xw.2).1 h
          · split at h
            · rename_i ts' rs' hs
              exact key _ _ (hsv _ _ _ _ _ _ hs).1 h
            · simp at h
        · split at h
          · rename_i ts' rs' hs
            exact key _ _ (hsv _ _ _ _ _ _ hs).1 h
          · simp at h
end

/-- A coercion between row-free signatures exists only along F-ing's subtyping. -/
theorem coeA2T_fing {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverOk sv) {f : Nat} {Γ : Ctx2} {x y : ASig2} {c : Tm} (xk : x.WK Γ) (xw : x.WF Γ)
    (xf : x.RF) (yk : y.WK Γ) (yw : y.WF Γ) (yf : y.RF) (h : coeA2T lvl sv f Γ x y = some c) :
    FASub Γ x y := by
  obtain ⟨ks, s⟩ := x; obtain ⟨ks', s'⟩ := y
  cases f with
  | zero => simp [coeA2T] at h
  | succ f =>
    simp only [coeA2T] at h
    split at h
    · cases h
    · rename_i ts rs hp
      have hok := pickExT_ok hp
      simp only [exOkT, Bool.and_eq_true] at hok
      obtain ⟨⟨-, hwk⟩, hd⟩ := hok
      obtain ⟨e₁, -⟩ := RF_subst_rows (ks := ks') (m := ks.length) (ts := ts) (rs := rs)
        (rs' := noRows)
      rw [e₁ s' yf.2] at hd
      have hw' := allTy_wk yf.1 (fun i hi hk => witWKB_ty hwk hi hk)
      have hO := inst_ok_ty (Γ := Γ) (ks' := ks) yf.1 hw'
      exact .ex ts hw' (subT_fing hsv f _ _ _ xk xw.2 xf.2 (Sig2.WK_subst hO s' yk)
        (Sig2.WF_subst hO s' yk yw.2) (Sig2.RF_subst _ s' yf.2) hd)

theorem subTD_fing {lvl : List Kind2 → Nat} {sv : SolverW} (hsv : SolverWOk sv) {Γ : Ctx2}
    {s t : Sig2} (sk : s.WK Γ) (sw : s.WF Γ) (sf : s.RF) (tk : t.WK Γ) (tw : t.WF Γ) (tf : t.RF)
    (h : subTD lvl sv Γ s t = true) : FSub Γ s t := by
  obtain ⟨f₀, hf⟩ := subTW_lim lvl sv (Γ := Γ) (Nat.le_max_left (s.tl lvl) (t.tl lvl))
    (Nat.le_max_right _ _)
  exact subT_fing hsv f₀ Γ s t sk sw sf tk tw tf ((hf f₀ (Nat.le_refl _)).trans h)

theorem coeAD_fing {lvl : List Kind2 → Nat} {sv : SolverW} (hsv : SolverWOk sv) {Γ : Ctx2}
    {x y : ASig2} {c : Tm} (xk : x.WK Γ) (xw : x.WF Γ) (xf : x.RF) (yk : y.WK Γ) (yw : y.WF Γ)
    (yf : y.RF) (h : coeAD lvl sv Γ x y = some c) : FASub Γ x y := by
  obtain ⟨f₀, hf⟩ := coeA2TW_lim lvl sv (Γ := Γ) (Nat.le_max_left (x.tl lvl) (y.tl lvl))
    (Nat.le_max_right _ _)
  exact coeA2T_fing hsv xk xw xf yk yw yf ((hf f₀ (Nat.le_refl _)).trans h)

/-- `matchAppTW`'s witnesses passed the checker. -/
theorem matchAppTW_check {lvl : List Kind2 → Nat} {sv : SolverW} {Γ : Ctx2} {s t : Sig2}
    {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : matchAppTW lvl sv Γ s ks t = some (ts, rs)) :
    subTD lvl sv Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true := by
  unfold matchAppTW at h
  have key : ∀ ts₀ rs₀, (if witLacksB Γ ks rs₀ &&
      subTD lvl sv Γ s (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then some (ts₀, rs₀) else none) =
      some (ts, rs) → subTD lvl sv Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true := by
    intro ts₀ rs₀ h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact hc.2
    · cases h
  split at h
  · exact key _ _ h
  · split at h
    · exact key _ _ h
    · cases h

/-- What F-ing conservativity needs of the algorithm: on row-free signatures its answers are F-ing's. -/
structure SubAlg.Fing (A : SubAlg) : Prop where
  app : ∀ {Γ : Ctx2} {s : Sig2} {ks : List Kind2} {t : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2},
    A.matchApp Γ s ks t = some (ts, rs) → s.WK Γ → s.WF Γ → s.RF →
    (t.subst (Subst2.inst ks.length 0 ts rs)).WK Γ → (t.subst (Subst2.inst ks.length 0 ts rs)).WF Γ →
    (t.subst (Subst2.inst ks.length 0 ts rs)).RF → FSub Γ s (t.subst (Subst2.inst ks.length 0 ts rs))
  sealing : ∀ {Γ : Ctx2} {x y : ASig2} {c : Tm}, A.coeA Γ x y = some c → x.WK Γ → x.WF Γ → x.RF →
    y.WK Γ → y.WF Γ → y.RF → FASub Γ x y

theorem stratAlg_fing {lvl : List Kind2 → Nat} {sv : SolverW} (hsv : SolverWOk sv) :
    (stratAlg lvl sv).Fing where
  app h k w f k' w' f' := subTD_fing hsv k w f k' w' f' (matchAppTW_check h)
  sealing h k w f k' w' f' := coeAD_fing hsv k w f k' w' f' h

/-! ## The elaborator's results are F-ing's -/

section
variable {A : SubAlg} (hA : A.Fing)
include hA

mutual
  theorem elabMD_fing : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm), ModE2.RF M → EnvRF C →
      CxOk C → elabMD A C M = some (x, e) → FingM C M x
    | C, .path p, x, e, _, _, _, h => by
        simp only [elabMD] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .path hr
    | C, .struct Bs, x, e, hM, hE, hC, h => by
        simp only [elabMD] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        have d := elabBsD_fing C [] .nil _ Bs _ e₀ hM hE hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h)) trivial hb
        have hrf := FingBs.rf d hE rfl trivial
        have hc := finishM_close h
        rw [close_true_allTy s hrf.1] at hc
        cases hc
        exact .struct d
    | C, .fct rows X S M, x, e, ⟨hrows, hSR, hMR⟩, hE, hC, h => by
        subst hrows
        simp only [elabMD] at h
        split at h
        · rename_i ks s hs
          have hC₁ := hC.bind (rowKinds []) (([] : List (String × List Label)).map fun r => some r.1)
          have dS := elabS2_fing _ _ _ hSR (hE.bind _ _) hs
          have r₁ := FingS.rf dS (hE.bind _ _)
          have k₁ := elabS2_wk _ _ _ hC₁.1 hs
          have w₁ := elabS2_wf joinFlexWF _ _ _ hC₁ hs
          obtain ⟨⟨x₀, e₀⟩, hM, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact .fct dS (elabMD_fing _ M _ _ hMR (((hE.bind _ _).bind _ _).push
              (e := { name := some X, sig := s }) r₁.2)
              ((hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) k₁ w₁.2) hM)
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, _, hE, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts rs hm
            split at h
            · rename_i hchk
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hw⟩, -⟩, -⟩ := hchk
              obtain ⟨c, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              have fk := Env2.resolve_wk (k := 0) hC.1 hr₁
              have fw := Env2.resolve_wf hC.2 hr₁
              have ff := Env2.resolve_rf hE hr₁
              have k₂ := (Env2.resolve_wk (k := 0) hC.1 hr₂).2
              have w₂ := Env2.resolve_wf hC.2 hr₂
              have f₂ := Env2.resolve_rf hE hr₂
              obtain ⟨e₁, e₂⟩ := RF_subst_rows (ks := ks) (m := 0) (ts := ts) (rs := rs)
                (rs' := noRows)
              rw [e₂ x₀ ff.2.2]
              have hw' := allTy_wk ff.1 (fun i hi hk => witWKB_ty hw hi hk)
              have hok := inst_ok_ty (Γ := C.kinds) (ks' := []) ff.1 hw'
              exact .app ts hr₁ hr₂ hw' (e₁ s ff.2.1 ▸ hA.app hm k₂ w₂ f₂
                (e₁ s ff.2.1 ▸ Sig2.WK_subst hok s fk.2.1)
                (e₁ s ff.2.1 ▸ Sig2.WF_subst hok s fk.2.1 fw.2.1)
                (e₁ s ff.2.1 ▸ Sig2.RF_subst _ s ff.2.1))
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, ⟨hMR, hSR⟩, hE, hC, h => by
        simp only [elabMD] at h
        split at h
        · rename_i x₀ e₀ y hM hS
          split at h
          · rename_i hwk
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have dM := elabMD_fing C M _ _ hMR hE hC hM
            have dS := elabS2_fing C S _ hSR hE hS
            exact .seal dM dS (hA.sealing hc (DeclM.ok (elabMD_decl A _ _ _ _ hM) hC).1
              (DeclM.ok (elabMD_decl A _ _ _ _ hM) hC).2 (FingM.rf dM hE)
              (elabS2_wk _ _ _ hC.1 hS) (elabS2_wf joinFlexWF _ _ _ hC hS) (FingS.rf dS hE))
          · cases h
        · cases h
    | _, .ext _ _, _, _, hM, _, _, _ | _, .remove _ _, _, _, hM, _, _, _
    | _, .over _ _, _, _, hM, _, _, _ | _, .with_ _ _, _, _, hM, _, _, _ => hM.elim
  theorem elabBD_fing : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm), BindE2.RF B → EnvRF C →
      CxOk C → elabBD A C B = some (x, e) → FingB C B x
    | C, .val l E, x, e, _, _, _, h => by
        simp only [elabBD] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .val hE
    | C, .typ l T, x, e, _, _, _, h => by
        simp only [elabBD] at h
        obtain ⟨τ, hT, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .typ hT
    | C, .module l M, x, e, hB, hE, hC, h => by
        simp only [elabBD] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .module (elabMD_fing C M _ _ hB hE hC hM) (by simpa using ha)
        · cases h
    | C, .sig l S, x, e, hB, hE, _, h => by
        simp only [elabBD] at h
        obtain ⟨y, hS, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .sig (elabS2_fing C S _ hB hE hS)
    | C, .include M, x, e, hB, hE, hC, h => by
        simp only [elabBD] at h
        exact .include (elabMD_fing C M _ _ hB hE hC h)
    | _, .row _ _, _, _, hB, _, _, _ => hB.elim
  theorem elabBsD_fing : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e₀ : Tm) (Bs : Binds2)
      (x : ASig2) (e : Tm), Binds2.RF Bs → EnvRF C → CxOk C →
      (Sig2.str cur).WK (ks ++ C.kinds) → (Sig2.str cur).WF (ks ++ C.kinds) →
      (Sig2.str cur).RF → elabBsD A C ks cur e₀ Bs = some (x, e) → FingBs C ks cur Bs x
    | C, ks, cur, e₀, .nil, x, e, _, _, _, _, _, _, h => by
        simp only [elabBsD, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .nil
    | C, ks, cur, e₀, .cons B Bs, x, e, ⟨hBR, hBsR⟩, hE, hC, hk, hw, hf, h => by
        simp only [elabBsD] at h
        split at h
        · rename_i kb rB eB hB
          have hC' := (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur })
            hk hw
          have hE' := hE.seqCx (ks := ks) hf
          have dB := elabBD_fing _ B _ _ hBR hE' hC' hB
          have rb := FingB.rf dB hE'
          have bk := (DeclB.ok (elabBD_decl A _ B _ _ hB) hC').1
          simp only [Cx.push, Cx.bind] at bk
          split at h
          · rename_i R hR
            have hcS : (cur.rename (· + kb.length)).RF := Row2.RF_rename _ _ hf
            obtain ⟨hn, rfl⟩ := (seqRow_true_rf hcS rb.2).mp hR
            have bw := (DeclB.ok (elabBD_decl A _ B _ _ hB) hC').2 kb rB rfl hn
            simp only [Cx.push, Cx.bind] at bw
            have hren := Ctx2.RenOk.shift (ks ++ C.kinds) kb
            have hRk := seqRow_wk (Γc := kb ++ ks ++ C.kinds)
              (by simpa [List.append_assoc] using Row2.WK_rename hren cur hk)
              (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using bk) hR
            have hRw := seqRow_wf (Γc := kb ++ ks ++ C.kinds)
              (by simpa [Sig2.rename, List.append_assoc] using Sig2.WF_rename hren (.str cur) hw)
              (by simpa [ASig2.WF, List.append_assoc] using bw.2) hR
            split at h
            · exact .cons dB hn (elabBsD_fing C _ _ _ Bs x e hBsR hE hC hRk
                (by simpa [List.append_assoc] using hRw)
                (Row2.RF_ofFlat _ (fun p hp => by
                  rcases List.mem_append.mp hp with hp | hp
                  · exact Row2.RF_of_mem hcS (List.mem_filter.mp hp).1
                  · exact Row2.RF_of_mem rb.2 hp)) h)
            · cases h
          · cases h
        · cases h
end

end

/-- **The elaborator on row-free programs is exactly F-ing's fragment** (`FingRules.lean`), signature
included, for any algorithm that is F-ing's on row-free signatures and complete there. -/
theorem elabMD_iff_fing {A : SubAlg} (hA : A.Fing) (h₁ : SealCompleteFor A rfRel)
    (h₂ : AppCompleteFor A rfRel) {C : Cx} {M : ModE2} (hM : ModE2.RF M) {x : ASig2} (hC : MInv C) :
    (∃ e, elabMD A C M = some (x, e)) ↔ FingM C M x :=
  ⟨fun ⟨e, h⟩ => elabMD_fing hA C M x e hM hC.2.1 hC.1 h,
    fun d => elabMD_complete h₁ h₂ ((fingM_iff hM hC).mp d) hC.1⟩

end RowModules
