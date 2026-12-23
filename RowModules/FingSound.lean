import RowModules.FingConservM

/-!
# The elaborator on row-free programs is F-ing (M1.4, converse)

Whatever the elaborator accepts in the row-free fragment, F-ing's rules give, with the same
signature (`fing_of_elab`). The checker's acceptance gives F-ing's subtyping directly
(`subA_fing`): every witness it uses is well-kinded (looked up in a well-kinded source, `int`, or
proposed by the guarded solver), which F-ing asks and the spec's `Sub2` does not.
-/

namespace RowModules

/-- Instantiating a row-free signature with its own variables is the identity. -/
theorem inst_self_RF {ks : List Kind2} (s : Sig2) (h : s.RF) :
    s.subst (Subst2.inst ks.length ks.length (fun i => .var i) noRows) = s := by
  refine (Sig2.subst_ext_fv (τ := Subst2.id) s (fun i _ => ?_)
    (fun i hi => by simp [Sig2.rowFv_RF s h] at hi)).trans (Sig2.subst_id s)
  simp only [Subst2.inst, Subst2.id]
  split
  · rfl
  · congr 1; omega

theorem inst_self_RF' {ks : List Kind2} (x : ASig2) (h : x.RF) :
    x.subst (Subst2.inst ks.length ks.length (fun i => .var i) noRows) = x := by
  refine (ASig2.subst_ext_fv (τ := Subst2.id) x (fun i _ => ?_)
    (fun i hi => by simp [ASig2.rowFv_RF x h] at hi)).trans (ASig2.subst_id x)
  simp only [Subst2.inst, Subst2.id]
  split
  · rfl
  · congr 1; omega

theorem var_wk_allTy {Γ : Ctx2} {ks : List Kind2} (h : Kind2.allTy ks = true) :
    ∀ i (hi : i < ks.length), (Ty.var i).WK (ks ++ Γ) := fun i hi => by
  show (ks ++ Γ)[i]? = some .ty
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Kind2.allTy_spec h i hi]

theorem FFields.of_all {Γ : Ctx2} {r : Row2} : ∀ {fs : List (Label × Sig2)},
    (∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ FSub Γ s₁ p.2) → FFields Γ r fs
  | [], _ => .nil
  | (l, c) :: fs, h => by
      obtain ⟨s₁, hl, hs⟩ := h (l, c) List.mem_cons_self
      exact .cons hl hs (FFields.of_all (fun p hp => h p (List.mem_cons_of_mem _ hp)))

mutual
  /-- F-ing's subtyping is reflexive on well-formed row-free signatures. -/
  theorem FSub.refl : ∀ {Γ : Ctx2} (s : Sig2), s.WF Γ → s.RF → FSub Γ s s
    | _, .val _, _, _ => .val
    | _, .typ _, _, _ => .typ
    | _, .sig x, hw, hf => .sig (FASub.refl x hw hf) (FASub.refl x hw hf)
    | _, .str r, hw, hf => .str (FFields.of_all (fun p hp =>
        ⟨p.2, Row2.lookup_of_mem hw.1.1 hp, Row2.refl_fields r hw.2.2 hf p hp⟩))
    | _, .rcomp _, _, hf => hf.elim
    | _, .fct ks s x, hw, ⟨ka, sf, xf⟩ =>
        .fct _ (var_wk_allTy ka) (by rw [inst_self_RF s sf]; exact FSub.refl s hw.2.1 sf)
          (by rw [inst_self_RF' x xf]; exact FASub.refl x hw.2.2 xf)
  theorem FASub.refl : ∀ {Γ : Ctx2} (x : ASig2), x.WF Γ → x.RF → FASub Γ x x
    | _, .ex ks s, hw, ⟨ka, sf⟩ =>
        .ex _ (var_wk_allTy ka) (by rw [inst_self_RF s sf]; exact FSub.refl s hw.2 sf)
  theorem Row2.refl_fields : ∀ {Γ : Ctx2} (r : Row2), r.WF Γ → r.RF →
      ∀ p ∈ r.fields, FSub Γ p.2 p.2
    | _, .nil, _, _, _, hp => by simp [Row2.fields] at hp
    | _, .cons l c rest, ⟨w₁, w₂⟩, ⟨f₁, f₂⟩, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact FSub.refl c w₁ f₁
        · exact Row2.refl_fields rest w₂ f₂ p hp
    | _, .tail _, _, hf, _, _ => hf.elim
end

/-! ## The checker gives F-ing's subtyping on row-free signatures -/

theorem allTy_wk {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} (ka : Kind2.allTy ks = true)
    (h : ∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Δ) :
    ∀ i (hi : i < ks.length), (ts i).WK Δ := fun i hi => h i hi (Kind2.allTy_spec ka i hi)

mutual
  theorem subA_fing : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2), s.WK Γ → s.WF Γ → s.RF →
      t.WK Γ → t.WF Γ → t.RF → subA genSolver f Γ s t = true → FSub Γ s t
    | 0, _, _, _, _, _, _, _, _, _, h => by simp [subA] at h
    | f + 1, Γ, s, t, sk, sw, sf, tk, tw, tf, h => by
        unfold subA at h
        by_cases e : s = t
        · subst e; exact FSub.refl s sw sf
        · simp only [e, ite_false] at h
          split at h
          · rename_i r r'
            exact recA_fing f Γ r r' sk sw sf tk tw tf h
          · exact sf.elim
          · rename_i x y
            simp only [Bool.and_eq_true] at h
            exact .sig (asubA_fing f Γ x y sk sw sf tk tw tf h.1)
              (asubA_fing f Γ y x tk tw tf sk sw sf h.2)
          · rename_i ks s₀ x ks' s' x'
            have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
                (∀ i (hi : i < ks.length), ks[i] = .ty → (ts' i).WK (ks' ++ Γ)) →
                (witFitsB (ks' ++ Γ) ks rs' &&
                  subA genSolver f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
                  asubA genSolver f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x')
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
                (subA_fing f _ _ _ tk.1 tw.2.1 tf.2.1 (Sig2.WK_subst hok s₀ sk.1)
                  (Sig2.WF_subst hok s₀ sk.1 sw.2.1) (Sig2.RF_subst _ s₀ sf.2.1) hd)
                (asubA_fing f _ _ _ (ASig2.WK_subst hok x sk.2) (ASig2.WF_subst hok x sk.2 sw.2.2)
                  (ASig2.RF_subst _ x sf.2.2) tk.2 tw.2.2 tf.2.2 hx)
            split at h
            · rename_i ts rs hw
              simp only [Bool.or_eq_true] at h
              rcases h with h | h
              · exact key _ _ (wits_ok hw tk.1 tw.2.1).1 h
              · split at h
                · rename_i ts' rs' hs
                  exact key _ _ (genSolver_ok _ _ _ _ _ _ hs).1 h
                · simp at h
            · split at h
              · rename_i ts' rs' hs
                exact key _ _ (genSolver_ok _ _ _ _ _ _ hs).1 h
              · simp at h
          · simp at h
  theorem recA_fing : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2), (Sig2.str r).WK Γ →
      (Sig2.str r).WF Γ → (Sig2.str r).RF → (Sig2.str r').WK Γ → (Sig2.str r').WF Γ →
      (Sig2.str r').RF → recA genSolver f Γ r r' = true → FSub Γ (.str r) (.str r') := by
    intro f Γ r r' sk sw sf tk tw tf h
    unfold recA at h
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
      exact ⟨s₁, hl, subA_fing f Γ _ _ o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 this⟩
    · simp at this
  theorem asubA_fing : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2), x.WK Γ → x.WF Γ → x.RF →
      y.WK Γ → y.WF Γ → y.RF → asubA genSolver f Γ x y = true → FASub Γ x y
    | 0, _, _, _, _, _, _, _, _, _, h => by
        rename_i x y _ _ _ _ _ _
        cases x; cases y; simp [asubA] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', xk, xw, xf, yk, yw, yf, h => by
        unfold asubA at h
        have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
            (∀ i (hi : i < ks'.length), ks'[i] = .ty → (ts' i).WK (ks ++ Γ)) →
            (witFitsB (ks ++ Γ) ks' rs' &&
              subA genSolver f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs')))
              = true → FASub Γ (.ex ks s) (.ex ks' s') := by
          intro ts' rs' hwk hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨e₁, -⟩ := RF_subst_rows (ks := ks') (m := ks.length) (ts := ts') (rs := rs')
            (rs' := noRows)
          have hd := hc.2
          rw [e₁ s' yf.2] at hd
          have hw' := allTy_wk yf.1 hwk
          have hok := inst_ok_ty (Γ := Γ) (ks' := ks) yf.1 hw'
          exact .ex ts' hw' (subA_fing f _ _ _ xk xw.2 xf.2 (Sig2.WK_subst hok s' yk)
            (Sig2.WF_subst hok s' yk yw.2) (Sig2.RF_subst _ s' yf.2) hd)
        split at h
        · rename_i ts rs hw
          simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · exact key _ _ (wits_ok hw xk xw.2).1 h
          · split at h
            · rename_i ts' rs' hs
              exact key _ _ (genSolver_ok _ _ _ _ _ _ hs).1 h
            · simp at h
        · split at h
          · rename_i ts' rs' hs
            exact key _ _ (genSolver_ok _ _ _ _ _ _ hs).1 h
          · simp at h
end

/-- A coercion between row-free signatures exists only along F-ing's subtyping. -/
theorem coeA2_fing {f : Nat} {Γ : Ctx2} {x y : ASig2} {c : Tm} (xk : x.WK Γ) (xw : x.WF Γ)
    (xf : x.RF) (yk : y.WK Γ) (yw : y.WF Γ) (yf : y.RF) (h : coeA2 genSolver f Γ x y = some c) :
    FASub Γ x y := by
  obtain ⟨ks, s⟩ := x; obtain ⟨ks', s'⟩ := y
  cases f with
  | zero => simp [coeA2] at h
  | succ f =>
    simp only [coeA2] at h
    split at h
    · cases h
    · rename_i ts rs hp
      have hok := pickEx_ok hp
      simp only [exOk, Bool.and_eq_true] at hok
      obtain ⟨⟨-, hwk⟩, hd⟩ := hok
      obtain ⟨e₁, -⟩ := RF_subst_rows (ks := ks') (m := ks.length) (ts := ts) (rs := rs)
        (rs' := noRows)
      rw [e₁ s' yf.2] at hd
      have hw' := allTy_wk yf.1 (fun i hi hk => witWKB_ty hwk hi hk)
      have hO := inst_ok_ty (Γ := Γ) (ks' := ks) yf.1 hw'
      exact .ex ts hw' (subA_fing f _ _ _ xk xw.2 xf.2 (Sig2.WK_subst hO s' yk)
        (Sig2.WF_subst hO s' yk yw.2) (Sig2.RF_subst _ s' yf.2) hd)

/-! ## The elaborator's results are F-ing's -/

mutual
  theorem elabM2_fing : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm), ModE2.RF M → EnvRF C →
      CxOk C → elabM2 C M = some (x, e) → FingM C M x
    | C, .path p, x, e, _, _, _, h => by
        simp only [elabM2] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .path hr
    | C, .struct Bs, x, e, hM, hE, hC, h => by
        simp only [elabM2] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        have d := elabBs2_fing C [] .nil _ Bs _ e₀ hM hE hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h)) trivial hb
        have hrf := FingBs.rf d hE rfl trivial
        have hc := finishM_close h
        rw [close_true_allTy s hrf.1] at hc
        cases hc
        exact .struct d
    | C, .fct rows X S M, x, e, ⟨hrows, hSR, hMR⟩, hE, hC, h => by
        subst hrows
        simp only [elabM2] at h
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
            exact .fct dS (elabM2_fing _ M _ _ hMR (((hE.bind _ _).bind _ _).push
              (e := { name := some X, sig := s }) r₁.2)
              ((hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) k₁ w₁.2) hM)
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, _, hE, hC, h => by
        simp only [elabM2] at h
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
              have hsub := matchApp_check hm
              obtain ⟨e₁, e₂⟩ := RF_subst_rows (ks := ks) (m := 0) (ts := ts) (rs := rs)
                (rs' := noRows)
              rw [e₁ s ff.2.1] at hsub
              rw [e₂ x₀ ff.2.2]
              have hw' := allTy_wk ff.1 (fun i hi hk => witWKB_ty hw hi hk)
              have hok := inst_ok_ty (Γ := C.kinds) (ks' := []) ff.1 hw'
              exact .app ts hr₁ hr₂ hw' (subA_fing _ _ _ _ k₂ w₂ f₂ (Sig2.WK_subst hok s fk.2.1)
                (Sig2.WF_subst hok s fk.2.1 fw.2.1) (Sig2.RF_subst _ s ff.2.1) hsub)
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, ⟨hMR, hSR⟩, hE, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i x₀ e₀ y hM hS
          split at h
          · rename_i hwk
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            have dM := elabM2_fing C M _ _ hMR hE hC hM
            have dS := elabS2_fing C S _ hSR hE hS
            exact .seal dM dS (coeA2_fing (elabM2_ws _ _ _ _ hC.1 hM).1
              (elabM2_wf joinFlexWF _ _ _ _ hC hM) (FingM.rf dM hE)
              (elabS2_wk _ _ _ hC.1 hS) (elabS2_wf joinFlexWF _ _ _ hC hS) (FingS.rf dS hE) hc)
          · cases h
        · cases h
    | _, .ext _ _, _, _, hM, _, _, _ | _, .remove _ _, _, _, hM, _, _, _
    | _, .over _ _, _, _, hM, _, _, _ | _, .with_ _ _, _, _, hM, _, _, _ => hM.elim
  theorem elabB2_fing : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm), BindE2.RF B → EnvRF C →
      CxOk C → elabB2 C B = some (x, e) → FingB C B x
    | C, .val l E, x, e, _, _, _, h => by
        simp only [elabB2] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .val hE
    | C, .typ l T, x, e, _, _, _, h => by
        simp only [elabB2] at h
        obtain ⟨τ, hT, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .typ hT
    | C, .module l M, x, e, hB, hE, hC, h => by
        simp only [elabB2] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .module (elabM2_fing C M _ _ hB hE hC hM) (by simpa using ha)
        · cases h
    | C, .sig l S, x, e, hB, hE, _, h => by
        simp only [elabB2] at h
        obtain ⟨y, hS, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .sig (elabS2_fing C S _ hB hE hS)
    | C, .include M, x, e, hB, hE, hC, h => by
        simp only [elabB2] at h
        exact .include (elabM2_fing C M _ _ hB hE hC h)
    | _, .row _ _, _, _, hB, _, _, _ => hB.elim
  theorem elabBs2_fing : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e₀ : Tm) (Bs : Binds2)
      (x : ASig2) (e : Tm), Binds2.RF Bs → EnvRF C → CxOk C →
      (Sig2.str cur).WK (ks ++ C.kinds) → (Sig2.str cur).WF (ks ++ C.kinds) →
      (Sig2.str cur).RF → elabBs2 C ks cur e₀ Bs = some (x, e) → FingBs C ks cur Bs x
    | C, ks, cur, e₀, .nil, x, e, _, _, _, _, _, _, h => by
        simp only [elabBs2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .nil
    | C, ks, cur, e₀, .cons B Bs, x, e, ⟨hBR, hBsR⟩, hE, hC, hk, hw, hf, h => by
        simp only [elabBs2] at h
        split at h
        · rename_i kb rB eB hB
          have hC' := (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur })
            hk hw
          have hE' := hE.seqCx (ks := ks) hf
          have dB := elabB2_fing _ B _ _ hBR hE' hC' hB
          have rb := FingB.rf dB hE'
          have bk := (elabB2_ws _ B _ _ hC'.1 hB).1
          simp only [Cx.push, Cx.bind] at bk
          split at h
          · rename_i R hR
            have hcS : (cur.rename (· + kb.length)).RF := Row2.RF_rename _ _ hf
            obtain ⟨hn, rfl⟩ := (seqRow_true_rf hcS rb.2).mp hR
            have bw := elabB2_wf joinFlexWF _ B _ _ hC' hB kb rB rfl hn
            simp only [Cx.push, Cx.bind] at bw
            have hren := Ctx2.RenOk.shift (ks ++ C.kinds) kb
            have hRk := seqRow_wk (Γc := kb ++ ks ++ C.kinds)
              (by simpa [List.append_assoc] using Row2.WK_rename hren cur hk)
              (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using bk) hR
            have hRw := seqRow_wf (Γc := kb ++ ks ++ C.kinds)
              (by simpa [Sig2.rename, List.append_assoc] using Sig2.WF_rename hren (.str cur) hw)
              (by simpa [ASig2.WF, List.append_assoc] using bw.2) hR
            split at h
            · exact .cons dB hn (elabBs2_fing C _ _ _ Bs x e hBsR hE hC hRk
                (by simpa [List.append_assoc] using hRw)
                (Row2.RF_ofFlat _ (fun p hp => by
                  rcases List.mem_append.mp hp with hp | hp
                  · exact Row2.RF_of_mem hcS (List.mem_filter.mp hp).1
                  · exact Row2.RF_of_mem rb.2 hp)) h)
            · cases h
          · cases h
        · cases h
end

/-- **Conservativity over F-ing for the elaborator (M1.4)**: a closed row-free program
elaborates with signature `Ξ` (for all enough fuel) iff F-ing's rules give it `Ξ`. (F-ing's rules
read only the kinds, names and environment of a context; its fuel field is irrelevant.) -/
theorem elab_iff_fing {M : ModE2} (hM : ModE2.RF M) {x : ASig2} :
    (∃ f₀, ∀ f ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f⟩ M = some (x, e)) ↔
      ∃ f, FingM ⟨[], [], [], f⟩ M x := by
  have hC (f : Nat) : CxOk ⟨[], [], [], f⟩ := by constructor <;> intro _ h <;> cases h
  have hE (f : Nat) : EnvRF ⟨[], [], [], f⟩ := fun _ h => by cases h
  constructor
  · rintro ⟨f₀, hf⟩
    obtain ⟨e, he⟩ := hf f₀ (Nat.le_refl _)
    exact ⟨f₀, elabM2_fing _ M x e hM (hE f₀) (hC f₀) he⟩
  · rintro ⟨f, d⟩
    exact elab_of_fing hM d

end RowModules
