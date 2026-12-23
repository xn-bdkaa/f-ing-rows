import RowModules.Match2GenFctComplete
import RowModules.SubXWT
import RowModules.Join2bWFJ4

/-!
# The checker is complete for exact subtyping, rooted or not (gap 3, step G4)

By induction on the height of a `SubXW` derivation. At a functor or `∃` level whose type
binders are all rooted, the lookup witnesses agree with the derivation's (as in
`CheckerRooted.lean`). Otherwise `genSolver` runs the generator (`matchFctG2`, `matchG2`): it
succeeds (`matchFctG2_complete`, `matchG2_complete`, on the `SubXH` derivation that
kind-cleaning gives, `SubXW.toH`), its witnesses pass the guard once cleaned, and the
derivation it yields (`matchFctG2_soundX`), cleaned and re-heighted against the given one
(`SubXW.reheight`), is low enough for the induction.
-/

namespace RowModules

/-! ## Lookup through `SubXW` -/

theorem FSubXW.find {Δ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs : List (Label × Sig2)}, FSubXW Δ n r fs → ∀ {l c}, (l, c) ∈ fs →
      ∃ s₁, r.lookup l = some s₁ ∧ SubXW Δ n s₁ c
  | _, .nil, _, _, h => by simp at h
  | _, .cons hl hs g, _, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨_, hl, hs⟩
      · exact FSubXW.find g h

theorem SubXW.path {Δ : Ctx2} : ∀ (p : List Label) {n : Nat} {s t u : Sig2}, SubXW Δ n s t →
    t.lookupPath p = some u → ∃ n' u', s.lookupPath p = some u' ∧ SubXW Δ n' u' u
  | [], n, s, t, u, h, hl => by
      simp only [Sig2.lookupPath, Option.some.injEq] at hl; subst hl
      exact ⟨n, s, rfl, h⟩
  | l :: p, n, s, .str r', u, h, hl => by
      simp only [Sig2.lookupPath] at hl
      split at hl
      · rename_i c hc
        cases h with
        | str ht g =>
            rename_i r _
            obtain ⟨s₁, hs₁, hsub⟩ := FSubXW.find g (List.mem_of_lookup hc)
            obtain ⟨n', u', hu', hsu⟩ := SubXW.path p hsub hl
            exact ⟨n', u', by simp [Sig2.lookupPath, hs₁, hu'], hsu⟩
      · cases hl
  | _ :: _, _, _, .val _, _, _, hl | _ :: _, _, _, .typ _, _, _, hl
  | _ :: _, _, _, .sig _, _, _, hl | _ :: _, _, _, .rcomp _, _, _, hl
  | _ :: _, _, _, .fct _ _ _, _, _, hl => by simp [Sig2.lookupPath] at hl

theorem tyWit_exactW {Γt Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {n m : Nat} (hw : tgt.WF Γt) (hr : TyRooted ks tgt)
    (hsub : SubXW Δ n src (tgt.subst (Subst2.inst ks.length m ts rs))) {i : Nat}
    (hi : i < ks.length) (hk : ks[i] = .ty) : tyWit src tgt i = some (ts i) := by
  obtain ⟨p₀, hp₀⟩ := hr i hi hk
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Sig2.typeRoot_isSome hp₀)
  have hl := Sig2.typeRoot_lookup hw hp
  have hl' := Sig2.lookupPath_subst (Subst2.inst ks.length m ts rs) p hl
  simp only [Sig2.subst, Ty.subst, Subst2.inst, hi, ite_true] at hl'
  obtain ⟨n', u', hu', hsu⟩ := SubXW.path p hsub hl'
  have e : u' = .typ (ts i) := by cases hsu; rfl
  subst e
  simp only [tyWit, hp, hu']

theorem wits_agreeW {Γt Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {n m : Nat} (hw : tgt.WF Γt) (hr : TyRooted ks tgt)
    (hex : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit src tgt i = some (rs i))
    (hsub : SubXW Δ n src (tgt.subst (Subst2.inst ks.length m ts rs))) :
    ∃ ts₀ rs₀, wits ks src tgt = some (ts₀, rs₀) ∧
      (∀ i (hi : i < ks.length), ks[i] = .ty → ts₀ i = ts i) ∧
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₀ i = rs i) := by
  obtain ⟨⟨ts₀, rs₀⟩, h⟩ := Option.isSome_iff_exists.mp (wits_isSome (src := src) (tgt := tgt)
    (fun i hi hk => by rw [tyWit_exactW hw hr hsub hi hk]; rfl)
    (fun i hi L hk => by rw [hex i hi L hk]; rfl))
  refine ⟨ts₀, rs₀, h, fun i hi hk => ?_, fun i hi L hk => ?_⟩
  · have := wits_tys h i hi hk
    rw [tyWit_exactW hw hr hsub hi hk] at this
    exact (Option.some.inj this).symm
  · have := wits_rows h i hi L hk
    rw [hex i hi L hk] at this
    exact (Option.some.inj this).symm

/-! ## Rootedness, decidably -/

theorem tyRooted_of_all {Γ : Ctx2} {ks : List Kind2} {s : Sig2} (hw : s.WF Γ)
    (h : allTyRooted ks s = true) : TyRooted ks s := by
  intro i hi hk
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, hk, bne_self_eq_false, Bool.false_or] at this
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp this
  exact ⟨p, Sig2.typeRoot_lookup hw hp⟩

theorem Sig2.typeRoot_rename_lift (m k : Nat) {i : Nat} (hi : i < k) (s : Sig2) :
    (s.rename (Ren.lift (· + m) k)).typeRoot i = s.typeRoot i := by
  have hP : ∀ t : Sig2, Sig2.isTypVar i (t.subst (Subst2.ofRen (Ren.lift (· + m) k))) =
      Sig2.isTypVar i t := by
    intro t
    cases t with
    | typ a =>
      cases a with
      | var j =>
        simp only [Sig2.subst, Ty.subst, Subst2.ofRen, Sig2.isTypVar, Ren.lift]
        split
        · rfl
        · rename_i h
          have e₁ : (j - k + m + k == i) = false := by simp; omega
          have e₂ : (j == i) = false := by simp; omega
          rw [e₁, e₂]
      | _ => simp [Sig2.subst, Ty.subst, Sig2.isTypVar]
    | _ => simp [Sig2.subst, Sig2.isTypVar]
  simp only [Sig2.typeRoot, Sig2.rename_eq_subst,
    Sig2.pathsWhere_subst (ofRen_lift_rowVar _ _) hP]

theorem allTyRooted_rename_lift (m : Nat) (ks : List Kind2) (s : Sig2) :
    allTyRooted ks (s.rename (Ren.lift (· + m) ks.length)) = allTyRooted ks s := by
  simp only [allTyRooted]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [Sig2.typeRoot_rename_lift m ks.length (List.mem_range.mp hi)]

/-! ## Small facts -/

theorem Tail2.kc_of_WK {Γ : Ctx2} : ∀ {t : Tail2}, t.WK Γ → t.kc Γ = t
  | .var _, _ => rfl
  | .nest r, h => by
      have e : r.kc Γ = r := Row2.kc_of_WK (show r.WK Γ from h)
      simp [Tail2.kc, e]

theorem rowWit_shared_eq (m : Nat) {ks : List Kind2} (src tgt : Sig2) {i : Nat}
    (hi : i < ks.length) :
    rowWit src (tgt.rename (Ren.lift (· + m) ks.length)) i = rowWit src tgt i := by
  have e := rowWit_subst_rowVar (σ := Subst2.id) (fun j => ⟨j, rfl⟩) (ofRen_lift_rowVar _ _)
    (ofRen_lift_hits m ks.length hi) src tgt
  rw [Sig2.subst_id, ← Sig2.rename_eq_subst] at e
  rw [e]
  cases rowWit src tgt i <;> simp [Tail2.subst_id]

theorem Tail2.wfB_complete' {Γ : Ctx2} : ∀ t : Tail2, t.WF Γ → t.wfB Γ = true
  | .var _, _ => rfl
  | .nest r, h => Row2.wfB_complete r h

theorem fields_okW {Γ : Ctx2} {r : Row2} (hk : (Sig2.str r).WK Γ) (hw : (Sig2.str r).WF Γ) :
    ∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ :=
  fun p hp => ⟨((Row2.WK_iff r Γ).mp hk).1 p hp, Row2.WF_of_fields hw.2.2 p hp⟩

theorem inst_rows_eq {k m : Nat} {ts : Nat → Ty} {rs rs' : Nat → Tail2}
    (h : ∀ i < k, rs' i = rs i) (s : Sig2) :
    s.subst (Subst2.inst k m ts rs') = s.subst (Subst2.inst k m ts rs) :=
  Sig2.subst_ext (σ := Subst2.inst k m ts rs') (τ := Subst2.inst k m ts rs) ⟨fun _ => rfl, fun i => by
    by_cases hi : i < k
    · simp only [Subst2.inst, hi, ite_true]; exact h i hi
    · simp only [Subst2.inst, hi, ite_false]⟩ s

theorem inst_rows_eqA {k m : Nat} {ts : Nat → Ty} {rs rs' : Nat → Tail2}
    (h : ∀ i < k, rs' i = rs i) (x : ASig2) :
    x.subst (Subst2.inst k m ts rs') = x.subst (Subst2.inst k m ts rs) :=
  ASig2.subst_ext (σ := Subst2.inst k m ts rs') (τ := Subst2.inst k m ts rs) ⟨fun _ => rfl, fun i => by
    by_cases hi : i < k
    · simp only [Subst2.inst, hi, ite_true]; exact h i hi
    · simp only [Subst2.inst, hi, ite_false]⟩ x

theorem witOkB_of {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (ht : ∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Γ)
    (hr : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Γ ∧ (rs i).WF Γ) :
    witOkB Γ ks ts rs = true := by
  simp only [witOkB, Bool.and_eq_true]
  refine ⟨witWKB_of ht (fun i hi L hk => (hr i hi L hk).1), List.all_eq_true.mpr fun i hi => ?_⟩
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => rfl
  | row L => exact Tail2.wfB_complete' _ (hr i hi' L hk).2

/-- The exact witnesses for a source moved under the target's binders are the source's. -/
theorem ExactWitsW.unshare {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (m : Nat)
    (h : ExactWitsW ks src (tgt.rename (Ren.lift (· + m) ks.length)) ts rs Δ) :
    ExactWitsW ks src tgt ts rs Δ := by
  intro i hi
  have := h i hi
  cases hk : ks[i] with
  | ty => rw [hk] at this; exact this
  | row L => rw [hk] at this; rw [← rowWit_shared_eq m src tgt hi]; exact this

/-- Clean rows: the exact remainders of a well-kinded source. -/
theorem ExactWitsW.rows_clean {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (h : ExactWitsW ks src tgt ts rs Δ) (hk : src.WK Δ) (hw : src.WF Δ) :
    ∀ i < ks.length, (rs i).kc Δ = rs i := by
  intro i hi
  have := h i hi
  cases hk' : ks[i] with
  | ty => rw [hk'] at this; rw [this]; rfl
  | row L => rw [hk'] at this; exact Tail2.kc_of_WK (rowWit_ok this.1 hk hw).1

/-! ## The induction -/

theorem checker_exact : ∀ n,
    (∀ Γ s t, SubXWT maxLv Γ n s t → s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ →
      ∀ f, n ≤ f → subA genSolver f Γ s t = true) ∧
    (∀ Γ x y, ASubXWT maxLv Γ n x y → x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ →
      ∀ f, n ≤ f → asubA genSolver f Γ x y = true) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih
  have fsub : ∀ m < n, ∀ Γ r fs, FSubXWT maxLv Γ m r fs → (∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ) →
      (∀ p ∈ fs, p.2.WK Γ ∧ p.2.WF Γ) → ∀ f, m ≤ f →
      ∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ subA genSolver f Γ s₁ p.2 = true := by
    intro m hm Γ r fs g hr hfs f hf p hp
    obtain ⟨s₁, hl, hsub⟩ := FSubXWT.find g (show (p.1, p.2) ∈ fs from hp)
    have o₁ := hr _ (List.mem_of_lookup hl)
    have o₂ := hfs p hp
    exact ⟨s₁, hl, (ih m hm).1 Γ s₁ p.2 hsub o₁.1 o₁.2 o₂.1 o₂.2 f hf⟩
  refine ⟨fun Γ s t h sk sw tk tw f hf => ?_, fun Γ x y h xk xw yk yw f hf => ?_⟩
  · cases h with
    | val =>
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      simp [subA]
    | typ =>
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      simp [subA]
    | str ht g =>
      rename_i m r r'
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hrec := recA_of ht (fsub m (by omega) Γ r r'.fields g (fields_okW sk sw)
        (fields_okW tk tw) f' (by omega))
      simp only [subA]
      split <;> first | rfl | exact hrec
    | rcomp h₁ h₂ =>
      rename_i m r r'
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      cases h₁ with
      | str ht₁ g₁ =>
        cases h₂ with
        | str ht₂ g₂ =>
          rename_i m'
          have a := recA_of ht₁ (fsub m' (by omega) Γ r r'.fields g₁ (fields_okW sk sw)
            (fields_okW tk tw) f' (by omega))
          have b := recA_of ht₂ (fsub m' (by omega) Γ r' r.fields g₂ (fields_okW tk tw)
            (fields_okW sk sw) f' (by omega))
          simp only [subA]
          split
          · rfl
          · simp [a, b]
    | sig h₁ h₂ =>
      rename_i m x y
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have a := (ih m (by omega)).2 Γ x y h₁ sk sw tk tw f' (by omega)
      have b := (ih m (by omega)).2 Γ y x h₂ tk tw sk sw f' (by omega)
      simp only [subA]
      split
      · rfl
      · simp [a, b]
    | fct ts rs he hv d c =>
      rename_i m ks s x ks' s' x'
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have IH := ih m (by omega)
      have tryOK : ∀ (ts₀ : Nat → Ty) (rs₀ : Nat → Tail2), witWKB (ks' ++ Γ) ks ts₀ rs₀ = true →
          (∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₀ i).WF (ks' ++ Γ)) →
          witFitsB (ks' ++ Γ) ks rs₀ = true →
          SubXWT maxLv (ks' ++ Γ) m s' (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₀)) →
          ASubXWT maxLv (ks' ++ Γ) m (x.subst (Subst2.inst ks.length ks'.length ts₀ rs₀)) x' →
          subA genSolver f' (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₀))
            = true ∧
          asubA genSolver f' (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts₀ rs₀)) x'
            = true := by
        intro ts₀ rs₀ hwk hwf hfit d₀ c₀
        have hok := Subst2.inst_ok' (Γ := Γ) hwk hfit hwf
        exact ⟨IH.1 _ _ _ d₀ tk.1 tw.2.1 (Sig2.WK_subst hok s sk.1) (Sig2.WF_subst hok s sk.1 sw.2.1)
            f' (by omega),
          IH.2 _ _ _ c₀ (ASig2.WK_subst hok x sk.2) (ASig2.WF_subst hok x sk.2 sw.2.2) tk.2 tw.2.2
            f' (by omega)⟩
      have hrw : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit s' s i = some (rs i) :=
        fun i hi L hk => by have := he.w i hi; rw [hk] at this; exact this.1
      have rowsOk : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
          (rs i).WK (ks' ++ Γ) ∧ (rs i).WF (ks' ++ Γ) :=
        fun i hi L hk => rowWit_ok (hrw i hi L hk) tk.1 tw.2.1
      have fitsR : WitFits (ks' ++ Γ) ks rs := fun i hi L hk => by
        have := he.w i hi; rw [hk] at this; exact ⟨this.2.2, he.lv i hi L hk⟩
      by_cases hall : allTyRooted ks s = true
      · -- every type binder is rooted: the lookup witnesses
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ :=
          wits_agreeW sw.2.1 (tyRooted_of_all sw.2.1 hall) hrw d.toW
        obtain ⟨e₁, e₂⟩ := inst_agree (Γ := Γ) (m := ks'.length) hts hrs
        have hwk : witWKB (ks' ++ Γ) ks ts₀ rs₀ = true := witWKB_of
          (fun i hi hk => tyWit_wk (wits_tys hwits i hi hk) tk.1)
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).1)
        have hfit : witFitsB (ks' ++ Γ) ks rs₀ = true := witFitsB_complete fun i hi L hk => by
          rw [hrs i hi L hk]; exact fitsR i hi L hk
        obtain ⟨a, b⟩ := tryOK ts₀ rs₀ hwk
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).2) hfit
          (by rw [e₁ s sk.1]; exact d) (by rw [e₂ x sk.2]; exact c)
        simp only [subA]
        split
        · rfl
        · simp [hwits, hfit, a, b]
      · -- some type binder is not rooted: the generator
        have hall' : allTyRooted ks s = false := by simpa using hall
        have hd := (SubXWT.fct ts rs he hv d c).toH sk tk
        obtain ⟨⟨ts', rs'⟩, hm⟩ := Option.isSome_iff_exists.mp (matchFctG2_complete hd (by omega))
        obtain ⟨he', ⟨n₁, d'⟩, ⟨n₂, c'⟩⟩ := matchFctG2_soundX hm
        rw [Sig2.rename_lift_inst] at d'
        rw [ASig2.rename_lift_inst] at c'
        have he'' : ExactWitsW ks s' s ts' rs' (ks' ++ Γ) := he'.unshare ks'.length
        have rsC := he''.rows_clean tk.1 tw.2.1
        have hK := kcSub_inst (Δ := Γ) (ks' := ks') (rs := rs') he''.int
        have dC := SubXW.kcW d'
        have cC := ASubXW.kcW c'
        rw [Sig2.kc_subst hK, Sig2.kc_of_WK tk.1, Sig2.kc_of_WK sk.1, inst_rows_eq rsC] at dC
        rw [ASig2.kc_subst hK, ASig2.kc_of_WK tk.2, ASig2.kc_of_WK sk.2, inst_rows_eqA rsC] at cC
        have ag := ExactWitsW.er_agree he.w he'' rfl rfl
        have dR := SubXWT.reheight d dC rfl (inst_er_eq ag rfl)
        have cR := ASubXWT.reheight c cC (inst_er_eqA ag rfl) rfl
        have rowsOk' : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
            (rs' i).WK (ks' ++ Γ) ∧ (rs' i).WF (ks' ++ Γ) := fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact rowWit_ok this.1 tk.1 tw.2.1
        have hfit : witFitsB (ks' ++ Γ) ks rs' = true := witFitsB_complete fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact ⟨this.2.2, he.lv.er ag i hi L hk⟩
        obtain ⟨a, b⟩ := tryOK (fun i => (ts' i).kc (ks' ++ Γ)) rs'
          (witWKB_of (fun i _ _ => Ty.kc_WK _ _) (fun i hi L hk => (rowsOk' i hi L hk).1))
          (fun i hi L hk => (rowsOk' i hi L hk).2) hfit dR cR
        have hok : witOkB (ks' ++ Γ) ks (fun i => (ts' i).kc (ks' ++ Γ)) rs' = true :=
          witOkB_of (fun i _ _ => Ty.kc_WK _ _) rowsOk'
        have hsv : genSolver f' (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') =
            some (fun i => (ts' i).kc (ks' ++ Γ), rs') := by
          simp only [genSolver, Solver.guard, rawGenSolver, fctProbs, allTyRooted_rename_lift,
            hall', Bool.false_eq_true, ite_false, hm, hok, ite_true]
        simp only [subA]
        split
        · rfl
        · cases hw : wits ks s' s with
          | none => simp [hw, hsv, hfit, a, b]
          | some p => simp [hw, hsv, hfit, a, b]
  · cases h with
    | ex ts rs he hv d =>
      rename_i m ks s ks' s'
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have IH := ih m (by omega)
      have tryOK : ∀ (ts₀ : Nat → Ty) (rs₀ : Nat → Tail2), witWKB (ks ++ Γ) ks' ts₀ rs₀ = true →
          (∀ i (hi : i < ks'.length) L, ks'[i] = .row L → (rs₀ i).WF (ks ++ Γ)) →
          witFitsB (ks ++ Γ) ks' rs₀ = true →
          SubXWT maxLv (ks ++ Γ) m s (s'.subst (Subst2.inst ks'.length ks.length ts₀ rs₀)) →
          subA genSolver f' (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts₀ rs₀))
            = true := by
        intro ts₀ rs₀ hwk hwf hfit d₀
        have hok := Subst2.inst_ok' (Γ := Γ) hwk hfit hwf
        exact IH.1 _ _ _ d₀ xk xw.2 (Sig2.WK_subst hok s' yk) (Sig2.WF_subst hok s' yk yw.2) f'
          (by omega)
      have hrw : ∀ i (hi : i < ks'.length) L, ks'[i] = .row L → rowWit s s' i = some (rs i) :=
        fun i hi L hk => by have := he.w i hi; rw [hk] at this; exact this.1
      have rowsOk : ∀ i (hi : i < ks'.length) L, ks'[i] = .row L →
          (rs i).WK (ks ++ Γ) ∧ (rs i).WF (ks ++ Γ) :=
        fun i hi L hk => rowWit_ok (hrw i hi L hk) xk xw.2
      have fitsR : WitFits (ks ++ Γ) ks' rs := fun i hi L hk => by
        have := he.w i hi; rw [hk] at this; exact ⟨this.2.2, he.lv i hi L hk⟩
      by_cases hall : allTyRooted ks' s' = true
      · obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ :=
          wits_agreeW yw.2 (tyRooted_of_all yw.2 hall) hrw d.toW
        obtain ⟨e₁, -⟩ := inst_agree (Γ := Γ) (m := ks.length) hts hrs
        have hwk : witWKB (ks ++ Γ) ks' ts₀ rs₀ = true := witWKB_of
          (fun i hi hk => tyWit_wk (wits_tys hwits i hi hk) xk)
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).1)
        have hfit : witFitsB (ks ++ Γ) ks' rs₀ = true := witFitsB_complete fun i hi L hk => by
          rw [hrs i hi L hk]; exact fitsR i hi L hk
        have a := tryOK ts₀ rs₀ hwk
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).2) hfit
          (by rw [e₁ s' yk]; exact d)
        simp [asubA, hwits, hfit, a]
      · have hall' : allTyRooted ks' s' = false := by simpa using hall
        have hd := (ASubXWT.ex ts rs he hv d).toH xk yk
        cases hd with
        | ex ts₁ rs₁ he₁ d₁ =>
        have hex₁ : ASubXH (ks ++ Γ) (m + 1) (.ex [] s)
            (.ex ks' (s'.rename (Ren.lift (· + ks.length) ks'.length))) :=
          .ex ts₁ rs₁ ⟨he₁.wits.shared ks.length, he₁.lv⟩
            (by rw [List.nil_append, List.length_nil, Sig2.rename_lift_inst]; exact d₁)
        obtain ⟨⟨ts', rs'⟩, hm⟩ := Option.isSome_iff_exists.mp (matchG2_complete hex₁ (by omega))
        obtain ⟨he', n₁, d'⟩ := matchG2_soundX hm
        simp only [List.nil_append, List.length_nil] at he' d'
        rw [Sig2.rename_lift_inst] at d'
        have he'' : ExactWitsW ks' s s' ts' rs' (ks ++ Γ) := he'.unshare ks.length
        have rsC := he''.rows_clean xk xw.2
        have hK := kcSub_inst (Δ := Γ) (ks := ks') (ks' := ks) (rs := rs') he''.int
        have dC := SubXW.kcW d'
        rw [Sig2.kc_subst hK, Sig2.kc_of_WK xk, Sig2.kc_of_WK yk, inst_rows_eq rsC] at dC
        have ag := ExactWitsW.er_agree he.w he'' rfl rfl
        have dR := SubXWT.reheight d dC rfl (inst_er_eq ag rfl)
        have rowsOk' : ∀ i (hi : i < ks'.length) L, ks'[i] = .row L →
            (rs' i).WK (ks ++ Γ) ∧ (rs' i).WF (ks ++ Γ) := fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact rowWit_ok this.1 xk xw.2
        have hfit : witFitsB (ks ++ Γ) ks' rs' = true := witFitsB_complete fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact ⟨this.2.2, he.lv.er ag i hi L hk⟩
        have a := tryOK (fun i => (ts' i).kc (ks ++ Γ)) rs'
          (witWKB_of (fun i _ _ => Ty.kc_WK _ _) (fun i hi L hk => (rowsOk' i hi L hk).1))
          (fun i hi L hk => (rowsOk' i hi L hk).2) hfit dR
        have hok : witOkB (ks ++ Γ) ks' (fun i => (ts' i).kc (ks ++ Γ)) rs' = true :=
          witOkB_of (fun i _ _ => Ty.kc_WK _ _) rowsOk'
        have hsv : genSolver f' (ks ++ Γ) ks' (exProbs ks ks' s s') =
            some (fun i => (ts' i).kc (ks ++ Γ), rs') := by
          simp only [genSolver, Solver.guard, rawGenSolver, exProbs, allTyRooted_rename_lift,
            hall', Bool.false_eq_true, ite_false, hm, hok, ite_true]
        simp only [asubA]
        cases hw : wits ks' s s' with
        | none => simp [hw, hsv, hfit, a]
        | some p => simp [hw, hsv, hfit, a]

/-- **Step 3b, unrooted: the checker is complete for exact subtyping.** -/
theorem checkerComplete : CheckerComplete := by
  intro Γ x y xk xw yk yw h
  obtain ⟨n, d⟩ := h
  exact ⟨n, fun f hf => (checker_exact n).2 Γ x y d.strat.weak xk xw yk yw f hf⟩

/-! ## Matching for application (G6) -/

mutual
  theorem Sig2.tyFv_fvs : ∀ s : Sig2, ∀ i ∈ s.tyFv, i ∈ s.fvs
    | .val _, _, h | .typ _, _, h => h
    | .sig x, i, h => ASig2.tyFv_fvs x i h
    | .str r, i, h => Row2.tyFv_fvs r i h
    | .rcomp r, i, h => Row2.tyFv_fvs r i h
    | .fct ks s x, i, h => by
        simp only [Sig2.tyFv, Sig2.fvs] at h ⊢
        refine mem_unbind2_iff.mpr ?_
        rcases List.mem_append.mp (mem_unbind2_iff.mp h) with h | h
        · exact List.mem_append_left _ (Sig2.tyFv_fvs s _ h)
        · exact List.mem_append_right _ (ASig2.tyFv_fvs x _ h)
  theorem ASig2.tyFv_fvs : ∀ x : ASig2, ∀ i ∈ x.tyFv, i ∈ x.fvs
    | .ex ks s, i, h => by
        simp only [ASig2.tyFv, ASig2.fvs] at h ⊢
        exact mem_unbind2_iff.mpr (Sig2.tyFv_fvs s _ (mem_unbind2_iff.mp h))
  theorem Row2.tyFv_fvs : ∀ r : Row2, ∀ i ∈ r.tyFv, i ∈ r.fvs
    | .nil, _, h => h
    | .cons _ s r, i, h => by
        simp only [Row2.tyFv, Row2.fvs, List.mem_append] at h ⊢
        exact h.imp (Sig2.tyFv_fvs s i) (Row2.tyFv_fvs r i)
    | .tail (.var _), _, h => by simp [Row2.tyFv, Tail2.tyFv] at h
    | .tail (.nest r), i, h => Row2.tyFv_fvs r i h
end

/-- A lookup witness of a type parameter that the target uses is the derivation's. -/
theorem tyWit_occ {Γt Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {n m : Nat} (hw : tgt.WF Γt)
    (hsub : SubXW Δ n src (tgt.subst (Subst2.inst ks.length m ts rs))) {i : Nat}
    (hi : i < ks.length) (hocc : i ∈ tgt.tyFv) {τ : Ty} (h : tyWit src tgt i = some τ) :
    τ = ts i := by
  cases hp : tgt.typeRoot i with
  | none =>
    simp only [tyWit, hp] at h
    split at h
    · cases h
    · rename_i hn; exact absurd (Sig2.tyFv_fvs tgt i hocc) hn
  | some p =>
    have hl := Sig2.typeRoot_lookup hw hp
    have hl' := Sig2.lookupPath_subst (Subst2.inst ks.length m ts rs) p hl
    simp only [Sig2.subst, Ty.subst, Subst2.inst, hi, ite_true] at hl'
    obtain ⟨n', u', hu', hsu⟩ := SubXW.path p hsub hl'
    have e : u' = .typ (ts i) := by cases hsu; rfl
    subst e
    simp only [tyWit, hp, hu', Option.some.injEq] at h
    exact h.symm

/-- Witnesses agreeing on the variables a well-kinded signature uses give the same instance. -/
theorem inst_agree_occ {Γ : Ctx2} {ks : List Kind2} {m : Nat} {ts ts' : Nat → Ty}
    {rs rs' : Nat → Tail2} {s : Sig2} (hk : s.WK (ks ++ Γ))
    (ht : ∀ i (hi : i < ks.length), i ∈ s.tyFv → ts' i = ts i)
    (hr : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rs' i = rs i) :
    s.subst (Subst2.inst ks.length m ts' rs') = s.subst (Subst2.inst ks.length m ts rs) := by
  have hfv := Sig2.WK_fv s hk
  refine Sig2.subst_ext_fv s (fun i h => ?_) (fun i h => ?_)
  · simp only [Subst2.inst]
    split
    · rename_i hlt; exact ht i hlt h
    · rfl
  · simp only [Subst2.inst]
    split
    · rename_i hlt
      obtain ⟨L, hL⟩ := hfv.2 i h
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at hL
      exact hr i hlt L hL
    · rfl

/-- **Step 3b, unrooted: matching for application is complete.** -/
theorem matchAppComplete : MatchAppComplete := by
  intro Γ s₂ ks s x ts rs s₂k s₂w fk fw _ ⟨wo, n, hsub⟩ hd
  have hrow : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit s₂ s i = some (rs i) :=
    fun i hi L hk => by have := wo i hi; rw [hk] at this; exact this.1
  have hok : Subst2.WitOk Γ ks ts rs := by
    intro i hi
    have := wo i hi
    split
    · rename_i hk; rw [hk] at this; exact this
    · rename_i L hk; rw [hk] at this
      exact ⟨(rowWit_ok this.1 s₂k s₂w).1, (rowWit_ok this.1 s₂k s₂w).2, this.2⟩
  obtain ⟨sσw, sσk⟩ := Sig2.WF_inst hok fk.1 fw.2.1
  have hfv := Sig2.WK_fv s fk.1
  -- the derivation's witnesses, padded as exact witnesses
  let tsP : Nat → Ty := fun i => if ks[i]? = some .ty then ts i else .int
  let rsP : Nat → Tail2 := fun i => if ks[i]? = some .ty then .nest .nil else rs i
  have heP : ExactWits Γ ks s₂ s tsP rsP := by
    intro i hi
    have := wo i hi
    cases hk : ks[i] with
    | ty => rw [hk] at this; simp [tsP, rsP, List.getElem?_eq_getElem hi, hk, this]
    | row L => rw [hk] at this; simp [tsP, rsP, List.getElem?_eq_getElem hi, hk, this]
  have e₀ : s.subst (Subst2.inst ks.length 0 tsP rsP) = s.subst (Subst2.inst ks.length 0 ts rs) :=
    (inst_agree (Γ := Γ) (m := 0)
      (fun i hi hk => by simp [tsP, List.getElem?_eq_getElem hi, hk])
      (fun i hi L hk => by simp [rsP, List.getElem?_eq_getElem hi, hk])).1 s fk.1
  have hsubP : SubXH Γ n s₂ (s.subst (Subst2.inst ks.length 0 tsP rsP)) := by rw [e₀]; exact hsub
  have appW : AppWits exactRel Γ s₂ ks s ts rs := ⟨wo, n, hsub⟩
  refine ⟨n, fun f hf => ?_⟩
  cases hw : wits ks s₂ s with
  | some p =>
    obtain ⟨ts₀, rs₀⟩ := p
    have hrs : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₀ i = rs i := fun i hi L hk => by
      have := wits_rows hw i hi L hk; rw [hrow i hi L hk] at this; exact (Option.some.inj this).symm
    have hts : ∀ i (hi : i < ks.length), i ∈ s.tyFv → ts₀ i = ts i := fun i hi hocc => by
      have hty : ks[i] = .ty := by
        have := hfv.1 i hocc
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.some.injEq] at this
        exact this
      exact tyWit_occ fw.2.1 hsub.weak hi hocc (wits_tys hw i hi hty)
    have e₁ := inst_agree_occ (m := 0) fk.1 hts hrs
    have hc := (checker_exact n).1 Γ s₂ _ hsub.strat.weak s₂k s₂w sσk sσw f hf
    rw [← e₁] at hc
    have hfit : witLacksB Γ ks rs₀ = true := witLacksB_complete fun i hi L hk => by
      rw [hrs i hi L hk]; have := wo i hi; rw [hk] at this; exact this.2
    have wo₀ : WitsOk Γ s₂ ks s ts₀ rs₀ := by
      intro i hi
      have := wo i hi
      cases hk : ks[i] with
      | ty => exact tyWit_wk (wits_tys hw i hi hk) s₂k
      | row L => rw [hk] at this; rw [hrs i hi L hk]; exact this
    refine ⟨ts₀, rs₀, by simp [matchApp, hw, hfit, hc], ?_, ?_,
      AppWits.unique fk.2 appW ⟨wo₀, n, by rw [e₁]; exact hsub⟩ hd⟩
    · refine witWKB_of (fun i hi hk => ?_) (fun i hi L hk => ?_)
      · exact tyWit_wk (wits_tys hw i hi hk) s₂k
      · rw [hrs i hi L hk]; exact (rowWit_ok (hrow i hi L hk) s₂k s₂w).1
    · exact exactRowsB_complete (fun i hi L hk => by rw [hrs i hi L hk]; exact hrow i hi L hk)
  | none =>
    have hall' : allTyRooted ks s = false := by
      cases hall : allTyRooted ks s with
      | false => rfl
      | true =>
        obtain ⟨ts₀, rs₀, hw', -⟩ := wits_agreeW fw.2.1 (tyRooted_of_all fw.2.1 hall) hrow hsub.weak
        rw [hw] at hw'; cases hw'
    have hex : ASubXA Γ (n + 1) (.ex [] s₂) (.ex ks s) := ⟨n, tsP, rsP, rfl, heP, hsubP⟩
    obtain ⟨⟨ts', rs'⟩, hm⟩ := Option.isSome_iff_exists.mp (matchG2_completeA (f := f) hex (by omega))
    obtain ⟨he', n₁, d'⟩ := matchG2_soundX hm
    simp only [List.nil_append, List.length_nil] at he' d'
    have rsC := he'.rows_clean s₂k s₂w
    have hK := kcSub_inst (Δ := Γ) (ks := ks) (ks' := []) (rs := rs') he'.int
    have dC := SubXW.kcW d'
    simp only [List.nil_append, List.length_nil] at hK
    rw [Sig2.kc_subst hK, Sig2.kc_of_WK s₂k, Sig2.kc_of_WK fk.1, inst_rows_eq rsC] at dC
    have ag := ExactWitsW.er_agree heP.weak he' rfl rfl
    have dR := SubXWT.reheight hsubP.strat.weak dC rfl (inst_er_eq ag rfl)
    have rowsOk' : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs' i).WK Γ ∧ (rs' i).WF Γ :=
      fun i hi L hk => by have := he' i hi; rw [hk] at this; exact rowWit_ok this.1 s₂k s₂w
    have hfit : witLacksB Γ ks rs' = true := witLacksB_complete fun i hi L hk => by
      have := he' i hi; rw [hk] at this; exact this.2.2
    have hwk : witWKB Γ ks (fun i => (ts' i).kc Γ) rs' = true :=
      witWKB_of (fun i _ _ => Ty.kc_WK _ _) (fun i hi L hk => (rowsOk' i hi L hk).1)
    have hokC := Subst2.inst_okL (Γ := Γ) (ks' := []) hwk (witLacksB_sound hfit) (fun i hi L hk => (rowsOk' i hi L hk).2)
    have hc := (checker_exact n).1 Γ s₂ _ dR s₂k s₂w (Sig2.WK_subst hokC s fk.1)
      (Sig2.WF_subst hokC s fk.1 fw.2.1) f hf
    have hokB : witOkB Γ ks (fun i => (ts' i).kc Γ) rs' = true :=
      witOkB_of (fun i _ _ => Ty.kc_WK _ _) rowsOk'
    have hsv : genSolver f Γ ks [(.ex [] s, .ex [] s₂, false)] = some (fun i => (ts' i).kc Γ, rs') := by
      simp only [genSolver, Solver.guard, rawGenSolver, hall', Bool.false_eq_true, ite_false, hm,
        hokB, ite_true]
    have wo' : WitsOk Γ s₂ ks s (fun i => (ts' i).kc Γ) rs' := by
      intro i hi
      have := he' i hi
      cases hk : ks[i] with
      | ty => exact Ty.kc_WK _ _
      | row L => rw [hk] at this; exact ⟨this.1, this.2.2⟩
    refine ⟨fun i => (ts' i).kc Γ, rs', by simp [matchApp, hw, hsv, hfit, hc], hwk, ?_,
      AppWits.unique fk.2 appW ⟨wo', n, dR.toH s₂k (Sig2.WK_subst hokC s fk.1)⟩ hd⟩
    exact exactRowsB_complete (fun i hi L hk => by have := he' i hi; rw [hk] at this; exact this.1)

/-- **Completeness of elaboration (M1.3), without rootedness**: if the exact declarative rules
give a closed `M : Ξ`, the elaborator returns `Ξ` for all large enough fuel. No hypotheses. -/
theorem elab_complete {f : Nat} {M : ModE2} {x : ASig2} (d : DeclM exactRel ⟨[], [], [], f⟩ M x) :
    ∃ f₀, ∀ f' ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f'⟩ M = some (x, e) :=
  elab_complete_exact checkerComplete matchAppComplete d

end RowModules
