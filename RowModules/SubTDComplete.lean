import RowModules.HeightW
import RowModules.ElabD

/-!
# The decision procedure is complete, rooted or not (2026-12-23)

`complSolver lvl` runs the checker's solver at a fuel that is provably enough for the generator:
the computed height of an exact derivation (`exactFuel`, from `hgtS`), or the
heuristic `solverFuel` if larger. With it, `subTD` accepts every exact subtyping between kinded,
well-formed signatures whose row witnesses respect the levels (`subTD_complete_all`): no
rootedness is assumed. The induction is that of `checker_exact`, on the fuel-free checker.
-/

namespace RowModules

/-- Enough fuel for the generator: the height of an exact derivation of the problem. -/
def exactFuel (lvl : List Kind2 → Nat) (ks : List Kind2) (probs : List Prob) : Nat :=
  match probs with
  | [(.ex [] t, .ex [] s, false)] =>
      -- the outer witnesses are not level-checked: at application they need not respect levels
      let b := t.subst (Subst2.inst ks.length 0 (fun _ => .int) (rowsOf ks s t))
      hgtS lvl (max (s.tl lvl) (b.tl lvl)) s b + 1
  | [(x, x', true), (.ex [] s, .ex [] s', false)] =>
      hgtS lvl (max ((Sig2.fct ks s x).tl lvl) ((Sig2.fct [] s' x').tl lvl)) (.fct ks s x)
        (.fct [] s' x')
  | _ => 0

/-- The checker's solver, at a provably sufficient fuel. -/
def complSolver (lvl : List Kind2 → Nat) : SolverW := fun Γ ks probs =>
  genSolver (max (solverFuel probs) (exactFuel lvl ks probs)) Γ ks probs

theorem ExactWitsW.shared {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (m : Nat) (h : ExactWitsW ks src tgt ts rs Δ) :
    ExactWitsW ks src (tgt.rename (Ren.lift (· + m) ks.length)) ts rs Δ := by
  intro i hi
  have := h i hi
  cases hk : ks[i] with
  | ty => rw [hk] at this; exact this
  | row L => rw [hk] at this; rw [rowWit_shared_eq m src tgt hi]; exact this

section
variable {lvl : List Kind2 → Nat}

theorem FSubXWT.find {Δ : Ctx2} {n : Nat} {r : Row2} : ∀ {fs : List (Label × Sig2)},
    FSubXWT lvl Δ n r fs → ∀ {l : Label} {t : Sig2}, (l, t) ∈ fs →
      ∃ s, r.lookup l = some s ∧ SubXWT lvl Δ n s t
  | _, .nil, _, _, h => by simp at h
  | _, .cons hl h g, l, t, hm => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨_, hl, h⟩
      · exact FSubXWT.find g hm

theorem lvlWitsB_exact {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (he : ExactWitsW ks src tgt ts rs Δ) (h : LvW lvl ks rs) :
    lvlWitsB lvl ks rs = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  have a := he i hi'
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => rw [hk] at a; simp only at a ⊢; rw [a]; rfl
  | row L => simpa using h i hi' L hk

/-- A derivable functor problem has a derivation of height `exactFuel`. -/
theorem SubXWT.fct_fuel {Γ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : SubXWT lvl Γ n (.fct ks s x) (.fct ks' s' x')) :
    SubXWT lvl Γ (exactFuel lvl ks (fctProbs ks ks' s x s' x')) (.fct ks s x) (.fct ks' s' x') := by
  cases h with
  | fct ts rs he hv d c =>
    rename_i m
    have S : SubXWT lvl (ks' ++ Γ) (m + 1) (.fct ks (s.rename (Ren.lift (· + ks'.length) ks.length))
        (x.rename (Ren.lift (· + ks'.length) ks.length))) (.fct [] s' x') :=
      .fct ts rs (he.shared _) hv
        (by rw [List.nil_append, List.length_nil, Sig2.rename_lift_inst]; exact d)
        (by rw [List.nil_append, List.length_nil, ASig2.rename_lift_inst]; exact c)
    have S' := SubXWT.hgt _ S rfl rfl (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simp only [exactFuel, fctProbs]
    generalize hgtS lvl _ _ _ = H at S' ⊢
    cases S' with
    | fct ts₂ rs₂ he₂ hv₂ d₂ c₂ =>
      rw [List.nil_append, List.length_nil, Sig2.rename_lift_inst] at d₂
      rw [List.nil_append, List.length_nil, ASig2.rename_lift_inst] at c₂
      exact .fct ts₂ rs₂ (he₂.unshare _) hv₂ d₂ c₂

/-- The body of an instantiation problem has a derivation below `exactFuel`. No level is asked of
the outer witnesses. -/
theorem SubXWT.inst_fuel {Δ : Ctx2} {n : Nat} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (he : ExactWitsW ks src tgt ts rs Δ)
    (d : SubXWT lvl Δ n src (tgt.subst (Subst2.inst ks.length 0 ts rs))) :
    ∃ H, exactFuel lvl ks [(.ex [] tgt, .ex [] src, false)] = H + 1 ∧
      SubXWT lvl Δ H src (tgt.subst (Subst2.inst ks.length 0 ts rs)) :=
  ⟨_, rfl, SubXWT.hgt _ d rfl (inst_er_eq (rowsOf_er he rfl rfl) rfl) (Nat.le_max_left _ _)
    (Nat.le_max_right _ _)⟩

theorem ASubXWT.ex_fuel {Γ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2}
    (h : ASubXWT lvl Γ n (.ex ks s) (.ex ks' s')) :
    ASubXWT lvl Γ (exactFuel lvl ks' (exProbs ks ks' s s')) (.ex ks s) (.ex ks' s') := by
  cases h with
  | ex ts rs he hv d =>
    obtain ⟨H, hH, d'⟩ := SubXWT.inst_fuel (lvl := lvl) (he.shared ks.length)
      (by rw [Sig2.rename_lift_inst]; exact d)
    rw [exProbs, hH]
    rw [Sig2.rename_lift_inst] at d'
    exact .ex ts rs he hv d'

end

theorem recTW_of {lvl : List Kind2 → Nat} {sv : SolverW} {K : Nat} {Γ : Ctx2} {r r' : Row2}
    (ht : r.tailLeB r' = true)
    (key : ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subTW lvl sv K Γ s₁ p.2 = true) :
    recTW lvl sv K Γ r r' = true := by
  rw [recTW]
  simp only [ht, Bool.true_and, List.all_eq_true]
  rintro ⟨⟨l, s₂⟩, hm⟩ -
  obtain ⟨s₁, hl, hs⟩ := key (l, s₂) hm
  simp only at hl hs ⊢
  split
  · rename_i s' hl'
    rw [hl] at hl'; cases hl'; exact hs
  · rename_i hl'; rw [hl] at hl'; cases hl'

theorem subTW_exact (lvl : List Kind2 → Nat) (K : Nat) : ∀ n,
    (∀ Γ s t, SubXWT lvl Γ n s t → s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ →
      s.tl lvl ≤ K → t.tl lvl ≤ K → subTW lvl (complSolver lvl) K Γ s t = true) ∧
    (∀ Γ x y, ASubXWT lvl Γ n x y → x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ →
      x.tl lvl ≤ K → y.tl lvl ≤ K → asubTW lvl (complSolver lvl) K Γ x y = true) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih
  have fsub : ∀ m < n, ∀ Γ r (r' : Row2), FSubXWT lvl Γ m r r'.fields →
      (∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ) → (∀ p ∈ r'.fields, p.2.WK Γ ∧ p.2.WF Γ) →
      r.tl lvl ≤ K → r'.tl lvl ≤ K → ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧
        subTW lvl (complSolver lvl) K Γ s₁ p.2 = true := by
    intro m hm Γ r r' g hr hfs b b' p hp
    obtain ⟨s₁, hl, hsub⟩ := FSubXWT.find g (show (p.1, p.2) ∈ r'.fields from hp)
    have o₁ := hr _ (List.mem_of_lookup hl)
    have o₂ := hfs p hp
    have t₁ := Row2.fields_tl (lvl := lvl) r _ (List.mem_of_lookup hl)
    have t₂ := Row2.fields_tl (lvl := lvl) r' _ hp
    simp only at t₁ t₂
    exact ⟨s₁, hl, (ih m hm).1 Γ s₁ p.2 hsub o₁.1 o₁.2 o₂.1 o₂.2 (by omega) (by omega)⟩
  refine ⟨fun Γ s t h sk sw tk tw bs bt => ?_, fun Γ x y h xk xw yk yw bx bz => ?_⟩
  · cases h with
    | val =>
      rw [subTW]; simp [bs, bt]
    | typ =>
      rw [subTW]; simp [bs, bt]
    | str ht g =>
      rename_i m r r'
      have hrec := recTW_of ht (fsub m (by omega) Γ r r' g (fields_okW sk sw)
        (fields_okW tk tw) bs bt)
      rw [subTW]; simp only [bs, bt, and_self, dite_true]
      split <;> first | rfl | exact hrec
    | rcomp h₁ h₂ =>
      rename_i m r r'
      cases h₁ with
      | str ht₁ g₁ =>
        cases h₂ with
        | str ht₂ g₂ =>
          rename_i m'
          have a := recTW_of ht₁ (fsub m' (by omega) Γ r r' g₁ (fields_okW sk sw)
            (fields_okW tk tw) bs bt)
          have b := recTW_of ht₂ (fsub m' (by omega) Γ r' r g₂ (fields_okW tk tw)
            (fields_okW sk sw) bt bs)
          rw [subTW]; simp only [bs, bt, and_self, dite_true]
          split
          · rfl
          · simp [a, b]
    | sig h₁ h₂ =>
      rename_i m x y
      have a := (ih m (by omega)).2 Γ x y h₁ sk sw tk tw bs bt
      have b := (ih m (by omega)).2 Γ y x h₂ tk tw sk sw bt bs
      rw [subTW]; simp only [bs, bt, and_self, dite_true]
      split
      · rfl
      · simp [a, b]
    | fct ts rs he hv d c =>
      rename_i m ks s x ks' s' x'
      have IH := ih m (by omega)
      have tryOK : ∀ (ts₀ : Nat → Ty) (rs₀ : Nat → Tail2), witWKB (ks' ++ Γ) ks ts₀ rs₀ = true →
          (∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₀ i).WF (ks' ++ Γ)) →
          witFitsB (ks' ++ Γ) ks rs₀ = true → lvlWitsB lvl ks rs₀ = true →
          SubXWT lvl (ks' ++ Γ) m s' (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₀)) →
          ASubXWT lvl (ks' ++ Γ) m (x.subst (Subst2.inst ks.length ks'.length ts₀ rs₀)) x' →
          subTW lvl (complSolver lvl) K (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₀))
            = true ∧
          asubTW lvl (complSolver lvl) K (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts₀ rs₀)) x'
            = true := by
        intro ts₀ rs₀ hwk hwf hfit hlv d₀ c₀
        obtain ⟨b₁, b₂⟩ := fct_child_tl (ks' := ks') (ts := ts₀) hlv bs
        have bt' := bt
        simp only [Sig2.tl] at bt'
        have hok := Subst2.inst_ok' (Γ := Γ) hwk hfit hwf
        exact ⟨IH.1 _ _ _ d₀ tk.1 tw.2.1 (Sig2.WK_subst hok s sk.1) (Sig2.WF_subst hok s sk.1 sw.2.1)
            (by omega) b₁,
          IH.2 _ _ _ c₀ (ASig2.WK_subst hok x sk.2) (ASig2.WF_subst hok x sk.2 sw.2.2) tk.2 tw.2.2
            b₂ (by omega)⟩
      have hrw : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit s' s i = some (rs i) :=
        fun i hi L hk => by have := he i hi; rw [hk] at this; exact this.1
      have rowsOk : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
          (rs i).WK (ks' ++ Γ) ∧ (rs i).WF (ks' ++ Γ) :=
        fun i hi L hk => rowWit_ok (hrw i hi L hk) tk.1 tw.2.1
      have fitsR : WitFits (ks' ++ Γ) ks rs := fun i hi L hk => by
        have := he i hi; rw [hk] at this; exact this.2.2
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
        have hlv := lvlWitsB_of hwits hrs hv
        obtain ⟨a, b⟩ := tryOK ts₀ rs₀ hwk
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).2) hfit hlv
          (by rw [e₁ s sk.1]; exact d) (by rw [e₂ x sk.2]; exact c)
        rw [subTW]; simp only [bs, bt, and_self, dite_true]
        split
        · rfl
        · simp [hwits, hfit, hlv, a, b]
      · -- some type binder is not rooted: the generator
        have hall' : allTyRooted ks s = false := by simpa using hall
        obtain ⟨F, hF, hfuel⟩ : ∃ F, complSolver lvl (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') =
            genSolver F (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') ∧
            exactFuel lvl ks (fctProbs ks ks' s x s' x') ≤ F := ⟨_, rfl, Nat.le_max_right _ _⟩
        have hd := (SubXWT.fct_fuel (.fct ts rs he hv d c)).toW.toH sk tk
        obtain ⟨⟨ts', rs'⟩, hm⟩ :=
          Option.isSome_iff_exists.mp (matchFctG2_complete hd (Nat.le_succ_of_le hfuel))
        obtain ⟨he', ⟨n₁, d'⟩, ⟨n₂, c'⟩⟩ := matchFctG2_soundX hm
        rw [Sig2.rename_lift_inst] at d'
        rw [ASig2.rename_lift_inst] at c'
        have he'' : ExactWitsW ks s' s ts' rs' (ks' ++ Γ) := he'.unshare ks'.length
        have rsC := he''.rows_clean tk.1 tw.2.1
        have hK := kcSub_inst (Δ := Γ) (ks' := ks') (rs := rs') he''.int
        have dC := SubXW.kcH d'
        have cC := ASubXW.kcH c'
        rw [Sig2.kc_subst hK, Sig2.kc_of_WK tk.1, Sig2.kc_of_WK sk.1, inst_rows_eq rsC] at dC
        rw [ASig2.kc_subst hK, ASig2.kc_of_WK tk.2, ASig2.kc_of_WK sk.2, inst_rows_eqA rsC] at cC
        have ag := ExactWitsW.er_agree he he'' rfl rfl
        have dR := SubXWT.reheight d dC.weak rfl (inst_er_eq ag rfl)
        have cR := ASubXWT.reheight c cC.weak (inst_er_eqA ag rfl) rfl
        have rowsOk' : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
            (rs' i).WK (ks' ++ Γ) ∧ (rs' i).WF (ks' ++ Γ) := fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact rowWit_ok this.1 tk.1 tw.2.1
        have hfit : witFitsB (ks' ++ Γ) ks rs' = true := witFitsB_complete fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact this.2.2
        have hlv := lvlWitsB_exact he'' (hv.er ag)
        obtain ⟨a, b⟩ := tryOK (fun i => (ts' i).kc (ks' ++ Γ)) rs'
          (witWKB_of (fun i _ _ => Ty.kc_WK _ _) (fun i hi L hk => (rowsOk' i hi L hk).1))
          (fun i hi L hk => (rowsOk' i hi L hk).2) hfit hlv dR cR
        have hok : witOkB (ks' ++ Γ) ks (fun i => (ts' i).kc (ks' ++ Γ)) rs' = true :=
          witOkB_of (fun i _ _ => Ty.kc_WK _ _) rowsOk'
        have hsv : complSolver lvl (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') =
            some (fun i => (ts' i).kc (ks' ++ Γ), rs') := by
          rw [hF]
          simp only [genSolver, Solver.guard, rawGenSolver, fctProbs, allTyRooted_rename_lift,
            hall', Bool.false_eq_true, ite_false, hm, hok, ite_true]
        rw [subTW]; simp only [bs, bt, and_self, dite_true]
        split
        · rfl
        · cases hw : wits ks s' s with
          | none => simp [hsv, hfit, hlv, a, b]
          | some p => simp [hsv, hfit, hlv, a, b]
  · cases h with
    | ex ts rs he hv d =>
      rename_i m ks s ks' s'
      have IH := ih m (by omega)
      have tryOK : ∀ (ts₀ : Nat → Ty) (rs₀ : Nat → Tail2), witWKB (ks ++ Γ) ks' ts₀ rs₀ = true →
          (∀ i (hi : i < ks'.length) L, ks'[i] = .row L → (rs₀ i).WF (ks ++ Γ)) →
          witFitsB (ks ++ Γ) ks' rs₀ = true → lvlWitsB lvl ks' rs₀ = true →
          SubXWT lvl (ks ++ Γ) m s (s'.subst (Subst2.inst ks'.length ks.length ts₀ rs₀)) →
          subTW lvl (complSolver lvl) K (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts₀ rs₀))
            = true := by
        intro ts₀ rs₀ hwk hwf hfit hlv d₀
        have b₁ := ex_child_tl (ks := ks) (ts := ts₀) hlv bz
        have bx' := bx
        simp only [ASig2.tl] at bx'
        have hok := Subst2.inst_ok' (Γ := Γ) hwk hfit hwf
        exact IH.1 _ _ _ d₀ xk xw.2 (Sig2.WK_subst hok s' yk) (Sig2.WF_subst hok s' yk yw.2)
          (by omega) b₁
      have hrw : ∀ i (hi : i < ks'.length) L, ks'[i] = .row L → rowWit s s' i = some (rs i) :=
        fun i hi L hk => by have := he i hi; rw [hk] at this; exact this.1
      have rowsOk : ∀ i (hi : i < ks'.length) L, ks'[i] = .row L →
          (rs i).WK (ks ++ Γ) ∧ (rs i).WF (ks ++ Γ) :=
        fun i hi L hk => rowWit_ok (hrw i hi L hk) xk xw.2
      have fitsR : WitFits (ks ++ Γ) ks' rs := fun i hi L hk => by
        have := he i hi; rw [hk] at this; exact this.2.2
      by_cases hall : allTyRooted ks' s' = true
      · obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ :=
          wits_agreeW yw.2 (tyRooted_of_all yw.2 hall) hrw d.toW
        obtain ⟨e₁, -⟩ := inst_agree (Γ := Γ) (m := ks.length) hts hrs
        have hwk : witWKB (ks ++ Γ) ks' ts₀ rs₀ = true := witWKB_of
          (fun i hi hk => tyWit_wk (wits_tys hwits i hi hk) xk)
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).1)
        have hfit : witFitsB (ks ++ Γ) ks' rs₀ = true := witFitsB_complete fun i hi L hk => by
          rw [hrs i hi L hk]; exact fitsR i hi L hk
        have hlv := lvlWitsB_of hwits hrs hv
        have a := tryOK ts₀ rs₀ hwk
          (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowsOk i hi L hk).2) hfit hlv
          (by rw [e₁ s' yk]; exact d)
        rw [asubTW]; simp only [bz, dite_true]
        simp [hwits, hfit, hlv, a]
      · have hall' : allTyRooted ks' s' = false := by simpa using hall
        obtain ⟨F, hF, hfuel⟩ : ∃ F, complSolver lvl (ks ++ Γ) ks' (exProbs ks ks' s s') =
            genSolver F (ks ++ Γ) ks' (exProbs ks ks' s s') ∧
            exactFuel lvl ks' (exProbs ks ks' s s') ≤ F := ⟨_, rfl, Nat.le_max_right _ _⟩
        have hd := (ASubXWT.ex_fuel (.ex ts rs he hv d)).toW.toH xk yk
        generalize exactFuel lvl ks' (exProbs ks ks' s s') = H at hd hfuel
        cases hd with
        | ex ts₁ rs₁ he₁ d₁ =>
        have hex₁ : ASubXH (ks ++ Γ) _ (.ex [] s)
            (.ex ks' (s'.rename (Ren.lift (· + ks.length) ks'.length))) :=
          .ex ts₁ rs₁ (he₁.shared ks.length)
            (by rw [List.nil_append, List.length_nil, Sig2.rename_lift_inst]; exact d₁)
        obtain ⟨⟨ts', rs'⟩, hm⟩ := Option.isSome_iff_exists.mp (matchG2_complete hex₁ (Nat.le_succ_of_le hfuel))
        obtain ⟨he', n₁, d'⟩ := matchG2_soundX hm
        simp only [List.nil_append, List.length_nil] at he' d'
        rw [Sig2.rename_lift_inst] at d'
        have he'' : ExactWitsW ks' s s' ts' rs' (ks ++ Γ) := he'.unshare ks.length
        have rsC := he''.rows_clean xk xw.2
        have hK := kcSub_inst (Δ := Γ) (ks := ks') (ks' := ks) (rs := rs') he''.int
        have dC := SubXW.kcH d'
        rw [Sig2.kc_subst hK, Sig2.kc_of_WK xk, Sig2.kc_of_WK yk, inst_rows_eq rsC] at dC
        have ag := ExactWitsW.er_agree he he'' rfl rfl
        have dR := SubXWT.reheight d dC.weak rfl (inst_er_eq ag rfl)
        have rowsOk' : ∀ i (hi : i < ks'.length) L, ks'[i] = .row L →
            (rs' i).WK (ks ++ Γ) ∧ (rs' i).WF (ks ++ Γ) := fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact rowWit_ok this.1 xk xw.2
        have hfit : witFitsB (ks ++ Γ) ks' rs' = true := witFitsB_complete fun i hi L hk => by
          have := he'' i hi; rw [hk] at this; exact this.2.2
        have hlv := lvlWitsB_exact he'' (hv.er ag)
        have a := tryOK (fun i => (ts' i).kc (ks ++ Γ)) rs'
          (witWKB_of (fun i _ _ => Ty.kc_WK _ _) (fun i hi L hk => (rowsOk' i hi L hk).1))
          (fun i hi L hk => (rowsOk' i hi L hk).2) hfit hlv dR
        have hok : witOkB (ks ++ Γ) ks' (fun i => (ts' i).kc (ks ++ Γ)) rs' = true :=
          witOkB_of (fun i _ _ => Ty.kc_WK _ _) rowsOk'
        have hsv : complSolver lvl (ks ++ Γ) ks' (exProbs ks ks' s s') =
            some (fun i => (ts' i).kc (ks ++ Γ), rs') := by
          rw [hF]
          simp only [genSolver, Solver.guard, rawGenSolver, exProbs, allTyRooted_rename_lift,
            hall', Bool.false_eq_true, ite_false, hm, hok, ite_true]
        rw [asubTW]; simp only [bz, dite_true]
        cases hw : wits ks' s s' with
        | none => simp [hsv, hfit, hlv, a]
        | some p => simp [hsv, hfit, hlv, a]

/-- **The decision procedure is complete** for exact subtyping with level-respecting row
witnesses, on all kinded, well-formed signatures. -/
theorem subTD_complete_all (lvl : List Kind2 → Nat) {Γ : Ctx2} {n : Nat} {s t : Sig2}
    (d : SubXHT lvl Γ n s t) (sk : s.WK Γ) (sw : s.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ) :
    subTD lvl (complSolver lvl) Γ s t = true :=
  (subTW_exact lvl _ n).1 Γ s t d.weak sk sw tk tw (Nat.le_max_left _ _) (Nat.le_max_right _ _)

end RowModules
