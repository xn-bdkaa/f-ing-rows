import RowModules.SubTDComplete
import RowModules.CoeTComplete
import RowModules.DeclOk

/-!
# The official elaborator is complete (2026-12-23)

`stratRel lvl` is exact subtyping whose row witnesses also respect the measure `lvl` (automatic for
`maxLv`, `DeclM.strat`), as a relation for the
declarative rules. If they derive `M : Ξ`, the fuel-free elaborator returns `Ξ`
(`elabMD_complete`, for any relation whose coercions and matching the elaborator finds;
`elabMD_complete_strat` for `stratRel`). Levels restrict subtyping and sealing only: the rule for
application is the unrestricted one, except that its subtyping premise is `stratRel`'s.
-/

namespace RowModules

/-- Exact subtyping whose row witnesses respect the levels. -/
def stratRel (lvl : List Kind2 → Nat) : SubRel where
  sub Γ a b := ∃ n, SubXHT lvl Γ n a b
  asub Γ x y := ∃ n, ASubXHT lvl Γ n x y

theorem complSolver_ok (lvl : List Kind2 → Nat) : SolverWOk (complSolver lvl) :=
  fun _ _ _ _ _ _ h => genSolver_ok _ _ _ _ _ _ h

/-! ## What the elaborator asks of a relation -/

/-- Sealing: a coercion is found along `R`. -/
def SealCompleteFor (lvl : List Kind2 → Nat) (sv : SolverW) (R : SubRel) : Prop :=
  ∀ (Γ : Ctx2) (x y : ASig2), x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → R.asub Γ x y →
    (coeAD lvl sv Γ x y).isSome

/-- Application: matching passes its checks, with the same codomain, and the argument has a
coercion. -/
def AppCompleteFor (lvl : List Kind2 → Nat) (sv : SolverW) (R : SubRel) : Prop :=
  ∀ (Γ : Ctx2) (s₂ : Sig2) (ks : List Kind2) (s : Sig2) (x : ASig2) (ts : Nat → Ty)
    (rs : Nat → Tail2), s₂.WK Γ → s₂.WF Γ → (Sig2.fct ks s x).WK Γ → (Sig2.fct ks s x).WF Γ →
    R.app Γ (.fct ks s x) → AppWits R Γ s₂ ks s ts rs → AppDet ks s x →
    ∃ ts' rs', matchAppTW lvl sv Γ s₂ ks s = some (ts', rs') ∧
      witWKB Γ ks ts' rs' = true ∧ exactRowsB s₂ s ks rs' = true ∧
      x.subst (Subst2.inst ks.length 0 ts' rs') = x.subst (Subst2.inst ks.length 0 ts rs) ∧
      (coeD lvl sv Γ s₂ (s.subst (Subst2.inst ks.length 0 ts' rs'))).isSome

theorem sealComplete_strat (lvl : List Kind2 → Nat) :
    SealCompleteFor lvl (complSolver lvl) (stratRel lvl) := fun Γ x y xk xw yk yw ⟨n, d⟩ =>
  coeAD_isSome (complSolver_ok lvl) xk xw yk yw
    ((subTW_exact lvl _ n).2 Γ x y d.weak xk xw yk yw (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem appComplete_strat (lvl : List Kind2 → Nat) :
    AppCompleteFor lvl (complSolver lvl) (stratRel lvl) := by
  intro Γ s₂ ks s x ts rs s₂k s₂w fk fw _ ⟨wo, n, hsub⟩ hd
  have hrow : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit s₂ s i = some (rs i) :=
    fun i hi L hk => by have := wo i hi; rw [hk] at this; exact this.1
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
  have hsubP : SubXHT lvl Γ n s₂ (s.subst (Subst2.inst ks.length 0 tsP rsP)) := by
    rw [e₀]; exact hsub
  have appW : AppWits exactRel Γ s₂ ks s ts rs := ⟨wo, n, hsub.toH⟩
  -- accepted witnesses have a coercion
  have done : ∀ (ts₀ : Nat → Ty) (rs₀ : Nat → Tail2), witWKB Γ ks ts₀ rs₀ = true →
      witLacksB Γ ks rs₀ = true → (∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₀ i).WF Γ) →
      SubXWT lvl Γ n s₂ (s.subst (Subst2.inst ks.length 0 ts₀ rs₀)) →
      subTD lvl (complSolver lvl) Γ s₂ (s.subst (Subst2.inst ks.length 0 ts₀ rs₀)) = true ∧
      (coeD lvl (complSolver lvl) Γ s₂ (s.subst (Subst2.inst ks.length 0 ts₀ rs₀))).isSome := by
    intro ts₀ rs₀ hwk hfit hwf d
    have hok := Subst2.inst_okL (Γ := Γ) (ks' := []) hwk (witLacksB_sound hfit) hwf
    have k := Sig2.WK_subst hok s fk.1
    have w := Sig2.WF_subst hok s fk.1 fw.2.1
    have a := (subTW_exact lvl _ n).1 Γ s₂ _ d s₂k s₂w k w (Nat.le_max_left _ _)
      (Nat.le_max_right _ _)
    exact ⟨a, coeD_isSome (complSolver_ok lvl) s₂k s₂w k w a⟩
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
      exact tyWit_occ fw.2.1 hsub.toH.weak hi hocc (wits_tys hw i hi hty)
    have e₁ := inst_agree_occ (m := 0) fk.1 hts hrs
    have hfit : witLacksB Γ ks rs₀ = true := witLacksB_complete fun i hi L hk => by
      rw [hrs i hi L hk]; have := wo i hi; rw [hk] at this; exact this.2
    have hwk : witWKB Γ ks ts₀ rs₀ = true := by
      refine witWKB_of (fun i hi hk => ?_) (fun i hi L hk => ?_)
      · exact tyWit_wk (wits_tys hw i hi hk) s₂k
      · rw [hrs i hi L hk]; exact (rowWit_ok (hrow i hi L hk) s₂k s₂w).1
    obtain ⟨hc, hco⟩ := done ts₀ rs₀ hwk hfit
      (fun i hi L hk => by rw [hrs i hi L hk]; exact (rowWit_ok (hrow i hi L hk) s₂k s₂w).2)
      (by rw [e₁]; exact hsub.weak)
    have wo₀ : WitsOk Γ s₂ ks s ts₀ rs₀ := by
      intro i hi
      have := wo i hi
      cases hk : ks[i] with
      | ty => exact tyWit_wk (wits_tys hw i hi hk) s₂k
      | row L => rw [hk] at this; rw [hrs i hi L hk]; exact this
    exact ⟨ts₀, rs₀, by simp [matchAppTW, hw, hfit, hc], hwk,
      exactRowsB_complete (fun i hi L hk => by rw [hrs i hi L hk]; exact hrow i hi L hk),
      AppWits.unique fk.2 appW ⟨wo₀, n, by rw [e₁]; exact hsub.toH⟩ hd, hco⟩
  | none =>
    have hall' : allTyRooted ks s = false := by
      cases hall : allTyRooted ks s with
      | false => rfl
      | true =>
        obtain ⟨ts₀, rs₀, hw', -⟩ :=
          wits_agreeW fw.2.1 (tyRooted_of_all fw.2.1 hall) hrow hsub.toH.weak
        rw [hw] at hw'; cases hw'
    obtain ⟨F, hF, hfuel⟩ : ∃ F, complSolver lvl Γ ks [(.ex [] s, .ex [] s₂, false)] =
        genSolver F Γ ks [(.ex [] s, .ex [] s₂, false)] ∧
        exactFuel lvl ks [(.ex [] s, .ex [] s₂, false)] ≤ F := ⟨_, rfl, Nat.le_max_right _ _⟩
    obtain ⟨H, hH, dH⟩ := SubXWT.inst_fuel heP.weak hsubP.weak
    rw [hH] at hfuel
    have hokP : (s.subst (Subst2.inst ks.length 0 tsP rsP)).WK Γ := by
      rw [e₀]
      refine (Sig2.WF_inst (ts := ts) (rs := rs) (fun i hi => ?_) fk.1 fw.2.1).2
      have := wo i hi
      split
      · rename_i hk; rw [hk] at this; exact this
      · rename_i L hk; rw [hk] at this
        exact ⟨(rowWit_ok this.1 s₂k s₂w).1, (rowWit_ok this.1 s₂k s₂w).2, this.2⟩
    have hex : ASubXA Γ (H + 1) (.ex [] s₂) (.ex ks s) :=
      ⟨H, tsP, rsP, rfl, heP, dH.toH s₂k hokP⟩
    obtain ⟨⟨ts', rs'⟩, hm⟩ := Option.isSome_iff_exists.mp
      (matchG2_completeA (f := F) hex (Nat.le_succ_of_le hfuel))
    obtain ⟨he', n₁, d'⟩ := matchG2_soundX hm
    simp only [List.nil_append, List.length_nil] at he' d'
    have rsC := he'.rows_clean s₂k s₂w
    have hK := kcSub_inst (Δ := Γ) (ks := ks) (ks' := []) (rs := rs') he'.int
    have dC := SubXW.kcW d'
    simp only [List.nil_append, List.length_nil] at hK
    rw [Sig2.kc_subst hK, Sig2.kc_of_WK s₂k, Sig2.kc_of_WK fk.1, inst_rows_eq rsC] at dC
    have ag := ExactWitsW.er_agree heP.weak he' rfl rfl
    have dR := SubXWT.reheight hsubP.weak dC rfl (inst_er_eq ag rfl)
    have rowsOk' : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs' i).WK Γ ∧ (rs' i).WF Γ :=
      fun i hi L hk => by have := he' i hi; rw [hk] at this; exact rowWit_ok this.1 s₂k s₂w
    have hfit : witLacksB Γ ks rs' = true := witLacksB_complete fun i hi L hk => by
      have := he' i hi; rw [hk] at this; exact this.2.2
    have hwk : witWKB Γ ks (fun i => (ts' i).kc Γ) rs' = true :=
      witWKB_of (fun i _ _ => Ty.kc_WK _ _) (fun i hi L hk => (rowsOk' i hi L hk).1)
    obtain ⟨hc, hco⟩ := done _ rs' hwk hfit (fun i hi L hk => (rowsOk' i hi L hk).2) dR
    have hokB : witOkB Γ ks (fun i => (ts' i).kc Γ) rs' = true :=
      witOkB_of (fun i _ _ => Ty.kc_WK _ _) rowsOk'
    have hsv : complSolver lvl Γ ks [(.ex [] s, .ex [] s₂, false)] =
        some (fun i => (ts' i).kc Γ, rs') := by
      rw [hF]
      simp only [genSolver, Solver.guard, rawGenSolver, hall', Bool.false_eq_true, ite_false, hm,
        hokB, ite_true]
    have wo' : WitsOk Γ s₂ ks s (fun i => (ts' i).kc Γ) rs' := by
      intro i hi
      have := he' i hi
      cases hk : ks[i] with
      | ty => exact Ty.kc_WK _ _
      | row L => rw [hk] at this; exact ⟨this.1, this.2.2⟩
    exact ⟨fun i => (ts' i).kc Γ, rs', by simp [matchAppTW, hw, hsv, hfit, hc], hwk,
      exactRowsB_complete (fun i hi L hk => by have := he' i hi; rw [hk] at this; exact this.1),
      AppWits.unique fk.2 appW ⟨wo', n, dR.toH s₂k (Sig2.WK_subst
        (Subst2.inst_okL (Γ := Γ) (ks' := []) hwk (witLacksB_sound hfit)
          (fun i hi L hk => (rowsOk' i hi L hk).2)) s fk.1)⟩ hd, hco⟩

/-! ## The theorem -/

section Complete
variable {lvl : List Kind2 → Nat} {sv : SolverW} {R : SubRel} (H1 : SealCompleteFor lvl sv R)
  (H2 : AppCompleteFor lvl sv R)
include H1 H2

mutual
  theorem elabMD_complete : ∀ {C : Cx} {M : ModE2} {x : ASig2}, DeclM R C M x → CxOk C →
      ∃ e, elabMD lvl sv C M = some (x, e)
    | C, _, _, .path h, _ => by simp only [elabMD, h, Option.map_some]; exact ⟨_, rfl⟩
    | C, _, _, .struct d hc, hC => by
        obtain ⟨e₀, he₀⟩ := elabBsD_complete d hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h)) (.pack [] .rnil .rnil)
        have hk := (DeclBs.ok d hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h))).1
        obtain ⟨e', he'⟩ := finishM_complete (C := C) e₀ hk hc
        exact ⟨e', by simp only [elabMD, he₀, Option.bind_some]; exact he'⟩
    | C, _, _, .fct (rows := rows) (X := X) (S := S) (M := M) (ks := ks) (s := s) (x := x)
        hS d hr, hC => by
        have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
        have hC₂ : CxOk (C.fctBody rows ks X s) :=
          (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s })
            (elabS2_wk _ S _ hC₁.1 hS) (elabS2_wf joinFlexWF _ S _ hC₁ hS).2
        obtain ⟨e, he⟩ := elabMD_complete d hC₂
        have he' : elabMD lvl sv (((C.bind (rowKinds rows) (rows.map fun r => some r.1)).bind
            ks (anon ks.length)).push { name := some X, sig := s }) M = some (x, e) := he
        simp only [elabMD, hS, he', Option.bind_some, Sig2.rootsAllB_complete hr, ite_true]
        exact ⟨_, rfl⟩
    | C, _, _, .app (P₁ := P₁) (P₂ := P₂) (ks := ks) (s := s) (x := x) (s₂ := s₂) ts rs h₁ h₂
        hs₂k hsk hxk hR hw hd, hC => by
        obtain ⟨ts', rs', hma, hwk, hex, hcod, hco⟩ := H2 C.kinds s₂ ks s x ts rs hs₂k
          (Env2.resolve_wf hC.2 h₂) ⟨hsk, hxk⟩ (Env2.resolve_wf hC.2 h₁) hR hw hd
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hco
        simp only [elabMD, h₁, h₂, hma, Sig2.wkB_complete _ hs₂k, Sig2.wkB_complete _ hsk,
          ASig2.wkB_complete _ hxk, hwk, appDetB_iff.mpr hd, hex, Bool.and_self, ite_true, hc,
          Option.map_some, hcod]
        exact ⟨_, rfl⟩
    | C, _, _, .seal (M := M) (S := S) (x := x) (y := y) d hS hsub, hC => by
        obtain ⟨e, he⟩ := elabMD_complete d hC
        have hyk := elabS2_wk C S y hC.1 hS
        obtain ⟨hxk, hxw⟩ := DeclM.ok d hC
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
          (H1 C.kinds x y hxk hxw hyk (elabS2_wf joinFlexWF C S y hC hS) hsub)
        simp only [elabMD, he, hS, ASig2.wkB_complete _ hxk, ASig2.wkB_complete _ hyk,
          Bool.and_self, ite_true, hc, Option.map_some]
        exact ⟨_, rfl⟩
    | C, _, _, .ext d₁ d₂ h, hC => by
        obtain ⟨e₁, he₁⟩ := elabMD_complete d₁ hC
        obtain ⟨e₂, he₂⟩ := elabMD_complete d₂ hC
        have hw₁ := (DeclM.ok d₁ hC).2
        have hw₂ := (DeclM.ok d₂ hC).2
        obtain ⟨ks₁, r₁, ks₂, r₂, ks, R, rfl, rfl, rfl⟩ := ASig2.ext_str h
        obtain ⟨rfl, t, rfl, ht⟩ := ASig2.ext_shape h
        have la := (ASig2.left_wf (ks₂ := ks₂) hw₁.2).1
        have lb := (ASig2.right_wf (ks₁ := ks₁) hw₂.2).1
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
          (Tm.buildR_two (y₁ := .var 1) (y₂ := .var 0) la lb (fun p hp => List.mem_append.mp hp) ht)
        have hlen : (ks₂ ++ ks₁).length = ks₁.length + ks₂.length := by
          rw [List.length_append, Nat.add_comm]
        simp only [elabMD, he₁, he₂, h, hlen, ite_true, hbody, Option.map_some]
        exact ⟨_, rfl⟩
    | C, _, _, .over d₁ d₂ h, hC => by
        obtain ⟨e₁, he₁⟩ := elabMD_complete d₁ hC
        obtain ⟨e₂, he₂⟩ := elabMD_complete d₂ hC
        obtain ⟨hk₁, hw₁⟩ := DeclM.ok d₁ hC
        obtain ⟨hk₂, hw₂⟩ := DeclM.ok d₂ hC
        rw [ASig2.override, ASig2.overrideWith_eq] at h
        obtain ⟨raw, hraw, hcl⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ks₁, r₁, ks₂, r₂, ks, R, rfl, rfl, rfl⟩ := ASig2.overrideWith_str hraw
        obtain ⟨rfl, t, rfl, ht⟩ := ASig2.overrideWith_shape hraw
        have la := (ASig2.left_wf (ks₂ := ks₂) hw₁.2).1
        have lb := (ASig2.right_wf (ks₁ := ks₁) hw₂.2).1
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
          (Tm.buildR_two (y₁ := .var 1) (y₂ := .var 0) la lb
            (fun p hp => (List.mem_append.mp hp).imp id (fun h => (List.mem_filter.mp h).1)) ht)
        have hrawk := ASig2.overrideWith_wk (k := fun ks s => some (.ex ks s))
          (fun _ _ _ hs hy => by cases hy; exact hs) hk₁ hk₂ hraw
        have hlen : (ks₂ ++ ks₁).length = ks₁.length + ks₂.length := by
          rw [List.length_append, Nat.add_comm]
        obtain ⟨e', he'⟩ := finishM_complete (C := C)
          (repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body _) hrawk hcl
        simp only [elabMD, he₁, he₂, hraw, hlen, ite_true]
        exact ⟨e', Option.bind_eq_some_iff.mpr ⟨body, hbody, he'⟩⟩
    | C, _, _, .remove (p := p) (x := x) d h, hC => by
        obtain ⟨e₀, he₀⟩ := elabMD_complete d hC
        obtain ⟨hsk, hw⟩ := DeclM.ok d hC
        obtain ⟨ks, s⟩ := x
        simp only [ASig2.remove, Option.bind_eq_some_iff] at h
        obtain ⟨s', hs', hcl⟩ := h
        obtain ⟨t, ht⟩ := Tm.removePath2_complete p s s' (.var 0) hw.2 hs'
        obtain ⟨e', he'⟩ := finishM_complete (C := C)
          (repack1 ks.length e₀ t s'.tr) (Sig2.removePath_wk p s s' hsk hs') hcl
        simp only [elabMD, he₀, hs', ht, ite_true]
        exact ⟨e', he'⟩
    | C, _, _, .with_ d b h, hC => by
        obtain ⟨e₀, he₀⟩ := elabMD_complete d hC
        obtain ⟨hk, hw⟩ := DeclM.ok d hC
        obtain ⟨e₂, he₂⟩ := elabBsD_complete b hC hk hw.2 e₀
        obtain ⟨e', he'⟩ := finishM_complete (C := C) e₂ (DeclBs.ok b hC hk hw.2).1 h
        simp only [elabMD, he₀, he₂, Option.bind_some]
        exact ⟨e', he'⟩
  theorem elabBD_complete : ∀ {C : Cx} {B : BindE2} {x : ASig2}, DeclB R C B x → CxOk C →
      ∃ e, elabBD lvl sv C B = some (x, e)
    | _, _, _, .val h, _ => by simp only [elabBD, h, Option.map_some]; exact ⟨_, rfl⟩
    | _, _, _, .typ h, _ => by simp only [elabBD, h, Option.map_some]; exact ⟨_, rfl⟩
    | _, _, _, .module d ha, hC => by
        obtain ⟨e, he⟩ := elabMD_complete d hC
        simp only [elabBD, he, ha, Bool.false_eq_true, if_false]; exact ⟨_, rfl⟩
    | _, _, _, .sig h, _ => by simp only [elabBD, h, Option.map_some]; exact ⟨_, rfl⟩
    | _, _, _, .include d, hC => by simpa only [elabBD] using elabMD_complete d hC
    | _, _, _, .row h, _ => by simp only [elabBD, h]; exact ⟨_, rfl⟩
  theorem elabBsD_complete : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x : ASig2},
      DeclBs R C ks cur Bs x → CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) →
      (Sig2.str cur).WF (ks ++ C.kinds) → ∀ e₀, ∃ e, elabBsD lvl sv C ks cur e₀ Bs = some (x, e)
    | _, _, _, _, _, .nil, _, _, _, e₀ => ⟨e₀, by simp only [elabBsD]⟩
    | C, ks, cur, _, _, .cons (B := B) (kb := kb) (rB := rB) d hR b, hC, hk, hw, e₀ => by
        have hC' := hC.seqCx hk hw
        obtain ⟨eB, heB⟩ := elabBD_complete d hC'
        obtain ⟨hk', hw', lb, lc⟩ := seqRow_ok (DeclB.ok d hC') hk hw hR
        have heB' : elabBD lvl sv ((C.bind ks (anon ks.length)).push
            { name := none, sig := .str cur }) B = some (.ex kb (.str rB), eB) := heB
        obtain ⟨t, rfl, ht⟩ := seqRow_shape hR
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
          (Tm.buildR_two (y₁ := .var 0) (y₂ := .var 1) lb lc
            (fs := (cur.rename (· + kb.length)).fields.filter (·.1 ∉ rB.labels) ++ rB.fields) (t := t)
            (fun p hp => (List.mem_append.mp hp).symm.imp id (fun h => (List.mem_filter.mp h).1))
            (by rcases ht with h | h | h
                · exact .inl h
                · exact .inr (.inr h)
                · exact .inr (.inl h)))
        obtain ⟨e, he⟩ := elabBsD_complete b hC hk' hw' (repack2 ks.length kb.length e₀ eB body
            (Row2.ofFlat ((cur.rename (· + kb.length)).fields.filter (·.1 ∉ rB.labels) ++ rB.fields) t).tr)
        refine ⟨e, ?_⟩
        simp only [elabBsD, heB', hR]
        rw [hbody]
        exact he
end

end Complete

/-! ## The exact rules are the stratified ones, for `maxLv` -/

mutual
  theorem DeclM.strat : ∀ {C : Cx} {M : ModE2} {x : ASig2}, DeclM exactRel C M x →
      DeclM (stratRel maxLv) C M x
    | _, _, _, .path h => .path h
    | _, _, _, .struct d h => .struct (DeclBs.strat d) h
    | _, _, _, .fct hS d hr => .fct hS (DeclM.strat d) hr
    | _, _, _, .app ts rs h₁ h₂ a b c _ ⟨hw, n, hs⟩ hd =>
        .app ts rs h₁ h₂ a b c trivial ⟨hw, n, hs.strat⟩ hd
    | _, _, _, .seal d hS ⟨n, h⟩ => .seal (DeclM.strat d) hS ⟨n, h.strat⟩
    | _, _, _, .ext d₁ d₂ h => .ext (DeclM.strat d₁) (DeclM.strat d₂) h
    | _, _, _, .over d₁ d₂ h => .over (DeclM.strat d₁) (DeclM.strat d₂) h
    | _, _, _, .remove d h => .remove (DeclM.strat d) h
    | _, _, _, .with_ d b h => .with_ (DeclM.strat d) (DeclBs.strat b) h
  theorem DeclB.strat : ∀ {C : Cx} {B : BindE2} {x : ASig2}, DeclB exactRel C B x →
      DeclB (stratRel maxLv) C B x
    | _, _, _, .val h => .val h
    | _, _, _, .typ h => .typ h
    | _, _, _, .module d ha => .module (DeclM.strat d) ha
    | _, _, _, .sig h => .sig h
    | _, _, _, .include d => .include (DeclM.strat d)
    | _, _, _, .row h => .row h
  theorem DeclBs.strat : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x : ASig2},
      DeclBs exactRel C ks cur Bs x → DeclBs (stratRel maxLv) C ks cur Bs x
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons d h b => .cons (DeclB.strat d) h (DeclBs.strat b)
end

/-- **Elaboration is complete for the stratified rules**, in any well-formed context. -/
theorem elabMD_complete_strat (lvl : List Kind2 → Nat) {C : Cx} {M : ModE2} {x : ASig2}
    (d : DeclM (stratRel lvl) C M x) (hC : CxOk C) :
    ∃ e, elabMD lvl (complSolver lvl) C M = some (x, e) :=
  elabMD_complete (sealComplete_strat lvl) (appComplete_strat lvl) d hC

end RowModules
