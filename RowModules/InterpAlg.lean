import RowModules.InterpCoe
import RowModules.FingOfficial

/-!
# The checker with interpolated rows, for the elaborator (2026-12-23)

`Interp.alg`: application matching, and coercions along `leT`/`leAT`. Matching proposes the same
witnesses as before (`matchAppTW`): the rows of an application are exact, so there is nothing to
interpolate at the top. Only the comparison of the argument with the instantiated domain is new.
* `sealComplete`, `appComplete`: it does whatever the checker without interpolation does.
* `alg_fing`: on row-free signatures, its answers are F-ing's.
-/

open RowModules

namespace Interp

/-- Application matching. The levels do not restrict the witnesses (user decision, 2026-12-23). -/
def matchApp (Γ : Ctx2) (s : Sig2) (ks : List Kind2) (t : Sig2) :
    Option ((Nat → Ty) × (Nat → Tail2)) :=
  let check := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
    if witLacksB Γ ks w.2 && leT Γ s (t.subst (Subst2.inst ks.length 0 w.1 w.2)) then some w else none
  match wits ks s t with
  | some w => check w
  | none => (complSolver maxLv Γ ks [(.ex [] t, .ex [] s, false)]).bind check

theorem matchApp_check {Γ : Ctx2} {s t : Sig2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : matchApp Γ s ks t = some (ts, rs)) :
    witLacksB Γ ks rs = true ∧ leT Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true := by
  have key : ∀ w : (Nat → Ty) × (Nat → Tail2), (if witLacksB Γ ks w.2 &&
      leT Γ s (t.subst (Subst2.inst ks.length 0 w.1 w.2)) then some w else none) = some (ts, rs) →
      witLacksB Γ ks rs = true ∧ leT Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true := by
    intro w h
    split at h
    · rename_i hc
      rw [Option.some.inj h] at hc
      simpa only [Bool.and_eq_true] using hc
    · cases h
  unfold matchApp at h
  split at h
  · exact key _ h
  · obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.mp h
    exact key _ h

/-- It finds whatever matching without interpolation finds. -/
theorem matchApp_of {Γ : Ctx2} {s t : Sig2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : matchAppTW maxLv (complSolver maxLv) Γ s ks t = some (ts, rs)) :
    matchApp Γ s ks t = some (ts, rs) := by
  have key : ∀ ts₀ rs₀, (if witLacksB Γ ks rs₀ && subTD maxLv (complSolver maxLv) Γ s
      (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then some (ts₀, rs₀) else none) = some (ts, rs) →
      (if witLacksB Γ ks rs₀ && leT Γ s (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then
        some (ts₀, rs₀) else none) = some (ts, rs) := by
    intro ts₀ rs₀ h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rw [if_pos (by simp only [hc.1, leT_of_subTD hc.2, Bool.and_self])]
      exact h
    · cases h
  unfold matchAppTW at h
  unfold matchApp
  split at h
  · rename_i ts₀ rs₀ hw
    rw [hw]; exact key _ _ h
  · rename_i hw
    rw [hw]
    split at h
    · rename_i ts₀ rs₀ hs
      simp only [hs, Option.bind_some]; exact key _ _ h
    · cases h

/-- The official algorithm. -/
def alg : SubAlg where
  matchApp := matchApp
  coe := coeT
  coeA := coeAT
  sound h := ⟨witLacksB_sound (matchApp_check h).1, leT_sound (matchApp_check h).2⟩
  coe_typed := coeT_typed
  coeA_typed := coeAT_typed
  coeA_asub := coeAT_asub

/-! ## Completeness carries over -/

theorem sealComplete : SealCompleteFor alg (stratRel maxLv) := fun Γ x y xk xw yk yw ⟨n, d⟩ =>
  coeAT_isSome xk xw yk yw (leAT_of_asubTW
    ((subTW_exact maxLv _ n).2 Γ x y d.weak xk xw yk yw (Nat.le_max_left _ _) (Nat.le_max_right _ _)))

theorem appComplete_of {R : SubRel}
    (H : AppCompleteFor (stratAlg maxLv (complSolver maxLv)) R) : AppCompleteFor alg R := by
  intro Γ s₂ ks s x ts rs s₂k s₂w fk fw ha hw hd
  obtain ⟨ts', rs', hm, hwk, hex, e, -⟩ := H Γ s₂ ks s x ts rs s₂k s₂w fk fw ha hw hd
  have hm' := matchApp_of hm
  obtain ⟨hl, hle⟩ := matchApp_check hm'
  have hok := Subst2.inst_okL (Γ := Γ) (ks' := []) hwk (witLacksB_sound hl)
    (fun i hi L hk => (rowWit_ok (exactRowsB_sound hex hi hk) s₂k s₂w).2)
  exact ⟨ts', rs', hm', hwk, hex, e,
    coeT_isSome s₂k s₂w (Sig2.WK_subst hok s fk.1) (Sig2.WF_subst hok s fk.1 fw.2.1) hle⟩

theorem appComplete : AppCompleteFor alg (stratRel maxLv) := appComplete_of (appComplete_strat maxLv)

theorem sealComplete_rf : SealCompleteFor alg rfRel := fun Γ x y xk xw yk yw ⟨⟨n, d⟩, xf, yf, _, _⟩ =>
  sealComplete Γ x y xk xw yk yw ⟨n, d.stratRF maxLv xf yf⟩

theorem appComplete_rf : AppCompleteFor alg rfRel := appComplete_of (RowModules.appComplete_rf maxLv)

/-! ## On row-free signatures it is F-ing's subtyping -/

theorem fns_fing {K : Nat} : ∀ m₀ : LV K,
    (∀ Γ s t, s.WK Γ → s.WF Γ → s.RF → t.WK Γ → t.WF Γ → t.RF → (fns m₀).le Γ s t = true →
      FSub Γ s t) ∧
    ∀ Γ x y, x.WK Γ → x.WF Γ → x.RF → y.WK Γ → y.WF Γ → y.RF → (fns m₀).leA Γ x y = true →
      FASub Γ x y := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun Γ s t sk sw sf tk tw tf h => ?_, fun Γ x y xk xw xf yk yw yf h => ?_⟩
  · rw [fns] at h
    simp only [leS] at h
    split at h
    · rename_i e; subst e; exact FSub.refl s sw sf
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, ihA⟩ := ih ⟨muS maxLv K s t 1⟩ hm
    split at h
    · refine .str (FFields.of_all fun p hp => ?_)
      obtain ⟨s₁, hl, hle⟩ := (leR_spec h).2 p hp
      have o₁ := recFields_of sk sw sf _ (List.mem_of_lookup hl)
      have o₂ := recFields_of tk tw tf _ hp
      exact ⟨s₁, hl, ihS Γ _ _ o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 hle⟩
    · exact sf.elim
    · simp only [Bool.and_eq_true] at h
      exact .sig (ihA Γ _ _ sk sw sf tk tw tf h.1) (ihA Γ _ _ tk tw tf sk sw sf h.2)
    · rename_i ks s₀ x ks' s' x' _
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      have gd := firstOk_good tk.1 tw.2.1 hw
      have hc := (firstOk_spec hw).1
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨-, hd⟩, hx⟩ := hc
      obtain ⟨e₁, e₂⟩ := RF_subst_rows (ks := ks) (m := ks'.length) (ts := w.1)
        (rs := w.2) (rs' := noRows)
      rw [e₁ s₀ sf.2.1] at hd
      rw [e₂ x sf.2.2] at hx
      have hw' := allTy_wk sf.1 gd.1
      have hok := inst_ok_ty (Γ := Γ) (ks' := ks') sf.1 hw'
      exact .fct _ hw'
        (ihS _ _ _ tk.1 tw.2.1 tf.2.1 (Sig2.WK_subst hok s₀ sk.1)
          (Sig2.WF_subst hok s₀ sk.1 sw.2.1) (Sig2.RF_subst _ s₀ sf.2.1) hd)
        (ihA _ _ _ (ASig2.WK_subst hok x sk.2) (ASig2.WF_subst hok x sk.2 sw.2.2)
          (ASig2.RF_subst _ x sf.2.2) tk.2 tw.2.2 tf.2.2 hx)
    · cases h
  · rw [fns] at h
    simp only [leAS] at h
    split at h
    · rename_i e; have e := beqA_eq e; subst e
      exact FASub.refl x xw xf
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
    have hd := hc.2
    obtain ⟨e₁, -⟩ := RF_subst_rows (ks := ks') (m := ks.length) (ts := w.1)
      (rs := w.2) (rs' := noRows)
    rw [e₁ s' yf.2] at hd
    have hw' := allTy_wk yf.1 gd.1
    have hok := inst_ok_ty (Γ := Γ) (ks' := ks) yf.1 hw'
    exact .ex _ hw' (ihS _ _ _ xk xw.2 xf.2 (Sig2.WK_subst hok s' yk)
      (Sig2.WF_subst hok s' yk yw.2) (Sig2.RF_subst _ s' yf.2) hd)

/-- A coercion exists only where the checker accepts. -/
theorem coeAT_leAT {Γ : Ctx2} {x y : ASig2} {c : Tm} (h : coeAT Γ x y = some c) :
    leAT Γ x y = true := by
  simp only [coeAT] at h
  rw [cfns] at h
  simp only [cAS] at h
  simp only [leAT]
  rw [fns]
  simp only [leAS]
  split at h
  · rename_i e; simp [e]
  rename_i hne
  split at h
  case isFalse => cases h
  rename_i hm
  simp only [hne, hm, ite_false, dite_true, Bool.false_eq_true]
  obtain ⟨ks, s⟩ := x
  obtain ⟨ks', s'⟩ := y
  simp only at h
  split at h
  · cases h
  · rename_i ts rs hp
    exact Option.isSome_iff_exists.mpr ⟨_, (Option.filter_eq_some_iff.mp hp).1⟩

theorem alg_fing : alg.Fing where
  app h k w f k' w' f' := (fns_fing _).1 _ _ _ k w f k' w' f' (matchApp_check h).2
  sealing h k w f k' w' f' := (fns_fing _).2 _ _ _ k w f k' w' f' (coeAT_leAT h)

end Interp
