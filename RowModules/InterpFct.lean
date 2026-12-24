import RowModules.InterpMonoComplete
import RowModules.InterpRows
import RowModules.RowsMono

/-!
# Functors with row parameters, abstract results and sealing: completeness for `Sub2` (2026-12-23)

The fragment: the bodies have no binders inside (`Sig2.Mono`), and what matching has to find occurs, if a
row, only as record tails reached through record fields (`RowFO`), any number of times, and, if a type,
rooted (`TyRooted`). Everything is well-kinded and well-formed. On it, the official checker accepts
**every** pair that the specification's `Sub2` relates, whatever witnesses the derivation uses:
* `leAT_ex_complete`: `∃kx. Σ ≤ ∃ky. Σ'` (sealing). Nothing is demanded of the hidden rows, so the
  empty ones do.
* `leT_fct_complete`: `∀ks. Σ → ∃kx. C ≤ ∀ks'. Σ' → ∃ky. C'`.
* `leT_trans_fct`, `leAT_trans_ex`: so what it accepts is transitive there, through any middle.

Neither the exact remainder nor D8's largest row is enough for (fct) (`LevelLimit` in
`D8ProbeTests.lean`, `FctTest` below).

**Abstract results.** A demand on a row may mention the types `ky` that the result hides. Type
components are equal along subtyping, so the types behind `ky` are found in the argument's own fields
(`own_ok`: they are below every row that fits), before anything is interpolated. The rows cannot mention
the left result's binders `kx`; the interpolant does not, as it mentions only what both sides do
(`Sig2.Free`).
-/

open RowModules

namespace Interp

/-! ## Preliminaries -/

mutual
  theorem Sig2.recDepth_le_ssz : ∀ s : Sig2, s.recDepth ≤ s.ssz
    | .str r => by simp only [Sig2.recDepth, Sig2.ssz]; have := Row2.recDepth_le_ssz r; omega
    | .val _ | .typ _ | .sig _ | .rcomp _ | .fct _ _ _ => by simp [Sig2.recDepth]
  theorem Row2.recDepth_le_ssz : ∀ r : Row2, r.recDepth ≤ r.ssz
    | .nil => by simp [Row2.recDepth]
    | .cons _ s r => by
        simp only [Row2.recDepth, Row2.ssz]
        have := Sig2.recDepth_le_ssz s; have := Row2.recDepth_le_ssz r; omega
    | .tail (.var _) => by simp [Row2.recDepth]
    | .tail (.nest r) => by
        simp only [Row2.recDepth, Row2.ssz, Tail2.ssz]; have := Row2.recDepth_le_ssz r; omega
end

theorem Subst2.lift_zero (σ : Subst2) : (σ.lift 0).Eqv σ := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Subst2.lift, Subst.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero, Ty.shift, Nat.add_zero]
    rw [Ty.rename_eq_subst]; exact Ty.subst_var _
  · simp only [Subst2.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero, Tail2.shift, Nat.add_zero]
    rw [Tail2.rename_eq_subst]; exact Tail2.subst_id _

theorem ex_subst (C : Sig2) (σ : Subst2) : (ASig2.ex [] C).subst σ = .ex [] (C.subst σ) := by
  simp only [ASig2.subst, List.length_nil]
  rw [Sig2.subst_ext (Subst2.lift_zero σ)]

/-- An instance stays without binders. -/
theorem Mono_subst {s : Sig2} (h : s.Mono) : ∀ {σ : Subst2} {Δ : Ctx2}, (s.subst σ).WF Δ →
    (∀ i, ∀ p ∈ (σ.row i).fields, p.2.Mono) → (s.subst σ).Mono := by
  induction h with
  | val => exact fun _ _ => .val
  | typ => exact fun _ _ => .typ
  | @str r _ _ ih =>
    intro σ Δ wf hσ
    refine .str wf.1.1 fun p hp => ?_
    have hw := Row2.WF_of_fields (r := r.subst σ) wf.2.2 p hp
    rw [Row2.subst_fields] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ih q hq hw hσ
    · cases ht : r.tailVar with
      | none => rw [ht] at hp; cases hp
      | some j => rw [ht] at hp; exact hσ j p hp
  | @fct s t _ _ h₁ h₂ =>
    intro σ Δ wf hσ
    have e : (Sig2.fct [] s (.ex [] t)).subst σ = .fct [] (s.subst σ) (.ex [] (t.subst σ)) := by
      simp only [Sig2.subst, List.length_nil]
      rw [Sig2.subst_ext (Subst2.lift_zero σ), ASig2.subst_ext (Subst2.lift_zero σ), ex_subst]
    rw [e] at wf ⊢
    exact .fct (h₁ wf.2.1 hσ) (h₂ wf.2.2.2 hσ)

/-! ## The checker for smaller problems, without binders -/

theorem fns_le_mono {K : Nat} {m₀ : LV K} {Γ : Ctx2} {a b : Sig2}
    (hm : LexF (K + 2) (muS maxLv K a b 1) m₀.v) (ha : a.Mono) (hb : b.Mono) (ak : a.WK Γ)
    (aw : a.WF Γ) (bk : b.WK Γ) (bw : b.WF Γ) (at_ : a.tl maxLv ≤ K) (bt : b.tl maxLv ≤ K)
    (h : Sub2 Γ a b) : (fns m₀).le Γ a b = true := by
  obtain ⟨n, d⟩ := exact_of_mono _ (Nat.le_refl _) ha hb h
  exact (fns_of_subTW (⟨muS maxLv K a b 1⟩ : LV K)).1 Γ a b rfl
    ((subTW_exact maxLv K n).1 Γ a b d.strat.weak ak aw bk bw at_ bt) m₀ hm

/-! ## The interpolating candidate -/

/-- An interpolated witness that passes the checks is accepted, unless an earlier one is. -/
theorem firstOk_of_itp {itp : Option Wit → Option Wit} {Δ : Ctx2} {ks : List Kind2} {w₀ : Option Wit}
    {probs : List Prob} {p : Wit → Bool}
    (hp : ∀ w w', sameWit ks.length w w' = true → p w = p w') {w : Wit}
    (hr : ks.any Kind2.isRow = true)
    (h : itp (w₀.orElse fun _ => complSolver maxLv Δ ks probs) = some w)
    (hk : witOkB Δ ks w.1 w.2 = true) (hw : p w = true) :
    (firstOk itp Δ ks w₀ probs p).isSome := by
  cases h₀ : w₀.filter p with
  | some w' => simp only [firstOk, h₀, Option.isSome_some]
  | none =>
    cases hs : (complSolver maxLv Δ ks probs).filter
        (fun w => !(w₀.any (sameWit ks.length w)) && p w) with
    | some w' => simp only [firstOk, h₀, hs, Option.isSome_some]
    | none =>
      -- an earlier equal candidate would have been accepted
      have n₀ : w₀.any (sameWit ks.length w) = false := by
        cases w₀ with
        | none => rfl
        | some w' =>
          cases e : sameWit ks.length w w' with
          | false => simpa using e
          | true => rw [hp _ _ e] at hw; simp [Option.filter, hw] at h₀
      have n₁ : (complSolver maxLv Δ ks probs).any (sameWit ks.length w) = false := by
        cases hc : complSolver maxLv Δ ks probs with
        | none => rfl
        | some w' =>
          cases e : sameWit ks.length w w' with
          | false => simpa using e
          | true =>
            rw [hc] at hs
            have hw' := hw
            rw [hp _ _ e] at hw'
            have n₂ : w₀.any (sameWit ks.length w') = false := by
              cases w₀ with
              | none => rfl
              | some w'' =>
                cases e' : sameWit ks.length w' w'' with
                | false => simpa using e'
                | true => rw [hp _ _ e'] at hw'; simp [Option.filter, hw'] at h₀
            simp [Option.filter, hw', n₂] at hs
      have hf : (itp (w₀.orElse fun _ => complSolver maxLv Δ ks probs)).filter (fun w =>
            witOkB Δ ks w.1 w.2 && !(w₀.any (sameWit ks.length w)) &&
              !((complSolver maxLv Δ ks probs).any (sameWit ks.length w)) && p w) = some w := by
        rw [h]
        simp only [Option.filter, hk, n₀, n₁, hw, Bool.not_false, Bool.and_self, ite_true]
      simp only [firstOk, h₀, hs, hr, Bool.not_true, Bool.false_eq_true, ite_false, hf,
        Option.isSome_some]

theorem mapM_rows' {ks : List Kind2} {g : Nat → RowK → Option Tail2}
    (h : ∀ i (hi : i < ks.length) L, ks[i] = .row L → ∃ w, g i L = some w) :
    ∃ rsL, ((List.range ks.length).mapM fun i => match (ks[i]? : Option Kind2) with
        | some (.row K) => g i K
        | _ => some (.var 0)) = some rsL ∧
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → g i L = some (rsL.getD i (.var 0))) ∧
      ∀ i, (∀ L, ks[i]? ≠ some (.row L)) → rsL.getD i (.var 0) = .var 0 := by
  obtain ⟨rsL, hL⟩ := Option.isSome_iff_exists.mp (List.mapM_isSome_of (l := List.range ks.length)
    (f := fun i => match (ks[i]? : Option Kind2) with
      | some (.row K) => g i K
      | _ => some (.var 0)) (fun i hi => by
      have hi' := List.mem_range.mp hi
      simp only [List.getElem?_eq_getElem hi']
      cases hk : ks[i] with
      | ty => rfl
      | row L => obtain ⟨w, e⟩ := h i hi' L hk; simp only [e, Option.isSome_some]))
  obtain ⟨hlen, hpt⟩ := List.mapM_option_spec _ _ _ hL
  rw [List.length_range] at hlen
  refine ⟨rsL, hL, fun i hi L hk => ?_, fun i hn => ?_⟩
  · obtain ⟨hi', e⟩ := hpt i (by simpa using hi)
    simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, e]
  · by_cases hi : i < ks.length
    · obtain ⟨hi', e⟩ := hpt i (by simpa using hi)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      cases hk : ks[i] with
      | ty =>
        simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at e
        exact (Option.some.inj e).symm
      | row L => exact absurd (by rw [List.getElem?_eq_getElem hi, hk]) (hn L)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

/-- What the collection finds for the problems of (fct). -/
theorem collectAll_fct {n f : Nat} {C C' s s' : Sig2} (fs : s.RowFO n) (fC : C.RowFO n) :
    collectAll n (f + 1) false [(.ex [] C, .ex [] C', true), (.ex [] s, .ex [] s', false)] =
        collectS n f 0 0 true C C' ∧
      collectAll n (f + 1) true [(.ex [] C, .ex [] C', true), (.ex [] s, .ex [] s', false)] =
        collectS n f 0 0 true s s' := by
  constructor <;>
    simp [collectAll, collectA, collectS_neg n f 0 _ _ fs, collectS_neg n f 0 _ _ fC]

theorem lvlWitsB_of_lv {Δ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2} (h : WitFits Δ ks rs)
    (hb : ∀ i (hi : i < ks.length), ks[i] = .ty → (rs i).bn = 0) : lvlWitsB maxLv ks rs = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => simp [hb i hi' hk]
  | row L => simpa using h.lv.lvW i hi' L hk

/-! ## Rows of an abstract signature -/

/-- No fields and no tail. -/
def nilRows : Nat → Tail2 := fun _ => .nest .nil

theorem nil_fits (Δ : Ctx2) (K : RowK) : (Tail2.nest .nil).FitsK Δ K :=
  ⟨⟨List.nodup_nil, by simp [Tail2.labels, Tail2.fields, Row2.fields],
    by simp [Tail2.labels, Tail2.fields, Row2.fields], fun _ h => by simp [Tail2.tailVar, Row2.tailVar] at h⟩,
    trivial⟩

/-- Nothing is demanded of the rows of an abstract signature that matching has to find: the empty ones
do whenever any do. -/
theorem drop_rows {Δ : Ctx2} {ky : List Kind2} {b : Sig2} (fo : b.RowFO ky.length) (m : Nat)
    (ts : Nat → Ty) (rs : Nat → Tail2) :
    Sub2 Δ (b.subst (Subst2.inst ky.length m ts rs)) (b.subst (Subst2.inst ky.length m ts nilRows)) := by
  rw [← Sig2.rename_lift_inst ky.length m ts rs b, ← Sig2.rename_lift_inst ky.length m ts nilRows b]
  refine Sig2.mono_FO (rs := rs) (rs' := nilRows) (fun j _ => ⟨fun p hp => ?_, .inl rfl⟩)
    _ (Sig2.RowFO_rename fo)
  simp [nilRows, Tail2.fields, Row2.fields] at hp

/-- An instance of a well-formed signature without binders, by good rows. -/
theorem good_inst {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (tk : ∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK (ks' ++ Γ))
    (fit : WitLacks (ks' ++ Γ) ks rs)
    (ok : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK (ks' ++ Γ) ∧ (rs i).WF (ks' ++ Γ))
    (fm : ∀ i, ∀ p ∈ (rs i).fields, p.2.Mono) {t : Sig2} (mt : t.Mono) (k : t.WK (ks ++ Γ))
    (w : t.WF (ks ++ Γ)) :
    (t.subst (Subst2.inst ks.length ks'.length ts rs)).Mono ∧
      (t.subst (Subst2.inst ks.length ks'.length ts rs)).WK (ks' ++ Γ) ∧
      (t.subst (Subst2.inst ks.length ks'.length ts rs)).WF (ks' ++ Γ) := by
  have hok := Subst2.inst_okL (Γ := Γ) (ks' := ks')
    (witWKB_of tk fun i hi L hk => (ok i hi L hk).1) fit (fun i hi L hk => (ok i hi L hk).2)
  have wf := Sig2.WF_subst hok t k w
  refine ⟨Mono_subst mt wf fun i p hp => ?_, Sig2.WK_subst hok t k, wf⟩
  simp only [Subst2.inst] at hp
  split at hp
  · exact fm i p hp
  · simp [Tail2.fields] at hp

/-! ## Rule (∃), and sealing -/

/-- The checker accepts whatever matching an abstract signature allows, if it does so for the bodies, once
types are found and the hidden rows are empty (`child`). -/
theorem fns_leA_ex' {K : Nat} {m₀ : LV K} {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2}
    (hm : LexF (K + 2) (muA maxLv K (.ex kx a) (.ex ky b)) m₀.v)
    (child : ∀ ts : Nat → Ty,
      LexF (K + 2) (muS maxLv K a (b.subst (Subst2.inst ky.length kx.length ts nilRows)) 1)
        (muA maxLv K (.ex kx a) (.ex ky b)) →
      (b.subst (Subst2.inst ky.length kx.length ts nilRows)).WK (kx ++ Γ) →
      (b.subst (Subst2.inst ky.length kx.length ts nilRows)).WF (kx ++ Γ) →
      a.tl maxLv ≤ K → (b.subst (Subst2.inst ky.length kx.length ts nilRows)).tl maxLv ≤ K →
      Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts nilRows)) →
      (fns (⟨muA maxLv K (.ex kx a) (.ex ky b)⟩ : LV K)).le (kx ++ Γ) a
        (b.subst (Subst2.inst ky.length kx.length ts nilRows)) = true)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (hty : TyRooted ky b) (fo : b.RowFO ky.length) (at_ : (ASig2.ex kx a).tl maxLv ≤ K)
    (bt : (ASig2.ex ky b).tl maxLv ≤ K) (h : ASub2 Γ (.ex kx a) (.ex ky b)) :
    (fns m₀).leA Γ (.ex kx a) (.ex ky b) = true := by
  rw [fns]
  simp only [leAS]
  split
  · rfl
  generalize hmm : (⟨muA maxLv K (.ex kx a) (.ex ky b)⟩ : LV K) = mm
  obtain ⟨_, h⟩ := h
  cases h with
  | ex ts rs hw d =>
  have hd : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs)) := ⟨_, d⟩
  obtain ⟨ts₀, rs₀, hw₀, hts⟩ := wits_of_sub (m := kx.length) bw.2 bw.1 hty aw hd.choose_spec
  have tk := (wits_ok hw₀ ak aw).1
  let p : Wit → Bool := fun w => witFitsB (kx ++ Γ) ky w.2 &&
    (fns mm).le (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length w.1 w.2))
  let B := b.subst (Subst2.inst ky.length kx.length ts₀ nilRows)
  -- with the types found by lookup, any rows can be dropped
  have e : ∀ rs₂, (∀ i (hi : i < ky.length) L, ky[i] = .row L → rs₂ i = nilRows i) →
      b.subst (Subst2.inst ky.length kx.length ts₀ rs₂) = B := fun rs₂ h =>
    (inst_agree (Γ := Γ) (fun _ _ _ => rfl) h).1 b bk
  have drop : Sub2 (kx ++ Γ) a B := by
    have := Sub2.trans hd (drop_rows (Δ := kx ++ Γ) fo kx.length ts rs)
    rwa [← (inst_agree (Γ := Γ) (rs := nilRows) hts fun _ _ _ _ => rfl).1 b bk] at this
  have hok := Subst2.inst_okL (Γ := Γ) (ks' := kx) (rs := nilRows)
    (witWKB_of tk fun _ _ _ _ => trivial) (fun i hi L hk => (nil_fits _ L).1) (fun _ _ _ _ => trivial)
  have Bk : B.WK (kx ++ Γ) := Sig2.WK_subst hok b bk
  have Bw : B.WF (kx ++ Γ) := Sig2.WF_subst hok b bk bw.2
  have acc : ∀ w : Wit, WitFits (kx ++ Γ) ky w.2 → lvlWitsB maxLv ky w.2 = true →
      b.subst (Subst2.inst ky.length kx.length w.1 w.2) = B → p w = true := by
    intro w fit lvB eB
    have t₁ := ex_child_tl (ks := kx) (ts := w.1) lvB bt
    have dD := dec_ex (K := K) (ks := kx) (s := a) (ts := w.1) lvB bt
    have aT : a.tl maxLv ≤ K := by simp only [ASig2.tl] at at_; omega
    simp only [p, Bool.and_eq_true]
    rw [eB] at t₁ dD ⊢
    exact ⟨witFitsB_complete fit, hmm ▸ child ts₀ dD Bk Bw aT t₁ drop⟩
  have hp : ∀ w w', sameWit ky.length w w' = true → p w = p w' := fun w w' e => by
    simp only [p, sameWit_inst e, sameWit_fits e]
  show (firstOk _ (kx ++ Γ) ky (wits ky a b) (exProbs kx ky a b) p).isSome = true
  cases hr : ky.any Kind2.isRow with
  | false =>
    have noRow : ∀ i (hi : i < ky.length) L, ky[i] = .row L → False := fun i hi L hk => by
      have := List.any_eq_false.mp hr _ (List.getElem_mem hi)
      rw [hk] at this; exact this rfl
    exact firstOk_of hp (.inl hw₀) (acc _ (fun i hi L hk => (noRow i hi L hk).elim)
      (lvlWitsB_of (rs := rs₀) hw₀ (fun _ _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim)
      (e rs₀ fun i hi L hk => (noRow i hi L hk).elim))
  | true =>
    have fo₁ : (b.rename (Ren.lift (· + kx.length) ky.length)).RowFO ky.length := Sig2.RowFO_rename fo
    obtain ⟨rsL, hL, row, other⟩ := mapM_rows' (ks := ky)
      (g := fun i L => rowOf (fun l => (fns mm).interp L.lv (kx ++ Γ) (kx ++ Γ)
        (boundsOf (collectAll ky.length (probFuel (exProbs kx ky a b)) true (exProbs kx ky a b)) i l)
        (boundsOf ([], []) i l)) i ([], [])) (fun _ _ _ _ => ⟨_, rfl⟩)
    have rows : ∀ i (hi : i < ky.length) L, ky[i] = .row L → rsL.getD i (.var 0) = nilRows i :=
      fun i hi L hk => (Option.some.inj (row i hi L hk)).symm
    have fit : WitFits (kx ++ Γ) ky fun i => rsL.getD i (.var 0) := fun i hi L hk => by
      simp only; rw [rows i hi L hk]; exact nil_fits _ L
    have up : collectAll ky.length (probFuel (exProbs kx ky a b)) false (exProbs kx ky a b) =
        ([], []) := by
      simp only [exProbs, probFuel, collectAll, List.foldl_cons, List.foldl_nil, collectA, bne_self_eq_false,
        List.length_nil, Nat.add_zero]
      rw [collectS_neg _ _ _ _ _ fo₁]; rfl
    refine firstOk_of_itp (w := (ts₀, fun i => rsL.getD i (.var 0))) hp hr ?_ ?_ (acc _ fit
      (lvlWitsB_of_lv fit fun i hi hk => ?_) (e _ rows))
    · simp only [hw₀]
      unfold solveI
      rw [up]
      exact Option.map_eq_some_iff.mpr ⟨rsL, hL, rfl⟩
    · exact witOkB_of tk fun i hi L hk => by
        simp only; rw [rows i hi L hk]; exact ⟨trivial, trivial⟩
    · simp only
      rw [other i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl

/-- Without binders in the bodies. -/
theorem fns_leA_ex {K : Nat} {m₀ : LV K} {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2}
    (hm : LexF (K + 2) (muA maxLv K (.ex kx a) (.ex ky b)) m₀.v) (ha : a.Mono) (hb : b.Mono)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (hty : TyRooted ky b) (fo : b.RowFO ky.length) (at_ : (ASig2.ex kx a).tl maxLv ≤ K)
    (bt : (ASig2.ex ky b).tl maxLv ≤ K) (h : ASub2 Γ (.ex kx a) (.ex ky b)) :
    (fns m₀).leA Γ (.ex kx a) (.ex ky b) = true :=
  fns_leA_ex' hm (fun ts hd Bk Bw at' bt' d => fns_le_mono hd ha (Mono_subst hb Bw fun i p hp => by
    simp only [Subst2.inst] at hp
    split at hp <;> simp [nilRows, Tail2.fields, Row2.fields] at hp) ak aw Bk Bw at' bt' d)
    ak aw bk bw hty fo at_ bt h

/-- The rows for matching an abstract signature: the checker finds some, and what it finds has no binders
inside. -/
theorem ex_pick {K : Nat} {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {mm : LV K}
    (hmm : (⟨muA maxLv K (.ex kx a) (.ex ky b)⟩ : LV K) = mm) (ha : a.Mono) (hb : b.Mono)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (hty : TyRooted ky b) (at_ : (ASig2.ex kx a).tl maxLv ≤ K)
    (bt : (ASig2.ex ky b).tl maxLv ≤ K) (h : ASub2 Γ (.ex kx a) (.ex ky b)) :
    let r := firstOk (fun w => solveI (fns mm) (kx ++ Γ) ky (exProbs kx ky a b) (w.map (·.1))) (kx ++ Γ) ky
      (wits ky a b) (exProbs kx ky a b) fun w => witFitsB (kx ++ Γ) ky w.2 &&
        (fns mm).le (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length w.1 w.2))
    r.isSome = true ∧ ∀ w, r = some w → RowsMono ky w.2 := by
  intro r
  obtain ⟨_, h⟩ := h
  cases h with
  | ex ts rs hw d =>
  have hd : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts rs)) := ⟨_, d⟩
  obtain ⟨ts₀, rs₀, hw₀, hts⟩ := wits_of_sub (m := kx.length) bw.2 bw.1 hty aw hd.choose_spec
  have tk := (wits_ok hw₀ ak aw).1
  let p : Wit → Bool := fun w => witFitsB (kx ++ Γ) ky w.2 &&
    (fns mm).le (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length w.1 w.2))
  have aT : a.tl maxLv ≤ K := by simp only [ASig2.tl] at at_; omega
  have acc : ∀ w : Wit, WitFits (kx ++ Γ) ky w.2 → lvlWitsB maxLv ky w.2 = true →
      (∀ i (hi : i < ky.length) L, ky[i] = .row L → (w.2 i).WK (kx ++ Γ) ∧ (w.2 i).WF (kx ++ Γ)) →
      (∀ i, ∀ p ∈ (w.2 i).fields, p.2.Mono) → (∀ i (hi : i < ky.length), ky[i] = .ty → (w.1 i).WK (kx ++ Γ)) →
      Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length w.1 w.2)) → p w = true := by
    intro w fit lvB ok fm tk' d'
    have dD := dec_ex (K := K) (ks := kx) (s := a) (ts := w.1) lvB bt
    obtain ⟨m₁, k₁, w₁⟩ := good_inst tk' fit.lacks ok fm hb bk bw.2
    simp only [p, Bool.and_eq_true]
    exact ⟨witFitsB_complete fit, fns_le_mono (by rw [← hmm]; exact dD) ha m₁ ak aw k₁ w₁ aT
      (ex_child_tl (ks := kx) (ts := w.1) lvB bt) d'⟩
  have hp : ∀ w w', sameWit ky.length w w' = true → p w = p w' := fun w w' e => by
    simp only [p, sameWit_inst e, sameWit_fits e]
  show (firstOk _ (kx ++ Γ) ky (wits ky a b) (exProbs kx ky a b) p).isSome = true ∧
    ∀ w, firstOk _ (kx ++ Γ) ky (wits ky a b) (exProbs kx ky a b) p = some w → RowsMono ky w.2
  have first := fun w (h : wits ky a b = some w) => wits_rowsMono h ha
  have second := fun w (h : complSolver maxLv (kx ++ Γ) ky (exProbs kx ky a b) = some w) =>
    complSolver_ex_mono h hty ha
  -- instances agree when rows and types do
  have agree : ∀ {ts₁ rs₁ ts₂ rs₂}, (∀ i (hi : i < ky.length), ky[i] = .ty → ts₁ i = ts₂ i) →
      (∀ i (hi : i < ky.length) L, ky[i] = .row L → rs₁ i = rs₂ i) →
      b.subst (Subst2.inst ky.length kx.length ts₁ rs₁) = b.subst (Subst2.inst ky.length kx.length ts₂ rs₂) :=
    fun h₁ h₂ => (inst_agree (Γ := Γ) h₁ h₂).1 b bk
  cases hr : ky.any Kind2.isRow with
  | false =>
    have noRow : ∀ i (hi : i < ky.length) L, ky[i] = .row L → False := fun i hi L hk => by
      have := List.any_eq_false.mp hr _ (List.getElem_mem hi)
      rw [hk] at this; exact this rfl
    have e₁ := agree (ts₁ := ts₀) (rs₁ := fun _ => .var 0) (ts₂ := ts) (rs₂ := rs) hts
      fun i hi L hk => (noRow i hi L hk).elim
    have e₂ := agree (ts₁ := ts₀) (rs₁ := rs₀) (ts₂ := ts₀) (rs₂ := fun _ => .var 0) (fun _ _ _ => rfl)
      fun i hi L hk => (noRow i hi L hk).elim
    have lvB : lvlWitsB maxLv ky rs₀ = true :=
      lvlWitsB_of (rs := rs₀) hw₀ (fun _ _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim
    have hB : p (ts₀, rs₀) = true := by
      have dD := dec_ex (K := K) (ks := kx) (s := a) (ts := ts₀) lvB bt
      have t₁ := ex_child_tl (ks := kx) (ts := ts₀) lvB bt
      obtain ⟨m₁, k₁, w₁⟩ := good_inst (rs := fun _ => .var 0) tk (fun i hi L hk => (noRow i hi L hk).elim)
        (fun i hi L hk => (noRow i hi L hk).elim) (fun _ _ h => by simp [Tail2.fields] at h) hb bk bw.2
      simp only [p, Bool.and_eq_true]
      rw [e₂] at dD t₁ ⊢
      exact ⟨witFitsB_complete fun i hi L hk => (noRow i hi L hk).elim,
        fns_le_mono (by rw [← hmm]; exact dD) ha m₁ ak aw k₁ w₁ aT t₁ (by rw [e₁]; exact hd)⟩
    exact ⟨firstOk_of hp (.inl hw₀) hB, fun w => firstOk_mono first second fun h => by rw [hr] at h; cases h⟩
  | true =>
    let b₁ := b.rename (Ren.lift (· + kx.length) ky.length)
    have hsh : Ctx2.RenOk (· + kx.length) Γ (kx ++ Γ) := renOk_shift kx Γ
    let cs : List Con := [(b₁, a, false)]
    obtain ⟨f, hf, hs⟩ : ∃ f, probFuel (cs.map Con.prob) = f + 1 ∧ b₁.ssz < f := by
      refine ⟨_, rfl, ?_⟩
      simp only [cs, Con.prob, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ASig2.ssz]
      omega
    have d₁ : Sub2 (kx ++ Γ) a (b₁.subst (Subst2.inst ky.length 0 ts rs)) := by
      rw [Sig2.rename_lift_inst]; exact hd
    have sr₁ : b₁.RootsAll ky := Sig2.RootsAll_rename _ bw.1
    obtain ⟨sol, core⟩ := rows_core (cs := cs) (f := f)
      (h := fun n j l => (fns mm).interp n (kx ++ Γ) (kx ++ Γ)
        (boundsOf (collectAll ky.length (f + 1) true (cs.map Con.prob)) j l)
        (boundsOf (collectAll ky.length (f + 1) false (cs.map Con.prob)) j l))
      (rs := rs) (ts := ts) hw
      (fun c hc => by
        simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact ⟨Mono_rename hb _, ha, Sig2.WF_rename (hsh.lift ky) b bw.2, ak, aw, hs, d₁⟩)
      (fun j hj L hk => by
        obtain ⟨r, r', hr, ht⟩ := rch_root (Mono_rename hb _) (sr₁ j hj (by rw [hk]; rfl)) d₁
        exact ⟨_, List.mem_cons_self .., false, r, r', hr, rfl, ht⟩)
      (fun n j l nA nU mA mU l' => interp_eq_midL mm nA nU mA mU l')
    obtain ⟨rsL, hL, row, other⟩ := mapM_rows' (ks := ky)
      (g := fun i L => rowOf (fun l => (fns mm).interp L.lv (kx ++ Γ) (kx ++ Γ)
        (boundsOf (collectAll ky.length (f + 1) true (cs.map Con.prob)) i l)
        (boundsOf (collectAll ky.length (f + 1) false (cs.map Con.prob)) i l)) i
        (collectAll ky.length (f + 1) false (cs.map Con.prob))) sol
    obtain ⟨fit, all, -, ok⟩ := core (fun i => rsL.getD i (.var 0)) (fun j hj L hk =>
      Option.some.inj ((row j hj L hk).symm.trans (sol j hj L hk).choose_spec))
    have d'' : Sub2 (kx ++ Γ) a (b.subst (Subst2.inst ky.length kx.length ts fun i => rsL.getD i (.var 0))) := by
      have : Sub2 (kx ++ Γ) a (b₁.subst (Subst2.inst ky.length 0 ts fun i => rsL.getD i (.var 0))) :=
        all _ (List.mem_cons_self ..)
      rwa [Sig2.rename_lift_inst] at this
    have rm : RowsMono ky fun i => rsL.getD i (.var 0) := .of (fun i hi L hk => (ok i hi L hk).2.2) other
    have found : solveI (fns mm) (kx ++ Γ) ky (exProbs kx ky a b)
        (((wits ky a b).orElse fun _ => complSolver maxLv (kx ++ Γ) ky (exProbs kx ky a b)).map (·.1)) =
        some (ts₀, fun i => rsL.getD i (.var 0)) := by
      simp only [hw₀]
      show solveI _ _ _ (cs.map Con.prob) _ = _
      unfold solveI
      rw [hf]
      exact Option.map_eq_some_iff.mpr ⟨rsL, hL, rfl⟩
    refine ⟨?_, fun w => firstOk_mono first second fun _ w h => by rw [found] at h; cases h; exact rm⟩
    refine firstOk_of_itp (w := (ts₀, fun i => rsL.getD i (.var 0))) hp hr found
      (witOkB_of tk fun i hi L hk => ⟨(ok i hi L hk).1, (ok i hi L hk).2.1⟩)
      (acc _ fit (lvlWitsB_of_lv fit fun i hi hk => ?_) (fun i hi L hk => ⟨(ok i hi L hk).1, (ok i hi L hk).2.1⟩)
        (fun i p hp => ?_) tk ?_)
    · simp only
      rw [other i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl
    · by_cases hL : ∃ L, ky[i]? = some (.row L)
      · obtain ⟨L, hL⟩ := hL
        obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hL
        exact (ok i hi L hk).2.2 p hp
      · simp only at hp
        rw [other i fun L h => hL ⟨L, h⟩] at hp; simp [Tail2.fields] at hp
    · simp only
      rw [agree (ts₁ := ts₀) (rs₁ := fun i => rsL.getD i (.var 0)) hts fun _ _ _ _ => rfl]
      exact d''

/-- **Matching an abstract signature, wherever its rows occur**, when the bodies have no binders inside. -/
theorem fns_leA_rows {K : Nat} {m₀ : LV K} {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2}
    (hm : LexF (K + 2) (muA maxLv K (.ex kx a) (.ex ky b)) m₀.v) (ha : a.Mono) (hb : b.Mono)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (hty : TyRooted ky b) (at_ : (ASig2.ex kx a).tl maxLv ≤ K)
    (bt : (ASig2.ex ky b).tl maxLv ≤ K) (h : ASub2 Γ (.ex kx a) (.ex ky b)) :
    (fns m₀).leA Γ (.ex kx a) (.ex ky b) = true := by
  rw [fns]
  simp only [leAS]
  split
  · rfl
  generalize hmm : (⟨muA maxLv K (.ex kx a) (.ex ky b)⟩ : LV K) = mm
  exact (ex_pick hmm ha hb ak aw bk bw hty at_ bt h).1

/-- **Sealing is complete** when the bodies have no binders inside: the checker accepts `Ξ ≤ ∃ky. Σ` whenever the
specification does, so a coercion is found (`coeAT_isSome`). The hidden rows may occur anywhere. -/
theorem leAT_ex_complete {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} (ha : a.Mono) (hb : b.Mono)
    (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ)) (bw : (ASig2.ex ky b).WF Γ)
    (hty : TyRooted ky b) (h : ASub2 Γ (.ex kx a) (.ex ky b)) :
    leAT Γ (.ex kx a) (.ex ky b) = true :=
  fns_leA_rows (muA_tag _ _ _) ha hb ak aw bk bw hty (Nat.le_max_left _ _) (Nat.le_max_right _ _) h

/-! ## Moving a result's binders outwards -/

/-- In `C`, under its own `a` binders and then the functor's `n`: the functor's come first, and `m` more
are added after both. -/
def pull (a n m : Nat) : Nat → Nat := fun i => if i < a then i + n else if i < a + n then i - a else i + m

theorem Sig2_rename_rename (f g : Nat → Nat) (s : Sig2) :
    (s.rename f).rename g = s.rename fun i => g (f i) := by
  rw [Sig2.rename_eq_subst g, Sig2.subst_rename, Sig2.rename_eq_subst]; rfl

theorem pull_renOk {kx ks ks' Γ : Ctx2} : Ctx2.RenOk (pull kx.length ks.length ks'.length)
    (kx ++ (ks ++ Γ)) (ks ++ (kx ++ (ks' ++ Γ))) := by
  intro i k hi
  simp only [pull]
  split
  · rename_i h
    rw [List.getElem?_append_left h] at hi
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_append_left h]; exact hi
  · rename_i h
    rw [List.getElem?_append_right (by omega)] at hi
    split
    · rw [List.getElem?_append_left (by omega)] at hi ⊢; exact hi
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega)]
      rw [← hi]; congr 1; omega

/-- Instantiating the functor's binders under the result's own. -/
theorem pull_inst (a n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (C : Sig2) :
    (C.rename (pull a n m)).subst (Subst2.inst n 0 (fun i => (ts i).shift a) fun i => (rs i).shift a) =
      C.subst ((Subst2.inst n m ts rs).lift a) := by
  rw [Sig2.subst_rename]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ C
  · simp only [Subst2.precomp, Subst2.inst, pull, Subst2.lift, Subst.lift]
    by_cases h : i < a
    · simp only [h, ite_true, show ¬ i + n < n by omega, ite_false]; congr 1; omega
    · by_cases h' : i < a + n
      · simp only [h, h', ite_true, ite_false, show i - a < n by omega]
      · simp only [h, h', ite_false, show ¬ i + m < n by omega, show ¬ i - a < n by omega, Ty.shift,
          Ty.rename]; congr 1; omega
  · simp only [Subst2.precomp, Subst2.inst, pull, Subst2.lift]
    by_cases h : i < a
    · simp only [h, ite_true, show ¬ i + n < n by omega, ite_false]; congr 1; omega
    · by_cases h' : i < a + n
      · simp only [h, h', ite_true, ite_false, show i - a < n by omega]
      · simp only [h, h', ite_false, show ¬ i + m < n by omega, show ¬ i - a < n by omega, Tail2.shift,
          Tail2.rename]; congr 1; omega

/-- The domain, with room for the result's binders. -/
theorem dom_inst (a n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (s : Sig2) :
    (s.rename (Ren.lift (· + (a + m)) n)).subst
        (Subst2.inst n 0 (fun i => (ts i).shift a) fun i => (rs i).shift a) =
      (s.subst (Subst2.inst n m ts rs)).rename (· + a) := by
  rw [Sig2.subst_rename, Sig2.rename_eq_subst, Sig2.subst_comp]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s
  · simp only [Subst2.precomp, Subst2.inst, Ren.lift, Subst2.comp, Subst2.ofRen]
    by_cases h : i < n
    · simp only [h, ite_true, Ty.shift]; exact Ty.rename_eq_subst _ _
    · simp only [h, ite_false, show ¬ i - n + (a + m) + n < n by omega, Ty.subst]; congr 1; omega
  · simp only [Subst2.precomp, Subst2.inst, Ren.lift, Subst2.comp, Subst2.ofRen]
    by_cases h : i < n
    · simp only [h, ite_true, Tail2.shift]; exact Tail2.rename_eq_subst _ _
    · simp only [h, ite_false, show ¬ i - n + (a + m) + n < n by omega, Tail2.subst]; congr 1; omega

/-- The result's binders, instantiated away: `int` for types, the empty row for rows. -/
def away (a : Nat) : Subst2 := Subst2.inst a 0 (fun _ => .int) nilRows

theorem shift_away (a : Nat) (t : Tail2) : (t.shift a).subst (away a) = t := by
  unfold away
  rw [Tail2.shift_subst_inst, Tail2.shift, Tail2.rename_eq_subst]
  exact (Tail2.subst_ext ⟨fun i => by simp [Subst2.ofRen, Subst2.id],
    fun i => by simp [Subst2.ofRen, Subst2.id]⟩ t).trans (Tail2.subst_id t)

theorem rename_away (a : Nat) (s : Sig2) : (s.rename (· + a)).subst (away a) = s := by
  rw [Sig2.subst_rename]
  exact (Sig2.subst_ext ⟨fun i => by simp [away, Subst2.precomp, Subst2.inst, Subst2.id],
    fun i => by
      simp only [away, Subst2.precomp, Subst2.inst, Subst2.id, show ¬ i + a < a by omega, ite_false,
        Nat.add_sub_cancel, Nat.add_zero]⟩ s).trans (Sig2.subst_id s)

theorem away_ok (kx Δ : Ctx2) : (away kx.length).Ok (kx ++ Δ) Δ := by
  have := Subst2.inst_okL (Γ := Δ) (ks := kx) (ks' := []) (ts := fun _ => .int) (rs := nilRows)
    (witWKB_of (fun _ _ _ => trivial) fun _ _ _ _ => trivial) (fun i hi L hk => (nil_fits _ L).1)
    (fun _ _ _ _ => trivial)
  exact this

theorem away_lok (kx Δ : Ctx2) : (away kx.length).LOk (kx ++ Δ) Δ :=
  Subst2.inst_lok (ks' := []) fun i hi L hk => nil_fits _ L

theorem Sub2_weaken (ks : List Kind2) {Δ : Ctx2} {a b : Sig2} (h : Sub2 Δ a b) :
    Sub2 (ks ++ Δ) (a.rename (· + ks.length)) (b.rename (· + ks.length)) := by
  rw [Sig2.rename_eq_subst, Sig2.rename_eq_subst]
  refine Sub2.subst (fun i L hi => ?_) h
  exact Tail2.var_fitsK (renOk_shift ks Δ i _ hi)

theorem RowGe_shift (ks : List Kind2) {Δ : Ctx2} {t t' : Tail2} (h : RowGe Δ t t') :
    RowGe (ks ++ Δ) (t.shift ks.length) (t'.shift ks.length) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [Tail2.shift, Tail2.rename_fields] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨c, hc, d⟩ := h.1 q hq
    refine ⟨c.rename (· + ks.length), ?_, Sub2_weaken ks d⟩
    rw [Tail2.shift, Tail2.rename_fields]; exact List.mem_map.mpr ⟨_, hc, rfl⟩
  · rw [Tail2.shift, Tail2.shift, Tail2.rename_tailVar, Tail2.rename_tailVar]
    rcases h.2 with e | e
    · left; rw [e]; rfl
    · right; rw [e]

/-! ## The argument's own rows -/

/-- The exact remainder, without what the parameter must lack, is above every row that fits: it has each
of its fields, with a subtype. -/
theorem own_ok {Γ Δ : Ctx2} {ks : List Kind2} {s s' : Sig2} {ts ts₀ : Nat → Ty} {rs rs₀ : Nat → Tail2}
    {m : Nat} (ms : s.Mono) (sw : s.WF (ks ++ Γ)) (sr : s.RootsAll ks) (sk' : s'.WK Δ) (sw' : s'.WF Δ)
    (fit : WitFits Δ ks rs) (hw₀ : wits ks s' s = some (ts₀, rs₀))
    (hd : Sub2 Δ s' (s.subst (Subst2.inst ks.length m ts rs))) :
    ∀ j (hj : j < ks.length) L, ks[j] = .row L → RowGe Δ (ownRows Δ ks rs₀ j) (rs j) ∧
      (ownRows Δ ks rs₀ j).Fits Δ L.lacks ∧ (ownRows Δ ks rs₀ j).WK Δ ∧ (ownRows Δ ks rs₀ j).WF Δ := by
  intro j hj L hk
  have hr := wits_rows hw₀ j hj L hk
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
    (Sig2.rowRoot_isSome sw (sr j hj (by rw [hk]; rfl)))
  obtain ⟨u, hu, hP⟩ := Sig2.rowRoot_lookup sw hp
  have hl' := Sig2.lookupPath_subst (Subst2.inst ks.length m ts rs) p hu
  obtain ⟨_, u', hu', hsu⟩ := SubH.path_wf p hd.choose_spec sw' hl'
  simp only [rowWit, hp, Option.bind_eq_bind, Option.bind_some, hu, hu'] at hr
  have mu := Mono_lookupPath p ms hu
  cases mu with
  | @str rt _ _ =>
    have ht : rt.tailVar = some j := by simpa [Sig2.isTailOf, Sig2.isCompOf] using hP
    obtain ⟨ss, rfl⟩ := SubH.str_right (b := rt.subst _) hsu
    have ssw := (Sig2.lookupPath_ok p s' _ hu').2 sw'
    have ssk := (Sig2.lookupPath_ok p s' _ hu').1 sk'
    have rtw := (Sig2.lookupPath_ok p s _ hu).2 sw
    obtain ⟨L', hL', hsub⟩ := rtw.2.1 j ht
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hk, Option.some.injEq,
      Kind2.row.injEq] at hL'
    subst hL'
    have hrem : rs₀ j = .nest (Row2.ofFlat (ss.fields.filter fun p => p.1 ∉ rt.labels) ss.tailVar) := by
      simp only [Row2.rem] at hr
      split at hr
      · exact (Option.some.inj hr).symm
      · cases hr
    have own : ownRows Δ ks rs₀ j = .nest (Row2.ofFlat (ss.fields.filter fun p => p.1 ∉ L.lacks)
        (ss.tailVar.filter fun π => Δ.lacksB π L.lacks)) := by
      simp only [ownRows, List.getElem?_eq_getElem hj, hk, hrem, Tail2.ofFlat_fields,
        Tail2.ofFlat_tailVar, List.filter_filter]
      congr 2
      refine List.filter_congr fun p _ => ?_
      by_cases h : p.1 ∈ L.lacks
      · simp [h]
      · have : p.1 ∉ rt.labels := fun h' => h (hsub _ h')
        simp [h, this]
    rw [own]
    have F := (fit j hj L hk).1
    obtain ⟨t, f⟩ := Sub2.str_inv' (b := rt.subst _) ⟨_, hsu⟩
    have tl : ∀ {π}, (ss.tailVar.filter fun π => Δ.lacksB π L.lacks) = some π →
        ss.tailVar = some π ∧ Δ.Lacks π L.lacks := fun h => by
      obtain ⟨h₁, h₂⟩ := Option.filter_eq_some_iff.mp h
      exact ⟨h₁, Ctx2.lacksB_sound h₂⟩
    refine ⟨⟨fun p hp => ?_, ?_⟩, ⟨?_, ?_, ?_, fun π hπ => ?_⟩, ?_, ?_⟩
    · obtain ⟨A, hA, dA⟩ := f (l := p.1) (s₂ := p.2) (by
        rw [Row2.subst_fields, ht]
        simp only [Subst2.inst, hj, ite_true]
        exact List.mem_append_right _ hp)
      refine ⟨A, ?_, dA⟩
      rw [Tail2.ofFlat_fields]
      have hn := F.2.2.1 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact List.mem_filter.mpr ⟨hA, by simpa using hn⟩
    · rw [Tail2.ofFlat_tailVar]
      cases hπ : (rs j).tailVar with
      | none => exact .inl rfl
      | some π =>
        right
        unfold Row2.TailLe at t
        rw [Row2.subst_tailVar, ht] at t
        simp only [Option.bind_some, Subst2.inst, hj, ite_true, hπ, reduceCtorEq, false_or] at t
        rw [← t]
        simp [Option.filter, Ctx2.lacksB_complete (F.2.2.2 π hπ).1]
    · simp only [Tail2.labels, Tail2.ofFlat_fields]
      exact ssw.1.1.sublist (List.filter_sublist.map _)
    · simp only [Tail2.labels, Tail2.ofFlat_fields]
      exact fun h => ssw.1.2 ((List.filter_sublist.map _).subset h)
    · intro l hl
      simp only [Tail2.labels, Tail2.ofFlat_fields, List.mem_map] at hl
      obtain ⟨q, hq, rfl⟩ := hl
      simpa using (List.mem_filter.mp hq).2
    · rw [Tail2.ofFlat_tailVar] at hπ
      obtain ⟨h₁, h₂⟩ := tl hπ
      refine ⟨h₂, (ssw.2.1 π h₁).sub fun l hl => ?_⟩
      simp only [Tail2.labels, Tail2.ofFlat_fields] at hl
      exact (List.filter_sublist.map _).subset hl
    · refine Row2.WK_ofFlat (fun q hq => ((Row2.WK_iff _ _).mp ssk).1 q (List.mem_filter.mp hq).1)
        fun π hπ => ((Row2.WK_iff _ _).mp ssk).2 π (tl hπ).1
    · refine (Row2.WF_iff _ _).mpr fun q hq => ?_
      rw [Row2.ofFlat_fields] at hq
      exact Row2.WF_of_fields ssw.2.2 q (List.mem_filter.mp hq).1
  | _ => simp [Sig2.isTailOf, Sig2.isCompOf] at hP

/-- In a signature without binders the hidden rows are tails, so nothing is demanded of them. -/
theorem hidRows_eq {ky : List Kind2} {C' : Sig2} (h : C'.Mono) (rs : Nat → Tail2) :
    ∀ i (hi : i < ky.length) L, ky[i] = .row L → hidRows ky C' rs i = nilRows i := by
  intro i hi L hk
  simp only [hidRows, List.getElem?_eq_getElem hi, hk]
  split
  · rename_i r e
    obtain ⟨p, -, hp⟩ := Option.bind_eq_some_iff.mp e
    cases Mono_lookupPath p h hp
  · rfl

theorem hidRows_ty {ky : List Kind2} {C' : Sig2} (rs : Nat → Tail2) (i : Nat)
    (h : ∀ L, ky[i]? ≠ some (.row L)) : hidRows ky C' rs i = .var 0 := by
  unfold hidRows
  split
  · rename_i L hL; exact absurd hL (h L)
  · rfl

theorem unshiftT?_of {d : Nat} {t : Tail2} (h : t.rename (fun i => i - d + d) = t) :
    ∃ u, unshiftT? d t = some u ∧ u.shift d = t := by
  have e : (t.rename (· - d)).rename (· + d) = t := by rw [Tail2.rename_rename]; exact h
  exact ⟨t.rename (· - d), by unfold unshiftT?; rw [if_pos (by rw [e])], e⟩

/-! ## Rule (fct) -/

/-- The rows for comparing two functors: the checker finds some, and what it finds has no binders inside. -/
theorem fct_pick {K : Nat} {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2} {mm : LV K}
    (hmm : (⟨muS maxLv K (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) 1⟩ : LV K) = mm)
    (hne : Sig2.fct ks s (.ex kx C) ≠ .fct ks' s' (.ex ky C'))
    (hK : (Sig2.fct ks s (.ex kx C)).tl maxLv ≤ K) (hK' : (Sig2.fct ks' s' (.ex ky C')).tl maxLv ≤ K)
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (h : Sub2 Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C'))) :
    let r := firstOk (solveF (fns mm) (ks' ++ Γ) ks ks' s (.ex kx C) s' (.ex ky C')) (ks' ++ Γ) ks (wits ks s' s)
      (fctProbs ks ks' s (.ex kx C) s' (.ex ky C')) fun w => witFitsB (ks' ++ Γ) ks w.2 &&
        (fns mm).le (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
        (fns mm).leA (ks' ++ Γ) ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length w.1 w.2)) (.ex ky C')
    r.isSome = true ∧ ∀ w, r = some w → RowsMono ks w.2 := by
  intro r
  let F := Sig2.fct ks s (.ex kx C)
  let G := Sig2.fct ks' s' (.ex ky C')
  let Δ := ks' ++ Γ
  let Δ' := kx ++ Δ
  obtain ⟨n, h⟩ := h
  cases h with
  | refl => exact absurd rfl hne
  | @fct _ _ _ _ _ _ _ _ ts rs hw d c =>
  have hd : Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) := ⟨_, d⟩
  have hc : ASub2 Δ ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length ts rs)) (.ex ky C') :=
    ⟨_, c⟩
  obtain ⟨ts₀, rs₀, hw₀, hts⟩ := wits_of_sub (m := ks'.length) fw.2.1 fw.1 hty gw.2.1 hd.choose_spec
  have tk := (wits_ok hw₀ gk.1 gw.2.1).1
  have asub : ∀ σ : Subst2, (ASig2.ex kx C).subst σ = .ex kx (C.subst (σ.lift kx.length)) := fun _ => rfl
  -- instances with rows that are well-formed and without binders
  have inst : ∀ rs₂ : Nat → Tail2, WitLacks Δ ks rs₂ →
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₂ i).WK Δ ∧ (rs₂ i).WF Δ) →
      (∀ i, ∀ p ∈ (rs₂ i).fields, p.2.Mono) →
      ((s.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).Mono ∧
        (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).WK Δ ∧
        (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).WF Δ) ∧
      ((C.subst ((Subst2.inst ks.length ks'.length ts₀ rs₂).lift kx.length)).Mono ∧
        (C.subst ((Subst2.inst ks.length ks'.length ts₀ rs₂).lift kx.length)).WK Δ' ∧
        (C.subst ((Subst2.inst ks.length ks'.length ts₀ rs₂).lift kx.length)).WF Δ') := by
    intro rs₂ fit ok fm
    refine ⟨good_inst tk fit ok fm ms fk.1 fw.2.1, ?_⟩
    have hok := (Subst2.inst_okL (Γ := Γ) (ks' := ks')
      (witWKB_of tk fun i hi L hk => (ok i hi L hk).1) fit (fun i hi L hk => (ok i hi L hk).2)).lift kx
    have wf := Sig2.WF_subst hok C fk.2 fw.2.2.2
    refine ⟨Mono_subst mC wf fun i p hp => ?_, Sig2.WK_subst hok C fk.2, wf⟩
    simp only [Subst2.lift, Subst2.inst] at hp
    split at hp
    · simp [Tail2.fields] at hp
    · rw [Tail2.shift, Tail2.rename_fields] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split at hq
      · exact Mono_rename (fm _ q hq) _
      · simp [Tail2.fields] at hq
  -- acceptance
  let p : Wit → Bool := fun w =>
    witFitsB (ks' ++ Γ) ks w.2 &&
      (fns mm).le (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
      (fns mm).leA (ks' ++ Γ) ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length w.1 w.2))
        (.ex ky C')
  have acc : ∀ w : Wit, WitFits Δ ks w.2 → lvlWitsB maxLv ks w.2 = true →
      ((s.subst (Subst2.inst ks.length ks'.length w.1 w.2)).Mono ∧
        (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)).WK Δ ∧
        (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)).WF Δ) ∧
      ((C.subst ((Subst2.inst ks.length ks'.length w.1 w.2).lift kx.length)).Mono ∧
        (C.subst ((Subst2.inst ks.length ks'.length w.1 w.2).lift kx.length)).WK Δ' ∧
        (C.subst ((Subst2.inst ks.length ks'.length w.1 w.2).lift kx.length)).WF Δ') →
      Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) →
      ASub2 Δ ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length w.1 w.2)) (.ex ky C') →
      p w = true := by
    intro w fit lvB ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ d' c'
    obtain ⟨t₁, t₂⟩ := fct_child_tl (ks' := ks') (ts := w.1) lvB hK
    have dD := dec_fct_dom (K := K) (ks' := ks') (s' := s') (x' := .ex ky C') (ts := w.1) lvB hK
    have dC := dec_fct_cod (K := K) (ks' := ks') (s' := s') (x' := .ex ky C') (ts := w.1) lvB hK
    have hG : s'.tl maxLv ≤ K ∧ (ASig2.ex ky C').tl maxLv ≤ K := by
      have := hK'
      simp only [G, Sig2.tl] at this
      omega
    simp only [p, Bool.and_eq_true]
    refine ⟨⟨witFitsB_complete fit, fns_le_mono (by rw [← hmm]; exact dD) ms' a₁ gk.1 gw.2.1 a₂ a₃
      hG.1 t₁ d'⟩, ?_⟩
    rw [asub] at dC t₂ c' ⊢
    exact fns_leA_ex (by rw [← hmm]; exact dC) b₁ mC' b₂ b₃ gk.2 gw.2.2 hty' fC' t₂ hG.2 c'
  have hp : ∀ w w', sameWit ks.length w w' = true → p w = p w' := fun w w' e => by
    simp only [p, sameWit_inst e, sameWit_fits e]
  show (firstOk (solveF (fns mm) Δ ks ks' s (.ex kx C) s' (.ex ky C')) (ks' ++ Γ) ks (wits ks s' s)
    (fctProbs ks ks' s (.ex kx C) s' (.ex ky C')) p).isSome = true ∧
    ∀ w, firstOk (solveF (fns mm) Δ ks ks' s (.ex kx C) s' (.ex ky C')) (ks' ++ Γ) ks (wits ks s' s)
      (fctProbs ks ks' s (.ex kx C) s' (.ex ky C')) p = some w → RowsMono ks w.2
  have first := fun w (h : wits ks s' s = some w) => wits_rowsMono h ms'
  have second := fun w (h : complSolver maxLv (ks' ++ Γ) ks (fctProbs ks ks' s (.ex kx C) s' (.ex ky C')) = some w) =>
    complSolver_fct_mono h hty ms' mC'
  -- instances agree when rows do
  have agree : ∀ {ts₁ rs₁ ts₂ rs₂}, (∀ i (hi : i < ks.length), ks[i] = .ty → ts₁ i = ts₂ i) →
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₁ i = rs₂ i) →
      s.subst (Subst2.inst ks.length ks'.length ts₁ rs₁) =
          s.subst (Subst2.inst ks.length ks'.length ts₂ rs₂) ∧
        (ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length ts₁ rs₁) =
          (ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length ts₂ rs₂) := fun h₁ h₂ =>
    have := inst_agree (Γ := Γ) (m := ks'.length) h₁ h₂
    ⟨this.1 s fk.1, this.2 _ fk.2⟩
  have unlift : ∀ {σ σ' : Subst2}, (ASig2.ex kx C).subst σ = (ASig2.ex kx C).subst σ' →
      C.subst (σ.lift kx.length) = C.subst (σ'.lift kx.length) := fun h => by
    rw [asub, asub, ASig2.ex.injEq] at h; exact h.2
  cases hr : ks.any Kind2.isRow with
  | false =>
    have noRow : ∀ i (hi : i < ks.length) L, ks[i] = .row L → False := fun i hi L hk => by
      have := List.any_eq_false.mp hr _ (List.getElem_mem hi)
      rw [hk] at this; exact this rfl
    obtain ⟨e₁, e₂⟩ := agree (ts₁ := ts₀) (rs₁ := rs₀) (ts₂ := ts) (rs₂ := rs) hts
      fun i hi L hk => (noRow i hi L hk).elim
    obtain ⟨e₃, e₄⟩ := agree (ts₁ := ts₀) (rs₁ := rs₀) (ts₂ := ts₀) (rs₂ := fun _ => .var 0)
      (fun _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim
    refine ⟨?_, fun w => firstOk_mono first second fun h => by rw [hr] at h; cases h⟩
    refine firstOk_of hp (.inl hw₀) (acc _ (fun i hi L hk => (noRow i hi L hk).elim)
      (lvlWitsB_of (rs := rs₀) hw₀ (fun _ _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim) ?_ ?_ ?_)
    · simp only
      rw [e₃, unlift e₄]
      exact inst _ (fun i hi L hk => (noRow i hi L hk).elim) (fun i hi L hk => (noRow i hi L hk).elim)
        fun _ _ hp => by simp [Tail2.fields] at hp
    · simp only; rw [e₁]; exact hd
    · simp only; rw [e₂]; exact hc
  | true =>
    -- under the binders of the left result
    let a := kx.length
    let C₁ := C.rename (pull a ks.length ks'.length)
    let C'₁ := C'.rename (Ren.lift (· + a) ky.length)
    let s₁ := s.rename (Ren.lift (· + (a + ks'.length)) ks.length)
    let up : (Nat → Tail2) → Nat → Tail2 := fun r i => (r i).shift a
    let upT : (Nat → Ty) → Nat → Ty := fun t i => (t i).shift a
    have hπ : Ctx2.RenOk (pull a ks.length ks'.length) (kx ++ (ks ++ Γ)) (ks ++ Δ') := pull_renOk
    have hsh : Ctx2.RenOk (· + a) Δ Δ' := renOk_shift kx Δ
    have hs₁ : Ctx2.RenOk (Ren.lift (· + (a + ks'.length)) ks.length) (ks ++ Γ) (ks ++ Δ') := by
      have := renOk_shift (kx ++ ks') Γ
      rw [List.length_append, List.append_assoc] at this
      exact this.lift ks
    have hC' : Ctx2.RenOk (Ren.lift (· + a) ky.length) (ky ++ Δ) (ky ++ Δ') := hsh.lift ky
    have kC₁ := Sig2.WK_rename hπ C fk.2
    have wC₁ := Sig2.WF_rename hπ C fw.2.2.2
    have kC'₁ := Sig2.WK_rename hC' C' gk.2
    have wC'₁ := Sig2.WF_rename hC' C' gw.2.2.2
    -- the result, at the given witnesses
    obtain ⟨_, cc⟩ := hc
    rw [asub] at cc
    cases cc with
    | ex ty ry hy dy =>
    have c₁ : Sub2 Δ' (C₁.subst (Subst2.inst ks.length 0 (upT ts) (up rs)))
        (C'₁.subst (Subst2.inst ky.length 0 ty ry)) := by
      rw [pull_inst, Sig2.rename_lift_inst]; exact ⟨_, dy⟩
    -- the types behind the result's binders are those of the argument's own fields
    let own := ownRows Δ ks rs₀
    have hown := own_ok ms fw.2.1 fw.1 gk.1 gw.2.1 hw hw₀ hd
    have okOwn : (Subst2.inst ks.length 0 (upT ts₀) (up own)).Ok (ks ++ Δ') Δ' :=
      Subst2.inst_okL (Γ := Δ') (ks' := []) (witWKB_of (fun i hi hk => Ty.WK_rename hsh _ (tk i hi hk))
        fun i hi L hk => Tail2.WK_rename hsh _ (hown i hi L hk).2.2.1)
        (fun i hi L hk => Tail2.Fits_rename hsh (hown i hi L hk).2.1)
        fun i hi L hk => Tail2.WF_rename hsh _ (hown i hi L hk).2.2.2
    let C₀ := C₁.subst (Subst2.inst ks.length 0 (upT ts₀) (up own))
    have kC₀ : C₀.WK Δ' := Sig2.WK_subst okOwn _ kC₁
    have wC₀ : C₀.WF Δ' := Sig2.WF_subst okOwn _ kC₁ wC₁
    have c₀ : PathLe C₀ (C'₁.subst (Subst2.inst ky.length 0 ty ry)) := by
      let rsA : Nat → Tail2 := fun j => match ks[j]? with | some (.row _) => rs j | _ => own j
      have ge : ∀ j < ks.length, RowGe Δ' (up own j) (up rsA j) := fun j hj => by
        refine RowGe_shift kx ?_
        simp only [rsA, List.getElem?_eq_getElem hj]
        cases hk : ks[j] with
        | ty => exact RowGe.refl _ _
        | row L => exact (hown j hj L hk).1
      intro p u hu
      refine inst_pathLe (ts := upT ts₀) ge p (Mono_rename mC _) wC₀ ?_ u hu
      rw [(inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (ts' := upT ts₀) (rs := up rs) (rs' := up rsA)
        (fun i hi hk => by simp only [upT, hts i hi hk])
        (fun i hi L hk => by simp only [up, rsA, List.getElem?_eq_getElem hi, hk])).1 C₁ kC₁]
      exact c₁
    have mC'₁ : C'₁.Mono := Mono_rename mC' _
    obtain ⟨tv, rv, hv, htv⟩ := wits_of_path (m := 0) wC'₁ (Sig2.RootsAll_rename _ gw.2.2.1)
      (hty'.rename_lift _) c₀
    have tvk := (wits_ok hv kC₀ wC₀).1
    -- the demands, without the result's binders
    let C₂ := C'₁.subst (Subst2.inst ky.length 0 tv (hidRows ky C'₁ rv))
    have c₂ : Sub2 Δ' (C₁.subst (Subst2.inst ks.length 0 (upT ts) (up rs))) C₂ := by
      refine c₁.trans ((drop_rows (Sig2.RowFO_rename fC') 0 ty ry).trans ?_)
      rw [(inst_agree (Γ := Δ') (m := 0) (ts := tv) (ts' := ty) (rs := hidRows ky C'₁ rv) (rs' := nilRows)
        (fun i hi hk => (htv i hi hk).symm)
        (fun i hi L hk => (hidRows_eq mC'₁ rv i hi L hk).symm)).1 C'₁ kC'₁]
      exact Sub2.refl _ _
    obtain ⟨mC₂, kC₂, wC₂⟩ : C₂.Mono ∧ C₂.WK Δ' ∧ C₂.WF Δ' := by
      refine good_inst (Γ := Δ') (ks' := []) tvk (fun i hi L hk => ?_) (fun i hi L hk => ?_)
        (fun i p hp => ?_) mC'₁ kC'₁ wC'₁
      · rw [hidRows_eq mC'₁ rv i hi L hk]; exact (nil_fits _ L).1
      · rw [hidRows_eq mC'₁ rv i hi L hk]; exact ⟨trivial, trivial⟩
      · by_cases hL : ∃ L, ky[i]? = some (.row L)
        · obtain ⟨L, hL⟩ := hL
          obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hL
          rw [hidRows_eq mC'₁ rv i hi L hk] at hp; simp [nilRows, Tail2.fields, Row2.fields] at hp
        · rw [hidRows_ty rv i fun L h => hL ⟨L, h⟩] at hp; simp [Tail2.fields] at hp
    -- solve
    let cs : List Con := [(C₁, C₂, true), (s₁, s'.rename (· + a), false)]
    obtain ⟨f, hf, h₁, h₂⟩ : ∃ f, probFuel (cs.map Con.prob) = f + 1 ∧ s₁.ssz < f ∧ C₁.ssz < f := by
      refine ⟨_, rfl, ?_, ?_⟩ <;>
      · simp only [cs, Con.prob, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ASig2.ssz]
        omega
    have d₁ : Sub2 Δ' (s'.rename (· + a)) (s₁.subst (Subst2.inst ks.length 0 (upT ts) (up rs))) := by
      rw [dom_inst]; exact Sub2_weaken kx hd
    have sr₁ : s₁.RootsAll ks := Sig2.RootsAll_rename _ fw.1
    obtain ⟨sol, core⟩ := rows_core (cs := cs) (f := f)
      (h := fun n j l => (fns mm).interp n Δ' Δ'
        (boundsOf (collectAll ks.length (f + 1) true (cs.map Con.prob)) j l)
        (boundsOf (collectAll ks.length (f + 1) false (cs.map Con.prob)) j l))
      (rs := up rs) (ts := upT ts) (fun i hi L hk => Tail2.FitsK_rename hsh (hw i hi L hk))
      (fun c hc => by
        simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨Mono_rename mC _, mC₂, wC₁, kC₂, wC₂, h₂, c₂⟩
        · exact ⟨Mono_rename ms _, Mono_rename ms' _, Sig2.WF_rename hs₁ s fw.2.1,
            Sig2.WK_rename hsh _ gk.1, Sig2.WF_rename hsh _ gw.2.1, h₁, d₁⟩)
      (fun j hj L hk => by
        obtain ⟨r, r', hr, ht⟩ := rch_root (Mono_rename ms _) (sr₁ j hj (by rw [hk]; rfl)) d₁
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), false, r, r', hr, rfl, ht⟩)
      (fun n j l nA nU mA mU l' => interp_eq_midL mm nA nU mA mU l')
    obtain ⟨rsL, hL, row, other⟩ := mapM_rows' (ks := ks)
      (g := fun i L => rowOf (fun l => (fns mm).interp L.lv Δ' Δ'
        (boundsOf (collectAll ks.length (f + 1) true (cs.map Con.prob)) i l)
        (boundsOf (collectAll ks.length (f + 1) false (cs.map Con.prob)) i l)) i
        (collectAll ks.length (f + 1) false (cs.map Con.prob))) sol
    obtain ⟨fit, all, free, ok⟩ := core (fun i => rsL.getD i (.var 0)) (fun j hj L hk =>
      Option.some.inj ((row j hj L hk).symm.trans (sol j hj L hk).choose_spec))
    have c'' : Sub2 Δ' (C₁.subst (Subst2.inst ks.length 0 (upT ts) fun i => rsL.getD i (.var 0))) C₂ :=
      all _ (List.mem_cons_self ..)
    have d'' : Sub2 Δ' (s'.rename (· + a)) (s₁.subst (Subst2.inst ks.length 0 (upT ts)
        fun i => rsL.getD i (.var 0))) := all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    -- the rows do not mention the result's binders
    have fr := free a (fun c hc => by
        simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rcases hC with fo | e
          · exact .inr ⟨rfl, fo⟩
          · left
            have : (fun i => i - a + a) = fun i => i := by funext i; simp [a, e]
            show Sig2.rename _ C₂ = C₂
            rw [this]
            rw [Sig2.rename_eq_subst]; exact Sig2.subst_id C₂
        · left
          show Sig2.rename _ (Sig2.rename _ s') = _
          rw [Sig2_rename_rename]; congr 1; funext i; omega)
      (fun j _ π h => by
        simp only [up, Tail2.shift, Tail2.rename_tailVar] at h
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
        omega)
    obtain ⟨M, hM, rowM, otherM⟩ := mapM_rows' (ks := ks)
      (g := fun i _ => unshiftT? a (rsL.getD i (.var 0)))
      (fun i hi L hk => by obtain ⟨u, e, -⟩ := unshiftT?_of (fr i hi L hk); exact ⟨u, e⟩)
    have hMs : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
        (M.getD i (.var 0)).shift a = rsL.getD i (.var 0) := fun i hi L hk => by
      obtain ⟨u, e, e'⟩ := unshiftT?_of (fr i hi L hk)
      have := rowM i hi L hk
      rw [e] at this
      rw [← Option.some.inj this]; exact e'
    have hMa : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
        M.getD i (.var 0) = (rsL.getD i (.var 0)).subst (away a) := fun i hi L hk => by
      rw [← hMs i hi L hk, shift_away]
    have fitM : WitFits Δ ks fun i => M.getD i (.var 0) := fun i hi L hk => by
      simp only
      rw [hMa i hi L hk]
      exact Tail2.FitsK_subst (away_lok kx Δ) (fit i hi L hk)
    have okM : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
        (M.getD i (.var 0)).WK Δ ∧ (M.getD i (.var 0)).WF Δ := fun i hi L hk => by
      rw [hMa i hi L hk]
      exact ⟨Tail2.WK_subst (away_ok kx Δ) _ (ok i hi L hk).1,
        Tail2.WF_subst (away_ok kx Δ) _ (ok i hi L hk).1 (ok i hi L hk).2.1⟩
    have fmM : ∀ i, ∀ p ∈ (M.getD i (Tail2.var 0)).fields, p.2.Mono := by
      intro i p hp
      by_cases hL : ∃ L, ks[i]? = some (.row L)
      · obtain ⟨L, hL⟩ := hL
        obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hL
        rw [hMa i hi L hk] at hp
        have wf := Tail2.WF_subst (away_ok kx Δ) _ (ok i hi L hk).1 (ok i hi L hk).2.1
        have hwp := (Tail2.WF_iff _ _).mp wf p hp
        rw [Tail2.subst_fields] at hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          refine Mono_subst ((ok i hi L hk).2.2 q hq) hwp fun j r hr => ?_
          simp only [away, Subst2.inst] at hr
          split at hr <;> simp [nilRows, Tail2.fields, Row2.fields] at hr
        · split at hp
          · simp only [away, Subst2.inst] at hp
            split at hp <;> simp [nilRows, Tail2.fields, Row2.fields] at hp
          · cases hp
      · rw [otherM i fun L h => hL ⟨L, h⟩] at hp; simp [Tail2.fields] at hp
    -- the premises
    have dM : Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length ts fun i => M.getD i (.var 0))) := by
      have := Sub2.subst (away_lok kx Δ) (show Sub2 Δ' (s'.rename (· + a)) _ from by
        have := d''
        rw [(inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (ts' := upT ts)
          (rs := up fun i => M.getD i (.var 0)) (rs' := fun i => rsL.getD i (.var 0)) (fun _ _ _ => rfl)
          (fun i hi L hk => (hMs i hi L hk).symm)).1 s₁ (Sig2.WK_rename hs₁ s fk.1), dom_inst] at this
        exact this)
      rwa [rename_away, rename_away] at this
    have cM : ASub2 Δ ((ASig2.ex kx C).subst
        (Subst2.inst ks.length ks'.length ts fun i => M.getD i (.var 0))) (.ex ky C') := by
      rw [asub]
      refine ASub2.ex_of tv (hidRows ky C'₁ rv) (fun i hi L hk => ?_) ?_
      · rw [hidRows_eq mC'₁ rv i hi L hk]; exact nil_fits _ L
      · rw [← Sig2.rename_lift_inst, ← pull_inst]
        have := c''
        rw [(inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (ts' := upT ts)
          (rs := up fun i => M.getD i (.var 0)) (rs' := fun i => rsL.getD i (.var 0)) (fun _ _ _ => rfl)
          (fun i hi L hk => (hMs i hi L hk).symm)).1 C₁ kC₁] at this
        exact this
    obtain ⟨e₁, e₂⟩ := agree (ts₁ := ts₀) (rs₁ := fun i => M.getD i (.var 0)) (ts₂ := ts)
      (rs₂ := fun i => M.getD i (.var 0)) hts fun _ _ _ _ => rfl
    -- this is what the solver computes
    have found : solveF (fns mm) Δ ks ks' s (.ex kx C) s' (.ex ky C') ((wits ks s' s).orElse fun _ =>
        complSolver maxLv (ks' ++ Γ) ks (fctProbs ks ks' s (.ex kx C) s' (.ex ky C'))) =
        some (ts₀, fun i => M.getD i (.var 0)) := by
      rw [hw₀]
      have hsol : solveI (fns mm) Δ' ks (cs.map Con.prob) none = some (fun _ => .int, fun i => rsL.getD i (.var 0)) := by
        unfold solveI
        rw [hf]
        exact Option.map_eq_some_iff.mpr ⟨rsL, hL, rfl⟩
      have hv' : wits ky (C₁.subst (Subst2.inst ks.length 0 (fun i => (ts₀ i).shift kx.length)
          fun i => (ownRows Δ ks rs₀ i).shift kx.length)) C'₁ = some (tv, rv) := hv
      simp only [solveF, Option.orElse_some, Option.bind_some, Option.map_some, Option.getD_some]
      show (match wits ky (C₁.subst (Subst2.inst ks.length 0 (fun i => (ts₀ i).shift kx.length)
          fun i => (ownRows Δ ks rs₀ i).shift kx.length)) C'₁ with | none => _ | some v => _) = _
      rw [hv']
      have ht₁ : tailsOnly ky.length (C'.rename (Ren.lift (· + kx.length) ky.length)) = true :=
        tailsOnly_of (Sig2.RowFO_rename fC')
      have ht₂ : (kx.isEmpty || tailsOnly ks.length (C.rename fun i => if i < kx.length then i + ks.length
          else if i < kx.length + ks.length then i - kx.length else i + ks'.length)) = true := by
        rcases hC with fo | e
        · rw [Bool.or_eq_true]; exact .inr (tailsOnly_of fo)
        · rw [e]; rfl
      simp only [ht₁, ht₂, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
      show (solveI (fns mm) Δ' ks (cs.map Con.prob) none).bind _ = _
      rw [hsol]
      exact Option.map_eq_some_iff.mpr ⟨M, hM, rfl⟩
    refine ⟨?_, fun w => firstOk_mono first second fun _ w h => by rw [found] at h; cases h; exact ⟨fmM, otherM⟩⟩
    refine firstOk_of_itp (w := (ts₀, fun i => M.getD i (.var 0))) hp hr found
      (witOkB_of tk okM) (acc _ fitM (lvlWitsB_of_lv fitM fun i hi hk => ?_)
        (inst _ fitM.lacks okM fmM) ?_ ?_)
    · simp only
      rw [otherM i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl
    · simp only; rw [e₁]; exact dM
    · simp only; rw [e₂]; exact cM

/-- **Completeness for functors with row parameters and abstract results**, for the specification's
subtyping, wherever the checker meets them. -/
theorem fns_fct_complete {K : Nat} {m₀ : LV K} {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2}
    (hm : LexF (K + 2) (muS maxLv K (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) 1) m₀.v)
    (hK : (Sig2.fct ks s (.ex kx C)).tl maxLv ≤ K) (hK' : (Sig2.fct ks' s' (.ex ky C')).tl maxLv ≤ K)
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (h : Sub2 Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C'))) :
    (fns m₀).le Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = true := by
  rw [fns]
  simp only [leS]
  split
  · rfl
  rename_i hne
  generalize hmm : (⟨muS maxLv K (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) 1⟩ : LV K) = mm
  exact (fct_pick hmm hne hK hK' ms mC ms' mC' fk fw gk gw hty hC hty' fC' h).1

/-- **Completeness for functors with row parameters and abstract results.** -/
theorem leT_fct_complete {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hC : (C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
    (hty' : TyRooted ky C') (fC' : C'.RowFO ky.length)
    (h : Sub2 Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C'))) :
    leT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = true :=
  fns_fct_complete (mvec_tag (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.lt_succ_self 1))
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) ms mC ms' mC' fk fw gk gw hty hC hty' fC' h

/-! ## The fragment, and transitivity -/

theorem Row_fv_ge {n : Nat} {g : Nat → Nat} (hg : ∀ i, n ≤ i → n ≤ g i) {s : Sig2}
    (h : ∀ j ∈ s.rowFv, n ≤ j) : ∀ j ∈ (s.rename g).rowFv, n ≤ j := fun j hj => by
  rw [Sig2.rename_eq_subst] at hj
  obtain ⟨i, hi, hj⟩ := Sig2.mem_rowFv_subst _ _ _ hj
  simp only [Subst2.ofRen, Tail2.rowFv, List.mem_singleton] at hj
  exact hj ▸ hg i (h i hi)

mutual
  theorem Sig2.RowFO_ren {n : Nat} {g : Nat → Nat} (hg : ∀ i, n ≤ i → n ≤ g i) : ∀ {s : Sig2},
      s.RowFO n → (s.rename g).RowFO n
    | .val _, _ | .typ _, _ => trivial
    | .str r, h => Row2.RowFO_ren hg (r := r) h
    | .sig x, h => Row_fv_ge hg (s := .sig x) h
    | .rcomp r, h => Row_fv_ge hg (s := .rcomp r) h
    | .fct ks s x, h => Row_fv_ge hg (s := .fct ks s x) h
  theorem Row2.RowFO_ren {n : Nat} {g : Nat → Nat} (hg : ∀ i, n ≤ i → n ≤ g i) : ∀ {r : Row2},
      r.RowFO n → (r.rename g).RowFO n
    | .nil, _ => trivial
    | .cons _ s r, ⟨hs, hr⟩ => ⟨Sig2.RowFO_ren hg hs, Row2.RowFO_ren hg hr⟩
    | .tail (.var _), _ => trivial
    | .tail (.nest r), h => Row2.RowFO_ren hg (r := r) h
end

/-- The left functor of the fragment. The parameters may occur anywhere in the domain, also inside functors. In the
result too, unless it hides something: then they occur only as record tails. (In the result, the parameters are
above its own binders `kx`.) -/
structure FctFO (ks : List Kind2) (s : Sig2) (kx : List Kind2) (C : Sig2) : Prop where
  dom : s.Mono
  cod : C.Mono
  tys : TyRooted ks s
  rows : (C.rename (pull kx.length ks.length 0)).RowFO ks.length ∨ kx = []

theorem FctFO.rows' {ks kx : List Kind2} {s C : Sig2} (f : FctFO ks s kx C) (m : Nat) :
    (C.rename (pull kx.length ks.length m)).RowFO ks.length ∨ kx = [] := by
  refine f.rows.imp (fun h => ?_) id
  have := Sig2.RowFO_ren (g := fun i => if i < ks.length + kx.length then i else i + m)
    (fun i hi => by split <;> omega) h
  rw [Sig2_rename_rename] at this
  have e : (fun i => if pull kx.length ks.length 0 i < ks.length + kx.length then
      pull kx.length ks.length 0 i else pull kx.length ks.length 0 i + m) =
      pull kx.length ks.length m := by
    funext i; simp only [pull]; split
    · split <;> omega
    · split
      · split <;> omega
      · split <;> omega
  rwa [e] at this

/-- An abstract signature to match against. -/
structure ExFO (ky : List Kind2) (b : Sig2) : Prop where
  body : b.Mono
  tys : TyRooted ky b
  rows : b.RowFO ky.length

/-- **Transitivity** between functors of the fragment, through any signature. -/
theorem leT_trans_fct {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' W : Sig2}
    (f : FctFO ks s kx C) (ms' : s'.Mono) (g : ExFO ky C')
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (h₁ : leT Γ (.fct ks s (.ex kx C)) W = true) (h₂ : leT Γ W (.fct ks' s' (.ex ky C')) = true) :
    leT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = true :=
  leT_fct_complete f.dom f.cod ms' g.body fk fw gk gw f.tys (f.rows' _) g.tys g.rows
    ((leT_sound h₁).trans (leT_sound h₂))

/-- Sealing in two steps succeeds only if sealing in one does. -/
theorem leAT_trans_ex {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {W : ASig2} (ma : a.Mono)
    (mb : b.Mono) (ty : TyRooted ky b) (ak : a.WK (kx ++ Γ)) (aw : a.WF (kx ++ Γ)) (bk : b.WK (ky ++ Γ))
    (bw : (ASig2.ex ky b).WF Γ) (h₁ : leAT Γ (.ex kx a) W = true) (h₂ : leAT Γ W (.ex ky b) = true) :
    leAT Γ (.ex kx a) (.ex ky b) = true :=
  leAT_ex_complete ma mb ak aw bk bw ty
    (((fns_sound _).2 _ _ _ h₁).trans ((fns_sound _).2 _ _ _ h₂))

/-! ## The hypotheses hold where they should -/

namespace FctTest

def ks : List Kind2 := [.row ⟨["p"], 0⟩]
/-- `{..ρ}`, with `ρ` at level 0 and lacking `p`. -/
def R : Sig2 := .str (.tail (.var 0))
/-- `{p : int, t : [= int], F : A}` and `{F : B}`, where only `mid A B` has level 0 (`MidTest`). -/
def D : Sig2 := .str (.cons "p" (.val .int) (.cons "t" (.typ .int) (.cons "F" MidTest.A .nil)))
def C' : Sig2 := .str (.cons "F" MidTest.B .nil)
/-- `{u : {..ρ}, v : {..ρ}}` against `{u : {F : B}, v : {F : {x : x}}}`: two demands on `F`. -/
def R₂ : Sig2 := .str (.cons "u" R (.cons "v" R .nil))
def C₂ (x : Sig2) : Sig2 :=
  .str (.cons "u" C' (.cons "v" (.str (.cons "F" (.str (.cons "x" x .nil)) .nil)) .nil))
/-- `∃α. {t : [= α]}` and `∃α. {t : [= α], x : α}`, over a context with one more binder. -/
def tA (more : Row2) : ASig2 := .ex [.ty] (.str (.cons "t" (.typ (.var 0)) more))

/-- `∃β. {h : [= β], u : {..ρ}}` below `∃α. {h : [= α], u : {t : [= int]}}` -/
def R₂' : Sig2 := .str (.cons "h" (.typ (.var 0)) (.cons "u" (.str (.tail (.var 1))) .nil))
def R₃ : Sig2 := .str (.cons "h" (.typ (.var 0)) (.cons "u" (.str (.cons "t" (.typ .int) .nil)) .nil))

def okB (C C' : ASig2) : Bool :=
  (Sig2.fct ks R C).wkB MidTest.Γ && (Sig2.fct ks R C).wfB MidTest.Γ &&
    (Sig2.fct [] D C').wkB MidTest.Γ && (Sig2.fct [] D C').wfB MidTest.Γ &&
    (match C, C' with | .ex _ C, .ex _ C' => R.monoB && C.monoB && D.monoB && C'.monoB)
def new (C C' : ASig2) : Bool := leT MidTest.Γ (.fct ks R C) (.fct [] D C')
def old (C C' : ASig2) : Bool := subTD maxLv (complSolver maxLv) MidTest.Γ (.fct ks R C) (.fct [] D C')

-- within the fragment, accepted, and only thanks to interpolation
#guard okB (.ex [] R) (.ex [] C') && new (.ex [] R) (.ex [] C') && !old (.ex [] R) (.ex [] C')
#guard okB (.ex [] R₂) (.ex [] (C₂ MidTest.cl)) && new (.ex [] R₂) (.ex [] (C₂ MidTest.cl)) &&
  !old (.ex [] R₂) (.ex [] (C₂ MidTest.cl))
-- a demand for the tail of level 1 cannot be met by a row of level 0
#guard okB (.ex [] R₂) (.ex [] (C₂ MidTest.op)) && !new (.ex [] R₂) (.ex [] (C₂ MidTest.op))
-- an abstract result: the demand on `t` mentions the hidden type. This pair was missed until
-- 2026-12-23, although the one with the concrete result `{t : [= int]}` was accepted
#guard okB (.ex [] R) (tA .nil) && new (.ex [] R) (tA .nil) && !old (.ex [] R) (tA .nil)
-- the hidden type must be used consistently
#guard okB (.ex [] R) (tA (.cons "F" (.typ (.var 0)) .nil)) &&
  !new (.ex [] R) (tA (.cons "F" (.typ (.var 0)) .nil))
-- abstract on both sides
#guard okB (.ex [.ty] R₂') (.ex [.ty] R₃) && new (.ex [.ty] R₂') (.ex [.ty] R₃)

/-! ### Polymorphic bounds: outside the theorems

Shapes found by `Archive/InterpBrute.lean`. `∀ρ@n#p. {p, u : {..ρ}, v : {..ρ}} → {u : {..ρ}, v : {..ρ}}`
against `{p, u : {F : x}, v : {F : y}} → {u : {F : z}, v : {F : z'}}`: the row needs a field above `x, y` and
below `z, z'`. -/

def rec1 (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def mono (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def poly (i : Nat) (nm c : List (Label × Sig2)) (t : Option Nat) : Sig2 :=
  .fct [.row ⟨["a", "b", "G"], i⟩] (rec1 nm (some 0)) (.ex [] (rec1 c t))
def twice (n : Nat) (x y z z' : Sig2) : Bool :=
  leT [] (.fct [.row ⟨["p"], n⟩] (rec1 [("p", .val .int), ("u", rec1 [] (some 0)), ("v", rec1 [] (some 0))])
      (.ex [] (rec1 [("u", rec1 [] (some 0)), ("v", rec1 [] (some 0))])))
    (mono (rec1 [("p", .val .int), ("u", rec1 [("F", x)]), ("v", rec1 [("F", y)])])
      (rec1 [("u", rec1 [("F", z)]), ("v", rec1 [("F", z')])]))
def int1 (l : Label) : List (Label × Sig2) := [(l, .val .int)]
def Id₀ (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (rec1 [] (some 0)) (.ex [] (rec1 [] (some 0)))

-- a kept parameter that no longer occurs: the answer is `{} → {}`, not the ill-formed `∀ρ. {} → {}`
#guard twice 1 (mono (rec1 []) (rec1 (int1 "a"))) (mono (rec1 []) (rec1 (int1 "b"))) (poly 0 (int1 "a") [] none)
  (poly 0 [("G", Id₀ 0)] [] none)
-- keeping a type parameter of an upper bound: `∀α. {t : [= α]} → {t : [= α]}`
#guard twice 0 (Id₀ 0) (Id₀ 1) (.fct [.ty] (rec1 [("t", .typ (.var 0))]) (.ex [] (rec1 [])))
  (mono (rec1 [("t", .typ .int)]) (rec1 [("t", .typ .int)]))
-- a lower bound's parameter at a lower level, `Id@0`: `Id@1 ≤ Id@0` is refused by the measure
#guard twice 1 (Id₀ 1) (Id₀ 1) (mono (rec1 []) (rec1 [])) (mono (rec1 (int1 "a")) (rec1 (int1 "a")))
-- two polymorphic lower bounds with different fields
#guard twice 1 (poly 0 (int1 "a") (int1 "a") (some 0)) (poly 1 [] [] (some 0)) (mono (rec1 (int1 "a")) (rec1 []))
  (poly 0 (int1 "a" ++ [("G", Id₀ 0)]) [] (some 0))

end FctTest

end Interp
