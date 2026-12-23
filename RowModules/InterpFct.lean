import RowModules.InterpMonoComplete

/-!
# Functors with row parameters: the checker is complete for `Sub2` (2026-12-23)

`leT_fct_complete`: for `∀ks. Σ → C` and `∀ks'. Σ' → C'`, the official checker accepts **every** pair
that the specification's `Sub2` relates, when
* `Σ, C, Σ', C'` have no binders inside (`Sig2.Mono`), and the functors are well-kinded and well-formed;
* the parameters `ks` of the left functor occur, if rows, only as record tails reached through record
  fields (`RowFO`), any number of times, and, if types, rooted in `Σ` (`TyRooted`).

The parameters `ks'` of the right functor may occur anywhere. Witnesses are unrestricted: `Sub2` may use
any rows of the right levels. Neither the exact remainder nor D8's largest row is enough here
(`LevelLimit` in `D8ProbeTests.lean`, `FctTest` below).

`leT_trans_fct`: so what the checker accepts is transitive between functors of the fragment, through any
middle signature.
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

theorem Mono_rename {s : Sig2} (h : s.Mono) : ∀ g : Nat → Nat, (s.rename g).Mono := by
  induction h with
  | val => exact fun _ => .val
  | typ => exact fun _ => .typ
  | @str r hn _ ih =>
    intro g
    refine .str (by rw [Row2.rename_labels]; exact hn) fun p hp => ?_
    rw [Row2.rename_fields] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ih q hq g
  | fct _ _ h₁ h₂ => intro g; exact .fct (h₁ _) (h₂ _)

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

theorem fns_leA_mono {K : Nat} {m₀ : LV K} {Γ : Ctx2} {a b : Sig2}
    (hm : LexF (K + 2) (muA maxLv K (.ex [] a) (.ex [] b)) m₀.v) (ha : a.Mono) (hb : b.Mono)
    (ak : a.WK Γ) (aw : a.WF Γ) (bk : b.WK Γ) (bw : b.WF Γ) (at_ : (ASig2.ex [] a).tl maxLv ≤ K)
    (bt : (ASig2.ex [] b).tl maxLv ≤ K) (h : Sub2 Γ a b) :
    (fns m₀).leA Γ (.ex [] a) (.ex [] b) = true := by
  obtain ⟨n, d⟩ := exact_of_mono _ (Nat.le_refl _) ha hb h
  have dA : ASubXH Γ (n + 1) (.ex [] a) (.ex [] b) :=
    .ex (ks := []) (ks' := []) (fun _ => .int) (fun _ => .var 0)
      ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      (by rw [List.length_nil, Sig2.subst_inst00]; exact d)
  have r : ∀ {c : Sig2}, c.WF Γ → (ASig2.ex [] c).WF Γ := fun h =>
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  exact (fns_of_subTW (⟨muA maxLv K (.ex [] a) (.ex [] b)⟩ : LV K)).2 Γ _ _ rfl
    ((subTW_exact maxLv K (n + 1)).2 Γ _ _ dA.strat.weak ak (r aw) bk (r bw) at_ bt) m₀ hm

/-! ## The interpolating candidate -/

/-- An interpolated witness that passes the checks is accepted, unless an earlier one is. -/
theorem firstOk_of_solveI {R : Fns} {Δ : Ctx2} {ks : List Kind2} {w₀ : Option Wit}
    {probs : List Prob} {p : Wit → Bool}
    (hp : ∀ w w', sameWit ks.length w w' = true → p w = p w') {w : Wit}
    (hr : ks.any Kind2.isRow = true)
    (h : solveI R Δ ks probs ((w₀.orElse fun _ => complSolver maxLv Δ ks probs).map (·.1)) = some w)
    (hk : witOkB Δ ks w.1 w.2 = true) (hw : p w = true) :
    (firstOk R Δ ks w₀ probs p).isSome := by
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
      have hf : (solveI R Δ ks probs
          ((w₀.orElse fun _ => complSolver maxLv Δ ks probs).map (·.1))).filter (fun w =>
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

theorem ex_nil_inv {Γ : Ctx2} {a b : Sig2} (h : ASub2 Γ (.ex [] a) (.ex [] b)) : Sub2 Γ a b := by
  obtain ⟨_, h⟩ := h
  cases h with
  | ex ts rs _ d => rw [List.length_nil, Sig2.subst_inst00] at d; exact ⟨_, d⟩

theorem lvlWitsB_of_lv {Δ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2} (h : WitFits Δ ks rs)
    (hb : ∀ i (hi : i < ks.length), ks[i] = .ty → (rs i).bn = 0) : lvlWitsB maxLv ks rs = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => simp [hb i hi' hk]
  | row L => simpa using h.lv.lvW i hi' L hk

/-! ## Rule (fct) -/

/-- **Completeness for functors with row parameters**, for the specification's subtyping. -/
theorem leT_fct_complete {Γ : Ctx2} {ks ks' : List Kind2} {s C s' C' : Sig2}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex [] C)).WK Γ) (fw : (Sig2.fct ks s (.ex [] C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex [] C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex [] C')).WF Γ)
    (hty : TyRooted ks s) (fs : s.RowFO ks.length) (fC : C.RowFO ks.length)
    (h : Sub2 Γ (.fct ks s (.ex [] C)) (.fct ks' s' (.ex [] C'))) :
    leT Γ (.fct ks s (.ex [] C)) (.fct ks' s' (.ex [] C')) = true := by
  let F := Sig2.fct ks s (.ex [] C)
  let G := Sig2.fct ks' s' (.ex [] C')
  let K := max (F.tl maxLv) (G.tl maxLv)
  let Δ := ks' ++ Γ
  let g := Ren.lift (· + ks'.length) ks.length
  show (fns (K := K) ⟨muS maxLv K F G 2⟩).le Γ F G = true
  rw [fns]
  simp only [leS]
  split
  · rfl
  rename_i hne
  have hm : LexF (K + 2) (muS maxLv K F G 1) (muS maxLv K F G 2) :=
    mvec_tag (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.lt_succ_self 1)
  split
  case isFalse hn => exact absurd hm hn
  generalize hmm : (⟨muS maxLv K (.fct ks s (.ex [] C)) (.fct ks' s' (.ex [] C')) 1⟩ : LV K) = mm
  have hK : F.tl maxLv ≤ K := Nat.le_max_left _ _
  have hK' : G.tl maxLv ≤ K := Nat.le_max_right _ _
  -- the given witnesses
  obtain ⟨n, h⟩ := h
  cases h with
  | refl => exact absurd rfl hne
  | @fct _ _ _ _ _ _ _ _ ts rs hw d c =>
  rw [ex_subst] at c
  have hc := ex_nil_inv ⟨_, c⟩
  have hd : Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) := ⟨_, d⟩
  obtain ⟨ts₀, rs₀, hw₀, hts⟩ := wits_of_sub (m := ks'.length) fw.2.1 fw.1 hty gw.2.1 hd.choose_spec
  have tk := (wits_ok hw₀ gk.1 gw.2.1).1
  -- instances with rows that are well-formed and without binders
  have inst : ∀ rs₂ : Nat → Tail2, WitFits Δ ks rs₂ →
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₂ i).WK Δ ∧ (rs₂ i).WF Δ) →
      (∀ i, ∀ p ∈ (rs₂ i).fields, p.2.Mono) → ∀ {t : Sig2}, t.Mono → t.WK (ks ++ Γ) →
      t.WF (ks ++ Γ) → (t.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).Mono ∧
        (t.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).WK Δ ∧
        (t.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).WF Δ := by
    intro rs₂ fit ok fm t mt tk' tw
    have hok := Subst2.inst_okL (Γ := Γ) (ks' := ks')
      (witWKB_of tk fun i hi L hk => (ok i hi L hk).1) fit.lacks (fun i hi L hk => (ok i hi L hk).2)
    have wf := Sig2.WF_subst hok t tk' tw
    refine ⟨Mono_subst mt wf fun i p hp => ?_, Sig2.WK_subst hok t tk', wf⟩
    simp only [Subst2.inst] at hp
    split at hp
    · exact fm i p hp
    · simp [Tail2.fields] at hp
  -- acceptance, for a witness whose instances are such
  let p : Wit → Bool := fun w =>
    witFitsB (ks' ++ Γ) ks w.2 &&
      (fns mm).le (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
      (fns mm).leA (ks' ++ Γ) ((ASig2.ex [] C).subst (Subst2.inst ks.length ks'.length w.1 w.2))
        (.ex [] C')
  have acc : ∀ w : Wit, WitFits Δ ks w.2 → lvlWitsB maxLv ks w.2 = true →
      (∀ t : Sig2, t.Mono → t.WK (ks ++ Γ) → t.WF (ks ++ Γ) →
        (t.subst (Subst2.inst ks.length ks'.length w.1 w.2)).Mono ∧
        (t.subst (Subst2.inst ks.length ks'.length w.1 w.2)).WK Δ ∧
        (t.subst (Subst2.inst ks.length ks'.length w.1 w.2)).WF Δ) →
      Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) →
      Sub2 Δ (C.subst (Subst2.inst ks.length ks'.length w.1 w.2)) C' → p w = true := by
    intro w fit lvB ok d' c'
    obtain ⟨t₁, t₂⟩ := fct_child_tl (ks' := ks') (ts := w.1) lvB hK
    obtain ⟨a₁, a₂, a₃⟩ := ok s ms fk.1 fw.2.1
    obtain ⟨b₁, b₂, b₃⟩ := ok C mC fk.2 fw.2.2.2
    have dD := dec_fct_dom (K := K) (ks' := ks') (s' := s') (x' := .ex [] C') (ts := w.1) lvB hK
    have dC := dec_fct_cod (K := K) (ks' := ks') (s' := s') (x' := .ex [] C') (ts := w.1) lvB hK
    have hG : s'.tl maxLv ≤ K ∧ (ASig2.ex [] C').tl maxLv ≤ K := by
      have := hK'
      simp only [G, Sig2.tl] at this
      omega
    simp only [p, Bool.and_eq_true]
    refine ⟨⟨witFitsB_complete fit, fns_le_mono (by rw [← hmm]; exact dD) ms' a₁ gk.1 gw.2.1 a₂ a₃
      hG.1 t₁ d'⟩, ?_⟩
    rw [ex_subst] at dC t₂ ⊢
    exact fns_leA_mono (by rw [← hmm]; exact dC) b₁ mC' b₂ b₃ gk.2 gw.2.2.2 t₂ hG.2 c'
  have hp : ∀ w w', sameWit ks.length w w' = true → p w = p w' := fun w w' e => by
    simp only [p, sameWit_inst e, sameWit_fits e]
  show (firstOk (fns mm) (ks' ++ Γ) ks (wits ks s' s)
    (fctProbs ks ks' s (.ex [] C) s' (.ex [] C')) p).isSome = true
  cases hr : ks.any Kind2.isRow with
  | false =>
    -- no row to solve for: the types found by lookup do
    have noRow : ∀ i (hi : i < ks.length) L, ks[i] = .row L → False := fun i hi L hk => by
      have := List.any_eq_false.mp hr _ (List.getElem_mem hi)
      rw [hk] at this; exact this rfl
    have fit : ∀ rs₂, WitFits Δ ks rs₂ := fun _ i hi L hk => (noRow i hi L hk).elim
    have e : ∀ t : Sig2, t.WK (ks ++ Γ) → ∀ rs₂, t.subst (Subst2.inst ks.length ks'.length ts₀ rs₀) =
        t.subst (Subst2.inst ks.length ks'.length ts₀ rs₂) := fun t ht rs₂ =>
      (inst_agree (Γ := Γ) (fun _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim).1 t ht
    have e' : ∀ t : Sig2, t.WK (ks ++ Γ) → t.subst (Subst2.inst ks.length ks'.length ts₀ rs₀) =
        t.subst (Subst2.inst ks.length ks'.length ts rs) := fun t ht =>
      (inst_agree (Γ := Γ) hts fun i hi L hk => (noRow i hi L hk).elim).1 t ht
    refine firstOk_of hp (.inl hw₀) (acc _ (fit _)
      (lvlWitsB_of (rs := rs₀) hw₀ (fun _ _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim)
      (fun t mt tk' tw => ?_) ?_ ?_)
    · simp only
      rw [e t tk' fun _ => .var 0]
      exact inst _ (fit _) (fun i hi L hk => (noRow i hi L hk).elim)
        (fun _ _ hp => by simp [Tail2.fields] at hp) mt tk' tw
    · simp only; rw [e' s fk.1]; exact hd
    · simp only; rw [e' C fk.2]; exact hc
  | true =>
    -- move the source under the target's binders
    have hR : Ctx2.RenOk g (ks ++ Γ) (ks ++ Δ) := (renOk_shift ks' Γ).lift ks
    have hprobs : fctProbs ks ks' s (.ex [] C) s' (.ex [] C') =
        [(.ex [] (C.rename g), .ex [] C', true), (.ex [] (s.rename g), .ex [] s', false)] := by
      simp only [fctProbs, ASig2.rename, List.length_nil, Ren.lift_zero_fun]
      rfl
    have fs₁ : (s.rename g).RowFO ks.length := Sig2.RowFO_rename fs
    have fC₁ : (C.rename g).RowFO ks.length := Sig2.RowFO_rename fC
    rw [hprobs]
    obtain ⟨f, hf, h₁, h₂⟩ : ∃ f, probFuel [(.ex [] (C.rename g), .ex [] C', true),
        (.ex [] (s.rename g), .ex [] s', false)] = f + 1 ∧ (s.rename g).recDepth < f ∧
        (C.rename g).recDepth < f := by
      refine ⟨_, rfl, ?_, ?_⟩ <;>
      · have := Sig2.recDepth_le_ssz (s.rename g)
        have := Sig2.recDepth_le_ssz (C.rename g)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ASig2.ssz]
        omega
    obtain ⟨cU, cL⟩ := collectAll_fct (f := f) (C' := C') (s' := s') fs₁ fC₁
    obtain ⟨sol, core⟩ := rowI_core
      (h := fun n j l => (fns mm).interp n Δ Δ
        (boundsOf (collectS ks.length f 0 0 true (s.rename g) s') j l)
        (boundsOf (collectS ks.length f 0 0 true (C.rename g) C') j l)) hw
      (Mono_rename ms g) (Mono_rename mC g) ms' mC' (Sig2.WF_rename hR s fw.2.1)
      (Sig2.WF_rename hR C fw.2.2.2) gk.1 gw.2.1 gk.2 gw.2.2.2 fs₁ fC₁
      (Sig2.RootsAll_rename _ fw.1) (by rw [Sig2.rename_lift_inst]; exact hd) (by rw [Sig2.rename_lift_inst]; exact hc) h₁ h₂
      (fun n j l nA nU mA mU l' => interp_eq_midL mm nA nU mA mU l')
    obtain ⟨rsL, hL, row, other⟩ := mapM_rows' (ks := ks)
      (g := fun i L => rowOf (fun l => (fns mm).interp L.lv Δ Δ
        (boundsOf (collectS ks.length f 0 0 true (s.rename g) s') i l)
        (boundsOf (collectS ks.length f 0 0 true (C.rename g) C') i l)) i
        (collectS ks.length f 0 0 true (C.rename g) C')) sol
    obtain ⟨fit, d', c', ok⟩ := core (fun i => rsL.getD i (.var 0)) (fun j hj L hk =>
      Option.some.inj ((row j hj L hk).symm.trans (sol j hj L hk).choose_spec))
    rw [Sig2.rename_lift_inst] at d' c'
    have e : ∀ t : Sig2, t.WK (ks ++ Γ) →
        t.subst (Subst2.inst ks.length ks'.length ts₀ fun i => rsL.getD i (.var 0)) =
        t.subst (Subst2.inst ks.length ks'.length ts fun i => rsL.getD i (.var 0)) := fun t ht =>
      (inst_agree (Γ := Γ) hts fun _ _ _ _ => rfl).1 t ht
    have fm : ∀ i, ∀ p ∈ (rsL.getD i (Tail2.var 0)).fields, p.2.Mono := by
      intro i p hp
      cases hk : ks[i]? with
      | none =>
        rw [other i (by rw [hk]; simp)] at hp; simp [Tail2.fields] at hp
      | some k =>
        cases k with
        | ty => rw [other i (by rw [hk]; simp)] at hp; simp [Tail2.fields] at hp
        | row L =>
          obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hk
          exact (ok i hi L hk).2.2 p hp
    refine firstOk_of_solveI (w := (ts₀, fun i => rsL.getD i (.var 0))) hp hr ?_ ?_ ?_
    · unfold solveI
      simp only [hf, cU, cL, hw₀]
      refine Option.map_eq_some_iff.mpr ⟨rsL, hL, rfl⟩
    · exact witOkB_of tk fun i hi L hk => ⟨(ok i hi L hk).1, (ok i hi L hk).2.1⟩
    · refine acc _ fit (lvlWitsB_of_lv fit fun i hi hk => ?_) (fun t mt tk' tw =>
        inst _ fit (fun i hi L hk => ⟨(ok i hi L hk).1, (ok i hi L hk).2.1⟩) fm mt tk' tw) ?_ ?_
      · simp only
        rw [other i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl
      · simp only; rw [e s fk.1]; exact d'
      · simp only; rw [e C fk.2]; exact c'

/-- The fragment of `leT_fct_complete`, for the left functor. -/
structure FctFO (ks : List Kind2) (s C : Sig2) : Prop where
  dom : s.Mono
  cod : C.Mono
  tys : TyRooted ks s
  rowsD : s.RowFO ks.length
  rowsC : C.RowFO ks.length

/-- **Transitivity** between functors of the fragment, through any signature. -/
theorem leT_trans_fct {Γ : Ctx2} {ks ks' : List Kind2} {s C s' C' W : Sig2} (f : FctFO ks s C)
    (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex [] C)).WK Γ) (fw : (Sig2.fct ks s (.ex [] C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex [] C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex [] C')).WF Γ)
    (h₁ : leT Γ (.fct ks s (.ex [] C)) W = true) (h₂ : leT Γ W (.fct ks' s' (.ex [] C')) = true) :
    leT Γ (.fct ks s (.ex [] C)) (.fct ks' s' (.ex [] C')) = true :=
  leT_fct_complete f.dom f.cod ms' mC' fk fw gk gw f.tys f.rowsD f.rowsC
    ((leT_sound h₁).trans (leT_sound h₂))

/-! ## The hypotheses hold where they should -/

namespace FctTest

def ks : List Kind2 := [.row ⟨["p"], 0⟩]
/-- `{..ρ}`, with `ρ` at level 0 and lacking `p`. -/
def R : Sig2 := .str (.tail (.var 0))
/-- `{p : int, F : A}` and `{F : B}`, where only `mid A B` has level 0 (`MidTest`). -/
def D : Sig2 := .str (.cons "p" (.val .int) (.cons "F" MidTest.A .nil))
def C' : Sig2 := .str (.cons "F" MidTest.B .nil)
/-- `{u : {..ρ}, v : {..ρ}}` against `{u : {F : B}, v : {F : {x : {a, ..π}}}}`: two demands on `F`. -/
def R₂ : Sig2 := .str (.cons "u" R (.cons "v" R .nil))
def C₂ (x : Sig2) : Sig2 := .str (.cons "u" C' (.cons "v" (.str (.cons "F" (.str (.cons "x" x .nil)) .nil)) .nil))

def okB (C C' : Sig2) : Bool :=
  R.monoB && C.monoB && D.monoB && C'.monoB &&
    (Sig2.fct ks R (.ex [] C)).wkB MidTest.Γ && (Sig2.fct ks R (.ex [] C)).wfB MidTest.Γ &&
    (Sig2.fct [] D (.ex [] C')).wkB MidTest.Γ && (Sig2.fct [] D (.ex [] C')).wfB MidTest.Γ
def new (C C' : Sig2) : Bool := leT MidTest.Γ (.fct ks R (.ex [] C)) (.fct [] D (.ex [] C'))
def old (C C' : Sig2) : Bool :=
  subTD maxLv (complSolver maxLv) MidTest.Γ (.fct ks R (.ex [] C)) (.fct [] D (.ex [] C'))

-- within the fragment, accepted, and only thanks to interpolation
#guard okB R C' && new R C' && !old R C'
#guard okB R₂ (C₂ MidTest.cl) && new R₂ (C₂ MidTest.cl) && !old R₂ (C₂ MidTest.cl)
-- a demand for the tail of level 1 cannot be met by a row of level 0
#guard okB R₂ (C₂ MidTest.op) && !new R₂ (C₂ MidTest.op)

end FctTest

end Interp
