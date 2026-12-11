import RowModules.Translate

/-!
# Coercions (step 6c)

`coe Σ Σ'` builds a target function `⟦Σ⟧ → ⟦Σ'⟧` for `Σ ≤ Σ'`, and `coeA Ξ Ξ'` one for
`Ξ ≤ Ξ'`. This one generator covers matching, sealing, functor application and the
repacking done by `nf`.

* Syntactically equal signatures get the identity.
* `[= Ξ] ≤ [= Ξ']` rebuilds the dummy `λ_:⟦Ξ'⟧. {}`; no witnesses are needed.
* Structures project each field required by the right-hand side and coerce it.
* `∃n.Σ ≤ ∃m.Σ'` unpacks, coerces the body, and repacks with the witnesses from `matchG`.
* `∀n.Σ → Ξ ≤ ∀m.Σ' → Ξ'` needs witnesses for the left `∀` that satisfy the domain **and**
  the codomain at once. The domain alone may leave a variable unconstrained that the
  codomain needs (spec §4). Both constraints are encoded as one top-level matching problem
  (`fctProbSrc`, `fctProbTgt`): a functor field flips the variance of the codomain, so
  `Ξ[ts] ≤ Ξ'` becomes part of an ordinary `Sub`.

**C1** (`coe_typed`): whenever `coe Σ Σ' = some f`, `f : ⟦Σ⟧ → ⟦Σ'⟧` in every context. This
needs no subtyping derivation; elaboration fails when `coe` does.
-/

namespace RowModules

/-! ## The joint functor problem -/

/-- A functor field `∀0.(∀0.{} → Ξ) → ∃0.{}`. Its `Sub` against the same shape with `Ξ'`
holds iff `Ξ ≤ Ξ'`: the inner functor sits in the contravariant domain. -/
def flipField (x : ASig) : Sig := .fct 0 (.fct 0 (.str .nil) x) (.ex 0 (.str .nil))

/-- `Sub (∀n.Σ → Ξ) (∀m.Σ' → Ξ')` iff `ASub (∃m. fctProbSrc Σ' Ξ') (∃n. fctProbTgt Σ Ξ)`. -/
def fctProbSrc (s' : Sig) (x' : ASig) : Sig :=
  .str (.cons "d" s' (.cons "c" (flipField x') .nil))

def fctProbTgt (s : Sig) (x : ASig) : Sig :=
  .str (.cons "d" s (.cons "c" (flipField x) .nil))

/-! ## The generator -/

mutual
  def coe : Sig → Sig → Option Tm
    | .sig x, .sig y => some (.lam (Sig.sig x).tr (.lam y.tr .rnil))
    | .str r, .str r' =>
        if Sig.beq (.str r) (.str r') then some (.lam r.tr (.var 0))
        else (coeF r r').map (.lam r.tr)
    | .fct n s x, .fct m s' x' =>
        if Sig.beq (.fct n s x) (.fct m s' x') then some (.lam (Sig.fct n s x).tr (.var 0))
        else
          match ASig.matchG (.ex m (fctProbSrc s' x')) (.ex n (fctProbTgt s x)) with
          | none => none
          | some ts =>
            match coe s' (s.subst (Subst.inst n m ts)), coeA (x.subst (Subst.inst n m ts)) x' with
            | some cd, some cc =>
                some (.lam (Sig.fct n s x).tr (.tlam m (.lam s'.tr
                  (.app cc (.app (.tapp (.var 1) (((List.range n).map ts).map Ty.toF)) (.app cd (.var 0)))))))
            | _, _ => none
    | a, b => if Sig.beq a b then some (.lam a.tr (.var 0)) else none
  termination_by a b => a.size + b.size
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega

  def coeA : ASig → ASig → Option Tm
    | .ex n s, .ex m s' =>
        if ASig.beq (.ex n s) (.ex m s') then some (.lam (ASig.ex n s).tr (.var 0))
        else
          match ASig.matchG (.ex n s) (.ex m s') with
          | none => none
          | some ts =>
            match coe s (s'.subst (Subst.inst m n ts)) with
            | some c =>
                some (.lam (ASig.ex n s).tr (.unpack n (.var 0)
                  (.pack (((List.range m).map ts).map Ty.toF) (.app c (.var 0))
                    (s'.tr.subst ((Subst.shiftBy n).lift m)))))
            | none => none
  termination_by x y => x.size + y.size
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega

  /-- The body of a structure coercion, with the source record as term variable 0. -/
  def coeF (r : Fields) : Fields → Option Tm
    | .nil => some .rnil
    | .cons l s' rest =>
        match h : r.lookup l with
        | none => none
        | some s =>
            match coe s s', coeF r rest with
            | some c, some t => some (.rcons l (.app c (.proj (.var 0) l)) t)
            | _, _ => none
  termination_by r' => r.size + r'.size
  decreasing_by
    all_goals simp_wf
    · have := Fields.size_lookup h; simp only [Fields.size]; omega
    · simp only [Fields.size]; omega
end

/-! ## Typing (C1) -/

theorem Subst.ofList_range (n : Nat) (ts : Nat → Ty) {i : Nat} (hi : i < n) :
    Subst.ofList ((List.range n).map ts) i = ts i := by
  simp [Subst.ofList, hi]

/-- Instantiating a binder after shifting the outside by `m` = `inst n m`. -/
theorem FTy.subst_shift_lift_inst (A : FTy) (n m : Nat) (ts : Nat → Ty) :
    (A.subst ((Subst.shiftBy m).lift n)).subst
        (Subst.inst n 0 (Subst.ofList ((List.range n).map ts))) =
      A.subst (Subst.inst n m ts) := by
  rw [FTy.subst_comp]; apply FTy.subst_ext; intro i
  simp only [Subst.comp, Subst.lift, Subst.inst, Subst.shiftBy]
  by_cases hi : i < n
  · simp [hi, Ty.subst, Subst.inst, Subst.ofList_range n ts hi]
  · simp only [hi, ite_false, Ty.shift, Ty.rename, Ty.subst, Subst.inst,
      show ¬ (i - n + m + n < n) by omega]
    congr 1; omega

theorem Tm.infer_id (Γ : List FTy) (A : FTy) : Tm.infer Γ (.lam A (.var 0)) = some (.arr A A) := by
  simp [Tm.infer]

mutual
  theorem coe_typed : ∀ (a b : Sig) (f : Tm) (Γ : List FTy), coe a b = some f →
      Tm.infer Γ f = some (.arr a.tr b.tr)
    | .sig x, .sig y, f, Γ, h => by
        simp only [coe] at h; cases h; simp [Tm.infer, Sig.tr]
    | .str r, .str r', f, Γ, h => by
        simp only [coe] at h
        split at h
        · rename_i hb; cases h; cases Sig.eq_of_beq hb; exact Tm.infer_id _ _
        · cases hc : coeF r r' with
          | none => rw [hc] at h; cases h
          | some t =>
              rw [hc] at h; cases h
              have := coeF_typed r r' t Γ hc
              simp [Tm.infer, Sig.tr, this]
    | .fct n s x, .fct m s' x', f, Γ, h => by
        simp only [coe] at h
        split at h
        · rename_i hb; cases h; rw [Sig.eq_of_beq hb]; exact Tm.infer_id _ _
        · cases hm : ASig.matchG (.ex m (fctProbSrc s' x')) (.ex n (fctProbTgt s x)) with
          | none => rw [hm] at h; cases h
          | some ts =>
            rw [hm] at h
            simp only at h
            cases hd : coe s' (s.subst (Subst.inst n m ts)) with
            | none => rw [hd] at h; cases h
            | some cd =>
              cases hx : coeA (x.subst (Subst.inst n m ts)) x' with
              | none => rw [hd, hx] at h; cases h
              | some cc =>
                rw [hd, hx] at h; cases h
                obtain ⟨Γ₂, hΓ₂⟩ : ∃ Γ₂, Γ₂ = s'.tr :: FCtx.shift m ((Sig.fct n s x).tr :: Γ) :=
                  ⟨_, rfl⟩
                have h1 := coe_typed s' _ cd Γ₂ hd
                have h2 := coeA_typed _ x' cc Γ₂ hx
                rw [Sig.tr_subst] at h1
                rw [ASig.tr_subst] at h2
                have hf : Tm.infer Γ₂ (.var 1) =
                    some (.all n ((FTy.arr s.tr x.tr).subst ((Subst.shiftBy m).lift n))) := by
                  rw [hΓ₂]; rfl
                have hv := Tm.infer_tappT (ts := (List.range n).map ts) hf (by simp)
                rw [FTy.subst_shift_lift_inst] at hv
                have h0 : Tm.infer Γ₂ (.var 0) = some s'.tr := by rw [hΓ₂]; rfl
                have hb := Tm.infer_app h2 (Tm.infer_app hv (Tm.infer_app h1 h0))
                rw [hΓ₂] at hb
                exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam hb))
    | .val _, .val _, f, Γ, h | .typ _, .typ _, f, Γ, h
    | .val _, .typ _, f, Γ, h | .val _, .sig _, f, Γ, h | .val _, .str _, f, Γ, h
    | .val _, .fct _ _ _, f, Γ, h | .typ _, .val _, f, Γ, h | .typ _, .sig _, f, Γ, h
    | .typ _, .str _, f, Γ, h | .typ _, .fct _ _ _, f, Γ, h | .sig _, .val _, f, Γ, h
    | .sig _, .typ _, f, Γ, h | .sig _, .str _, f, Γ, h | .sig _, .fct _ _ _, f, Γ, h
    | .str _, .val _, f, Γ, h | .str _, .typ _, f, Γ, h | .str _, .sig _, f, Γ, h
    | .str _, .fct _ _ _, f, Γ, h | .fct _ _ _, .val _, f, Γ, h | .fct _ _ _, .typ _, f, Γ, h
    | .fct _ _ _, .sig _, f, Γ, h | .fct _ _ _, .str _, f, Γ, h => by
        simp only [coe] at h
        split at h
        · rename_i hb; cases h; rw [Sig.eq_of_beq hb]; exact Tm.infer_id _ _
        · cases h
  termination_by a b => a.size + b.size
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega

  theorem coeA_typed : ∀ (x y : ASig) (f : Tm) (Γ : List FTy), coeA x y = some f →
      Tm.infer Γ f = some (.arr x.tr y.tr)
    | .ex n s, .ex m s', f, Γ, h => by
        simp only [coeA] at h
        split at h
        · rename_i hb; cases h; rw [ASig.eq_of_beq hb]; exact Tm.infer_id _ _
        · cases hm : ASig.matchG (.ex n s) (.ex m s') with
          | none => rw [hm] at h; cases h
          | some ts =>
            rw [hm] at h
            simp only at h
            cases hc : coe s (s'.subst (Subst.inst m n ts)) with
            | none => rw [hc] at h; cases h
            | some c =>
              rw [hc] at h; cases h
              obtain ⟨Γ', hΓ'⟩ : ∃ Γ', Γ' = s.tr :: FCtx.shift n ((ASig.ex n s).tr :: Γ) := ⟨_, rfl⟩
              have h1 := coe_typed s _ c Γ' hc
              rw [Sig.tr_subst] at h1
              have h0 : Tm.infer Γ' (.var 0) = some s.tr := by rw [hΓ']; rfl
              have hp := Tm.infer_packT (ts := (List.range m).map ts)
                (B := s'.tr.subst ((Subst.shiftBy n).lift m)) (Tm.infer_app h1 h0)
                (by simp only [List.length_map, List.length_range]; rw [FTy.subst_shift_lift_inst])
              simp only [List.length_map, List.length_range] at hp
              rw [hΓ'] at hp
              have hu := Tm.infer_unpack (C := (ASig.ex m s').tr) (n := n) (B := s.tr)
                (Γ := (ASig.ex n s).tr :: Γ) (e₁ := .var 0) rfl hp
              exact Tm.infer_lam hu
  termination_by x y => x.size + y.size
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega

  theorem coeF_typed : ∀ (r r' : Fields) (t : Tm) (Γ : List FTy), coeF r r' = some t →
      Tm.infer (r.tr :: Γ) t = some r'.tr
    | r, .nil, t, Γ, h => by simp only [coeF] at h; cases h; rfl
    | r, .cons l s' rest, t, Γ, h => by
        simp only [coeF] at h
        split at h
        · cases h
        · rename_i s hl
          have := Fields.size_lookup hl
          cases hc : coe s s' with
          | none => rw [hc] at h; cases h
          | some c =>
            cases ht : coeF r rest with
            | none => rw [hc, ht] at h; cases h
            | some t' =>
              rw [hc, ht] at h; cases h
              have h1 := coe_typed s s' c (r.tr :: Γ) hc
              have h2 := coeF_typed r rest t' Γ ht
              simp [Tm.infer, h1, h2, Fields.tr_lookup, hl, Fields.tr]
  termination_by r r' => r.size + r'.size
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [Fields.size])
    all_goals omega
end

theorem coeA_typed₀ {x y : ASig} {f : Tm} (h : coeA x y = some f) :
    Tm.infer [] f = some (.arr x.tr y.tr) := coeA_typed x y f [] h

/-! ## Completeness: `Σ ≤ Σ'` implies that `coe` succeeds -/

theorem Fields.WF_lookup {l : Label} {s : Sig} : ∀ {r : Fields}, r.WF → r.lookup l = some s → s.WF
  | .nil, _, h => by simp [Fields.lookup] at h
  | .cons k t r, ⟨ht, hr⟩, h => by
      simp only [Fields.lookup] at h
      split at h
      · cases h; exact ht
      · exact Fields.WF_lookup hr h

theorem Subst.inst_zero (ts : Nat → Ty) (i : Nat) : Subst.inst 0 0 ts i = .var i := by
  simp [Subst.inst]

theorem Sig.subst_inst_zero (ts : Nat → Ty) (s : Sig) : s.subst (Subst.inst 0 0 ts) = s := by
  rw [Sig.subst_ext (Subst.inst_zero ts), Sig.subst_var]

theorem ASig.subst_inst_zero (ts : Nat → Ty) (x : ASig) : x.subst (Subst.inst 0 0 ts) = x := by
  rw [ASig.subst_ext (Subst.inst_zero ts), ASig.subst_var]

theorem flipField_subst (σ : Subst) (x : ASig) : (flipField x).subst σ = flipField (x.subst σ) := by
  simp only [flipField, Sig.subst, ASig.subst, Fields.subst]
  rw [ASig.subst_ext (fun i => by rw [Subst.lift_zero, Subst.lift_zero])]

theorem fctProbTgt_subst (σ : Subst) (s : Sig) (x : ASig) :
    (fctProbTgt s x).subst σ = fctProbTgt (s.subst σ) (x.subst σ) := by
  simp only [fctProbTgt, Sig.subst, Fields.subst, flipField_subst]

theorem flipField_WF {x : ASig} (h : x.WF) : (flipField x).WF := by
  simp [flipField, Sig.WF, ASig.WF, Fields.WF, Fields.labels, h]

theorem fctProb_WF {s : Sig} {x : ASig} (hs : s.WF) (hx : x.WF) :
    (fctProbSrc s x).WF ∧ (fctProbTgt s x).WF := by
  have := flipField_WF hx
  constructor <;> simp_all [fctProbSrc, fctProbTgt, Sig.WF, Fields.WF, Fields.labels]

/-- `Ξ ≤ Ξ'` iff `flipField Ξ ≤ flipField Ξ'`. -/
theorem flipField_sub {x x' : ASig} (h : ASub x x') : Sub (flipField x') (flipField x) := by
  refine .fct Ty.var ?_ ?_
  · rw [Sig.subst_inst_zero]
    refine .fct Ty.var ?_ ?_
    · simp only [Sig.subst, Fields.subst]; exact .str .nil
    · rw [ASig.subst_inst_zero]; exact h
  · simp only [ASig.subst, Sig.subst, Fields.subst]; exact .ex Ty.var (.str .nil)

theorem flipField_inv {x x' : ASig} (h : Sub (flipField x') (flipField x)) : ASub x x' := by
  obtain ⟨n, t, y, ts, he, hd, _⟩ := Sub.inv_fct h
  simp only [flipField, Sig.fct.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  rw [Sig.subst_inst_zero] at hd
  obtain ⟨n', t', y', ts', he', _, hc'⟩ := Sub.inv_fct hd
  simp only [Sig.fct.injEq] at he'
  obtain ⟨rfl, rfl, rfl⟩ := he'
  rwa [ASig.subst_inst_zero] at hc'

theorem fctProb_of_sub {s s' : Sig} {x x' : ASig} (hd : Sub s' s) (hc : ASub x x') :
    Sub (fctProbSrc s' x') (fctProbTgt s x) :=
  .str (.cons (by simp [fctProbSrc, Fields.lookup]) hd
    (.cons (by simp [fctProbSrc, Fields.lookup]) (flipField_sub hc) .nil))

theorem sub_of_fctProb {s s' : Sig} {x x' : ASig} (h : Sub (fctProbSrc s' x') (fctProbTgt s x)) :
    Sub s' s ∧ ASub x x' := by
  obtain ⟨r, hr, hf⟩ := Sub.inv_str h
  simp only [fctProbSrc, Sig.str.injEq] at hr; subst hr
  cases hf with
  | cons hl hs hrest =>
    simp [Fields.lookup] at hl; subst hl
    cases hrest with
    | cons hl' hs' _ =>
      simp [Fields.lookup] at hl'; subst hl'
      exact ⟨hs, flipField_inv hs'⟩

theorem Option.isSome_map' {α β} {f : α → β} {o : Option α} (h : o.isSome) : (o.map f).isSome := by
  cases o <;> simp_all

mutual
  theorem coe_complete : ∀ (a b : Sig), a.WF → b.WF → Sub a b → (coe a b).isSome
    | .val t, b, _, _, h => by
        cases h; simp [coe, Sig.beq]
    | .typ t, b, _, _, h => by
        cases h; simp [coe, Sig.beq]
    | .sig x, b, _, _, h => by
        cases h; simp [coe]
    | .str r, b, wa, wb, h => by
        obtain ⟨r', hb, hf⟩ : ∃ r', b = .str r' ∧ FSub r r' := by cases h; exact ⟨_, rfl, by assumption⟩
        subst hb
        simp only [coe]
        split
        · rfl
        · exact Option.isSome_map' (coeF_complete r r' wa.2 wb.2 hf)
    | .fct n s x, b, wa, wb, h => by
        obtain ⟨m, s', x', ts, hb, hd, hc⟩ : ∃ m s' x' ts, b = .fct m s' x' ∧
            Sub s' (s.subst (Subst.inst n m ts)) ∧ ASub (x.subst (Subst.inst n m ts)) x' := by
          cases h; exact ⟨_, _, _, _, rfl, by assumption, by assumption⟩
        subst hb
        simp only [coe]
        split
        · rfl
        · have hp := fctProb_of_sub hd hc
          rw [← fctProbTgt_subst] at hp
          have ⟨w₁, _⟩ := fctProb_WF wb.1 wb.2
          have ⟨_, w₂⟩ := fctProb_WF wa.1 wa.2
          obtain ⟨ts₀, hm⟩ := ASig.matchG_complete w₁ w₂ (.ex ts hp)
          have d := ASig.matchG_sound' w₁ w₂ hm
          rw [fctProbTgt_subst] at d
          obtain ⟨hd₀, hc₀⟩ := sub_of_fctProb d
          have i₁ := coe_complete s' (s.subst (Subst.inst n m ts₀)) wb.1
            (Sig.WF_subst _ s wa.1) hd₀
          have i₂ := coeA_complete (x.subst (Subst.inst n m ts₀)) x'
            (ASig.WF_subst _ x wa.2) wb.2 hc₀
          obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp i₁
          obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp i₂
          simp [hm, hcd, hcc]
  termination_by a b => a.size + b.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega

  theorem coeA_complete : ∀ (x y : ASig), x.WF → y.WF → ASub x y → (coeA x y).isSome
    | .ex n s, .ex m s', wx, wy, h => by
        simp only [coeA]
        split
        · rfl
        · obtain ⟨ts₀, hm⟩ := ASig.matchG_complete wx wy h
          have d := ASig.matchG_sound' wx wy hm
          have i := coe_complete s (s'.subst (Subst.inst m n ts₀)) wx (Sig.WF_subst _ s' wy) d
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp i
          simp [hm, hc]
  termination_by x y => x.size + y.size
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega

  theorem coeF_complete : ∀ (r r' : Fields), r.WF → r'.WF → FSub r r' → (coeF r r').isSome
    | r, .nil, _, _, _ => by simp [coeF]
    | r, .cons l s' rest, wr, ⟨ws', wrest⟩, h => by
        obtain ⟨s, hl, hs, hrest⟩ : ∃ s, r.lookup l = some s ∧ Sub s s' ∧ FSub r rest := by
          cases h; exact ⟨_, by assumption, by assumption, by assumption⟩
        have := Fields.size_lookup hl
        have i₁ := coe_complete s s' (Fields.WF_lookup wr hl) ws' hs
        have i₂ := coeF_complete r rest wr wrest hrest
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp i₁
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp i₂
        simp only [coeF]
        split
        · rename_i h'; rw [hl] at h'; cases h'
        · rename_i s₀ h'; rw [hl] at h'; cases h'; simp [hc, ht]
  termination_by r r' => r.size + r'.size
  decreasing_by
    all_goals simp_wf
    all_goals (try simp only [Fields.size])
    all_goals omega
end

/-- Sealing and matching never fail on a valid subtyping. -/
theorem coeA_complete' {x y : ASig} (wx : x.WF) (wy : y.WF) (h : ASub x y) :
    ∃ f, coeA x y = some f ∧ Tm.infer [] f = some (.arr x.tr y.tr) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (coeA_complete x y wx wy h)
  exact ⟨f, hf, coeA_typed₀ hf⟩

/-! ## Tests -/

namespace CoerceTests

private def fld (l : Label) (s : Sig) (r : Fields) : Fields := .cons l s r

-- {x : [int], y : [int]} ≤ {y : [int]}
#guard (coe (.str (fld "x" (.val .int) (fld "y" (.val .int) .nil))) (.str (fld "y" (.val .int) .nil))).isSome

-- sealing: ∃0.{t : [= int], f : [int → int]}  ≤  ∃1.{t : [= α], f : [α → α]}
private def impl : ASig := .ex 0 (.str (fld "t" (.typ .int) (fld "f" (.val (.arr .int .int)) .nil)))
private def spec : ASig := .ex 1 (.str (fld "t" (.typ (.var 0)) (fld "f" (.val (.arr (.var 0) (.var 0))) .nil)))
#guard (coeA impl spec).isSome
#guard ((coeA impl spec).bind (Tm.infer [])) = some (.arr impl.tr spec.tr)

-- a functor whose ∀ variable is fixed only by the codomain:
-- ∀1.{g : ∀0.{x : [α]} → {}} → ∃0.{v : [α]}   ≤   ∀0.{g : ∀0.{} → {}} → ∃0.{v : [base b]}
private def unit : ASig := .ex 0 (.str .nil)
private def F₁ : Sig :=
  .fct 1 (.str (fld "g" (.fct 0 (.str (fld "x" (.val (.var 0)) .nil)) unit) .nil))
    (.ex 0 (.str (fld "v" (.val (.var 0)) .nil)))
private def F₂ : Sig :=
  .fct 0 (.str (fld "g" (.fct 0 (.str .nil) unit) .nil))
    (.ex 0 (.str (fld "v" (.val (.base "b")) .nil)))
#guard (coe F₁ F₂).isSome
#guard ((coe F₁ F₂).bind (Tm.infer [])) = some (.arr F₁.tr F₂.tr)

-- not a subtype: no coercion
#guard (coe (.str (fld "x" (.val .int) .nil)) (.str (fld "y" (.val .int) .nil))).isNone

end CoerceTests

end RowModules
