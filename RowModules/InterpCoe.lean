import RowModules.Interp
import RowModules.CoeTComplete

/-!
# Coercions along the checker with interpolated rows (2026-12-23)

`coeT`, `coeAT` generate the coercion for `s ≤ t` by following `Interp.fns`: the same candidates, the
same measure. As there, the functions are not recursive, and `cfns` ties the recursion.
* `coeT_typed`, `coeAT_typed`: the coercion has type `⟦s⟧ → ⟦t⟧`.
* `coeT_isSome`, `coeAT_isSome`: it exists whenever the checker accepts, for well-kinded, well-formed
  signatures. Every candidate is well-kinded and well-formed (`firstOk_good`): the exact witnesses, the
  solver's, and the interpolated ones, which are checked.
-/

open RowModules

namespace Interp

/-! ## Candidates are well-kinded and well-formed -/

/-- What a coercion needs of witnesses. -/
def WitGood (Δ : Ctx2) (ks : List Kind2) (w : (Nat → Ty) × (Nat → Tail2)) : Prop :=
  (∀ i (hi : i < ks.length), ks[i] = .ty → (w.1 i).WK Δ) ∧
    ∀ i (hi : i < ks.length) L, ks[i] = .row L → (w.2 i).WK Δ ∧ (w.2 i).WF Δ

theorem witOkB_good {Δ : Ctx2} {ks : List Kind2} {w : Wit} (h : witOkB Δ ks w.1 w.2 = true) :
    WitGood Δ ks w := by
  simp only [witOkB, Bool.and_eq_true, List.all_eq_true] at h
  have kok := Subst2.inst_kok (Γ := Δ) (ks' := []) (ts := w.1) (rs := w.2) h.1
  refine ⟨fun i hi hk => ?_, fun i hi L hk => ⟨?_, ?_⟩⟩
  · have := kok.1 i (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])
    simpa [Subst2.inst, hi] using this
  · have := kok.2 i L (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])
    simpa [Subst2.inst, hi] using this
  · have := h.2 i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, hk] at this
    exact Tail2.wfB_sound _ this

theorem firstOk_good {R : Option Wit → Option Wit} {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {probs : List Prob}
    {p : Wit → Bool} {w : Wit} (hk : src.WK Δ) (hw : src.WF Δ)
    (h : firstOk R Δ ks (wits ks src tgt) probs p = some w) : WitGood Δ ks w := by
  rcases (firstOk_spec h).2 with h | h | h
  · exact wits_ok (ts := w.1) (rs := w.2) h hk hw
  · exact genSolver_ok _ _ _ _ w.1 w.2 h
  · exact witOkB_good h

/-! ## The generator -/

/-- The witness (fct) uses, chosen as in the checker, and checked to be well-kinded. -/
def pickFct (R : Fns) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2) (ks' : List Kind2)
    (s' : Sig2) (x' : ASig2) : Option Wit :=
  (firstOk (solveF R (ks' ++ Γ) ks ks' s x s' x') (ks' ++ Γ) ks (wits ks s' s) (fctProbs ks ks' s x s' x') fun w =>
    witFitsB (ks' ++ Γ) ks w.2 && R.le (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
      R.leA (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length w.1 w.2)) x').filter fun w =>
    witWKB (ks' ++ Γ) ks w.1 w.2

/-- The witness (ex) uses. -/
def pickEx (R : Fns) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (ks' : List Kind2) (s' : Sig2) :
    Option Wit :=
  (firstOk (fun w => solveI R (ks ++ Γ) ks' (exProbs ks ks' s s') (w.map (·.1))) (ks ++ Γ) ks'
    (wits ks' s s') (exProbs ks ks' s s') fun w =>
    witFitsB (ks ++ Γ) ks' w.2 && R.le (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length w.1 w.2))).filter
    fun w => witWKB (ks ++ Γ) ks' w.1 w.2

/-- The generator's functions, for problems below a given measure. -/
structure CFns where
  c : Ctx2 → Sig2 → Sig2 → Option Tm
  cA : Ctx2 → ASig2 → ASig2 → Option Tm

/-- The body of a record coercion, with the source record as term variable 0. -/
def coeRW (C : CFns) (Γ : Ctx2) (r : Row2) : Row2 → Option Tm
  | .nil => some .rnil
  | .cons l c' rest =>
    match r.access l with
    | none => none
    | some (p, c) =>
      match C.c Γ c c', coeRW C Γ r rest with
      | some k, some t => some (.rcons l (.app k ((Tm.var 0).projs p)) t)
      | _, _ => none
  | .tail (.var j) =>
    match r.tailAccess with
    | some (p, j') => if j' = j then some (.rcons tailLabel ((Tm.var 0).projs p) .rnil) else none
    | none => none
  | .tail (.nest r'') => (coeRW C Γ r r'').map fun t => .rcons tailLabel t .rnil
termination_by r' => sizeOf r'

def cS {K : Nat} (m₀ : LV K) (rec : ∀ mm : LV K, LexF (K + 2) mm.v m₀.v → CFns) (Γ : Ctx2)
    (s t : Sig2) : Option Tm :=
  if s = t then some (.lam s.tr (.var 0)) else
  let mm : LV K := ⟨muS maxLv K s t 1⟩
  if hm : LexF (K + 2) mm.v m₀.v then
    let C := rec mm hm
    match s, t with
    | .str r, .str r' => (coeRW C Γ r r').map (.lam r.tr)
    | .rcomp r, .rcomp r' => some (.lam (Sig2.rcomp r).tr (.lam r'.tr .rnil))
    | .sig x, .sig y => some (.lam (Sig2.sig x).tr (.lam y.tr .rnil))
    | .fct ks s₀ x, .fct ks' s' x' =>
      match pickFct (fns mm) Γ ks s₀ x ks' s' x' with
      | none => none
      | some (ts, rs) =>
        match C.c (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)),
          C.cA (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' with
        | some cd, some cc => some (.lam (Sig2.fct ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
            (.app cc (.app (.tapp (.var 1) (Subst2.witTys ks ts rs)) (.app cd (.var 0)))))))
        | _, _ => none
    | _, _ => none
  else none

def cAS {K : Nat} (m₀ : LV K) (rec : ∀ mm : LV K, LexF (K + 2) mm.v m₀.v → CFns) (Γ : Ctx2)
    (x y : ASig2) : Option Tm :=
  if beqA x y then some (.lam x.tr (.var 0)) else
  let mm : LV K := ⟨muA maxLv K x y⟩
  if hm : LexF (K + 2) mm.v m₀.v then
    let C := rec mm hm
    match x, y with
    | .ex ks s, .ex ks' s' =>
      match pickEx (fns mm) Γ ks s ks' s' with
      | none => none
      | some (ts, rs) =>
        match C.c (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) with
        | some c => some (.lam (ASig2.ex ks s).tr (.unpack ks.length (.var 0)
            (.pack (Subst2.witTys ks' ts rs) (.app c (.var 0))
              (s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)))))
        | none => none
  else none

def cfns {K : Nat} (m₀ : LV K) : CFns :=
  { c := cS m₀ fun mm _ => cfns mm
    cA := cAS m₀ fun mm _ => cfns mm }
termination_by m₀
decreasing_by all_goals assumption

/-- The coercion for `s ≤ t`. -/
def coeT (Γ : Ctx2) (s t : Sig2) : Option Tm :=
  let K := max (s.tl maxLv) (t.tl maxLv)
  (cfns (K := K) ⟨muS maxLv K s t 2⟩).c Γ s t

theorem muA_tag (K : Nat) (x y : ASig2) :
    LexF (K + 2) (muA maxLv K x y) (muS maxLv K (.sig x) (.sig y) 1) := dec_sig₁ x y

/-- The checker and the coercion for `x ≤ y`. -/
def leAT (Γ : Ctx2) (x y : ASig2) : Bool :=
  let K := max (x.tl maxLv) (y.tl maxLv)
  (fns (K := K) ⟨muS maxLv K (.sig x) (.sig y) 1⟩).leA Γ x y

def coeAT (Γ : Ctx2) (x y : ASig2) : Option Tm :=
  let K := max (x.tl maxLv) (y.tl maxLv)
  (cfns (K := K) ⟨muS maxLv K (.sig x) (.sig y) 1⟩).cA Γ x y

/-! ## Typing -/

theorem pickFct_spec {R : Fns} {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2} {ks' : List Kind2}
    {s' : Sig2} {x' : ASig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickFct R Γ ks s x ks' s' x' = some (ts, rs)) :
    witWKB (ks' ++ Γ) ks ts rs = true ∧ witFitsB (ks' ++ Γ) ks rs = true ∧
      R.le (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) = true ∧
      R.leA (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' = true := by
  obtain ⟨h, hk⟩ := Option.filter_eq_some_iff.mp h
  have := (firstOk_spec h).1
  simp only [Bool.and_eq_true] at this
  exact ⟨hk, this.1.1, this.1.2, this.2⟩

theorem pickEx_spec {R : Fns} {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {ks' : List Kind2} {s' : Sig2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : pickEx R Γ ks s ks' s' = some (ts, rs)) :
    witWKB (ks ++ Γ) ks' ts rs = true ∧ witFitsB (ks ++ Γ) ks' rs = true ∧
      R.le (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) = true := by
  obtain ⟨h, hk⟩ := Option.filter_eq_some_iff.mp h
  have := (firstOk_spec h).1
  simp only [Bool.and_eq_true] at this
  exact ⟨hk, this.1, this.2⟩

theorem coeRW_typed {C : CFns} {Γ : Ctx2}
    (ih : ∀ s t e Γt, s.WK Γ → t.WK Γ → C.c Γ s t = some e → Tm.infer Γt e = some (.arr s.tr t.tr))
    {r : Row2} (hr : r.WK Γ) (Γt : List FTy) : ∀ (r' : Row2) (e : Tm), r'.WK Γ →
      coeRW C Γ r r' = some e → Tm.infer (r.tr :: Γt) e = some r'.tr
  | .nil, e, _, h => by simp only [coeRW, Option.some.injEq] at h; subst h; rfl
  | .cons l c' rest, e, hr', h => by
      simp only [coeRW] at h
      split at h
      · cases h
      · rename_i p c hac
        split at h
        · rename_i k t hk ht
          simp only [Option.some.injEq] at h
          subst h
          have h1 := ih c c' k (r.tr :: Γt) (Row2.access_WK hr hac) hr'.1 hk
          have h2 := coeRW_typed ih hr Γt rest t hr'.2 ht
          have hp := Tm.infer_projs (Γ := r.tr :: Γt) p (e := .var 0) rfl (Row2.access_tr hac)
          exact Tm.infer_rcons (Tm.infer_app h1 hp) h2
        · cases h
  | .tail (.var j), e, _, h => by
      simp only [coeRW] at h
      split at h
      · rename_i p j' hta
        split at h
        · rename_i hj
          subst hj
          simp only [Option.some.injEq] at h
          subst h
          have hp := Tm.infer_projs (Γ := r.tr :: Γt) p (e := .var 0) rfl (Row2.tailAccess_tr hta)
          exact Tm.infer_rcons hp rfl
        · cases h
      · cases h
  | .tail (.nest r''), e, hr', h => by
      simp only [coeRW] at h
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Tm.infer_rcons (coeRW_typed ih hr Γt r'' t hr' ht) rfl
termination_by r' => sizeOf r'

theorem cfns_typed {K : Nat} : ∀ m₀ : LV K,
    (∀ Γ s t e Γt, s.WK Γ → t.WK Γ → (cfns m₀).c Γ s t = some e →
      Tm.infer Γt e = some (.arr s.tr t.tr)) ∧
    ∀ Γ x y e Γt, x.WK Γ → y.WK Γ → (cfns m₀).cA Γ x y = some e →
      Tm.infer Γt e = some (.arr x.tr y.tr) := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun Γ s t e Γt hs ht h => ?_, fun Γ x y e Γt hx hy h => ?_⟩
  · rw [cfns] at h
    simp only [cS] at h
    split at h
    · rename_i hst
      simp only [Option.some.injEq] at h
      subst h; subst hst; simp [Tm.infer]
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, ihA⟩ := ih ⟨muS maxLv K s t 1⟩ hm
    split at h
    · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Tm.infer_lam (coeRW_typed (ihS Γ) hs Γt _ b ht hb)
    · simp only [Option.some.injEq] at h; subst h; simp [Tm.infer, Sig2.tr]
    · simp only [Option.some.injEq] at h; subst h; simp [Tm.infer, Sig2.tr]
    · rename_i ks s₀ x ks' s' x' _
      split at h
      · cases h
      · rename_i ts rs hp
        split at h
        · rename_i cd cc hcd hcc
          simp only [Option.some.injEq] at h
          subst h
          have hk := Subst2.inst_kok (pickFct_spec hp).1
          obtain ⟨hs₀, hx⟩ := hs
          obtain ⟨hs', hx'⟩ := ht
          obtain ⟨Γ₂, hΓ₂⟩ : ∃ Γ₂, Γ₂ = s'.tr :: FCtx.shift ks'.length
              ((Sig2.fct ks s₀ x).tr :: Γt) := ⟨_, rfl⟩
          have h1 := ihS _ _ _ cd Γ₂ hs' (Sig2.WK_substK hk s₀ hs₀) hcd
          have h2 := ihA _ _ _ cc Γ₂ (ASig2.WK_substK hk x hx) hx' hcc
          rw [Sig2.tr_subst _ s₀ hs₀] at h1
          rw [ASig2.tr_subst _ x hx] at h2
          have hf : Tm.infer Γ₂ (.var 1) = some (.all ks.length
              ((FTy.arr s₀.tr x.tr).subst ((Subst.shiftBy ks'.length).lift ks.length))) := by
            rw [hΓ₂]; rfl
          have hv := Tm.infer_tapp (ts := Subst2.witTys ks ts rs) hf
            (Subst2.witTys_length ks ts rs)
          rw [Subst2.tapp_inst_tr ks Γ] at hv
          simp only [FTy.fsubst] at hv
          have h0 : Tm.infer Γ₂ (.var 0) = some s'.tr := by rw [hΓ₂]; rfl
          have hb := Tm.infer_app h2 (Tm.infer_app hv (Tm.infer_app h1 h0))
          rw [hΓ₂] at hb
          exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam hb))
        · cases h
    · cases h
  · rw [cfns] at h
    simp only [cAS] at h
    split at h
    · rename_i hst
      simp only [Option.some.injEq] at h
      subst h; rw [← beqA_eq hst]; simp [Tm.infer]
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, -⟩ := ih ⟨muA maxLv K x y⟩ hm
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    simp only at h
    split at h
    · cases h
    · rename_i ts rs hp
      split at h
      · rename_i c hc
        simp only [Option.some.injEq] at h
        subst h
        have hk := Subst2.inst_kok (pickEx_spec hp).1
        obtain ⟨Γ', hΓ'⟩ : ∃ Γ', Γ' = s.tr :: FCtx.shift ks.length ((ASig2.ex ks s).tr :: Γt) :=
          ⟨_, rfl⟩
        have h1 := ihS _ _ _ c Γ' hx (Sig2.WK_substK hk s' hy) hc
        rw [Sig2.tr_subst _ s' hy] at h1
        have h0 : Tm.infer Γ' (.var 0) = some s.tr := by rw [hΓ']; rfl
        have hp' := Tm.infer_pack (ts := Subst2.witTys ks' ts rs)
          (B := s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)) (Tm.infer_app h1 h0)
          (by rw [Subst2.witTys_length, Subst2.tapp_inst_tr ks' Γ])
        rw [Subst2.witTys_length] at hp'
        rw [hΓ'] at hp'
        have hu := Tm.infer_unpack (C := (ASig2.ex ks' s').tr) (n := ks.length) (B := s.tr)
          (Γ := (ASig2.ex ks s).tr :: Γt) (e₁ := .var 0) rfl hp'
        exact Tm.infer_lam hu
      · cases h

theorem coeT_typed {Γ : Ctx2} {s t : Sig2} {e : Tm} (Γt : List FTy) (hs : s.WK Γ) (ht : t.WK Γ)
    (h : coeT Γ s t = some e) : Tm.infer Γt e = some (.arr s.tr t.tr) :=
  (cfns_typed _).1 Γ s t e Γt hs ht h

theorem coeAT_typed {Γ : Ctx2} {x y : ASig2} {e : Tm} (Γt : List FTy) (hx : x.WK Γ) (hy : y.WK Γ)
    (h : coeAT Γ x y = some e) : Tm.infer Γt e = some (.arr x.tr y.tr) :=
  (cfns_typed _).2 Γ x y e Γt hx hy h

/-- A coercion between abstract signatures is generated only along subtyping. -/
theorem coeAT_asub {Γ : Ctx2} {x y : ASig2} {c : Tm} (h : coeAT Γ x y = some c) : ASub2 Γ x y := by
  simp only [coeAT] at h
  rw [cfns] at h
  simp only [cAS] at h
  split at h
  · rename_i e; exact beqA_eq e ▸ ASub2.refl Γ x
  split at h
  case isFalse => cases h
  obtain ⟨ks, s⟩ := x
  obtain ⟨ks', s'⟩ := y
  simp only at h
  split at h
  · cases h
  · rename_i ts rs hp
    obtain ⟨-, hf, hl⟩ := pickEx_spec hp
    exact ASub2.ex_of _ _ (witFitsB_sound hf) ((fns_sound _).1 _ _ _ hl)

/-! ## A coercion exists whenever the checker accepts -/

theorem coeRW_complete {C : CFns} {R : Fns} {Γ : Ctx2}
    (H : ∀ s t : Sig2, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → R.le Γ s t = true → (C.c Γ s t).isSome)
    {r : Row2} (hk : ∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ) (hb : tailLabel ∉ r.labels) :
    ∀ r' : Row2, (∀ p ∈ r'.fields, p.2.WK Γ ∧ p.2.WF Γ) →
      (r'.tailVar = none ∨ r'.tailVar = r.tailVar) →
      (∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ R.le Γ s₁ p.2 = true) →
      (coeRW C Γ r r').isSome
  | .nil, _, _, _ => by simp [coeRW]
  | .cons l c' rest, hk', ht, hs => by
      obtain ⟨s₁, hl, hsub⟩ := hs (l, c') (by simp [Row2.fields])
      obtain ⟨p, hp⟩ := Row2.access_of_lookup r hb hl
      have hm := List.mem_of_lookup hl
      have e₁ := H s₁ c' (hk _ hm).1 (hk _ hm).2 (hk' (l, c') (by simp [Row2.fields])).1
        (hk' (l, c') (by simp [Row2.fields])).2 hsub
      have e₂ := coeRW_complete H hk hb rest (fun q hq => hk' q (by simp [Row2.fields, hq]))
        (by simpa [Row2.tailVar] using ht) (fun q hq => hs q (by simp [Row2.fields, hq]))
      obtain ⟨k, hk₁⟩ := Option.isSome_iff_exists.mp e₁
      obtain ⟨t, ht₁⟩ := Option.isSome_iff_exists.mp e₂
      simp [coeRW, hp, hk₁, ht₁]
  | .tail (.var j), _, ht, _ => by
      simp only [Row2.tailVar, Tail2.tailVar, reduceCtorEq, false_or] at ht
      obtain ⟨p, hp⟩ := Row2.tailAccess_of_tailVar r hb ht.symm
      simp [coeRW, hp]
  | .tail (.nest r''), hk', ht, hs => by
      have := coeRW_complete H hk hb r'' (by simpa [Row2.fields, Tail2.fields] using hk')
        (by simpa [Row2.tailVar, Tail2.tailVar] using ht)
        (by simpa [Row2.fields, Tail2.fields] using hs)
      simp only [coeRW, Option.isSome_map]; exact this
termination_by r' => sizeOf r'

theorem leR_spec {R : Fns} {Γ : Ctx2} {r r' : Row2} (h : leR R Γ r r' = true) :
    (r'.tailVar = none ∨ r'.tailVar = r.tailVar) ∧
      ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ R.le Γ s₁ p.2 = true := by
  simp only [leR, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨Row2.tailLeB_sound h.1, fun p hp => ?_⟩
  have := h.2 p hp
  split at this
  · rename_i s₁ hl; exact ⟨s₁, hl, this⟩
  · cases this

theorem cfns_complete {K : Nat} : ∀ m₀ : LV K,
    (∀ Γ s t, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → (fns m₀).le Γ s t = true →
      ((cfns m₀).c Γ s t).isSome) ∧
    ∀ Γ x y, x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → (fns m₀).leA Γ x y = true →
      ((cfns m₀).cA Γ x y).isSome := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun Γ s t ws fs wt ft h => ?_, fun Γ x y wx fx wy fy h => ?_⟩
  · rw [fns] at h
    simp only [leS] at h
    rw [cfns]
    simp only [cS]
    split at h
    · rename_i e; simp [e]
    rename_i hne
    simp only [hne, ite_false]
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, ihA⟩ := ih ⟨muS maxLv K s t 1⟩ hm
    simp only [hm, dite_true]
    split at h
    · obtain ⟨hk, hb⟩ := Sig2.str_parts ws fs
      obtain ⟨hk', -⟩ := Sig2.str_parts wt ft
      obtain ⟨ht, hs⟩ := leR_spec h
      simp only [Option.isSome_map]
      exact coeRW_complete (ihS _) hk hb _ hk' ht hs
    · rfl
    · rfl
    · rename_i ks s₀ x ks' s' x'
      obtain ⟨⟨ts, rs⟩, hw⟩ := Option.isSome_iff_exists.mp h
      have gd := firstOk_good wt.1 ft.2.1 hw
      have hp : pickFct (fns (⟨muS maxLv K (.fct ks s₀ x) (.fct ks' s' x') 1⟩ : LV K))
          Γ ks s₀ x ks' s' x' = some (ts, rs) := Option.filter_eq_some_iff.mpr
        ⟨hw, witWKB_of gd.1 fun i hi L hk => (gd.2 i hi L hk).1⟩
      obtain ⟨wkb', fit, d, c⟩ := pickFct_spec hp
      have hO := Subst2.inst_ok' wkb' fit fun i hi L hk => (gd.2 i hi L hk).2
      have e₁ := ihS _ s' _ wt.1 ft.2.1 (Sig2.WK_subst hO _ ws.1) (Sig2.WF_subst hO _ ws.1 fs.2.1) d
      have e₂ := ihA _ _ x' (ASig2.WK_subst hO _ ws.2) (ASig2.WF_subst hO _ ws.2 fs.2.2)
        wt.2 ft.2.2 c
      obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp e₁
      obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp e₂
      simp [hp, hcd, hcc]
    · cases h
  · rw [fns] at h
    simp only [leAS] at h
    rw [cfns]
    simp only [cAS]
    split at h
    · rename_i e; simp [e]
    rename_i hne
    simp only [hne, ite_false, Bool.false_eq_true]
    split at h
    case isFalse => cases h
    rename_i hm
    obtain ⟨ihS, -⟩ := ih ⟨muA maxLv K x y⟩ hm
    simp only [hm, dite_true]
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    obtain ⟨⟨ts, rs⟩, hw⟩ := Option.isSome_iff_exists.mp h
    have gd := firstOk_good wx fx.2 hw
    have hp : pickEx (fns (⟨muA maxLv K (.ex ks s) (.ex ks' s')⟩ : LV K)) Γ ks s ks' s' =
        some (ts, rs) := Option.filter_eq_some_iff.mpr
      ⟨hw, witWKB_of gd.1 fun i hi L hk => (gd.2 i hi L hk).1⟩
    obtain ⟨wkb', fit, d⟩ := pickEx_spec hp
    have hO := Subst2.inst_ok' wkb' fit fun i hi L hk => (gd.2 i hi L hk).2
    have e₁ := ihS _ s _ wx fx.2 (Sig2.WK_subst hO _ wy) (Sig2.WF_subst hO _ wy fy.2) d
    obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp e₁
    simp [hp, hcd]

theorem coeT_isSome {Γ : Ctx2} {s t : Sig2} (ws : s.WK Γ) (fs : s.WF Γ) (wt : t.WK Γ) (ft : t.WF Γ)
    (h : leT Γ s t = true) : (coeT Γ s t).isSome := (cfns_complete _).1 Γ s t ws fs wt ft h

theorem coeAT_isSome {Γ : Ctx2} {x y : ASig2} (wx : x.WK Γ) (fx : x.WF Γ) (wy : y.WK Γ) (fy : y.WF Γ)
    (h : leAT Γ x y = true) : (coeAT Γ x y).isSome := (cfns_complete _).2 Γ x y wx fx wy fy h

/-- The checker for abstract signatures accepts everything the one without interpolation does. -/
theorem leAT_of_asubTW {Γ : Ctx2} {x y : ASig2}
    (h : asubTW maxLv (complSolver maxLv) (max (x.tl maxLv) (y.tl maxLv)) Γ x y = true) :
    leAT Γ x y = true :=
  (fns_of_subTW (⟨muA maxLv _ x y⟩ : LV _)).2 Γ x y rfl h _ (muA_tag _ x y)

end Interp
