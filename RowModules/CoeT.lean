import RowModules.StratRows
import RowModules.Source2
import RowModules.Decl2Sound

/-!
# Level-checked coercions and application, with fuel (2026-12-19)

The coercion generator (`coe2T`, `coeA2T`) and application matching (`matchAppT`) with every row
witness checked against the levels. They are the scaffold for the fuel-free versions
(`CoeTW.lean`), which are their limits (`CoeTWEq.lean`) and inherit typing (`coe2T_typed`) and
soundness (`coeA2T_asub`).
-/

namespace RowModules

/-! ## Witness choice, with levels -/

/-- The checks (fct) makes on candidate witnesses. -/
def fctOkT (lvl : List Kind2 → Nat) (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2)
    (ks' : List Kind2) (s' : Sig2) (x' : ASig2) (ts : Nat → Ty) (rs : Nat → Tail2) : Bool :=
  lvlWitsB lvl ks rs && witFitsB (ks' ++ Γ) ks rs && witWKB (ks' ++ Γ) ks ts rs &&
    subT lvl sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) &&
    asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x'

/-- The witnesses (fct) uses: the exact ones if they pass, else the solver's. -/
def pickFctT (lvl : List Kind2 → Nat) (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2)
    (ks' : List Kind2) (s' : Sig2) (x' : ASig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  match wits ks s' s with
  | some (ts, rs) =>
    if fctOkT lvl sv f Γ ks s x ks' s' x' ts rs then some (ts, rs) else
      match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
      | some (ts', rs') => if fctOkT lvl sv f Γ ks s x ks' s' x' ts' rs' then some (ts', rs') else none
      | none => none
  | none =>
      match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
      | some (ts', rs') => if fctOkT lvl sv f Γ ks s x ks' s' x' ts' rs' then some (ts', rs') else none
      | none => none

/-- The checks (ex) makes on candidate witnesses. -/
def exOkT (lvl : List Kind2 → Nat) (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2)
    (ks' : List Kind2) (s' : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) : Bool :=
  lvlWitsB lvl ks' rs && witFitsB (ks ++ Γ) ks' rs && witWKB (ks ++ Γ) ks' ts rs &&
    subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))

/-- The witnesses (ex) uses. -/
def pickExT (lvl : List Kind2 → Nat) (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2)
    (ks' : List Kind2) (s' : Sig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  match wits ks' s s' with
  | some (ts, rs) =>
    if exOkT lvl sv f Γ ks s ks' s' ts rs then some (ts, rs) else
      match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
      | some (ts', rs') => if exOkT lvl sv f Γ ks s ks' s' ts' rs' then some (ts', rs') else none
      | none => none
  | none =>
      match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
      | some (ts', rs') => if exOkT lvl sv f Γ ks s ks' s' ts' rs' then some (ts', rs') else none
      | none => none

theorem pickFctT_ok {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2}
    {ks' : List Kind2} {s' : Sig2} {x' : ASig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickFctT lvl sv f Γ ks s x ks' s' x' = some (ts, rs)) :
    fctOkT lvl sv f Γ ks s x ks' s' x' ts rs = true := by
  unfold pickFctT at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; assumption
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; assumption
        · cases h
      · cases h
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; assumption
      · cases h
    · cases h

theorem pickExT_ok {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2}
    {ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickExT lvl sv f Γ ks s ks' s' = some (ts, rs)) : exOkT lvl sv f Γ ks s ks' s' ts rs = true := by
  unfold pickExT at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; assumption
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; assumption
        · cases h
      · cases h
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; assumption
      · cases h
    · cases h

theorem pickFctT_wk {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2}
    {ks' : List Kind2} {s' : Sig2} {x' : ASig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickFctT lvl sv f Γ ks s x ks' s' x' = some (ts, rs)) : witWKB (ks' ++ Γ) ks ts rs = true := by
  have := pickFctT_ok h
  simp only [fctOkT, Bool.and_eq_true] at this
  exact this.1.1.2

theorem pickExT_wk {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2}
    {ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickExT lvl sv f Γ ks s ks' s' = some (ts, rs)) : witWKB (ks ++ Γ) ks' ts rs = true := by
  have := pickExT_ok h
  simp only [exOkT, Bool.and_eq_true] at this
  exact this.1.2

/-! ## The coercion generator, with levels -/

mutual
  def coe2T (lvl : List Kind2 → Nat) (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Option Tm
    | 0, _, _, _ => none
    | f + 1, Γ, s, t =>
      if s = t then some (.lam s.tr (.var 0)) else
      match s, t with
      | .str r, .str r' => (coeRT lvl sv f Γ r r').map (.lam r.tr)
      | .rcomp r, .rcomp r' => some (.lam (Sig2.rcomp r).tr (.lam r'.tr .rnil))
      | .sig x, .sig y => some (.lam (Sig2.sig x).tr (.lam y.tr .rnil))
      | .fct ks s₀ x, .fct ks' s' x' =>
        match pickFctT lvl sv f Γ ks s₀ x ks' s' x' with
        | none => none
        | some (ts, rs) =>
          match coe2T lvl sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)),
            coeA2T lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' with
          | some cd, some cc => some (.lam (Sig2.fct ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
              (.app cc (.app (.tapp (.var 1) (Subst2.witTys ks ts rs)) (.app cd (.var 0)))))))
          | _, _ => none
      | _, _ => none
  termination_by f => (f, 0, 0)
  /-- The body of a record coercion, with the source record as term variable 0; it follows the
  target row's nesting. -/
  def coeRT (lvl : List Kind2 → Nat) (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Option Tm
    | _, _, _, .nil => some .rnil
    | f, Γ, r, .cons l c' rest =>
      match r.access l with
      | none => none
      | some (p, c) =>
        match coe2T lvl sv f Γ c c', coeRT lvl sv f Γ r rest with
        | some k, some t => some (.rcons l (.app k ((Tm.var 0).projs p)) t)
        | _, _ => none
    | _, _, r, .tail (.var j) =>
      match r.tailAccess with
      | some (p, j') => if j' = j then some (.rcons tailLabel ((Tm.var 0).projs p) .rnil) else none
      | none => none
    | f, Γ, r, .tail (.nest r'') => (coeRT lvl sv f Γ r r'').map fun t => .rcons tailLabel t .rnil
  termination_by f _ _ r' => (f, 1, sizeOf r')
  def coeA2T (lvl : List Kind2 → Nat) (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Option Tm
    | 0, _, _, _ => none
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      match pickExT lvl sv f Γ ks s ks' s' with
      | none => none
      | some (ts, rs) =>
        match coe2T lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) with
        | some c => some (.lam (ASig2.ex ks s).tr (.unpack ks.length (.var 0)
            (.pack (Subst2.witTys ks' ts rs) (.app c (.var 0))
              (s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)))))
        | none => none
  termination_by f => (f, 0, 0)
end

/-! ## Coercions are well-typed -/

mutual
  theorem coe2T_typed (lvl : List Kind2 → Nat) (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2) (e : Tm)
      (Γt : List FTy), s.WK Γ → t.WK Γ → coe2T lvl sv f Γ s t = some e →
        Tm.infer Γt e = some (.arr s.tr t.tr)
    | 0, _, _, _, _, _, _, _, h => by simp [coe2T] at h
    | f + 1, Γ, s, t, e, Γt, hs, ht, h => by
        unfold coe2T at h
        by_cases hst : s = t
        · simp only [hst, ite_true, Option.some.injEq] at h
          subst h; subst hst; simp [Tm.infer]
        · simp only [hst, ite_false] at h
          split at h
          · -- records
            rename_i r r'
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
            exact Tm.infer_lam (coeRT_typed lvl sv f Γ r r' b Γt hs ht hb)
          · simp only [Option.some.injEq] at h; subst h; simp [Tm.infer, Sig2.tr]
          · simp only [Option.some.injEq] at h; subst h; simp [Tm.infer, Sig2.tr]
          · -- functors
            rename_i ks s₀ x ks' s' x'
            split at h
            · simp at h
            · rename_i ts rs hp
              split at h
              · rename_i cd cc hcd hcc
                simp only [Option.some.injEq] at h
                subst h
                have hk := Subst2.inst_kok (pickFctT_wk hp)
                obtain ⟨hs₀, hx⟩ := hs
                obtain ⟨hs', hx'⟩ := ht
                obtain ⟨Γ₂, hΓ₂⟩ : ∃ Γ₂, Γ₂ = s'.tr :: FCtx.shift ks'.length
                    ((Sig2.fct ks s₀ x).tr :: Γt) := ⟨_, rfl⟩
                have h1 := coe2T_typed lvl sv f _ _ _ cd Γ₂ hs' (Sig2.WK_substK hk s₀ hs₀) hcd
                have h2 := coeA2T_typed lvl sv f _ _ _ cc Γ₂ (ASig2.WK_substK hk x hx) hx' hcc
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
              · simp at h
          · simp at h
  termination_by f => (f, 0, 0)
  theorem coeRT_typed (lvl : List Kind2 → Nat) (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2) (e : Tm)
      (Γt : List FTy), r.WK Γ → r'.WK Γ → coeRT lvl sv f Γ r r' = some e →
        Tm.infer (r.tr :: Γt) e = some r'.tr
    | _, _, _, .nil, e, _, _, _, h => by
        simp only [coeRT, Option.some.injEq] at h; subst h; rfl
    | f, Γ, r, .cons l c' rest, e, Γt, hr, hr', h => by
        simp only [coeRT] at h
        split at h
        · simp at h
        · rename_i p c hac
          split at h
          · rename_i k t hk ht
            simp only [Option.some.injEq] at h
            subst h
            have h1 := coe2T_typed lvl sv f Γ c c' k (r.tr :: Γt) (Row2.access_WK hr hac) hr'.1 hk
            have h2 := coeRT_typed lvl sv f Γ r rest t Γt hr hr'.2 ht
            have hp := Tm.infer_projs (Γ := r.tr :: Γt) p (e := .var 0) rfl (Row2.access_tr hac)
            exact Tm.infer_rcons (Tm.infer_app h1 hp) h2
          · simp at h
    | _, _, r, .tail (.var j), e, Γt, _, _, h => by
        simp only [coeRT] at h
        split at h
        · rename_i p j' hta
          split at h
          · rename_i hj
            subst hj
            simp only [Option.some.injEq] at h
            subst h
            have hp := Tm.infer_projs (Γ := r.tr :: Γt) p (e := .var 0) rfl (Row2.tailAccess_tr hta)
            exact Tm.infer_rcons hp rfl
          · simp at h
        · simp at h
    | f, Γ, r, .tail (.nest r''), e, Γt, hr, hr', h => by
        simp only [coeRT] at h
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Tm.infer_rcons (coeRT_typed lvl sv f Γ r r'' t Γt hr hr' ht) rfl
  termination_by f _ _ r' => (f, 1, sizeOf r')
  theorem coeA2T_typed (lvl : List Kind2 → Nat) (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2) (e : Tm)
      (Γt : List FTy), x.WK Γ → y.WK Γ → coeA2T lvl sv f Γ x y = some e →
        Tm.infer Γt e = some (.arr x.tr y.tr)
    | 0, _, _, _, _, _, _, _, h => by simp [coeA2T] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', e, Γt, hx, hy, h => by
        simp only [coeA2T] at h
        split at h
        · simp at h
        · rename_i ts rs hp
          split at h
          · rename_i c hc
            simp only [Option.some.injEq] at h
            subst h
            have hk := Subst2.inst_kok (pickExT_wk hp)
            obtain ⟨Γ', hΓ'⟩ : ∃ Γ', Γ' = s.tr :: FCtx.shift ks.length ((ASig2.ex ks s).tr :: Γt) :=
              ⟨_, rfl⟩
            have h1 := coe2T_typed lvl sv f _ _ _ c Γ' hx (Sig2.WK_substK hk s' hy) hc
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
          · simp at h
  termination_by f => (f, 0, 0)
end


/-! ## Application, with levels -/

def matchAppT (lvl : List Kind2 → Nat) (sv : Solver) (f : Nat) (Γ : Ctx2) (s : Sig2) (ks : List Kind2) (t : Sig2) :
    Option ((Nat → Ty) × (Nat → Tail2)) :=
  let check := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
    if lvlWitsB lvl ks rs && witFitsB Γ ks rs && subT lvl sv f Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) then
      some (ts, rs)
    else none
  match wits ks s t with
  | some (ts, rs) => check ts rs
  | none =>
    -- an unrooted type variable: the solver's witnesses (its rows must be exact, D1)
    match sv f Γ ks [(.ex [] t, .ex [] s, false)] with
    | some (ts, rs) => check ts rs
    | none => none

theorem matchAppT_sound {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {s t : Sig2} {ks : List Kind2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : matchAppT lvl sv f Γ s ks t = some (ts, rs)) :
    WitFits Γ ks rs ∧ Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) := by
  unfold matchAppT at h
  have key : ∀ ts₀ rs₀, (if lvlWitsB lvl ks rs₀ && witFitsB Γ ks rs₀ &&
      subT lvl sv f Γ s (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then some (ts₀, rs₀) else none) =
      some (ts, rs) → WitFits Γ ks rs ∧ Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) := by
    intro ts₀ rs₀ h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨witFitsB_sound hc.1.2, subT_sound lvl sv f Γ _ _ hc.2⟩
    · simp at h
  split at h
  · exact key _ _ h
  · split at h
    · exact key _ _ h
    · simp at h


/-- **Coercions exist only between subtypes.** -/
theorem coeA2T_asub {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {x y : ASig2} {c : Tm}
    (h : coeA2T lvl sv f Γ x y = some c) : ASub2 Γ x y := by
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
      obtain ⟨n, hn⟩ := subT_sound lvl sv f _ _ _ hok.2
      exact ⟨n + 1, .ex ts rs (witFitsB_sound hok.1.1.2) hn⟩

end RowModules
