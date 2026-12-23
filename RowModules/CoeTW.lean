import RowModules.StratRowsWEq
import RowModules.CoeT

/-!
# Coercions and application without fuel (2026-12-19)

The level-checked coercion generator and application matching of `CoeT.lean`, without fuel:
`coe2TW`, `coeRTW` and `coeA2TW` by well-founded recursion on the measure of
`StratRowsMeasure.lean` (as `subTW`), with witnesses chosen by `pickFctTW` and `pickExTW`, which
use the fuel-free checker. `matchAppTW` uses `subTD`. With `CoeTWEq.lean` they are the limits of
the fuelled versions, so they inherit typing and soundness.
-/

namespace RowModules

/-! ## Witness choice -/

def fctOkTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (ks : List Kind2)
    (s : Sig2) (x : ASig2) (ks' : List Kind2) (s' : Sig2) (x' : ASig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) : Bool :=
  lvlWitsB lvl ks rs && witFitsB (ks' ++ Γ) ks rs && witWKB (ks' ++ Γ) ks ts rs &&
    subTW lvl sv K (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) &&
    asubTW lvl sv K (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x'

def pickFctTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (ks : List Kind2)
    (s : Sig2) (x : ASig2) (ks' : List Kind2) (s' : Sig2) (x' : ASig2) :
    Option ((Nat → Ty) × (Nat → Tail2)) :=
  match wits ks s' s with
  | some (ts, rs) =>
    if fctOkTW lvl sv K Γ ks s x ks' s' x' ts rs then some (ts, rs) else
      match sv (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
      | some (ts', rs') => if fctOkTW lvl sv K Γ ks s x ks' s' x' ts' rs' then some (ts', rs') else none
      | none => none
  | none =>
      match sv (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
      | some (ts', rs') => if fctOkTW lvl sv K Γ ks s x ks' s' x' ts' rs' then some (ts', rs') else none
      | none => none

def exOkTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (ks : List Kind2)
    (s : Sig2) (ks' : List Kind2) (s' : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) : Bool :=
  lvlWitsB lvl ks' rs && witFitsB (ks ++ Γ) ks' rs && witWKB (ks ++ Γ) ks' ts rs &&
    subTW lvl sv K (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))

def pickExTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (ks : List Kind2)
    (s : Sig2) (ks' : List Kind2) (s' : Sig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  match wits ks' s s' with
  | some (ts, rs) =>
    if exOkTW lvl sv K Γ ks s ks' s' ts rs then some (ts, rs) else
      match sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
      | some (ts', rs') => if exOkTW lvl sv K Γ ks s ks' s' ts' rs' then some (ts', rs') else none
      | none => none
  | none =>
      match sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
      | some (ts', rs') => if exOkTW lvl sv K Γ ks s ks' s' ts' rs' then some (ts', rs') else none
      | none => none

theorem pickFctTW_ok {lvl : List Kind2 → Nat} {sv : SolverW} {K : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {x : ASig2} {ks' : List Kind2} {s' : Sig2} {x' : ASig2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : pickFctTW lvl sv K Γ ks s x ks' s' x' = some (ts, rs)) :
    fctOkTW lvl sv K Γ ks s x ks' s' x' ts rs = true := by
  unfold pickFctTW at h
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

theorem pickExTW_ok {lvl : List Kind2 → Nat} {sv : SolverW} {K : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickExTW lvl sv K Γ ks s ks' s' = some (ts, rs)) :
    exOkTW lvl sv K Γ ks s ks' s' ts rs = true := by
  unfold pickExTW at h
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

theorem pickFctTW_lvl {lvl : List Kind2 → Nat} {sv : SolverW} {K : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {x : ASig2} {ks' : List Kind2} {s' : Sig2} {x' : ASig2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : pickFctTW lvl sv K Γ ks s x ks' s' x' = some (ts, rs)) :
    lvlWitsB lvl ks rs = true := by
  have := pickFctTW_ok h
  simp only [fctOkTW, Bool.and_eq_true] at this
  exact this.1.1.1.1

theorem pickExTW_lvl {lvl : List Kind2 → Nat} {sv : SolverW} {K : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickExTW lvl sv K Γ ks s ks' s' = some (ts, rs)) : lvlWitsB lvl ks' rs = true := by
  have := pickExTW_ok h
  simp only [exOkTW, Bool.and_eq_true] at this
  exact this.1.1.1

/-! ## Decrease for the record coercion -/

section
variable {lvl : List Kind2 → Nat} {K : Nat}

theorem dec_coeR_field {r : Row2} {l : Label} {c c' : Sig2} {rest : Row2}
    (m₁ : (l, c) ∈ r.fields) :
    LexF (K + 2) (muS lvl K c c' 1) (muR lvl K r (.cons l c' rest)) := by
  have b₁ := Row2.fields_bound r _ m₁
  simp only at b₁
  refine mvec_size (fun j _ => ?_) ?_ ?_
  · have := Row2.fields_cn (lvl := lvl) j r _ m₁; simp only at this; simp only [Row2.cn]; omega
  · simp only [Row2.bn]; omega
  · simp only [Row2.ssz]; omega

theorem dec_coeR_rest (r : Row2) (l : Label) (c' : Sig2) (rest : Row2) :
    LexF (K + 2) (muR lvl K r rest) (muR lvl K r (.cons l c' rest)) :=
  mvec_size (fun j _ => by simp only [Row2.cn]; omega) (by simp only [Row2.bn]; omega)
    (by simp only [Row2.ssz]; omega)

theorem dec_coeR_nest (r r'' : Row2) :
    LexF (K + 2) (muR lvl K r r'') (muR lvl K r (.tail (.nest r''))) :=
  mvec_size (fun j _ => by simp [Row2.cn, Tail2.cn]) (by simp [Row2.bn, Tail2.bn])
    (by simp only [Row2.ssz, Tail2.ssz]; omega)

end

/-! ## The coercion generator -/

mutual
  def coe2TW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (s t : Sig2) :
      Option Tm :=
    if hK : t.tl lvl ≤ K ∧ s.tl lvl ≤ K then
      if s = t then some (.lam s.tr (.var 0)) else
      match s, t, hK with
      | .str r, .str r', _ => (coeRTW lvl sv K Γ r r').map (.lam r.tr)
      | .rcomp r, .rcomp r', _ => some (.lam (Sig2.rcomp r).tr (.lam r'.tr .rnil))
      | .sig x, .sig y, _ => some (.lam (Sig2.sig x).tr (.lam y.tr .rnil))
      | .fct ks s₀ x, .fct ks' s' x', hK =>
        match pickFctTW lvl sv K Γ ks s₀ x ks' s' x' with
        | none => none
        | some (ts, rs) =>
          if hm : lvlWitsB lvl ks rs = true then
            match coe2TW lvl sv K (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)),
              coeA2TW lvl sv K (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' with
            | some cd, some cc => some (.lam (Sig2.fct ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
                (.app cc (.app (.tapp (.var 1) (Subst2.witTys ks ts rs)) (.app cd (.var 0)))))))
            | _, _ => none
          else none
      | _, _, _ => none
    else none
  termination_by (⟨muS lvl K s t 1⟩ : LV K)
  decreasing_by
    all_goals try simp only [InvImage, WellFoundedRelation.rel]
    · exact dec_str _ _
    · exact dec_fct_dom hm hK.2
    · exact dec_fct_cod hm hK.2
  def coeRTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (r r' : Row2) :
      Option Tm :=
    match r' with
    | .nil => some .rnil
    | .cons l c' rest =>
      match r.access l with
      | none => none
      | some (p, c) =>
        if hc : (l, c) ∈ r.fields then
          match coe2TW lvl sv K Γ c c', coeRTW lvl sv K Γ r rest with
          | some k, some t => some (.rcons l (.app k ((Tm.var 0).projs p)) t)
          | _, _ => none
        else none
    | .tail (.var j) =>
      match r.tailAccess with
      | some (p, j') => if j' = j then some (.rcons tailLabel ((Tm.var 0).projs p) .rnil) else none
      | none => none
    | .tail (.nest r'') => (coeRTW lvl sv K Γ r r'').map fun t => .rcons tailLabel t .rnil
  termination_by (⟨muR lvl K r r'⟩ : LV K)
  decreasing_by
    all_goals try simp only [InvImage, WellFoundedRelation.rel]
    · exact dec_coeR_field hc
    · exact dec_coeR_rest _ _ _ _
    · exact dec_coeR_nest _ _
  def coeA2TW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (x y : ASig2) :
      Option Tm :=
    match x, y with
    | .ex ks s, .ex ks' s' =>
      if hK : (ASig2.ex ks' s').tl lvl ≤ K then
        match pickExTW lvl sv K Γ ks s ks' s' with
        | none => none
        | some (ts, rs) =>
          if hm : lvlWitsB lvl ks' rs = true then
            match coe2TW lvl sv K (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) with
            | some c => some (.lam (ASig2.ex ks s).tr (.unpack ks.length (.var 0)
                (.pack (Subst2.witTys ks' ts rs) (.app c (.var 0))
                  (s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)))))
            | none => none
          else none
      else none
  termination_by (⟨muA lvl K x y⟩ : LV K)
  decreasing_by
    all_goals try simp only [InvImage, WellFoundedRelation.rel]
    exact dec_ex hm hK
end

/-! ## Entry points: the level bound from the inputs -/

def coeD (lvl : List Kind2 → Nat) (sv : SolverW) (Γ : Ctx2) (s t : Sig2) : Option Tm :=
  coe2TW lvl sv (max (s.tl lvl) (t.tl lvl)) Γ s t

def coeAD (lvl : List Kind2 → Nat) (sv : SolverW) (Γ : Ctx2) (x y : ASig2) : Option Tm :=
  coeA2TW lvl sv (max (x.tl lvl) (y.tl lvl)) Γ x y

/-- Application matching without fuel. The levels do not restrict the witnesses of an application
(user decision, 2026-12-23): its comparison is decided on its own, with its own level bound. -/
def matchAppTW (lvl : List Kind2 → Nat) (sv : SolverW) (Γ : Ctx2) (s : Sig2) (ks : List Kind2)
    (t : Sig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  let check := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
    if witLacksB Γ ks rs &&
        subTD lvl sv Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) then
      some (ts, rs)
    else none
  match wits ks s t with
  | some (ts, rs) => check ts rs
  | none =>
    match sv Γ ks [(.ex [] t, .ex [] s, false)] with
    | some (ts, rs) => check ts rs
    | none => none

theorem matchAppTW_sound {lvl : List Kind2 → Nat} {sv : SolverW} {Γ : Ctx2} {s t : Sig2}
    {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : matchAppTW lvl sv Γ s ks t = some (ts, rs)) :
    WitLacks Γ ks rs ∧ Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) := by
  unfold matchAppTW at h
  have key : ∀ ts₀ rs₀, (if witLacksB Γ ks rs₀ &&
      subTD lvl sv Γ s (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then some (ts₀, rs₀) else none) =
      some (ts, rs) → WitLacks Γ ks rs ∧ Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) := by
    intro ts₀ rs₀ h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨witLacksB_sound hc.1, subTD_sound lvl sv hc.2⟩
    · simp at h
  split at h
  · exact key _ _ h
  · split at h
    · exact key _ _ h
    · simp at h

end RowModules
