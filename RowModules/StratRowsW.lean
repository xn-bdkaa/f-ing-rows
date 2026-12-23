import RowModules.StratRowsMeasure

/-!
# The stratified checker without fuel (2026-12-19)

`subTW lvl sv K` is `subT lvl` with no fuel, defined by well-founded recursion on the measure of
`StratRowsMeasure.lean`. It is a total, computable function: the decision procedure.
* `K` bounds the levels. At the top it is the inputs' top level, and subproblems never exceed it
  (`Sig2.tl_subst`).
* `sv` is a fuel-free solver (`SolverW`). With `fun _ _ _ => none` it is the exact rule.
The decrease lemmas (`dec_*`) are the steps of `stabT`, stated once per recursive call.
-/

namespace RowModules

/-- A solver without fuel. -/
abbrev SolverW := Ctx2 → List Kind2 → List Prob → Option ((Nat → Ty) × (Nat → Tail2))

/-- Measure vectors for a fixed level bound `K`, ordered lexicographically. -/
structure LV (K : Nat) where
  v : Nat → Nat

instance (K : Nat) : WellFoundedRelation (LV K) :=
  ⟨InvImage (LexF (K + 2)) LV.v, InvImage.wf _ (lexF_wf _)⟩

/-! ## One decrease lemma per recursive call -/

section
variable {lvl : List Kind2 → Nat} {K : Nat}

theorem dec_str (r r' : Row2) :
    LexF (K + 2) (muR lvl K r r') (muS lvl K (.str r) (.str r') 1) :=
  mvec_tag (fun l _ => by simp [Sig2.cn]) (by simp [Sig2.bn]) (by simp only [Sig2.ssz]; omega)
    (by omega)

theorem dec_rcomp₁ (r r' : Row2) :
    LexF (K + 2) (muR lvl K r r') (muS lvl K (.rcomp r) (.rcomp r') 1) :=
  mvec_tag (fun l _ => by simp [Sig2.cn]) (by simp [Sig2.bn]) (by simp only [Sig2.ssz]; omega)
    (by omega)

theorem dec_rcomp₂ (r r' : Row2) :
    LexF (K + 2) (muR lvl K r' r) (muS lvl K (.rcomp r) (.rcomp r') 1) :=
  mvec_tag (fun l _ => by simp [Sig2.cn]; omega) (by simp [Sig2.bn]; omega)
    (by simp only [Sig2.ssz]; omega) (by omega)

theorem dec_sig₁ (x y : ASig2) :
    LexF (K + 2) (muA lvl K x y) (muS lvl K (.sig x) (.sig y) 1) :=
  mvec_bn (fun l _ => by simp [Sig2.cn]) (by simp [Sig2.bn]; omega)

theorem dec_sig₂ (x y : ASig2) :
    LexF (K + 2) (muA lvl K y x) (muS lvl K (.sig x) (.sig y) 1) :=
  mvec_bn (fun l _ => by simp [Sig2.cn]; omega) (by simp [Sig2.bn]; omega)

theorem dec_field {r r' : Row2} {l : Label} {s₁ s₂ : Sig2} (hl : r.lookup l = some s₁)
    (hm : (l, s₂) ∈ r'.fields) : LexF (K + 2) (muS lvl K s₁ s₂ 1) (muR lvl K r r') := by
  have m₁ := List.mem_of_lookup hl
  have b₁ := Row2.fields_bound r _ m₁
  have b₂ := Row2.fields_bound r' _ hm
  simp only at b₁ b₂
  refine mvec_size (fun j _ => ?_) (by omega) (by omega)
  have := Row2.fields_cn (lvl := lvl) j r _ m₁
  have := Row2.fields_cn (lvl := lvl) j r' _ hm
  simp only at *; omega

theorem dec_fct_dom {ks ks' : List Kind2} {s₀ s' : Sig2} {x x' : ASig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (hm : lvlWitsB lvl ks rs = true) (hK : (Sig2.fct ks s₀ x).tl lvl ≤ K) :
    LexF (K + 2) (muS lvl K s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)) 1)
      (muS lvl K (.fct ks s₀ x) (.fct ks' s' x') 1) := by
  simp only [Sig2.tl] at hK
  cases hk : hasRow ks
  · have hσ := lvlWitsB_small hm hk ks'.length ts
    refine mvec_bn (fun l _ => ?_) ?_
    · rw [Sig2.cn_subst (hσ.cnZero l)]; simp only [Sig2.cn]; omega
    · rw [Sig2.bn_subst hσ]; simp only [Sig2.bn]; omega
  · have htl := lvlWitsB_tl hm ks'.length ts
    simp only [nodeLv, hk, ite_true] at hK
    refine mvec_level (j := lvl ks) (by omega) (fun l hl _ => ?_) ?_
    · rw [Sig2.cn_subst (htl.cnZero (by omega))]; simp only [Sig2.cn]; omega
    · rw [Sig2.cn_subst (htl.cnZero (Nat.le_refl _))]
      simp only [Sig2.cn, atLv, hk, true_and, ite_true]; omega

theorem dec_fct_cod {ks ks' : List Kind2} {s₀ s' : Sig2} {x x' : ASig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (hm : lvlWitsB lvl ks rs = true) (hK : (Sig2.fct ks s₀ x).tl lvl ≤ K) :
    LexF (K + 2) (muA lvl K (x.subst (Subst2.inst ks.length ks'.length ts rs)) x')
      (muS lvl K (.fct ks s₀ x) (.fct ks' s' x') 1) := by
  simp only [Sig2.tl] at hK
  cases hk : hasRow ks
  · have hσ := lvlWitsB_small hm hk ks'.length ts
    refine mvec_bn (fun l _ => ?_) ?_
    · rw [ASig2.cn_subst (hσ.cnZero l)]; simp only [Sig2.cn]; omega
    · rw [ASig2.bn_subst hσ]; simp only [Sig2.bn]; omega
  · have htl := lvlWitsB_tl hm ks'.length ts
    simp only [nodeLv, hk, ite_true] at hK
    refine mvec_level (j := lvl ks) (by omega) (fun l hl _ => ?_) ?_
    · rw [ASig2.cn_subst (htl.cnZero (by omega))]; simp only [Sig2.cn]; omega
    · rw [ASig2.cn_subst (htl.cnZero (Nat.le_refl _))]
      simp only [Sig2.cn, atLv, hk, true_and, ite_true]; omega

theorem dec_ex {ks ks' : List Kind2} {s s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hm : lvlWitsB lvl ks' rs = true) (hK : (ASig2.ex ks' s').tl lvl ≤ K) :
    LexF (K + 2) (muS lvl K s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) 1)
      (muA lvl K (.ex ks s) (.ex ks' s')) := by
  simp only [ASig2.tl] at hK
  cases hk : hasRow ks'
  · have hσ := lvlWitsB_small hm hk ks.length ts
    refine mvec_bn (fun l _ => ?_) ?_
    · rw [Sig2.cn_subst (hσ.cnZero l)]; simp only [ASig2.cn]; omega
    · rw [Sig2.bn_subst hσ]; simp only [ASig2.bn]; omega
  · have htl := lvlWitsB_tl hm ks.length ts
    simp only [nodeLv, hk, ite_true] at hK
    refine mvec_level (j := lvl ks') (by omega) (fun l hl _ => ?_) ?_
    · rw [Sig2.cn_subst (htl.cnZero (by omega))]; simp only [ASig2.cn]; omega
    · rw [Sig2.cn_subst (htl.cnZero (Nat.le_refl _))]
      simp only [ASig2.cn, atLv, hk, true_and, ite_true]; omega

end

/-! ## The checker -/

mutual
  /-- `Γ ⊢ s ≤ t`, without fuel, for signatures with levels below `K`. -/
  def subTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (s t : Sig2) : Bool :=
    if hK : t.tl lvl ≤ K ∧ s.tl lvl ≤ K then
      if s = t then true else
      match s, t, hK with
      | .str r, .str r', _ => recTW lvl sv K Γ r r'
      | .rcomp r, .rcomp r', _ => recTW lvl sv K Γ r r' && recTW lvl sv K Γ r' r
      | .sig x, .sig y, _ => asubTW lvl sv K Γ x y && asubTW lvl sv K Γ y x
      | .fct ks s₀ x, .fct ks' s' x', hK =>
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          if hm : lvlWitsB lvl ks rs = true then
            witFitsB (ks' ++ Γ) ks rs &&
              subTW lvl sv K (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)) &&
              asubTW lvl sv K (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x'
          else false
        match wits ks s' s₀ with
        | some (ts, rs) =>
          try_ ts rs || match sv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
        | none =>
          match sv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
      | _, _, _ => false
    else false
  termination_by (⟨muS lvl K s t 1⟩ : LV K)
  decreasing_by
    all_goals try simp only [InvImage, WellFoundedRelation.rel]
    · exact dec_str _ _
    · exact dec_rcomp₁ _ _
    · exact dec_rcomp₂ _ _
    · exact dec_sig₁ _ _
    · exact dec_sig₂ _ _
    · exact dec_fct_dom hm hK.2
    · exact dec_fct_cod hm hK.2
  def recTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (r r' : Row2) : Bool :=
    r.tailLeB r' && r'.fields.attach.all fun ⟨(l, s₂), hm⟩ =>
      match hl : r.lookup l with
      | some s₁ => subTW lvl sv K Γ s₁ s₂
      | none => false
  termination_by (⟨muR lvl K r r'⟩ : LV K)
  decreasing_by
    try simp only [InvImage, WellFoundedRelation.rel]
    exact dec_field hl hm
  def asubTW (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat) (Γ : Ctx2) (x y : ASig2) : Bool :=
    match x, y with
    | .ex ks s, .ex ks' s' =>
      if hK : (ASig2.ex ks' s').tl lvl ≤ K then
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          if hm : lvlWitsB lvl ks' rs = true then
            witFitsB (ks ++ Γ) ks' rs &&
              subTW lvl sv K (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
          else false
        match wits ks' s s' with
        | some (ts, rs) =>
          try_ ts rs || match sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
        | none =>
          match sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
      else false
  termination_by (⟨muA lvl K x y⟩ : LV K)
  decreasing_by
    all_goals try simp only [InvImage, WellFoundedRelation.rel]
    all_goals exact dec_ex hm hK
end

/-- The decision procedure: the levels are bounded by the inputs'. -/
def subTD (lvl : List Kind2 → Nat) (sv : SolverW) (Γ : Ctx2) (s t : Sig2) : Bool :=
  subTW lvl sv (max (s.tl lvl) (t.tl lvl)) Γ s t

end RowModules
