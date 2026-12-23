import RowModules.StratRowsMeasure
import RowModules.Archive.SolverStable

/-!
# The stratified checker stabilises (2026-12-19)

For any level assignment `lvl` and any stabilising solver, `subT lvl` stabilises in fuel
(`subT_stable`). The measure of a problem with all levels below `K` is the vector

    (count at level K-1, …, count at level 0, binder nodes, size, tag)

compared lexicographically (`LexF`, well-founded by `lexF_wf`). Instantiating the row binders
of a node of level `j` removes that node and adds only nodes of lower levels. The counts above
`j` do not grow and the count at `j` drops. Type-only instantiation substitutes small rows, so
binder nodes drop. `[= Ξ]` steps drop binder nodes. Record steps keep the counts, drop the size
into the fields, and use the tag (a signature step comes before the record step it unfolds to).

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules

section
variable (lvl : List Kind2 → Nat) (sv : Solver) (K : Nat)

/-- What is proved for every measure value `u`. -/
def StabT (u : Nat → Nat) : Prop :=
  (∀ Γ x y, x.tl lvl ≤ K → y.tl lvl ≤ K → muA lvl K x y = u →
      Stab (fun f => asubT lvl sv f Γ x y)) ∧
  (∀ Γ r r', r.tl lvl ≤ K → r'.tl lvl ≤ K → muR lvl K r r' = u →
      Stab (fun f => recT lvl sv f Γ r r')) ∧
  (∀ Γ s t, s.tl lvl ≤ K → t.tl lvl ≤ K → muS lvl K s t 1 = u →
      Stab (fun f => subT lvl sv f Γ s t))

end

theorem stabT {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverStable sv) (K : Nat) :
    ∀ u, StabT lvl sv K u := by
  intro u
  induction u using (lexF_wf (K + 2)).induction with
  | _ u ih =>
  have subI : ∀ Γ s t, s.tl lvl ≤ K → t.tl lvl ≤ K → LexF (K + 2) (muS lvl K s t 1) u →
      Stab (fun f => subT lvl sv f Γ s t) :=
    fun Γ s t hs ht h => (ih _ h).2.2 Γ s t hs ht rfl
  have asubI : ∀ Γ x y, x.tl lvl ≤ K → y.tl lvl ≤ K → LexF (K + 2) (muA lvl K x y) u →
      Stab (fun f => asubT lvl sv f Γ x y) :=
    fun Γ x y hs ht h => (ih _ h).1 Γ x y hs ht rfl
  have recI : ∀ Γ r r', r.tl lvl ≤ K → r'.tl lvl ≤ K → LexF (K + 2) (muR lvl K r r') u →
      Stab (fun f => recT lvl sv f Γ r r') :=
    fun Γ r r' hs ht h => (ih _ h).2.1 Γ r r' hs ht rfl
  refine ⟨?_, ?_, ?_⟩
  -- existentials
  · intro Γ x y hx hy hu
    subst hu
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    simp only [ASig2.tl] at hx hy
    have hT : ∀ ts rs, Stab (fun f => lvlWitsB lvl ks' rs && witFitsB (ks ++ Γ) ks' rs &&
        subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))) := by
      intro ts rs
      by_cases hm : lvlWitsB lvl ks' rs = true
      · have htl := lvlWitsB_tl hm ks.length ts
        have hs : Stab (fun f => subT lvl sv f (ks ++ Γ) s
            (s'.subst (Subst2.inst ks'.length ks.length ts rs))) := by
          cases hk : hasRow ks'
          · have hσ := lvlWitsB_small hm hk ks.length ts
            have hsub := Sig2.tl_subst (hσ.tlLe (lvl := lvl)) s'
            refine subI _ _ _ (by omega) (by omega) (mvec_bn (fun l _ => ?_) ?_)
            · rw [Sig2.cn_subst (hσ.cnZero l)]
              simp only [ASig2.cn]; omega
            · rw [Sig2.bn_subst hσ]; simp only [ASig2.bn]; omega
          · simp only [nodeLv, hk, ite_true] at hy
            have hsub := Sig2.tl_subst htl s'
            refine subI _ _ _ (by omega) (by omega) ?_
            refine mvec_level (j := lvl ks') (by omega) (fun l hl _ => ?_) ?_
            · rw [Sig2.cn_subst (htl.cnZero (by omega))]
              simp only [ASig2.cn]; omega
            · rw [Sig2.cn_subst (htl.cnZero (Nat.le_refl _))]
              simp only [ASig2.cn, atLv, hk, true_and, ite_true]; omega
        exact Stab.of_eq (fun f => by simp [hm]) ((Stab.const (witFitsB (ks ++ Γ) ks' rs)).and hs)
      · exact Stab.of_eq (fun f => by simp [hm]) (Stab.const false)
    have hS := Stab.solver hsv (ks ++ Γ) ks' (exProbs ks ks' s s') _ hT
    refine Stab.succ ?_
    cases hw : wits ks' s s' with
    | none => exact Stab.of_eq (fun f => by
        simp only [asubT, hw]; generalize sv f (ks ++ Γ) ks' (exProbs ks ks' s s') = o
        rcases o with _ | ⟨a, b⟩ <;> rfl) hS
    | some w =>
      obtain ⟨ts, rs⟩ := w
      exact Stab.of_eq (fun f => by
        simp only [asubT, hw]; generalize sv f (ks ++ Γ) ks' (exProbs ks ks' s s') = o
        rcases o with _ | ⟨a, b⟩ <;> rfl) ((hT ts rs).or hS)
  -- records
  · intro Γ r r' hr hr' hu
    subst hu
    refine Stab.of_eq (fun f => by rw [recT]) ((Stab.const (r.tailLeB r')).and ?_)
    refine Stab.all _ _ (fun a _ => ?_)
    obtain ⟨⟨l, s₂⟩, hm⟩ := a
    cases hl : r.lookup l with
    | none => exact Stab.of_eq (fun f => by simp [hl]) (Stab.const false)
    | some s₁ =>
      have m₁ := List.mem_of_lookup hl
      have b₁ := Row2.fields_bound r _ m₁
      have b₂ := Row2.fields_bound r' _ hm
      have t₁ := Row2.fields_tl (lvl := lvl) r _ m₁
      have t₂ := Row2.fields_tl (lvl := lvl) r' _ hm
      simp only at b₁ b₂ t₁ t₂
      refine Stab.of_eq (fun f => by simp [hl]) (subI Γ s₁ s₂ (by omega) (by omega) ?_)
      refine mvec_size (fun j _ => ?_) (by omega) (by omega)
      have := Row2.fields_cn (lvl := lvl) j r _ m₁
      have := Row2.fields_cn (lvl := lvl) j r' _ hm
      simp only at *; omega
  -- signatures
  · intro Γ s t hs ht hu
    subst hu
    refine Stab.succ ?_
    by_cases heq : s = t
    · subst heq
      exact Stab.of_eq (fun f => by rw [subT.eq_def]; simp) (Stab.const true)
    cases s <;> cases t
    case str.str r r' =>
      exact Stab.of_eq (fun f => by simp [subT, heq])
        (recI Γ r r' (by simpa [Sig2.tl] using hs) (by simpa [Sig2.tl] using ht)
          (mvec_tag (fun l _ => by simp [Sig2.cn]) (by simp [Sig2.bn])
            (by simp only [Sig2.ssz]; omega) (by omega)))
    case rcomp.rcomp r r' =>
      simp only [Sig2.tl] at hs ht
      exact Stab.of_eq (fun f => by simp [subT, heq])
        ((recI Γ r r' hs ht (mvec_tag (fun l _ => by simp [Sig2.cn]) (by simp [Sig2.bn])
            (by simp only [Sig2.ssz]; omega) (by omega))).and
         (recI Γ r' r ht hs (mvec_tag (fun l _ => by simp [Sig2.cn]; omega) (by simp [Sig2.bn]; omega)
            (by simp only [Sig2.ssz]; omega) (by omega))))
    case sig.sig x y =>
      simp only [Sig2.tl] at hs ht
      exact Stab.of_eq (fun f => by simp [subT, heq])
        ((asubI Γ x y hs ht (mvec_bn (fun l _ => by simp [Sig2.cn]) (by simp [Sig2.bn]; omega))).and
         (asubI Γ y x ht hs (mvec_bn (fun l _ => by simp [Sig2.cn]; omega)
            (by simp [Sig2.bn]; omega))))
    case fct.fct ks s₀ x ks' s' x' =>
      simp only [Sig2.tl] at hs ht
      have hT : ∀ ts rs, Stab (fun f =>
          lvlWitsB lvl ks rs && witFitsB (ks' ++ Γ) ks rs &&
            subT lvl sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)) &&
            asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x') := by
        intro ts rs
        by_cases hm : lvlWitsB lvl ks rs = true
        · have htl := lvlWitsB_tl hm ks'.length ts
          have hs₀ := Sig2.tl_subst htl s₀
          have hx := ASig2.tl_subst htl x
          have hpair : Stab (fun f =>
              subT lvl sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs))) ∧
              Stab (fun f => asubT lvl sv f (ks' ++ Γ)
                (x.subst (Subst2.inst ks.length ks'.length ts rs)) x') := by
            cases hk : hasRow ks
            · have hσ := lvlWitsB_small hm hk ks'.length ts
              have hσt := hσ.tlLe (lvl := lvl)
              have e₁ := Sig2.tl_subst hσt s₀
              have e₂ := ASig2.tl_subst hσt x
              refine ⟨subI _ _ _ (by omega) (by omega) (mvec_bn (fun l _ => ?_) ?_),
                asubI _ _ _ (by omega) (by omega) (mvec_bn (fun l _ => ?_) ?_)⟩
              · rw [Sig2.cn_subst (hσ.cnZero l)]; simp only [Sig2.cn]; omega
              · rw [Sig2.bn_subst hσ]; simp only [Sig2.bn]; omega
              · rw [ASig2.cn_subst (hσ.cnZero l)]; simp only [Sig2.cn]; omega
              · rw [ASig2.bn_subst hσ]; simp only [Sig2.bn]; omega
            · simp only [nodeLv, hk, ite_true] at hs
              refine ⟨subI _ _ _ (by omega) (by omega) (mvec_level (j := lvl ks) (by omega)
                  (fun l hl _ => ?_) ?_),
                asubI _ _ _ (by omega) (by omega) (mvec_level (j := lvl ks) (by omega)
                  (fun l hl _ => ?_) ?_)⟩
              · rw [Sig2.cn_subst (htl.cnZero (by omega))]; simp only [Sig2.cn]; omega
              · rw [Sig2.cn_subst (htl.cnZero (Nat.le_refl _))]
                simp only [Sig2.cn, atLv, hk, true_and, ite_true]; omega
              · rw [ASig2.cn_subst (htl.cnZero (by omega))]; simp only [Sig2.cn]; omega
              · rw [ASig2.cn_subst (htl.cnZero (Nat.le_refl _))]
                simp only [Sig2.cn, atLv, hk, true_and, ite_true]; omega
          exact Stab.of_eq (fun f => by simp [hm, Bool.and_assoc])
            ((Stab.const (witFitsB (ks' ++ Γ) ks rs)).and (hpair.1.and hpair.2))
        · exact Stab.of_eq (fun f => by simp [hm]) (Stab.const false)
      have hS := Stab.solver hsv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') _ hT
      cases hw : wits ks s' s₀ with
      | none => exact Stab.of_eq (fun f => by
          simp only [subT, heq, hw, ite_false]
          generalize sv f (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') = o
          rcases o with _ | ⟨a, b⟩ <;> rfl) hS
      | some w =>
        obtain ⟨ts, rs⟩ := w
        exact Stab.of_eq (fun f => by
          simp only [subT, heq, hw, ite_false]
          generalize sv f (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') = o
          rcases o with _ | ⟨a, b⟩ <;> rfl) ((hT ts rs).or hS)
    all_goals exact Stab.of_eq (fun f => by simp [subT, heq]) (Stab.const false)

/-- **The stratified checker terminates**, for every level assignment and every stabilising
solver. -/
theorem subT_stable (lvl : List Kind2 → Nat) {sv : Solver} (hsv : SolverStable sv) (Γ : Ctx2)
    (s t : Sig2) : ∃ f₀, ∀ f ≥ f₀, subT lvl sv f Γ s t = subT lvl sv f₀ Γ s t :=
  (stabT hsv (max (s.tl lvl) (t.tl lvl)) _).2.2 Γ s t (by omega) (by omega) rfl

/-- With the checker's own solver. -/
theorem subT_stable_gen (lvl : List Kind2 → Nat) (Γ : Ctx2) (s t : Sig2) :
    ∃ f₀, ∀ f ≥ f₀, subT lvl genSolver f Γ s t = subT lvl genSolver f₀ Γ s t :=
  subT_stable lvl genSolver_stable Γ s t

end RowModules
