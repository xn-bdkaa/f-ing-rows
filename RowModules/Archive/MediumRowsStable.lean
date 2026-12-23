import RowModules.Archive.MediumRows
import RowModules.Archive.SolverStable

/-!
# The medium-row checker stabilises (2026-12-19)

By induction on row-binding nodes, then binder nodes, then size. Instantiating row binders removes
a row-binding node and adds none (`Sig2.rbn_subst`), though it may add type-only functors.
Instantiating only type binders substitutes small rows (`mediumWitsB_small`), so binder nodes
drop. `[= Ξ]` steps drop binder nodes, and record steps descend into strictly smaller fields.

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules

mutual
  theorem Row2.fields_rbn : ∀ r : Row2, ∀ p ∈ r.fields, p.2.rbn ≤ r.rbn
    | .nil, p, h => by simp [Row2.fields] at h
    | .cons l s r, p, h => by
        simp only [Row2.fields, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [Row2.rbn]; omega
        · have := Row2.fields_rbn r p h
          simp only [Row2.rbn]; omega
    | .tail t, p, h => by
        have := Tail2.fields_rbn t p h
        simpa [Row2.rbn] using this
  theorem Tail2.fields_rbn : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.rbn ≤ t.rbn
    | .var _, p, h => by simp [Tail2.fields] at h
    | .nest r, p, h => by
        have := Row2.fields_rbn r p h
        simpa [Tail2.rbn] using this
end

/-- The induction statement: at most `R` row-binding nodes, `B` binder nodes, size `S`. -/
def StabAtM (sv : Solver) (R B S : Nat) : Prop :=
  (∀ Γ x y, ASig2.rbn x + ASig2.rbn y ≤ R → ASig2.bn x + ASig2.bn y ≤ B →
      Stab (fun f => asubM sv f Γ x y)) ∧
  (∀ Γ r r', r.rbn + r'.rbn ≤ R → r.bn + r'.bn ≤ B → r.ssz + r'.ssz + 2 ≤ S →
      Stab (fun f => recM sv f Γ r r')) ∧
  (∀ Γ s t, s.rbn + t.rbn ≤ R → s.bn + t.bn ≤ B → s.ssz + t.ssz ≤ S →
      Stab (fun f => subM sv f Γ s t))

theorem stabAtM {sv : Solver} (hsv : SolverStable sv) : ∀ R B S, StabAtM sv R B S := by
  intro R
  induction R using Nat.strongRecOn with
  | _ R ihR =>
  intro B
  induction B using Nat.strongRecOn with
  | _ B ihB =>
  -- fewer row-binding nodes: any binder count
  have subR : ∀ Γ s t, s.rbn + t.rbn < R → Stab (fun f => subM sv f Γ s t) := fun Γ s t h =>
    (ihR _ h (s.bn + t.bn) (s.ssz + t.ssz)).2.2 Γ s t (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_refl _)
  have asubR : ∀ Γ x y, ASig2.rbn x + ASig2.rbn y < R → Stab (fun f => asubM sv f Γ x y) :=
    fun Γ x y h => (ihR _ h (ASig2.bn x + ASig2.bn y) 0).1 Γ x y (Nat.le_refl _) (Nat.le_refl _)
  -- as many row-binding nodes, fewer binder nodes
  have subB : ∀ Γ s t, s.rbn + t.rbn ≤ R → s.bn + t.bn < B → Stab (fun f => subM sv f Γ s t) :=
    fun Γ s t hr h => (ihB _ h (s.ssz + t.ssz)).2.2 Γ s t hr (Nat.le_refl _) (Nat.le_refl _)
  have asubB : ∀ Γ x y, ASig2.rbn x + ASig2.rbn y ≤ R → ASig2.bn x + ASig2.bn y < B →
      Stab (fun f => asubM sv f Γ x y) :=
    fun Γ x y hr h => (ihB _ h 0).1 Γ x y hr (Nat.le_refl _)
  -- existentials
  have hA : ∀ Γ x y, ASig2.rbn x + ASig2.rbn y ≤ R → ASig2.bn x + ASig2.bn y ≤ B →
      Stab (fun f => asubM sv f Γ x y) := by
    intro Γ x y hr hb
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    simp only [ASig2.rbn, ASig2.bn] at hr hb
    have hT : ∀ ts rs, Stab (fun f => mediumWitsB ks' rs && witFitsB (ks ++ Γ) ks' rs &&
        subM sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))) := by
      intro ts rs
      by_cases hm : mediumWitsB ks' rs = true
      · have hσ := mediumWitsB_inst hm ks.length ts
        have hs : Stab (fun f => subM sv f (ks ++ Γ) s
            (s'.subst (Subst2.inst ks'.length ks.length ts rs))) := by
          cases hk : hasRow ks'
          · simp only [hk, ↓reduceIte, Bool.false_eq_true] at hr
            refine subB _ _ _ (by rw [Sig2.rbn_subst hσ]; omega)
              (by rw [Sig2.bn_subst (mediumWitsB_small hm hk _ ts)]; omega)
          · simp only [hk, ↓reduceIte, Bool.false_eq_true] at hr
            exact subR _ _ _ (by rw [Sig2.rbn_subst hσ]; omega)
        exact Stab.of_eq (fun f => by simp [hm]) ((Stab.const (witFitsB (ks ++ Γ) ks' rs)).and hs)
      · exact Stab.of_eq (fun f => by simp [hm]) (Stab.const false)
    have hS := Stab.solver hsv (ks ++ Γ) ks' (exProbs ks ks' s s') _ hT
    refine Stab.succ ?_
    cases hw : wits ks' s s' with
    | none => exact Stab.of_eq (fun f => by
        simp only [asubM, hw]; generalize sv f (ks ++ Γ) ks' (exProbs ks ks' s s') = o
        rcases o with _ | ⟨a, b⟩ <;> rfl) hS
    | some w =>
      obtain ⟨ts, rs⟩ := w
      exact Stab.of_eq (fun f => by
        simp only [asubM, hw]; generalize sv f (ks ++ Γ) ks' (exProbs ks ks' s s') = o
        rcases o with _ | ⟨a, b⟩ <;> rfl) ((hT ts rs).or hS)
  intro S
  induction S using Nat.strongRecOn with
  | _ S ihS =>
  have hR : ∀ Γ r r', r.rbn + r'.rbn ≤ R → r.bn + r'.bn ≤ B → r.ssz + r'.ssz + 2 ≤ S →
      Stab (fun f => recM sv f Γ r r') := by
    intro Γ r r' hr hb hs
    refine Stab.of_eq (fun f => by rw [recM]) ((Stab.const (r.tailLeB r')).and ?_)
    refine Stab.all _ _ (fun a _ => ?_)
    obtain ⟨⟨l, s₂⟩, hm⟩ := a
    cases hl : r.lookup l with
    | none => exact Stab.of_eq (fun f => by simp [hl]) (Stab.const false)
    | some s₁ =>
      have b₁ := Row2.fields_bound r _ (List.mem_of_lookup hl)
      have b₂ := Row2.fields_bound r' _ hm
      have c₁ := Row2.fields_rbn r _ (List.mem_of_lookup hl)
      have c₂ := Row2.fields_rbn r' _ hm
      simp only at b₁ b₂ c₁ c₂
      have := (ihS (S - 1) (by omega)).2.2 Γ s₁ s₂ (by omega) (by omega) (by omega)
      exact Stab.of_eq (fun f => by simp [hl]) this
  refine ⟨hA, hR, ?_⟩
  intro Γ s t hr hb hs
  refine Stab.succ ?_
  by_cases heq : s = t
  · subst heq
    exact Stab.of_eq (fun f => by rw [subM.eq_def]; simp) (Stab.const true)
  cases s <;> cases t
  case str.str r r' =>
    exact Stab.of_eq (fun f => by simp [subM, heq])
      (hR Γ r r' (by simpa [Sig2.rbn] using hr) (by simpa [Sig2.bn] using hb)
        (by simp only [Sig2.ssz] at hs; omega))
  case rcomp.rcomp r r' =>
    simp only [Sig2.rbn, Sig2.bn, Sig2.ssz] at hr hb hs
    exact Stab.of_eq (fun f => by simp [subM, heq])
      ((hR Γ r r' (by omega) (by omega) (by omega)).and (hR Γ r' r (by omega) (by omega) (by omega)))
  case sig.sig x y =>
    simp only [Sig2.rbn, Sig2.bn] at hr hb
    exact Stab.of_eq (fun f => by simp [subM, heq])
      ((asubB Γ x y (by omega) (by omega)).and (asubB Γ y x (by omega) (by omega)))
  case fct.fct ks s₀ x ks' s' x' =>
    simp only [Sig2.rbn, Sig2.bn] at hr hb
    have hT : ∀ ts rs, Stab (fun f =>
        mediumWitsB ks rs && witFitsB (ks' ++ Γ) ks rs &&
          subM sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)) &&
          asubM sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x') := by
      intro ts rs
      by_cases hm : mediumWitsB ks rs = true
      · have hσ := mediumWitsB_inst hm ks'.length ts
        have hpair : Stab (fun f =>
            subM sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs))) ∧
            Stab (fun f => asubM sv f (ks' ++ Γ)
              (x.subst (Subst2.inst ks.length ks'.length ts rs)) x') := by
          cases hk : hasRow ks
          · simp only [hk, ↓reduceIte, Bool.false_eq_true] at hr
            have hσs := mediumWitsB_small hm hk ks'.length ts
            refine ⟨subB _ _ _ (by rw [Sig2.rbn_subst hσ]; omega)
                (by rw [Sig2.bn_subst hσs]; omega),
              asubB _ _ _ (by rw [ASig2.rbn_subst hσ]; omega)
                (by rw [ASig2.bn_subst hσs]; omega)⟩
          · simp only [hk, ↓reduceIte, Bool.false_eq_true] at hr
            exact ⟨subR _ _ _ (by rw [Sig2.rbn_subst hσ]; omega),
              asubR _ _ _ (by rw [ASig2.rbn_subst hσ]; omega)⟩
        exact Stab.of_eq (fun f => by simp [hm, Bool.and_assoc])
          ((Stab.const (witFitsB (ks' ++ Γ) ks rs)).and (hpair.1.and hpair.2))
      · exact Stab.of_eq (fun f => by simp [hm]) (Stab.const false)
    have hS := Stab.solver hsv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') _ hT
    cases hw : wits ks s' s₀ with
    | none => exact Stab.of_eq (fun f => by
        simp only [subM, heq, hw, ite_false]
        generalize sv f (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') = o
        rcases o with _ | ⟨a, b⟩ <;> rfl) hS
    | some w =>
      obtain ⟨ts, rs⟩ := w
      exact Stab.of_eq (fun f => by
        simp only [subM, heq, hw, ite_false]
        generalize sv f (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') = o
        rcases o with _ | ⟨a, b⟩ <;> rfl) ((hT ts rs).or hS)
  all_goals exact Stab.of_eq (fun f => by simp [subM, heq]) (Stab.const false)

/-- **The medium-row checker terminates**, for any solver whose proposals stabilise. -/
theorem subM_stable {sv : Solver} (hsv : SolverStable sv) (Γ : Ctx2) (s t : Sig2) :
    ∃ f₀, ∀ f ≥ f₀, subM sv f Γ s t = subM sv f₀ Γ s t :=
  (stabAtM hsv _ _ _).2.2 Γ s t (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

/-- With the checker's own solver. -/
theorem subM_stable_gen (Γ : Ctx2) (s t : Sig2) :
    ∃ f₀, ∀ f ≥ f₀, subM genSolver f Γ s t = subM genSolver f₀ Γ s t :=
  subM_stable genSolver_stable Γ s t

/-! ## Tests: medium rows accept more than small rows -/

namespace MediumTest

def unitA : ASig2 := .ex [] (.str .nil)
/-- A functor field without row binders. -/
def Fld : Sig2 := .fct [] (.str (.cons "a" (.val .int) .nil)) unitA
/-- `∀ρ. {..ρ} → {..ρ}` -/
def Fid : Sig2 := .fct [.row ⟨[], 0⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
/-- `{g : Fld} → {g : Fld}` -/
def Gsp : Sig2 := .fct [] (.str (.cons "g" Fld .nil)) (.ex [] (.str (.cons "g" Fld .nil)))

#guard subA genSolver 30 [] Fid Gsp
#guard subM genSolver 30 [] Fid Gsp
#guard !subS genSolver 30 [] Fid Gsp

end MediumTest

end RowModules
