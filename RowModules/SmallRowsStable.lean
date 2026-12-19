import RowModules.SmallRows

/-!
# The small-row checker stabilises (2026-12-19)

With the exact rule (`Solver.none`), the answer of `subS` no longer changes from some fuel on
(`subS_stable`), so a fuel-free version of it terminates. The proof is by induction on the
number of binder nodes of the two sides, then on their size. A binder step (functor, `∃`,
`[= Ξ]`) removes a node on each side, and the substituted side gains none because the witnesses
are small (`Sig2.bn_subst`). A record step descends into fields, which are smaller and have no
more binder nodes.
-/

namespace RowModules

/-- `g` is eventually constant. -/
def Stab (g : Nat → Bool) : Prop := ∃ f₀, ∀ f ≥ f₀, g f = g f₀

theorem Stab.const (b : Bool) : Stab (fun _ => b) := ⟨0, fun _ _ => rfl⟩

theorem Stab.of_eq {g g' : Nat → Bool} (h : ∀ f, g f = g' f) (hs : Stab g') : Stab g := by
  obtain ⟨f₀, hf⟩ := hs
  exact ⟨f₀, fun f hf' => by rw [h, h]; exact hf f hf'⟩

theorem Stab.and {g h : Nat → Bool} (hg : Stab g) (hh : Stab h) : Stab (fun f => g f && h f) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := hh
  exact ⟨max a b, fun f hf => by
    simp only
    rw [ha f (by omega), hb f (by omega), ha (max a b) (by omega), hb (max a b) (by omega)]⟩

theorem Stab.succ {g : Nat → Bool} (h : Stab (fun f => g (f + 1))) : Stab g := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a + 1, fun f hf => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  exact ha f' (by omega)

theorem Stab.all {α : Type} (l : List α) (P : Nat → α → Bool)
    (h : ∀ a ∈ l, Stab (fun f => P f a)) : Stab (fun f => l.all (P f)) := by
  induction l with
  | nil => exact Stab.of_eq (fun f => by simp) (Stab.const true)
  | cons a l ih =>
    exact Stab.of_eq (fun f => by simp [List.all_cons])
      ((h a (by simp)).and (ih fun b hb => h b (by simp [hb])))

mutual
  theorem Row2.fields_bound : ∀ r : Row2, ∀ p ∈ r.fields, p.2.bn ≤ r.bn ∧ p.2.ssz + 1 ≤ r.ssz
    | .nil, p, h => by simp [Row2.fields] at h
    | .cons l s r, p, h => by
        simp only [Row2.fields, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [Row2.bn, Row2.ssz]; omega
        · have := Row2.fields_bound r p h
          simp only [Row2.bn, Row2.ssz]; omega
    | .tail t, p, h => by
        have := Tail2.fields_bound t p h
        simpa [Row2.bn, Row2.ssz] using this
  theorem Tail2.fields_bound : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.bn ≤ t.bn ∧ p.2.ssz + 1 ≤ t.ssz
    | .var _, p, h => by simp [Tail2.fields] at h
    | .nest r, p, h => by
        have := Row2.fields_bound r p h
        simpa [Tail2.bn, Tail2.ssz] using this
end

/-- The statement proved by induction: rows and signatures with at most `n` binder nodes and
size at most `S`, and existentials with at most `n` binder nodes. -/
def StabAt (n S : Nat) : Prop :=
  (∀ Γ r r', r.bn + r'.bn ≤ n → r.ssz + r'.ssz + 2 ≤ S →
      Stab (fun f => recS Solver.none f Γ r r')) ∧
  (∀ Γ s t, s.bn + t.bn ≤ n → s.ssz + t.ssz ≤ S → Stab (fun f => subS Solver.none f Γ s t))

theorem stab_asub (n : Nat) (ih : ∀ m < n, ∀ S, StabAt m S) :
    ∀ Γ x y, ASig2.bn x + ASig2.bn y ≤ n → Stab (fun f => asubS Solver.none f Γ x y) := by
  intro Γ x y hb
  obtain ⟨ks, s⟩ := x
  obtain ⟨ks', s'⟩ := y
  refine Stab.succ ?_
  cases hw : wits ks' s s' with
  | none => exact Stab.of_eq (fun f => by simp [asubS, hw, Solver.none]) (Stab.const false)
  | some w =>
    obtain ⟨ts, rs⟩ := w
    by_cases hsm : smallWitsB ks' rs = true
    · have hσ := smallWitsB_inst hsm ks.length ts
      have hb' : s.bn + (s'.subst (Subst2.inst ks'.length ks.length ts rs)).bn < n := by
        rw [Sig2.bn_subst hσ]; simp only [ASig2.bn] at hb; omega
      have hs := (ih _ hb' (s.ssz + (s'.subst (Subst2.inst ks'.length ks.length ts rs)).ssz)).2
        (ks ++ Γ) s _ (Nat.le_refl _) (Nat.le_refl _)
      exact Stab.of_eq (fun f => by simp [asubS, hw, Solver.none, hsm])
        ((Stab.const (witFitsB (ks ++ Γ) ks' rs)).and hs)
    · exact Stab.of_eq (fun f => by simp [asubS, hw, Solver.none, hsm]) (Stab.const false)

theorem stabAt : ∀ n S, StabAt n S := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  have hA := stab_asub n ih
  intro S
  induction S using Nat.strongRecOn with
  | _ S ihS =>
  -- rows first: their fields are strictly smaller
  have hR : ∀ Γ r r', r.bn + r'.bn ≤ n → r.ssz + r'.ssz + 2 ≤ S →
      Stab (fun f => recS Solver.none f Γ r r') := by
    intro Γ r r' hb hs
    refine Stab.of_eq (fun f => by rw [recS]) ((Stab.const (r.tailLeB r')).and ?_)
    refine Stab.all _ _ (fun a _ => ?_)
    obtain ⟨⟨l, s₂⟩, hm⟩ := a
    cases hl : r.lookup l with
    | none => exact Stab.of_eq (fun f => by simp [hl]) (Stab.const false)
    | some s₁ =>
      have b₁ := Row2.fields_bound r _ (List.mem_of_lookup hl)
      have b₂ := Row2.fields_bound r' _ hm
      simp only at b₁ b₂
      have := (ihS (S - 1) (by omega)).2 Γ s₁ s₂ (by omega) (by omega)
      exact Stab.of_eq (fun f => by simp [hl]) this
  refine ⟨hR, ?_⟩
  intro Γ s t hb hs
  refine Stab.succ ?_
  by_cases heq : s = t
  · subst heq
    exact Stab.of_eq (fun f => by rw [subS.eq_def]; simp) (Stab.const true)
  cases s <;> cases t
  case str.str r r' =>
    exact Stab.of_eq (fun f => by simp [subS, heq])
      (hR Γ r r' (by simpa [Sig2.bn] using hb) (by simp only [Sig2.ssz] at hs; omega))
  case rcomp.rcomp r r' =>
    simp only [Sig2.bn, Sig2.ssz] at hb hs
    exact Stab.of_eq (fun f => by simp [subS, heq])
      ((hR Γ r r' (by omega) (by omega)).and (hR Γ r' r (by omega) (by omega)))
  case sig.sig x y =>
    simp only [Sig2.bn] at hb
    exact Stab.of_eq (fun f => by simp [subS, heq])
      ((hA Γ x y (by omega)).and (hA Γ y x (by omega)))
  case fct.fct ks s₀ x ks' s' x' =>
    cases hw : wits ks s' s₀ with
    | none => exact Stab.of_eq (fun f => by simp [subS, heq, hw, Solver.none]) (Stab.const false)
    | some w =>
      obtain ⟨ts, rs⟩ := w
      by_cases hsm : smallWitsB ks rs = true
      · have hσ := smallWitsB_inst hsm ks'.length ts
        simp only [Sig2.bn] at hb
        have hb₁ : s'.bn + (s₀.subst (Subst2.inst ks.length ks'.length ts rs)).bn < n := by
          rw [Sig2.bn_subst hσ]; omega
        have h₁ := (ih _ hb₁ (s'.ssz + (s₀.subst (Subst2.inst ks.length ks'.length ts rs)).ssz)).2
          (ks' ++ Γ) s' _ (Nat.le_refl _) (Nat.le_refl _)
        have h₂ := hA (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x'
          (by rw [ASig2.bn_subst hσ]; omega)
        exact Stab.of_eq (fun f => by simp [subS, heq, hw, Solver.none, hsm, Bool.and_assoc])
          ((Stab.const (witFitsB (ks' ++ Γ) ks rs)).and (h₁.and h₂))
      · exact Stab.of_eq (fun f => by simp [subS, heq, hw, Solver.none, hsm]) (Stab.const false)
  all_goals exact Stab.of_eq (fun f => by simp [subS, heq]) (Stab.const false)

/-- **The small-row checker terminates.** With the exact rule, the answer of `subS` no longer
changes from some fuel on, for any problem: a fuel-free version of the checker halts. -/
theorem subS_stable (Γ : Ctx2) (s t : Sig2) :
    ∃ f₀, ∀ f ≥ f₀, subS Solver.none f Γ s t = subS Solver.none f₀ Γ s t :=
  (stabAt _ _).2 Γ s t (Nat.le_refl _) (Nat.le_refl _)

end RowModules
