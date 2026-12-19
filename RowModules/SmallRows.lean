import RowModules.Match2

/-!
# Small row witnesses: a terminating checker (2026-12-19)

The checker `subA` does not terminate on every input (`TermLoop.lean`): a row witness can copy a
functor that mentions the binder being instantiated. In 1ML's terms, rows are *large*. Here
row witnesses are restricted to *small* rows: tails with no binder node (no functor, `[= Ξ]`
component or `∃`) among their fields, at any depth. `subS` is `subA` with that extra check on
every witness it tries.

* `subS_sound`: `subS` is sound for the spec relation, like `subA`.
* `subS_stable` (`SmallRowsStable.lean`): with the exact rule, the answer of `subS` no longer
  changes from some fuel on, so a fuel-free version terminates. The measure is (binder nodes,
  size): substituting small rows never adds binder nodes (`Sig2.bn_subst`), each binder step
  removes one node on each side, and every other step descends into subterms.
-/

namespace RowModules

/-! ## Binder nodes and size -/

mutual
  /-- Binder nodes: functors, `[= Ξ]` components and `∃`. -/
  def Sig2.bn : Sig2 → Nat
    | .val _ => 0
    | .typ _ => 0
    | .sig x => x.bn + 1
    | .str r => r.bn
    | .rcomp r => r.bn
    | .fct _ s x => s.bn + x.bn + 1
  def ASig2.bn : ASig2 → Nat
    | .ex _ s => s.bn + 1
  def Row2.bn : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.bn + r.bn
    | .tail t => t.bn
  def Tail2.bn : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.bn
end

mutual
  def Sig2.ssz : Sig2 → Nat
    | .val _ => 1
    | .typ _ => 1
    | .sig x => x.ssz + 1
    | .str r => r.ssz + 1
    | .rcomp r => r.ssz + 1
    | .fct _ s x => s.ssz + x.ssz + 1
  def ASig2.ssz : ASig2 → Nat
    | .ex _ s => s.ssz + 1
  def Row2.ssz : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.ssz + r.ssz + 1
    | .tail t => t.ssz
  def Tail2.ssz : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.ssz + 1
end

/-- A small row: no binder node anywhere among its fields. -/
def Tail2.Small (t : Tail2) : Prop := t.bn = 0

mutual
  theorem Sig2.bn_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).bn = s.bn
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.rename, Sig2.bn, ASig2.bn_rename f x]
    | .str r => by simp [Sig2.rename, Sig2.bn, Row2.bn_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.bn, Row2.bn_rename f r]
    | .fct ks s x => by
        simp [Sig2.rename, Sig2.bn, Sig2.bn_rename _ s, ASig2.bn_rename _ x]
  theorem ASig2.bn_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).bn = x.bn
    | .ex ks s => by simp [ASig2.rename, ASig2.bn, Sig2.bn_rename _ s]
  theorem Row2.bn_rename (f : Nat → Nat) : ∀ r : Row2, (r.rename f).bn = r.bn
    | .nil => rfl
    | .cons _ s r => by simp [Row2.rename, Row2.bn, Sig2.bn_rename f s, Row2.bn_rename f r]
    | .tail t => by simp [Row2.rename, Row2.bn, Tail2.bn_rename f t]
  theorem Tail2.bn_rename (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).bn = t.bn
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.bn, Row2.bn_rename f r]
end

/-- Every row a substitution maps to is small. -/
def Subst2.SmallRows (σ : Subst2) : Prop := ∀ i, (σ.row i).bn = 0

theorem Subst2.SmallRows.lift {σ : Subst2} (h : σ.SmallRows) (n : Nat) : (σ.lift n).SmallRows := by
  intro i
  simp only [Subst2.lift]
  split
  · rfl
  · simp only [Tail2.shift, Tail2.bn_rename]; exact h _

mutual
  /-- Substituting small rows adds no binder node. -/
  theorem Sig2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ s : Sig2, (s.subst σ).bn = s.bn
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.subst, Sig2.bn, ASig2.bn_subst h x]
    | .str r => by simp [Sig2.subst, Sig2.bn, Row2.bn_subst h r]
    | .rcomp r => by simp [Sig2.subst, Sig2.bn, Row2.bn_subst h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.bn, Sig2.bn_subst (h.lift _) s, ASig2.bn_subst (h.lift _) x]
  theorem ASig2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ x : ASig2, (x.subst σ).bn = x.bn
    | .ex ks s => by simp [ASig2.subst, ASig2.bn, Sig2.bn_subst (h.lift _) s]
  theorem Row2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ r : Row2, (r.subst σ).bn = r.bn
    | .nil => rfl
    | .cons _ s r => by simp [Row2.subst, Row2.bn, Sig2.bn_subst h s, Row2.bn_subst h r]
    | .tail t => by simp [Row2.subst, Row2.bn, Tail2.bn_subst h t]
  theorem Tail2.bn_subst {σ : Subst2} (h : σ.SmallRows) : ∀ t : Tail2, (t.subst σ).bn = t.bn
    | .var j => by simp [Tail2.subst, Tail2.bn, h j]
    | .nest r => by simp [Tail2.subst, Tail2.bn, Row2.bn_subst h r]
end

/-- The witnesses tried for the binders `ks` are small rows. -/
def smallWitsB (ks : List Kind2) (rs : Nat → Tail2) : Bool :=
  (List.range ks.length).all fun i => (rs i).bn == 0

theorem smallWitsB_inst {ks : List Kind2} {rs : Nat → Tail2} (h : smallWitsB ks rs = true)
    (m : Nat) (ts : Nat → Ty) : (Subst2.inst ks.length m ts rs).SmallRows := by
  intro i
  simp only [Subst2.inst]
  split
  · rename_i hi
    have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simpa using this
  · rfl

/-! ## The checker with small row witnesses -/

mutual
  /-- `subA`, trying a witness only when its rows are small. -/
  def subS (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, s, t =>
      if s = t then true else
      match s, t with
      | .str r, .str r' => recS sv f Γ r r'
      | .rcomp r, .rcomp r' => recS sv f Γ r r' && recS sv f Γ r' r
      | .sig x, .sig y => asubS sv f Γ x y && asubS sv f Γ y x
      | .fct ks s x, .fct ks' s' x' =>
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          let σ := Subst2.inst ks.length ks'.length ts rs
          smallWitsB ks rs && witFitsB (ks' ++ Γ) ks rs && subS sv f (ks' ++ Γ) s' (s.subst σ) &&
            asubS sv f (ks' ++ Γ) (x.subst σ) x'
        match wits ks s' s with
        | some (ts, rs) =>
          try_ ts rs || match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
        | none =>
          match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
      | _, _ => false
  def recS (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Bool
    | f, Γ, r, r' => r.tailLeB r' && r'.fields.attach.all fun ⟨(l, s₂), _⟩ =>
        match r.lookup l with
        | some s₁ => subS sv f Γ s₁ s₂
        | none => false
  def asubS (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
        smallWitsB ks' rs && witFitsB (ks ++ Γ) ks' rs &&
          subS sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
      match wits ks' s s' with
      | some (ts, rs) =>
        try_ ts rs || match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
          | some (ts', rs') => try_ ts' rs'
          | none => false
      | none =>
        match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
          | some (ts', rs') => try_ ts' rs'
          | none => false
end

/-! ## Soundness -/

mutual
  theorem subS_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2),
      subS sv f Γ s t = true → Sub2 Γ s t
    | 0, _, _, _, h => by simp [subS] at h
    | f + 1, Γ, s, t, h => by
        unfold subS at h
        by_cases e : s = t
        · subst e; exact Sub2.refl Γ s
        · simp only [e, ite_false] at h
          split at h
          · exact recS_sound sv f Γ _ _ h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := recS_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := recS_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1,
              .rcomp (SubH.mono g₁ (by omega)) (SubH.mono g₂ (by omega))⟩
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := asubS_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := asubS_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono g₁ (by omega)) (ASubH.mono g₂ (by omega))⟩
          · rename_i ks s₀ x ks' s' x'
            have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
                (smallWitsB ks rs' && witFitsB (ks' ++ Γ) ks rs' &&
                  subS sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
                  asubS sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x')
                  = true → Sub2 Γ (.fct ks s₀ x) (.fct ks' s' x') := by
              intro ts' rs' hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨⟨-, hw⟩, hd⟩, hx⟩ := hc
              obtain ⟨n₁, d⟩ := subS_sound sv f _ _ _ hd
              obtain ⟨n₂, c⟩ := asubS_sound sv f _ _ _ hx
              exact ⟨max n₁ n₂ + 1, .fct ts' rs' (witFitsB_sound hw)
                (SubH.mono d (by omega)) (ASubH.mono c (by omega))⟩
            split at h
            · simp only [Bool.or_eq_true] at h
              rcases h with h | h
              · exact key _ _ h
              · split at h
                · exact key _ _ h
                · simp at h
            · split at h
              · exact key _ _ h
              · simp at h
          · simp at h
  theorem recS_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2),
      recS sv f Γ r r' = true → Sub2 Γ (.str r) (.str r') := by
    intro f Γ r r' h
    unfold recS at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, hall⟩ := h
    have hf : ∀ p ∈ r'.fields, ∃ s₁, (p.1, s₁) ∈ r.fields ∧ Sub2 Γ s₁ p.2 := by
      intro p hp
      have := List.all_eq_true.mp hall ⟨p, hp⟩ (List.mem_attach _ _)
      simp only at this
      split at this
      · rename_i s₁ hl
        exact ⟨s₁, List.mem_of_lookup hl, subS_sound sv f Γ _ _ this⟩
      · simp at this
    obtain ⟨n, g⟩ := FSubH.of_all _ hf
    exact ⟨n + 1, .str g (Row2.tailLeB_sound ht)⟩
  theorem asubS_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2),
      asubS sv f Γ x y = true → ASub2 Γ x y
    | 0, _, _, _, h => by simp [asubS] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', h => by
        unfold asubS at h
        have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
            (smallWitsB ks' rs' && witFitsB (ks ++ Γ) ks' rs' &&
              subS sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs')))
              = true → ASub2 Γ (.ex ks s) (.ex ks' s') := by
          intro ts' rs' hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨n, d⟩ := subS_sound sv f _ _ _ hc.2
          exact ⟨n + 1, .ex ts' rs' (witFitsB_sound hc.1.2) d⟩
        split at h
        · simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · exact key _ _ h
          · split at h
            · exact key _ _ h
            · simp at h
        · split at h
          · exact key _ _ h
          · simp at h
end

end RowModules
