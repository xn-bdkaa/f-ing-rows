import RowModules.Measure

/-!
# Medium row witnesses: a larger terminating fragment (2026-12-19)

The loop of `TermLoop.lean` needs a row witness containing a functor that binds a row variable.
*Medium* rows exclude exactly that: a row witness may contain functors and `[= Ξ]` components
whose binders are all type variables, but no node binding a row variable (`Sig2.rbn = 0`).
Witnesses at type-binder positions, which never occur in well-formed terms, must be small.
`subM` is `subA` with that check. Small rows are medium, so this extends `SmallRows.lean`.

* `subM_sound`: sound, like `subA`.
* `subM_stable` (`MediumRowsStable.lean`): its answer stabilises in fuel, for any stabilising
  solver. The measure is (row-binding nodes, binder nodes, size): instantiating row binders
  removes a row-binding node and adds none, and instantiating only type binders substitutes
  small rows, so binder nodes drop.
* `subM_complete` (`MediumRowsComplete.lean`): complete on the rooted fragment for exact subtyping
  with medium witnesses.

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules

mutual
  /-- Row-binding nodes: functors and `∃` with a row binder. -/
  def Sig2.rbn : Sig2 → Nat
    | .val _ => 0
    | .typ _ => 0
    | .sig x => x.rbn
    | .str r => r.rbn
    | .rcomp r => r.rbn
    | .fct ks s x => s.rbn + x.rbn + (if hasRow ks then 1 else 0)
  def ASig2.rbn : ASig2 → Nat
    | .ex ks s => s.rbn + (if hasRow ks then 1 else 0)
  def Row2.rbn : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.rbn + r.rbn
    | .tail t => t.rbn
  def Tail2.rbn : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.rbn
end

mutual
  theorem Sig2.rbn_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).rbn = s.rbn
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.rename, Sig2.rbn, ASig2.rbn_rename f x]
    | .str r => by simp [Sig2.rename, Sig2.rbn, Row2.rbn_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.rbn, Row2.rbn_rename f r]
    | .fct ks s x => by
        simp [Sig2.rename, Sig2.rbn, Sig2.rbn_rename _ s, ASig2.rbn_rename _ x]
  theorem ASig2.rbn_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).rbn = x.rbn
    | .ex ks s => by simp [ASig2.rename, ASig2.rbn, Sig2.rbn_rename _ s]
  theorem Row2.rbn_rename (f : Nat → Nat) : ∀ r : Row2, (r.rename f).rbn = r.rbn
    | .nil => rfl
    | .cons _ s r => by simp [Row2.rename, Row2.rbn, Sig2.rbn_rename f s, Row2.rbn_rename f r]
    | .tail t => by simp [Row2.rename, Row2.rbn, Tail2.rbn_rename f t]
  theorem Tail2.rbn_rename (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).rbn = t.rbn
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.rbn, Row2.rbn_rename f r]
end

/-- Every row a substitution maps to binds no row. -/
def Subst2.MedRows (σ : Subst2) : Prop := ∀ i, (σ.row i).rbn = 0

theorem Subst2.MedRows.lift {σ : Subst2} (h : σ.MedRows) (n : Nat) : (σ.lift n).MedRows := by
  intro i
  simp only [Subst2.lift]
  split
  · rfl
  · simp only [Tail2.shift, Tail2.rbn_rename]; exact h _

mutual
  /-- Substituting medium rows adds no row-binding node. -/
  theorem Sig2.rbn_subst {σ : Subst2} (h : σ.MedRows) : ∀ s : Sig2, (s.subst σ).rbn = s.rbn
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.subst, Sig2.rbn, ASig2.rbn_subst h x]
    | .str r => by simp [Sig2.subst, Sig2.rbn, Row2.rbn_subst h r]
    | .rcomp r => by simp [Sig2.subst, Sig2.rbn, Row2.rbn_subst h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.rbn, Sig2.rbn_subst (h.lift _) s, ASig2.rbn_subst (h.lift _) x]
  theorem ASig2.rbn_subst {σ : Subst2} (h : σ.MedRows) : ∀ x : ASig2, (x.subst σ).rbn = x.rbn
    | .ex ks s => by simp [ASig2.subst, ASig2.rbn, Sig2.rbn_subst (h.lift _) s]
  theorem Row2.rbn_subst {σ : Subst2} (h : σ.MedRows) : ∀ r : Row2, (r.subst σ).rbn = r.rbn
    | .nil => rfl
    | .cons _ s r => by simp [Row2.subst, Row2.rbn, Sig2.rbn_subst h s, Row2.rbn_subst h r]
    | .tail t => by simp [Row2.subst, Row2.rbn, Tail2.rbn_subst h t]
  theorem Tail2.rbn_subst {σ : Subst2} (h : σ.MedRows) : ∀ t : Tail2, (t.subst σ).rbn = t.rbn
    | .var j => by simp [Tail2.subst, Tail2.rbn, h j]
    | .nest r => by simp [Tail2.subst, Tail2.rbn, Row2.rbn_subst h r]
end

mutual
  theorem Sig2.rbn_le_bn : ∀ s : Sig2, s.rbn ≤ s.bn
    | .val _ | .typ _ => by simp [Sig2.rbn, Sig2.bn]
    | .sig x => by have := ASig2.rbn_le_bn x; simp [Sig2.rbn, Sig2.bn]; omega
    | .str r => by simpa [Sig2.rbn, Sig2.bn] using Row2.rbn_le_bn r
    | .rcomp r => by simpa [Sig2.rbn, Sig2.bn] using Row2.rbn_le_bn r
    | .fct ks s x => by
        have := Sig2.rbn_le_bn s; have := ASig2.rbn_le_bn x
        simp only [Sig2.rbn, Sig2.bn]; split <;> omega
  theorem ASig2.rbn_le_bn : ∀ x : ASig2, x.rbn ≤ x.bn
    | .ex ks s => by
        have := Sig2.rbn_le_bn s
        simp only [ASig2.rbn, ASig2.bn]; split <;> omega
  theorem Row2.rbn_le_bn : ∀ r : Row2, r.rbn ≤ r.bn
    | .nil => by simp [Row2.rbn, Row2.bn]
    | .cons _ s r => by
        have := Sig2.rbn_le_bn s; have := Row2.rbn_le_bn r
        simp only [Row2.rbn, Row2.bn]; omega
    | .tail t => by simpa [Row2.rbn, Row2.bn] using Tail2.rbn_le_bn t
  theorem Tail2.rbn_le_bn : ∀ t : Tail2, t.rbn ≤ t.bn
    | .var _ => by simp [Tail2.rbn, Tail2.bn]
    | .nest r => by simpa [Tail2.rbn, Tail2.bn] using Row2.rbn_le_bn r
end

/-- The witnesses tried for `ks` are medium: rows for row binders bind no row; the (unused)
witnesses at type binders are small. -/
def mediumWitsB (ks : List Kind2) (rs : Nat → Tail2) : Bool :=
  (List.range ks.length).all fun i => match ks[i]? with
    | some (.row _) => (rs i).rbn == 0
    | _ => (rs i).bn == 0

theorem mediumWitsB_inst {ks : List Kind2} {rs : Nat → Tail2} (h : mediumWitsB ks rs = true)
    (m : Nat) (ts : Nat → Ty) : (Subst2.inst ks.length m ts rs).MedRows := by
  intro i
  simp only [Subst2.inst]
  split
  · rename_i hi
    have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi] at this
    split at this
    · simpa using this
    · have := Tail2.rbn_le_bn (rs i); simp at *; omega
  · rfl

/-- Without row binders, medium witnesses are small. -/
theorem mediumWitsB_small {ks : List Kind2} {rs : Nat → Tail2} (h : mediumWitsB ks rs = true)
    (hr : hasRow ks = false) (m : Nat) (ts : Nat → Ty) : (Subst2.inst ks.length m ts rs).SmallRows := by
  intro i
  simp only [Subst2.inst]
  split
  · rename_i hi
    have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi] at this
    split at this
    · rename_i L hk
      have hk' : ks[i] = Kind2.row L := Option.some.inj hk
      have : hasRow ks = true := List.any_eq_true.mpr ⟨ks[i], List.getElem_mem hi, by rw [hk']⟩
      simp_all
    · simpa using this
  · rfl

/-! ## The checker with medium row witnesses -/

mutual
  /-- `subA`, trying a witness only when its rows are medium (`mediumWitsB`). -/
  def subM (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, s, t =>
      if s = t then true else
      match s, t with
      | .str r, .str r' => recM sv f Γ r r'
      | .rcomp r, .rcomp r' => recM sv f Γ r r' && recM sv f Γ r' r
      | .sig x, .sig y => asubM sv f Γ x y && asubM sv f Γ y x
      | .fct ks s x, .fct ks' s' x' =>
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          let σ := Subst2.inst ks.length ks'.length ts rs
          mediumWitsB ks rs && witFitsB (ks' ++ Γ) ks rs && subM sv f (ks' ++ Γ) s' (s.subst σ) &&
            asubM sv f (ks' ++ Γ) (x.subst σ) x'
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
  def recM (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Bool
    | f, Γ, r, r' => r.tailLeB r' && r'.fields.attach.all fun ⟨(l, s₂), _⟩ =>
        match r.lookup l with
        | some s₁ => subM sv f Γ s₁ s₂
        | none => false
  def asubM (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
        mediumWitsB ks' rs && witFitsB (ks ++ Γ) ks' rs &&
          subM sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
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
  theorem subM_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2),
      subM sv f Γ s t = true → Sub2 Γ s t
    | 0, _, _, _, h => by simp [subM] at h
    | f + 1, Γ, s, t, h => by
        unfold subM at h
        by_cases e : s = t
        · subst e; exact Sub2.refl Γ s
        · simp only [e, ite_false] at h
          split at h
          · exact recM_sound sv f Γ _ _ h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := recM_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := recM_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1,
              .rcomp (SubH.mono g₁ (by omega)) (SubH.mono g₂ (by omega))⟩
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := asubM_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := asubM_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono g₁ (by omega)) (ASubH.mono g₂ (by omega))⟩
          · rename_i ks s₀ x ks' s' x'
            have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
                (mediumWitsB ks rs' && witFitsB (ks' ++ Γ) ks rs' &&
                  subM sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
                  asubM sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x')
                  = true → Sub2 Γ (.fct ks s₀ x) (.fct ks' s' x') := by
              intro ts' rs' hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨⟨-, hw⟩, hd⟩, hx⟩ := hc
              obtain ⟨n₁, d⟩ := subM_sound sv f _ _ _ hd
              obtain ⟨n₂, c⟩ := asubM_sound sv f _ _ _ hx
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
  theorem recM_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2),
      recM sv f Γ r r' = true → Sub2 Γ (.str r) (.str r') := by
    intro f Γ r r' h
    unfold recM at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, hall⟩ := h
    have hf : ∀ p ∈ r'.fields, ∃ s₁, (p.1, s₁) ∈ r.fields ∧ Sub2 Γ s₁ p.2 := by
      intro p hp
      have := List.all_eq_true.mp hall ⟨p, hp⟩ (List.mem_attach _ _)
      simp only at this
      split at this
      · rename_i s₁ hl
        exact ⟨s₁, List.mem_of_lookup hl, subM_sound sv f Γ _ _ this⟩
      · simp at this
    obtain ⟨n, g⟩ := FSubH.of_all _ hf
    exact ⟨n + 1, .str g (Row2.tailLeB_sound ht)⟩
  theorem asubM_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2),
      asubM sv f Γ x y = true → ASub2 Γ x y
    | 0, _, _, _, h => by simp [asubM] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', h => by
        unfold asubM at h
        have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
            (mediumWitsB ks' rs' && witFitsB (ks ++ Γ) ks' rs' &&
              subM sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs')))
              = true → ASub2 Γ (.ex ks s) (.ex ks' s') := by
          intro ts' rs' hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨n, d⟩ := subM_sound sv f _ _ _ hc.2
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
