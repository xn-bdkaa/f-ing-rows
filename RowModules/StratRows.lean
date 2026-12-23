import RowModules.Measure

/-!
# Stratified row witnesses: the largest terminating fragment so far (2026-12-19)

Each row-binding node (a functor or `∃` with a row binder) has a *level*, `lvl ks`, given by an
arbitrary function of its binder list. Binder lists are never changed by substitution, so every
copy of a node keeps its level. A witness for the row binders of `ks` may contain row-binding
nodes of levels below `lvl ks` only (`lvlWitsB`). Witnesses at type binders, which never occur in
well-formed terms, must be small. `subT lvl` is `subA` with that check.

* `lvl = fun _ => 0` is medium rows: no row-binding node in a witness.
* Any assignment excludes the loop of `TermLoop.lean`, whose witness contains its own binding
  node.
* Levels declared on row binders, once `Kind2` carries them, are one such assignment. Until then
  the theorems are stated for every `lvl`.

`subT_sound` (here), `subT_stable` (`Archive/StratRowsStable.lean`): termination by the multiset of
levels, encoded as per-level counts compared lexicographically from the top level, then binder
nodes, size and a tag.
-/

namespace RowModules

section
variable (lvl : List Kind2 → Nat)

/-- The level of a binder list as a node: `lvl ks + 1` if it binds a row, else `0`. -/
def nodeLv (ks : List Kind2) : Nat := if hasRow ks then lvl ks + 1 else 0

mutual
  /-- One more than the highest level of a row-binding node (`0` if none). -/
  def Sig2.tl : Sig2 → Nat
    | .val _ => 0
    | .typ _ => 0
    | .sig x => x.tl
    | .str r => r.tl
    | .rcomp r => r.tl
    | .fct ks s x => max (max s.tl x.tl) (nodeLv lvl ks)
  def ASig2.tl : ASig2 → Nat
    | .ex ks s => max s.tl (nodeLv lvl ks)
  def Row2.tl : Row2 → Nat
    | .nil => 0
    | .cons _ s r => max s.tl r.tl
    | .tail t => t.tl
  def Tail2.tl : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.tl
end

/-- Whether `ks` is a row-binding node of level `j`. -/
def atLv (j : Nat) (ks : List Kind2) : Nat := if hasRow ks ∧ lvl ks = j then 1 else 0

mutual
  /-- The number of row-binding nodes of level `j`. -/
  def Sig2.cn (j : Nat) : Sig2 → Nat
    | .val _ => 0
    | .typ _ => 0
    | .sig x => x.cn j
    | .str r => r.cn j
    | .rcomp r => r.cn j
    | .fct ks s x => s.cn j + x.cn j + atLv lvl j ks
  def ASig2.cn (j : Nat) : ASig2 → Nat
    | .ex ks s => s.cn j + atLv lvl j ks
  def Row2.cn (j : Nat) : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.cn j + r.cn j
    | .tail t => t.cn j
  def Tail2.cn (j : Nat) : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.cn j
end

end

section
variable {lvl : List Kind2 → Nat}

mutual
  theorem Sig2.tl_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).tl lvl = s.tl lvl
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.rename, Sig2.tl, ASig2.tl_rename f x]
    | .str r => by simp [Sig2.rename, Sig2.tl, Row2.tl_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.tl, Row2.tl_rename f r]
    | .fct ks s x => by simp [Sig2.rename, Sig2.tl, Sig2.tl_rename _ s, ASig2.tl_rename _ x]
  theorem ASig2.tl_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).tl lvl = x.tl lvl
    | .ex ks s => by simp [ASig2.rename, ASig2.tl, Sig2.tl_rename _ s]
  theorem Row2.tl_rename (f : Nat → Nat) : ∀ r : Row2, (r.rename f).tl lvl = r.tl lvl
    | .nil => rfl
    | .cons _ s r => by simp [Row2.rename, Row2.tl, Sig2.tl_rename f s, Row2.tl_rename f r]
    | .tail t => by simp [Row2.rename, Row2.tl, Tail2.tl_rename f t]
  theorem Tail2.tl_rename (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).tl lvl = t.tl lvl
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.tl, Row2.tl_rename f r]
end

mutual
  theorem Sig2.cn_rename (j : Nat) (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).cn lvl j = s.cn lvl j
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.rename, Sig2.cn, ASig2.cn_rename j f x]
    | .str r => by simp [Sig2.rename, Sig2.cn, Row2.cn_rename j f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.cn, Row2.cn_rename j f r]
    | .fct ks s x => by simp [Sig2.rename, Sig2.cn, Sig2.cn_rename j _ s, ASig2.cn_rename j _ x]
  theorem ASig2.cn_rename (j : Nat) (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).cn lvl j = x.cn lvl j
    | .ex ks s => by simp [ASig2.rename, ASig2.cn, Sig2.cn_rename j _ s]
  theorem Row2.cn_rename (j : Nat) (f : Nat → Nat) : ∀ r : Row2, (r.rename f).cn lvl j = r.cn lvl j
    | .nil => rfl
    | .cons _ s r => by simp [Row2.rename, Row2.cn, Sig2.cn_rename j f s, Row2.cn_rename j f r]
    | .tail t => by simp [Row2.rename, Row2.cn, Tail2.cn_rename j f t]
  theorem Tail2.cn_rename (j : Nat) (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).cn lvl j = t.cn lvl j
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.cn, Row2.cn_rename j f r]
end

/-- Every row of `σ` has top level at most `m`. -/
def Subst2.TlLe (lvl : List Kind2 → Nat) (σ : Subst2) (m : Nat) : Prop := ∀ i, (σ.row i).tl lvl ≤ m

theorem Subst2.TlLe.lift {σ : Subst2} {m : Nat} (h : σ.TlLe lvl m) (n : Nat) :
    (σ.lift n).TlLe lvl m := by
  intro i
  simp only [Subst2.lift]
  split
  · simp [Tail2.tl]
  · simp only [Tail2.shift, Tail2.tl_rename]; exact h _

mutual
  theorem Sig2.tl_subst {σ : Subst2} {m : Nat} (h : σ.TlLe lvl m) :
      ∀ s : Sig2, (s.subst σ).tl lvl ≤ max (s.tl lvl) m
    | .val _ => by simp [Sig2.subst, Sig2.tl]
    | .typ _ => by simp [Sig2.subst, Sig2.tl]
    | .sig x => by simpa [Sig2.subst, Sig2.tl] using ASig2.tl_subst h x
    | .str r => by simpa [Sig2.subst, Sig2.tl] using Row2.tl_subst h r
    | .rcomp r => by simpa [Sig2.subst, Sig2.tl] using Row2.tl_subst h r
    | .fct ks s x => by
        have a := Sig2.tl_subst (h.lift ks.length) s
        have b := ASig2.tl_subst (h.lift ks.length) x
        simp only [Sig2.subst, Sig2.tl]; omega
  theorem ASig2.tl_subst {σ : Subst2} {m : Nat} (h : σ.TlLe lvl m) :
      ∀ x : ASig2, (x.subst σ).tl lvl ≤ max (x.tl lvl) m
    | .ex ks s => by
        have a := Sig2.tl_subst (h.lift ks.length) s
        simp only [ASig2.subst, ASig2.tl]; omega
  theorem Row2.tl_subst {σ : Subst2} {m : Nat} (h : σ.TlLe lvl m) :
      ∀ r : Row2, (r.subst σ).tl lvl ≤ max (r.tl lvl) m
    | .nil => by simp [Row2.subst, Row2.tl]
    | .cons _ s r => by
        have a := Sig2.tl_subst h s
        have b := Row2.tl_subst h r
        simp only [Row2.subst, Row2.tl]; omega
    | .tail t => by simpa [Row2.subst, Row2.tl] using Tail2.tl_subst h t
  theorem Tail2.tl_subst {σ : Subst2} {m : Nat} (h : σ.TlLe lvl m) :
      ∀ t : Tail2, (t.subst σ).tl lvl ≤ max (t.tl lvl) m
    | .var j => by have := h j; simp only [Tail2.subst, Tail2.tl]; omega
    | .nest r => by simpa [Tail2.subst, Tail2.tl] using Row2.tl_subst h r
end

/-- No row of `σ` has a row-binding node of level `j`. -/
def Subst2.CnZero (lvl : List Kind2 → Nat) (σ : Subst2) (j : Nat) : Prop :=
  ∀ i, (σ.row i).cn lvl j = 0

theorem Subst2.CnZero.lift {σ : Subst2} {j : Nat} (h : σ.CnZero lvl j) (n : Nat) :
    (σ.lift n).CnZero lvl j := by
  intro i
  simp only [Subst2.lift]
  split
  · simp [Tail2.cn]
  · simp only [Tail2.shift, Tail2.cn_rename]; exact h _

mutual
  theorem Sig2.cn_subst {σ : Subst2} {j : Nat} (h : σ.CnZero lvl j) :
      ∀ s : Sig2, (s.subst σ).cn lvl j = s.cn lvl j
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.subst, Sig2.cn, ASig2.cn_subst h x]
    | .str r => by simp [Sig2.subst, Sig2.cn, Row2.cn_subst h r]
    | .rcomp r => by simp [Sig2.subst, Sig2.cn, Row2.cn_subst h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.cn, Sig2.cn_subst (h.lift _) s, ASig2.cn_subst (h.lift _) x]
  theorem ASig2.cn_subst {σ : Subst2} {j : Nat} (h : σ.CnZero lvl j) :
      ∀ x : ASig2, (x.subst σ).cn lvl j = x.cn lvl j
    | .ex ks s => by simp [ASig2.subst, ASig2.cn, Sig2.cn_subst (h.lift _) s]
  theorem Row2.cn_subst {σ : Subst2} {j : Nat} (h : σ.CnZero lvl j) :
      ∀ r : Row2, (r.subst σ).cn lvl j = r.cn lvl j
    | .nil => rfl
    | .cons _ s r => by simp [Row2.subst, Row2.cn, Sig2.cn_subst h s, Row2.cn_subst h r]
    | .tail t => by simp [Row2.subst, Row2.cn, Tail2.cn_subst h t]
  theorem Tail2.cn_subst {σ : Subst2} {j : Nat} (h : σ.CnZero lvl j) :
      ∀ t : Tail2, (t.subst σ).cn lvl j = t.cn lvl j
    | .var i => by simp [Tail2.subst, Tail2.cn, h i]
    | .nest r => by simp [Tail2.subst, Tail2.cn, Row2.cn_subst h r]
end

mutual
  /-- Above the top level there is no node. -/
  theorem Sig2.cn_of_tl {j : Nat} : ∀ s : Sig2, s.tl lvl ≤ j → s.cn lvl j = 0
    | .val _, _ => rfl
    | .typ _, _ => rfl
    | .sig x, h => by simp only [Sig2.cn]; exact ASig2.cn_of_tl x (by simpa [Sig2.tl] using h)
    | .str r, h => by simp only [Sig2.cn]; exact Row2.cn_of_tl r (by simpa [Sig2.tl] using h)
    | .rcomp r, h => by simp only [Sig2.cn]; exact Row2.cn_of_tl r (by simpa [Sig2.tl] using h)
    | .fct ks s x, h => by
        simp only [Sig2.tl, nodeLv] at h
        simp only [Sig2.cn, atLv]
        rw [Sig2.cn_of_tl s (by omega), ASig2.cn_of_tl x (by omega)]
        split <;> split at h <;> simp_all <;> omega
  theorem ASig2.cn_of_tl {j : Nat} : ∀ x : ASig2, x.tl lvl ≤ j → x.cn lvl j = 0
    | .ex ks s, h => by
        simp only [ASig2.tl, nodeLv] at h
        simp only [ASig2.cn, atLv]
        rw [Sig2.cn_of_tl s (by omega)]
        split <;> split at h <;> simp_all <;> omega
  theorem Row2.cn_of_tl {j : Nat} : ∀ r : Row2, r.tl lvl ≤ j → r.cn lvl j = 0
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row2.tl] at h
        simp only [Row2.cn]
        rw [Sig2.cn_of_tl s (by omega), Row2.cn_of_tl r (by omega)]
    | .tail t, h => by simp only [Row2.cn]; exact Tail2.cn_of_tl t (by simpa [Row2.tl] using h)
  theorem Tail2.cn_of_tl {j : Nat} : ∀ t : Tail2, t.tl lvl ≤ j → t.cn lvl j = 0
    | .var _, _ => rfl
    | .nest r, h => by simp only [Tail2.cn]; exact Row2.cn_of_tl r (by simpa [Tail2.tl] using h)
end

mutual
  theorem Sig2.cn_le_bn (j : Nat) : ∀ s : Sig2, s.cn lvl j ≤ s.bn
    | .val _ | .typ _ => by simp [Sig2.cn, Sig2.bn]
    | .sig x => by have := ASig2.cn_le_bn j x; simp [Sig2.cn, Sig2.bn]; omega
    | .str r => by simpa [Sig2.cn, Sig2.bn] using Row2.cn_le_bn j r
    | .rcomp r => by simpa [Sig2.cn, Sig2.bn] using Row2.cn_le_bn j r
    | .fct ks s x => by
        have := Sig2.cn_le_bn j s; have := ASig2.cn_le_bn j x
        simp only [Sig2.cn, Sig2.bn, atLv]; split <;> omega
  theorem ASig2.cn_le_bn (j : Nat) : ∀ x : ASig2, x.cn lvl j ≤ x.bn
    | .ex ks s => by
        have := Sig2.cn_le_bn j s
        simp only [ASig2.cn, ASig2.bn, atLv]; split <;> omega
  theorem Row2.cn_le_bn (j : Nat) : ∀ r : Row2, r.cn lvl j ≤ r.bn
    | .nil => by simp [Row2.cn, Row2.bn]
    | .cons _ s r => by
        have := Sig2.cn_le_bn j s; have := Row2.cn_le_bn j r
        simp only [Row2.cn, Row2.bn]; omega
    | .tail t => by simpa [Row2.cn, Row2.bn] using Tail2.cn_le_bn j t
  theorem Tail2.cn_le_bn (j : Nat) : ∀ t : Tail2, t.cn lvl j ≤ t.bn
    | .var _ => by simp [Tail2.cn, Tail2.bn]
    | .nest r => by simpa [Tail2.cn, Tail2.bn] using Row2.cn_le_bn j r
end

mutual
  theorem Sig2.tl_le_bn : ∀ s : Sig2, s.bn = 0 → s.tl lvl = 0
    | .val _, _ | .typ _, _ => rfl
    | .sig x, h => by simp [Sig2.bn] at h
    | .str r, h => by simp only [Sig2.tl]; exact Row2.tl_le_bn r (by simpa [Sig2.bn] using h)
    | .rcomp r, h => by simp only [Sig2.tl]; exact Row2.tl_le_bn r (by simpa [Sig2.bn] using h)
    | .fct .., h => by simp [Sig2.bn] at h
  theorem Row2.tl_le_bn : ∀ r : Row2, r.bn = 0 → r.tl lvl = 0
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row2.bn] at h
        simp only [Row2.tl, Sig2.tl_le_bn s (by omega), Row2.tl_le_bn r (by omega)]; rfl
    | .tail t, h => by simp only [Row2.tl]; exact Tail2.tl_le_bn t (by simpa [Row2.bn] using h)
  theorem Tail2.tl_le_bn : ∀ t : Tail2, t.bn = 0 → t.tl lvl = 0
    | .var _, _ => rfl
    | .nest r, h => by simp only [Tail2.tl]; exact Row2.tl_le_bn r (by simpa [Tail2.bn] using h)
end

end

/-- The witnesses tried for `ks` respect the levels: rows for row binders contain row-binding
nodes of levels below `lvl ks` only; the (unused) witnesses at type binders are small. -/
def lvlWitsB (lvl : List Kind2 → Nat) (ks : List Kind2) (rs : Nat → Tail2) : Bool :=
  (List.range ks.length).all fun i => match ks[i]? with
    | some (.row _) => decide ((rs i).tl lvl ≤ lvl ks)
    | _ => (rs i).bn == 0

theorem lvlWitsB_tl {lvl : List Kind2 → Nat} {ks : List Kind2} {rs : Nat → Tail2}
    (h : lvlWitsB lvl ks rs = true) (m : Nat) (ts : Nat → Ty) :
    (Subst2.inst ks.length m ts rs).TlLe lvl (lvl ks) := by
  intro i
  simp only [Subst2.inst]
  split
  · rename_i hi
    have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi] at this
    split at this
    · simpa using this
    · rw [Tail2.tl_le_bn _ (by simpa using this)]; omega
  · simp [Tail2.tl]

/-- Without row binders, the witnesses are small. -/
theorem lvlWitsB_small {lvl : List Kind2 → Nat} {ks : List Kind2} {rs : Nat → Tail2}
    (h : lvlWitsB lvl ks rs = true) (hr : hasRow ks = false) (m : Nat) (ts : Nat → Ty) :
    (Subst2.inst ks.length m ts rs).SmallRows := by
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

/-! ## The checker with stratified row witnesses -/

mutual
  /-- `subA`, trying a witness only when it respects the levels (`lvlWitsB`). -/
  def subT (lvl : List Kind2 → Nat) (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, s, t =>
      if s = t then true else
      match s, t with
      | .str r, .str r' => recT lvl sv f Γ r r'
      | .rcomp r, .rcomp r' => recT lvl sv f Γ r r' && recT lvl sv f Γ r' r
      | .sig x, .sig y => asubT lvl sv f Γ x y && asubT lvl sv f Γ y x
      | .fct ks s x, .fct ks' s' x' =>
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          let σ := Subst2.inst ks.length ks'.length ts rs
          lvlWitsB lvl ks rs && witFitsB (ks' ++ Γ) ks rs && subT lvl sv f (ks' ++ Γ) s' (s.subst σ) &&
            asubT lvl sv f (ks' ++ Γ) (x.subst σ) x'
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
  def recT (lvl : List Kind2 → Nat) (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Bool
    | f, Γ, r, r' => r.tailLeB r' && r'.fields.attach.all fun ⟨(l, s₂), _⟩ =>
        match r.lookup l with
        | some s₁ => subT lvl sv f Γ s₁ s₂
        | none => false
  def asubT (lvl : List Kind2 → Nat) (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
        lvlWitsB lvl ks' rs && witFitsB (ks ++ Γ) ks' rs &&
          subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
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

section
variable (lvl : List Kind2 → Nat)

mutual
  theorem subT_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2),
      subT lvl sv f Γ s t = true → Sub2 Γ s t
    | 0, _, _, _, h => by simp [subT] at h
    | f + 1, Γ, s, t, h => by
        unfold subT at h
        by_cases e : s = t
        · subst e; exact Sub2.refl Γ s
        · simp only [e, ite_false] at h
          split at h
          · exact recT_sound sv f Γ _ _ h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := recT_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := recT_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1,
              .rcomp (SubH.mono g₁ (by omega)) (SubH.mono g₂ (by omega))⟩
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := asubT_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := asubT_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono g₁ (by omega)) (ASubH.mono g₂ (by omega))⟩
          · rename_i ks s₀ x ks' s' x'
            have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
                (lvlWitsB lvl ks rs' && witFitsB (ks' ++ Γ) ks rs' &&
                  subT lvl sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
                  asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x')
                  = true → Sub2 Γ (.fct ks s₀ x) (.fct ks' s' x') := by
              intro ts' rs' hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨⟨-, hw⟩, hd⟩, hx⟩ := hc
              obtain ⟨n₁, d⟩ := subT_sound sv f _ _ _ hd
              obtain ⟨n₂, c⟩ := asubT_sound sv f _ _ _ hx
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
  theorem recT_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2),
      recT lvl sv f Γ r r' = true → Sub2 Γ (.str r) (.str r') := by
    intro f Γ r r' h
    unfold recT at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, hall⟩ := h
    have hf : ∀ p ∈ r'.fields, ∃ s₁, (p.1, s₁) ∈ r.fields ∧ Sub2 Γ s₁ p.2 := by
      intro p hp
      have := List.all_eq_true.mp hall ⟨p, hp⟩ (List.mem_attach _ _)
      simp only at this
      split at this
      · rename_i s₁ hl
        exact ⟨s₁, List.mem_of_lookup hl, subT_sound sv f Γ _ _ this⟩
      · simp at this
    obtain ⟨n, g⟩ := FSubH.of_all _ hf
    exact ⟨n + 1, .str g (Row2.tailLeB_sound ht)⟩
  theorem asubT_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2),
      asubT lvl sv f Γ x y = true → ASub2 Γ x y
    | 0, _, _, _, h => by simp [asubT] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', h => by
        unfold asubT at h
        have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
            (lvlWitsB lvl ks' rs' && witFitsB (ks ++ Γ) ks' rs' &&
              subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs')))
              = true → ASub2 Γ (.ex ks s) (.ex ks' s') := by
          intro ts' rs' hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨n, d⟩ := subT_sound sv f _ _ _ hc.2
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

end

end RowModules
