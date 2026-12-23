import RowModules.StratRows

/-!
# The termination measure of the stratified checker (2026-12-19)

The measure of a problem with all levels below `K` is the vector

    (count at level K-1, …, count at level 0, binder nodes, size, tag)

compared lexicographically (`LexF`, well-founded by `lexF_wf`). Instantiating the row binders
of a node of level `j` removes that node and adds only nodes of lower levels. The counts above
`j` do not grow and the count at `j` drops. Type-only instantiation substitutes small rows, so
binder nodes drop. `[= Ξ]` steps drop binder nodes. Record steps keep the counts, drop the size
into the fields, and use the tag (a signature step comes before the record step it unfolds to).
The checker by recursion on this measure is `subTW` (`StratRowsW.lean`).
-/

namespace RowModules

/-! ## Lexicographic order on vectors -/

/-- `u` is below `v` lexicographically on positions `0 … N`. -/
def LexF : Nat → (Nat → Nat) → (Nat → Nat) → Prop
  | 0, u, v => u 0 < v 0
  | N + 1, u, v => u 0 < v 0 ∨ (u 0 = v 0 ∧ LexF N (fun i => u (i + 1)) (fun i => v (i + 1)))

theorem lexF_wf : ∀ N, WellFounded (LexF N)
  | 0 => Subrelation.wf (fun h => h) (measure (fun u : Nat → Nat => u 0)).wf
  | N + 1 => by
    have W : WellFounded (Prod.Lex (· < ·) (LexF N)) :=
      (Prod.lex ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, lexF_wf N⟩).wf
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (LexF N))
      (fun u : Nat → Nat => (u 0, fun i => u (i + 1)))) (fun {u v} h => ?_) (InvImage.wf _ W)
    rcases h with h | ⟨he, h⟩
    · exact Prod.Lex.left _ _ h
    · simp only [InvImage]; rw [he]; exact Prod.Lex.right _ h

/-- Lexicographic decrease: smaller at `p`, not larger before. -/
theorem LexF.of_prefix : ∀ (N p : Nat) (u v : Nat → Nat), p ≤ N → (∀ i < p, u i ≤ v i) →
    u p < v p → LexF N u v
  | 0, p, u, v, hp, _, h => by
    obtain rfl : p = 0 := by omega
    exact h
  | N + 1, p, u, v, hp, hle, h => by
    cases p with
    | zero => exact Or.inl h
    | succ q =>
      have h0 := hle 0 (by omega)
      rcases Nat.lt_or_eq_of_le h0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨h0, LexF.of_prefix N q _ _ (by omega)
          (fun i hi => hle (i + 1) (by omega)) h⟩

/-- The measure vector: level counts from the top level `K - 1` down, then binder nodes, size
and tag. -/
def mvec (K : Nat) (c : Nat → Nat) (b z tg : Nat) : Nat → Nat := fun i =>
  if i < K then c (K - 1 - i) else if i = K then b else if i = K + 1 then z else tg

theorem mvec_level {K j : Nat} {c c' : Nat → Nat} {b b' z z' t t' : Nat} (hj : j < K)
    (hab : ∀ l, j < l → l < K → c' l ≤ c l) (hlt : c' j < c j) :
    LexF (K + 2) (mvec K c' b' z' t') (mvec K c b z t) := by
  refine LexF.of_prefix _ (K - 1 - j) _ _ (by omega) (fun i hi => ?_) ?_
  · simp only [mvec, show i < K from by omega, if_true]
    exact hab _ (by omega) (by omega)
  · simp only [mvec, show K - 1 - j < K from by omega, if_true]
    rw [show K - 1 - (K - 1 - j) = j from by omega]; exact hlt

theorem mvec_bn {K : Nat} {c c' : Nat → Nat} {b b' z z' t t' : Nat}
    (hc : ∀ l < K, c' l ≤ c l) (hb : b' < b) :
    LexF (K + 2) (mvec K c' b' z' t') (mvec K c b z t) := by
  refine LexF.of_prefix _ K _ _ (by omega) (fun i hi => ?_) ?_
  · simp only [mvec, hi, if_true]; exact hc _ (by omega)
  · simp [mvec, hb]

theorem mvec_size {K : Nat} {c c' : Nat → Nat} {b b' z z' t t' : Nat}
    (hc : ∀ l < K, c' l ≤ c l) (hb : b' ≤ b) (hz : z' < z) :
    LexF (K + 2) (mvec K c' b' z' t') (mvec K c b z t) := by
  refine LexF.of_prefix _ (K + 1) _ _ (by omega) (fun i hi => ?_) ?_
  · by_cases h : i < K
    · simp only [mvec, h, if_true]; exact hc _ (by omega)
    · have : i = K := by omega
      subst this; simp [mvec, hb]
  · simp [mvec, show ¬(K + 1 < K) by omega, hz]

theorem mvec_tag {K : Nat} {c c' : Nat → Nat} {b b' z z' t t' : Nat}
    (hc : ∀ l < K, c' l ≤ c l) (hb : b' ≤ b) (hz : z' ≤ z) (ht : t' < t) :
    LexF (K + 2) (mvec K c' b' z' t') (mvec K c b z t) := by
  refine LexF.of_prefix _ (K + 2) _ _ (by omega) (fun i hi => ?_) ?_
  · by_cases h : i < K
    · simp only [mvec, h, if_true]; exact hc _ (by omega)
    · by_cases h' : i = K
      · subst h'; simp [mvec, hb]
      · have : i = K + 1 := by omega
        subst this; simp [mvec, show ¬(K + 1 < K) by omega, hz]
  · simp [mvec, show ¬(K + 2 < K) by omega, show K + 2 ≠ K by omega, show K + 2 ≠ K + 1 by omega, ht]

/-! ## Fields -/

section
variable {lvl : List Kind2 → Nat}

mutual
  theorem Row2.fields_cn (j : Nat) : ∀ r : Row2, ∀ p ∈ r.fields, p.2.cn lvl j ≤ r.cn lvl j
    | .nil, p, h => by simp [Row2.fields] at h
    | .cons l s r, p, h => by
        simp only [Row2.fields, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [Row2.cn]; omega
        · have := Row2.fields_cn j r p h
          simp only [Row2.cn]; omega
    | .tail t, p, h => by
        have := Tail2.fields_cn j t p h
        simpa [Row2.cn] using this
  theorem Tail2.fields_cn (j : Nat) : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.cn lvl j ≤ t.cn lvl j
    | .var _, p, h => by simp [Tail2.fields] at h
    | .nest r, p, h => by
        have := Row2.fields_cn j r p h
        simpa [Tail2.cn] using this
end

mutual
  theorem Row2.fields_tl : ∀ r : Row2, ∀ p ∈ r.fields, p.2.tl lvl ≤ r.tl lvl
    | .nil, p, h => by simp [Row2.fields] at h
    | .cons l s r, p, h => by
        simp only [Row2.fields, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [Row2.tl]; omega
        · have := Row2.fields_tl r p h
          simp only [Row2.tl]; omega
    | .tail t, p, h => by
        have := Tail2.fields_tl t p h
        simpa [Row2.tl] using this
  theorem Tail2.fields_tl : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.tl lvl ≤ t.tl lvl
    | .var _, p, h => by simp [Tail2.fields] at h
    | .nest r, p, h => by
        have := Row2.fields_tl r p h
        simpa [Tail2.tl] using this
end

/-- Witnesses of top level at most `m` have no node of level `m` or above. -/
theorem Subst2.TlLe.cnZero {σ : Subst2} {m : Nat} (h : σ.TlLe lvl m) {l : Nat} (hl : m ≤ l) :
    σ.CnZero lvl l := fun i => Tail2.cn_of_tl _ (by have := h i; omega)

theorem Subst2.SmallRows.cnZero {σ : Subst2} (h : σ.SmallRows) (l : Nat) : σ.CnZero lvl l :=
  fun i => by have := Tail2.cn_le_bn (lvl := lvl) l (σ.row i); have := h i; omega

theorem Subst2.SmallRows.tlLe {σ : Subst2} (h : σ.SmallRows) : σ.TlLe lvl 0 :=
  fun i => by rw [Tail2.tl_le_bn _ (h i)]; exact Nat.le_refl 0

end

/-! ## Measures of problems -/

section
variable (lvl : List Kind2 → Nat) (K : Nat)

def muS (s t : Sig2) (tg : Nat) : Nat → Nat :=
  mvec K (fun j => s.cn lvl j + t.cn lvl j) (s.bn + t.bn) (s.ssz + t.ssz) tg
def muA (x y : ASig2) : Nat → Nat :=
  mvec K (fun j => x.cn lvl j + y.cn lvl j) (x.bn + y.bn) (x.ssz + y.ssz) 1
def muR (r r' : Row2) : Nat → Nat :=
  mvec K (fun j => r.cn lvl j + r'.cn lvl j) (r.bn + r'.bn) (r.ssz + r'.ssz + 2) 0

end

end RowModules
