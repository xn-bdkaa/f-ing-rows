import RowModules.Source2

/-!
# The signature operations keep signatures well-kinded (M1.2)

For the operations elaboration uses outside the join: collecting binders (`close`), removal,
difference, extension, override, record sequencing (`seqRow`), and the substitutions of
`where row` and `where type`. Each returns a well-kinded signature when its operands are.
(`nf` keeps well-kindedness by `ASig2.nf_wk`; the joins are in `JoinWK.lean`.)
-/

namespace RowModules

theorem Row2.WK_ofFlat {Γ : Ctx2} {fs : List (Label × Sig2)} {t : Option Nat}
    (hf : ∀ p ∈ fs, p.2.WK Γ) (ht : ∀ j, t = some j → ∃ L, Γ[j]? = some (.row L)) :
    (Row2.ofFlat fs t).WK Γ := by
  rw [Row2.WK_iff, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
  exact ⟨hf, ht⟩

theorem Row2.WK_fields {Γ : Ctx2} {r : Row2} (h : r.WK Γ) : ∀ p ∈ r.fields, p.2.WK Γ :=
  ((Row2.WK_iff r Γ).mp h).1

theorem Row2.WK_tail {Γ : Ctx2} {r : Row2} (h : r.WK Γ) :
    ∀ j, r.tailVar = some j → ∃ L, Γ[j]? = some (.row L) :=
  ((Row2.WK_iff r Γ).mp h).2

/-! ## Collecting binders -/

theorem ASig2.gc_wk {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {kt : Bool} (hk : s.WK (ks ++ Γ)) :
    (ASig2.gc ks s kt).WK Γ := by
  unfold ASig2.gc
  split
  · exact hk
  · exact Sig2.WK_subst canon2_ok s hk

theorem ASig2.close_wk {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {kt : Bool} {y : ASig2}
    (hk : s.WK (ks ++ Γ)) (h : ASig2.close ks s kt = some y) : y.WK Γ := by
  unfold ASig2.close at h
  have hg := ASig2.gc_wk (Γ := Γ) (kt := kt) hk
  revert hg h
  generalize ASig2.gc ks s kt = g
  obtain ⟨ks', s'⟩ := g
  intro h hg
  simp only at h
  split at h
  · cases h; exact hg
  · cases h

/-! ## Removal, difference, extension, override -/

theorem ASig2.remove_wk {Γ : Ctx2} {p : List Label} {x y : ASig2} (hk : x.WK Γ)
    (h : ASig2.remove p x = some y) : y.WK Γ := by
  obtain ⟨ks, s⟩ := x
  simp only [ASig2.remove, Option.bind_eq_some_iff] at h
  obtain ⟨s', hs', hc⟩ := h
  exact ASig2.close_wk (Sig2.removePath_wk p s s' hk hs') hc

theorem ASig2.diff_wk {Γ : Ctx2} {x y z : ASig2} (hk : x.WK Γ)
    (h : ASig2.diff x y = some z) : z.WK Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.diff, reduceCtorEq, Option.bind_eq_some_iff] at h
  rename_i r₁ r₂
  obtain ⟨t, ht, hc⟩ := h
  refine ASig2.close_wk (s := .str (Row2.ofFlat _ t)) ?_ hc
  show Row2.WK _ _
  refine Row2.WK_ofFlat (fun p hp => ?_) (fun j hj => ?_)
  · exact Row2.WK_fields hk p (List.mem_filter.mp hp).1
  · split at ht
    · cases ht; exact Row2.WK_tail hk j hj
    · split at ht
      · cases ht; cases hj
      · cases ht

/-- The raw result of `ext`/`override` before finishing: a flat record over both operands. -/
theorem combined_wk {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2}
    (h₁ : (Sig2.str r₁).WK (ks₁ ++ Γ)) (h₂ : (Sig2.str r₂).WK (ks₂ ++ Γ))
    {fs : List (Label × Sig2)} {t : Option Nat}
    (hfs : ∀ p ∈ fs, p ∈ (ASig2.left ks₂.length r₁).fields ∨
      p ∈ (ASig2.right ks₁.length ks₂.length r₂).fields)
    (ht : t = none ∨ t = (ASig2.left ks₂.length r₁).tailVar ∨
      t = (ASig2.right ks₁.length ks₂.length r₂).tailVar) :
    (Sig2.str (Row2.ofFlat fs t)).WK (ks₂ ++ ks₁ ++ Γ) := by
  have a := ASig2.left_wk (ks₂ := ks₂) h₁
  have b := ASig2.right_wk (ks₁ := ks₁) h₂
  refine Row2.WK_ofFlat (fun p hp => ?_) (fun j hj => ?_)
  · rcases hfs p hp with hp | hp
    · exact Row2.WK_fields a p hp
    · exact Row2.WK_fields b p hp
  · rcases ht with rfl | rfl | rfl
    · cases hj
    · exact Row2.WK_tail a j hj
    · exact Row2.WK_tail b j hj

theorem ASig2.ext_wk {Γ : Ctx2} {x y z : ASig2} (hx : x.WK Γ) (hy : y.WK Γ)
    (h : ASig2.ext Γ x y = some z) : z.WK Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.ext, reduceCtorEq] at h
  rename_i r₁ r₂
  have key : ∀ t, (t = none ∨ t = (ASig2.left ks₂.length r₁).tailVar ∨
      t = (ASig2.right ks₁.length ks₂.length r₂).tailVar) →
      (ASig2.ex (ks₂ ++ ks₁) (.str (Row2.ofFlat ((ASig2.left ks₂.length r₁).fields ++
        (ASig2.right ks₁.length ks₂.length r₂).fields) t))).WK Γ := fun t ht => by
    show Sig2.WK _ _
    exact combined_wk hx hy (fun p hp => List.mem_append.mp hp) ht
  split at h
  · split at h
    · cases h; exact key none (.inl rfl)
    · rename_i t ha _
      split at h
      · cases h; exact key (some t) (.inr (.inl ha.symm))
      · cases h
    · rename_i t _ hb
      split at h
      · cases h; exact key (some t) (.inr (.inr hb.symm))
      · cases h
    · cases h
  · cases h

theorem ASig2.overrideWith_wk {Γ : Ctx2} {k : List Kind2 → Sig2 → Option ASig2}
    (hk : ∀ ks s y, s.WK (ks ++ Γ) → k ks s = some y → y.WK Γ)
    {x y z : ASig2} (hx : x.WK Γ) (hy : y.WK Γ)
    (h : ASig2.overrideWith k Γ x y = some z) : z.WK Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.overrideWith, reduceCtorEq] at h
  rename_i r₁ r₂
  have key : ∀ t, (t = none ∨ t = (ASig2.left ks₂.length r₁).tailVar ∨
      t = (ASig2.right ks₁.length ks₂.length r₂).tailVar) →
      ∀ z, k (ks₂ ++ ks₁) (.str (Row2.ofFlat ((ASig2.left ks₂.length r₁).fields ++
        ((ASig2.right ks₁.length ks₂.length r₂).fields.filter (·.1 ∉ r₁.labels))) t)) = some z →
      z.WK Γ := fun t ht z hz => by
    refine hk _ _ z ?_ hz
    exact combined_wk hx hy (fun p hp => by
      rcases List.mem_append.mp hp with hp | hp
      · exact .inl hp
      · exact .inr ((List.mem_filter.mp hp).1)) ht
  split at h
  · exact key none (.inl rfl) z h
  · rename_i t ha _
    split at h
    · exact key (some t) (.inr (.inl ha.symm)) z h
    · cases h
  · rename_i t _ hb
    split at h
    · exact key (some t) (.inr (.inr hb.symm)) z h
    · cases h
  · cases h

theorem ASig2.override_wk {Γ : Ctx2} {x y z : ASig2} (hx : x.WK Γ) (hy : y.WK Γ)
    (h : ASig2.override Γ x y = some z) : z.WK Γ :=
  ASig2.overrideWith_wk (fun _ _ _ hs hc => ASig2.close_wk hs hc) hx hy h

/-! ## Sequencing records, `where row`, `where type` -/

theorem seqRow_wk {Γc : Ctx2} {ovr : Bool} {curS rB R : Row2} (hc : curS.WK Γc) (hb : rB.WK Γc)
    (h : seqRow Γc ovr curS rB = some R) : R.WK Γc := by
  simp only [seqRow] at h
  split at h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    refine Row2.WK_ofFlat (fun p hp => ?_) (fun j hj => ?_)
    · rcases List.mem_append.mp hp with hp | hp
      · exact Row2.WK_fields hc p ((List.mem_filter.mp hp).1)
      · exact Row2.WK_fields hb p hp
    · subst hj
      split at ht
      · cases ht
      · rename_i k hk _
        split at ht
        · cases ht; exact Row2.WK_tail hc _ hk
        · cases ht
      · rename_i k _ hk
        split at ht
        · cases ht; exact Row2.WK_tail hb _ hk
        · cases ht
      · cases ht
  · cases h

theorem rowAt_kok {Δ : Ctx2} {j : Nat} {r : Row2} (hr : r.WK Δ) : (rowAt j r).KOk Δ Δ :=
  ⟨fun i hi => hi, fun i L hi => by
    simp only [rowAt]
    split
    · exact hr
    · exact ⟨L, hi⟩⟩

theorem tyAt_kok {Δ : Ctx2} {k : Nat} {τ : Ty} (hτ : τ.WK Δ) : (tyAt k τ).KOk Δ Δ :=
  ⟨fun i hi => by
    simp only [tyAt]
    split
    · exact hτ
    · exact hi,
   fun i L hi => ⟨L, hi⟩⟩

end RowModules
