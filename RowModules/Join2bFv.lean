import RowModules.Join2bPrincipal

/-!
# Free type variables of the join's equations (J4 2b, step e)

The join's type equations (the meet's and those of the solver's pairs) mention only the operands'
type variables (`DEqnB`), so two type substitutions that agree on those solve the same equations
(`DHolds.ext`). Principality needs this because the join's output renaming is not injective
beyond the fresh rows.
-/

namespace RowModules

/-- Equations whose free type variables, outside their binders, are below `M`. -/
def DEqnB (M : Nat) (E : List DEqn) : Prop :=
  ∀ e ∈ E, (∀ i ∈ e.1.fvs, i < e.2.2 + M) ∧ ∀ i ∈ e.2.1.fvs, i < e.2.2 + M

theorem DEqnB.append {M : Nat} {E E' : List DEqn} (h : DEqnB M E) (h' : DEqnB M E') :
    DEqnB M (E ++ E') := fun e he => (List.mem_append.mp he).elim (h e) (h' e)

/-- Substitutions agreeing below `M` solve the same bounded equations. -/
theorem DHolds.ext {ρ ρ' : Subst} {M : Nat} {E : List DEqn} (hb : DEqnB M E)
    (hag : ∀ i < M, ρ i = ρ' i) (h : DHolds ρ E) : DHolds ρ' E := by
  intro e he
  have agree : ∀ t : Ty, (∀ i ∈ t.fvs, i < e.2.2 + M) →
      t.subst (Subst.lift ρ e.2.2) = t.subst (Subst.lift ρ' e.2.2) := fun t ht =>
    Ty.subst_ext_fvs t fun i hi => by
      simp only [Subst.lift]
      split
      · rfl
      · have := ht i hi; rw [hag (i - e.2.2) (by omega)]
  rw [← agree _ (hb e he).1, ← agree _ (hb e he).2]
  exact h e he

/-! ## `structEqs` keeps the bound -/

mutual
  theorem Sig2.structEqs_bound : ∀ (d M : Nat) (s t : Sig2) (E : List DEqn),
      Sig2.structEqs d s t = some E → (∀ i ∈ s.tyFv, i < M) → (∀ i ∈ t.tyFv, i < M) →
      ∀ e ∈ E, d ≤ e.2.2 ∧ (∀ i ∈ e.1.fvs, i + d < e.2.2 + M) ∧ ∀ i ∈ e.2.1.fvs, i + d < e.2.2 + M
    | d, M, .val a, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h
        intro e he
        simp only [List.mem_singleton] at he; subst he
        refine ⟨Nat.le_refl _, fun i hi => ?_, fun i hi => ?_⟩
        · have := hs i (by simpa [Sig2.tyFv] using hi); dsimp only; omega
        · have := ht i (by simpa [Sig2.tyFv] using hi); dsimp only; omega
    | d, M, .typ a, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h
        intro e he
        simp only [List.mem_singleton] at he; subst he
        refine ⟨Nat.le_refl _, fun i hi => ?_, fun i hi => ?_⟩
        · have := hs i (by simpa [Sig2.tyFv] using hi); dsimp only; omega
        · have := ht i (by simpa [Sig2.tyFv] using hi); dsimp only; omega
    | d, M, .sig x, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        exact ASig2.structEqs_bound d M x _ E h hs ht
    | d, M, .str r, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        exact Row2.structEqs_bound d M r _ E h hs ht
    | d, M, .rcomp r, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        exact Row2.structEqs_bound d M r _ E h hs ht
    | d, M, .fct ks s x, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        rename_i ks' s' x'
        split at h
        · rename_i hk
          subst hk
          split at h
          · rename_i E₁ E₂ h₁ h₂
            simp only [Option.some.injEq] at h
            subst h
            have lift : ∀ (l : List Nat), (∀ i ∈ unbind2 ks.length l, i < M) →
                ∀ i ∈ l, i < M + ks.length := fun l hl i hi => by
              by_cases hk : i < ks.length
              · omega
              · have := hl (i - ks.length) (mem_unbind2_iff.mpr (by
                  rw [Nat.sub_add_cancel (by omega)]; exact hi))
                omega
            have hs' := lift _ hs
            have ht' := lift _ ht
            intro e he
            rcases List.mem_append.mp he with he | he
            · obtain ⟨a, b, c⟩ := Sig2.structEqs_bound _ _ s s' E₁ h₁
                (fun i hi => hs' i (List.mem_append_left _ hi))
                (fun i hi => ht' i (List.mem_append_left _ hi)) e he
              exact ⟨by omega, fun i hi => by have := b i hi; omega,
                fun i hi => by have := c i hi; omega⟩
            · obtain ⟨a, b, c⟩ := ASig2.structEqs_bound _ _ x x' E₂ h₂
                (fun i hi => hs' i (List.mem_append_right _ hi))
                (fun i hi => ht' i (List.mem_append_right _ hi)) e he
              exact ⟨by omega, fun i hi => by have := b i hi; omega,
                fun i hi => by have := c i hi; omega⟩
          · cases h
        · cases h
  theorem ASig2.structEqs_bound : ∀ (d M : Nat) (x y : ASig2) (E : List DEqn),
      ASig2.structEqs d x y = some E → (∀ i ∈ x.tyFv, i < M) → (∀ i ∈ y.tyFv, i < M) →
      ∀ e ∈ E, d ≤ e.2.2 ∧ (∀ i ∈ e.1.fvs, i + d < e.2.2 + M) ∧ ∀ i ∈ e.2.1.fvs, i + d < e.2.2 + M
    | d, M, .ex ks s, .ex ks' s', E, h, hs, ht => by
        simp only [ASig2.structEqs] at h
        split at h
        · rename_i hk
          subst hk
          have lift : ∀ (l : List Nat), (∀ i ∈ unbind2 ks.length l, i < M) →
              ∀ i ∈ l, i < M + ks.length := fun l hl i hi => by
            by_cases hk : i < ks.length
            · omega
            · have := hl (i - ks.length) (mem_unbind2_iff.mpr (by
                rw [Nat.sub_add_cancel (by omega)]; exact hi))
              omega
          intro e he
          obtain ⟨a, b, c⟩ := Sig2.structEqs_bound _ _ s s' E h (lift _ hs) (lift _ ht) e he
          exact ⟨by omega, fun i hi => by have := b i hi; omega, fun i hi => by have := c i hi; omega⟩
        · cases h
  theorem Row2.structEqs_bound : ∀ (d M : Nat) (r r' : Row2) (E : List DEqn),
      Row2.structEqs d r r' = some E → (∀ i ∈ r.tyFv, i < M) → (∀ i ∈ r'.tyFv, i < M) →
      ∀ e ∈ E, d ≤ e.2.2 ∧ (∀ i ∈ e.1.fvs, i + d < e.2.2 + M) ∧ ∀ i ∈ e.2.1.fvs, i + d < e.2.2 + M
    | d, M, .nil, r', E, h, _, _ => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h; intro e he; simp at he
    | d, M, .cons l s r, r', E, h, hs, ht => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq] at h
        rename_i l' s' r'
        split at h
        · split at h
          · rename_i E₁ E₂ h₁ h₂
            simp only [Option.some.injEq] at h
            subst h
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact Sig2.structEqs_bound d M s s' E₁ h₁
                (fun i hi => hs i (by simp [Row2.tyFv, hi])) (fun i hi => ht i (by simp [Row2.tyFv, hi])) e he
            · exact Row2.structEqs_bound d M r r' E₂ h₂
                (fun i hi => hs i (by simp [Row2.tyFv, hi])) (fun i hi => ht i (by simp [Row2.tyFv, hi])) e he
          · cases h
        · cases h
    | d, M, .tail t, r', E, h, hs, ht => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq] at h
        exact Tail2.structEqs_bound d M t _ E h hs ht
  theorem Tail2.structEqs_bound : ∀ (d M : Nat) (t t' : Tail2) (E : List DEqn),
      Tail2.structEqs d t t' = some E → (∀ i ∈ t.tyFv, i < M) → (∀ i ∈ t'.tyFv, i < M) →
      ∀ e ∈ E, d ≤ e.2.2 ∧ (∀ i ∈ e.1.fvs, i + d < e.2.2 + M) ∧ ∀ i ∈ e.2.1.fvs, i + d < e.2.2 + M
    | d, M, .var j, t', E, h, _, _ => by
        cases t' <;> simp only [Tail2.structEqs, reduceCtorEq] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; intro e he; simp at he
        · cases h
    | d, M, .nest r, t', E, h, hs, ht => by
        cases t' <;> simp only [Tail2.structEqs, reduceCtorEq] at h
        exact Row2.structEqs_bound d M r _ E h hs ht
end

/-- At depth 0, the equations are bounded. -/
theorem structEqs_deqnB {M : Nat} {s t : Sig2} {E : List DEqn} (h : Sig2.structEqs 0 s t = some E)
    (hs : ∀ i ∈ s.tyFv, i < M) (ht : ∀ i ∈ t.tyFv, i < M) : DEqnB M E := fun e he => by
  obtain ⟨-, a, b⟩ := Sig2.structEqs_bound 0 M s t E h hs ht e he
  exact ⟨fun i hi => by have := a i hi; omega, fun i hi => by have := b i hi; omega⟩

/-! ## Flat-sorting adds no free type variable -/

mutual
  theorem Sig2.tyFv_flatSort : ∀ s : Sig2, ∀ i ∈ s.flatSort.tyFv, i ∈ s.tyFv
    | .val _ => fun _ h => h
    | .typ _ => fun _ h => h
    | .sig x => fun i h => ASig2.tyFv_flatSort x i h
    | .str r => fun i h => by
        simp only [Sig2.flatSort, Sig2.tyFv, Row2.tyFv_eq, Row2.ofFlat_fields, List.mem_flatMap] at h ⊢
        obtain ⟨p, hp, hi⟩ := h
        rw [(sortF_perm _).mem_iff, Row2.fsFields_eq] at hp
        obtain ⟨c, hc, ec⟩ := mem_viewL.mp hp
        rw [← ec] at hi
        exact ⟨(p.1, c), hc, Row2.fields_tyFv_flatSort r _ hc i hi⟩
    | .rcomp r => fun i h => by
        simp only [Sig2.flatSort, Sig2.tyFv, Row2.tyFv_eq, Row2.ofFlat_fields, List.mem_flatMap] at h ⊢
        obtain ⟨p, hp, hi⟩ := h
        rw [(sortF_perm _).mem_iff, Row2.fsFields_eq] at hp
        obtain ⟨c, hc, ec⟩ := mem_viewL.mp hp
        rw [← ec] at hi
        exact ⟨(p.1, c), hc, Row2.fields_tyFv_flatSort r _ hc i hi⟩
    | .fct ks s x => fun i h => by
        simp only [Sig2.flatSort, Sig2.tyFv, mem_unbind2_iff, List.mem_append] at h ⊢
        exact h.imp (Sig2.tyFv_flatSort s _) (ASig2.tyFv_flatSort x _)
  theorem ASig2.tyFv_flatSort : ∀ x : ASig2, ∀ i ∈ x.flatSort.tyFv, i ∈ x.tyFv
    | .ex ks s => fun i h => by
        simp only [ASig2.flatSort, ASig2.tyFv, mem_unbind2_iff] at h ⊢
        exact Sig2.tyFv_flatSort s _ h
  theorem Row2.fields_tyFv_flatSort : ∀ r : Row2, ∀ p ∈ r.fields, ∀ i ∈ p.2.flatSort.tyFv, i ∈ p.2.tyFv
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.tyFv_flatSort s
        · exact Row2.fields_tyFv_flatSort r p hp
    | .tail (.var _), _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_tyFv_flatSort r p hp
end

/-! ## The meet's equations are bounded -/

theorem tyFv_lt_of_wk {Δ : Ctx2} {s : Sig2} (h : s.WK Δ) : ∀ i ∈ s.tyFv, i < Δ.length :=
  (Sig2.fv_lt h).1

theorem getD_deqnB {M : Nat} {s t : Sig2} (hs : ∀ i ∈ s.tyFv, i < M) (ht : ∀ i ∈ t.tyFv, i < M) :
    DEqnB M ((Sig2.structEqs 0 s t).getD []) := by
  cases h : Sig2.structEqs 0 s t with
  | none => intro e he; simp at he
  | some E => exact structEqs_deqnB h hs ht

mutual
  theorem Sig2.meetB_eqsB {Γ Δ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → s₁.WK Δ → s₂.WK Δ → DEqnB Δ.length o.eqs
    | c, .str r₁, .str r₂, m, o, c', h, w₁, w₂ => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          have := Row2.meetLB_eqsB c r₁ r₂ fs o₀ c₁ hm ((Row2.WK_iff r₁ Δ).mp w₁).1
            ((Row2.WK_iff r₂ Δ).mp w₂).1
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            simpa [MeetOut.app] using this
          · cases h
        · cases h
    | c, .val a, .val b, m, o, c', h, w₁, w₂ | c, .typ a, .typ b, m, o, c', h, w₁, w₂ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        intro e he
        simp only [List.mem_singleton] at he; subst he
        exact ⟨fun i hi => by have := tyFv_lt_of_wk w₁ i hi; dsimp only; omega,
          fun i hi => by have := tyFv_lt_of_wk w₂ i hi; dsimp only; omega⟩
    | c, .sig x, .sig y, m, o, c', h, w₁, w₂ | c, .rcomp x, .rcomp y, m, o, c', h, w₁, w₂ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact getD_deqnB (tyFv_lt_of_wk (Sig2.nf_wk _ Δ w₁)) (tyFv_lt_of_wk (Sig2.nf_wk _ Δ w₂))
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        intro e he; simp at he
    | c, .val _, .typ _, _, _, _, h, _, _ | c, .val _, .str _, _, _, _, h, _, _
    | c, .val _, .sig _, _, _, _, h, _, _ | c, .val _, .rcomp _, _, _, _, h, _, _
    | c, .val _, .fct _ _ _, _, _, _, h, _, _ | c, .typ _, .val _, _, _, _, h, _, _
    | c, .typ _, .str _, _, _, _, h, _, _ | c, .typ _, .sig _, _, _, _, h, _, _
    | c, .typ _, .rcomp _, _, _, _, h, _, _ | c, .typ _, .fct _ _ _, _, _, _, h, _, _
    | c, .str _, .val _, _, _, _, h, _, _ | c, .str _, .typ _, _, _, _, h, _, _
    | c, .str _, .sig _, _, _, _, h, _, _ | c, .str _, .rcomp _, _, _, _, h, _, _
    | c, .str _, .fct _ _ _, _, _, _, h, _, _ | c, .sig _, .val _, _, _, _, h, _, _
    | c, .sig _, .typ _, _, _, _, h, _, _ | c, .sig _, .str _, _, _, _, h, _, _
    | c, .sig _, .rcomp _, _, _, _, h, _, _ | c, .sig _, .fct _ _ _, _, _, _, h, _, _
    | c, .rcomp _, .val _, _, _, _, h, _, _ | c, .rcomp _, .typ _, _, _, _, h, _, _
    | c, .rcomp _, .str _, _, _, _, h, _, _ | c, .rcomp _, .sig _, _, _, _, h, _, _
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _ | c, .fct _ _ _, .val _, _, _, _, h, _, _
    | c, .fct _ _ _, .typ _, _, _, _, h, _, _ | c, .fct _ _ _, .str _, _, _, _, h, _, _
    | c, .fct _ _ _, .sig _, _, _, _, h, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_eqsB {Γ Δ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
        (∀ p ∈ r₁.fields, p.2.WK Δ) → (∀ p ∈ r₂.fields, p.2.WK Δ) → DEqnB Δ.length o.eqs
    | c, .nil, _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        intro e he; simp at he
    | c, .cons l s r, r₂, fs, o, c', h, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          have ih := Row2.meetLB_eqsB c r r₂ m o₀ c₁ hr
            (fun p hp => w₁ p (by simp [Row2.fields, hp])) w₂
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              exact (Sig2.meetB_eqsB c₁ s s' ms o' c₂ hms (w₁ (l, s) (by simp [Row2.fields]))
                (w₂ (l, s') (List.mem_of_lookup hl))).append ih
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        intro e he; simp at he
    | c, .tail (.nest r), r₂, fs, o, c', h, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_eqsB c r r₂ fs o c' h w₁ w₂
end

/-! ## The solver's pairs are well-kinded -/

/-- One step keeps well-kinded fields and makes well-kinded pairs. -/
theorem unifyRowsB_wk {Δ : Ctx2} {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (hφ : ∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ) (ha : ∀ p ∈ a.1, p.2.WK Δ)
    (hb : ∀ p ∈ b.1, p.2.WK Δ) (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    (∀ x ∈ φ', ∀ p ∈ x.2.1, p.2.WK Δ) ∧ ∀ q ∈ ps, q.1.WK Δ ∧ q.2.WK Δ := by
  have r₁ : ∀ p ∈ (φ.resolve a.1 a.2).1, p.2.WK Δ := fun p hp =>
    (resolveR_fields _ _ _ p hp).elim (ha p) fun ⟨x, hx, h⟩ => hφ x hx p h
  have r₂ : ∀ p ∈ (φ.resolve b.1 b.2).1, p.2.WK Δ := fun p hp =>
    (resolveR_fields _ _ _ p hp).elim (hb p) fun ⟨x, hx, h⟩ => hφ x hx p h
  obtain ⟨eps, hcase⟩ := unifyRowsB_spec h
  refine ⟨?_, fun q hq => ?_⟩
  · have e₁ : ∀ p ∈ extra₁ (φ.resolve a.1 a.2).1 (φ.resolve b.1 b.2).1, p.2.WK Δ :=
      fun p hp => r₁ p (mem_extra₁.mp hp).1
    have e₂ : ∀ p ∈ extra₁ (φ.resolve b.1 b.2).1 (φ.resolve a.1 a.2).1, p.2.WK Δ :=
      fun p hp => r₂ p (mem_extra₁.mp hp).1
    rcases hcase with ⟨rfl, -⟩ | ⟨v, -, rfl, -⟩ | ⟨w, -, rfl, -⟩ | ⟨v, w, -, -, rfl⟩ <;>
      intro x hx <;> try simp only [List.mem_cons] at hx
    · exact hφ x hx
    · rcases hx with rfl | hx
      · exact e₂
      · exact hφ x hx
    · rcases hx with rfl | hx
      · exact e₁
      · exact hφ x hx
    · rcases hx with rfl | rfl | hx
      · exact e₁
      · exact e₂
      · exact hφ x hx
  · rw [eps] at hq
    obtain ⟨⟨l, c₁⟩, hc, e⟩ := List.mem_filterMap.mp hq
    cases hl : (φ.resolve b.1 b.2).1.lookup l with
    | none => simp [hl] at e
    | some c₂ =>
      simp only [hl, Option.map_some, Option.some.injEq] at e
      subst e
      exact ⟨r₁ _ hc, r₂ _ (mem_of_lookup_eq_some hl)⟩

theorem pairWork_wk {Δ : Ctx2} : ∀ {ps : List (Sig2 × Sig2)}, (∀ q ∈ ps, q.1.WK Δ ∧ q.2.WK Δ) →
    (∀ e ∈ (pairWork ps).1, (∀ p ∈ e.1.fields, p.2.WK Δ) ∧ ∀ p ∈ e.2.fields, p.2.WK Δ) ∧
      ∀ q ∈ (pairWork ps).2, q.1.WK Δ ∧ q.2.WK Δ := by
  intro ps h
  refine ⟨fun e he => ?_, fun q hq => ?_⟩
  · -- every row pair comes from a pair of records or of row components
    induction ps with
    | nil => simp [pairWork] at he
    | cons q ps ih =>
      obtain ⟨a, b⟩ := q
      simp only [pairWork] at he
      split at he
      · rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨w₁, w₂⟩ := h _ List.mem_cons_self
          exact ⟨((Row2.WK_iff _ Δ).mp w₁).1, ((Row2.WK_iff _ Δ).mp w₂).1⟩
        · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) he
      · rcases List.mem_cons.mp he with rfl | he
        · obtain ⟨w₁, w₂⟩ := h _ List.mem_cons_self
          exact ⟨((Row2.WK_iff _ Δ).mp w₁).1, ((Row2.WK_iff _ Δ).mp w₂).1⟩
        · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) he
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) he
  · induction ps with
    | nil => simp [pairWork] at hq
    | cons q' ps ih =>
      obtain ⟨a, b⟩ := q'
      simp only [pairWork] at hq
      split at hq
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hq
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact h _ List.mem_cons_self
        · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hq

theorem solveRowsB_wk {Δ : Ctx2} {flex : Nat → Bool} :
    ∀ (f : Nat) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2))
      (φ' : RBind) (E' : List (Sig2 × Sig2)) (c' : Nat),
      (∀ e ∈ Q, (∀ p ∈ e.1.fields, p.2.WK Δ) ∧ ∀ p ∈ e.2.fields, p.2.WK Δ) →
      (∀ x ∈ A, ∀ p ∈ x.2.1, p.2.WK Δ) → (∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ) →
      (∀ q ∈ E, q.1.WK Δ ∧ q.2.WK Δ) →
      solveRowsB flex f φ c Q D A E = some (φ', E', c') → ∀ q ∈ E', q.1.WK Δ ∧ q.2.WK Δ
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [solveRowsB] at h
  | f + 1, φ, c, (r₁, r₂) :: Q, D, A, E, φ', E', c', hQ, hA, hφ, hE, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        obtain ⟨q₁, q₂⟩ := hQ _ List.mem_cons_self
        obtain ⟨hφ₁, hps⟩ := unifyRowsB_wk hφ q₁ q₂ hu
        obtain ⟨pq, pe⟩ := pairWork_wk hps
        exact solveRowsB_wk f _ c₁ _ _ A _ φ' E' c'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact pq e he
            · exact hQ e (List.mem_cons_of_mem _ he))
          hA hφ₁ (fun q hq => (List.mem_append.mp hq).elim (hE q) (pe q)) h
  | f + 1, φ, c, [], D, (v, k, t) :: A, E, φ', E', c', hQ, hA, hφ, hE, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        obtain ⟨hφ₁, hps⟩ := unifyRowsB_wk hφ (fun _ h => by simp at h)
          (hA _ List.mem_cons_self) hu
        obtain ⟨pq, pe⟩ := pairWork_wk hps
        exact solveRowsB_wk f _ c₁ _ _ A _ φ' E' c'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact pq e he
            · simp at he)
          (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hφ₁
          (fun q hq => (List.mem_append.mp hq).elim (hE q) (pe q)) h
  | f + 1, φ, c, [], D, [], E, φ', E', c', _, _, _, hE, h => by
      simp only [solveRowsB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hE

theorem pairEqs_deqnB {Δ : Ctx2} {P : List (Sig2 × Sig2)} (h : ∀ q ∈ P, q.1.WK Δ ∧ q.2.WK Δ) :
    DEqnB Δ.length (pairEqs P) := by
  intro e he
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  exact getD_deqnB (fun i hi => tyFv_lt_of_wk (h q hq).1 i (Sig2.tyFv_flatSort _ i hi))
    (fun i hi => tyFv_lt_of_wk (h q hq).2 i (Sig2.tyFv_flatSort _ i hi)) e he

/-- The solver's bindings stay well-kinded. -/
theorem solveRowsB_wk_bind {Δ : Ctx2} {flex : Nat → Bool} :
    ∀ (f : Nat) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2))
      (φ' : RBind) (E' : List (Sig2 × Sig2)) (c' : Nat),
      (∀ e ∈ Q, (∀ p ∈ e.1.fields, p.2.WK Δ) ∧ ∀ p ∈ e.2.fields, p.2.WK Δ) →
      (∀ x ∈ A, ∀ p ∈ x.2.1, p.2.WK Δ) → (∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ) →
      solveRowsB flex f φ c Q D A E = some (φ', E', c') → ∀ x ∈ φ', ∀ p ∈ x.2.1, p.2.WK Δ
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [solveRowsB] at h
  | f + 1, φ, c, (r₁, r₂) :: Q, D, A, E, φ', E', c', hQ, hA, hφ, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        obtain ⟨q₁, q₂⟩ := hQ _ List.mem_cons_self
        obtain ⟨hφ₁, hps⟩ := unifyRowsB_wk hφ q₁ q₂ hu
        obtain ⟨pq, -⟩ := pairWork_wk hps
        exact solveRowsB_wk_bind f _ c₁ _ _ A _ φ' E' c'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact pq e he
            · exact hQ e (List.mem_cons_of_mem _ he))
          hA hφ₁ h
  | f + 1, φ, c, [], D, (v, k, t) :: A, E, φ', E', c', hQ, hA, hφ, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        obtain ⟨hφ₁, hps⟩ := unifyRowsB_wk hφ (fun _ h => by simp at h)
          (hA _ List.mem_cons_self) hu
        obtain ⟨pq, -⟩ := pairWork_wk hps
        exact solveRowsB_wk_bind f _ c₁ _ _ A _ φ' E' c'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact pq e he
            · simp at he)
          (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hφ₁ h
  | f + 1, φ, c, [], D, [], E, φ', E', c', _, _, hφ, h => by
      simp only [solveRowsB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact hφ

/-- The join's solver: its pairs and bindings are well-kinded when its input is. -/
theorem solveRows_wk {Δ : Ctx2} {flex : Nat → Bool} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} {φ : RBind} {P : List (Sig2 × Sig2)}
    {c' : Nat} (hQ : ∀ e ∈ Q, (∀ p ∈ e.1.fields, p.2.WK Δ) ∧ ∀ p ∈ e.2.fields, p.2.WK Δ)
    (hA : ∀ x ∈ A, ∀ p ∈ x.2.1, p.2.WK Δ) (h : solveRows flex c Q A = some (φ, P, c')) :
    (∀ q ∈ P, q.1.WK Δ ∧ q.2.WK Δ) ∧ ∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ := by
  have hQ' : ∀ e ∈ pushNew [] Q [], (∀ p ∈ e.1.fields, p.2.WK Δ) ∧ ∀ p ∈ e.2.fields, p.2.WK Δ :=
    fun e he => by
      rcases pushNew_mem he with he | he
      · exact hQ e he
      · simp at he
  exact ⟨solveRowsB_wk _ [] c _ [] A [] φ P c' hQ' hA (fun _ h => by simp at h)
      (fun _ h => by simp at h) h,
    solveRowsB_wk_bind _ [] c _ [] A [] φ P c' hQ' hA (fun _ h => by simp at h) h⟩

end RowModules
