import RowModules.Join2b

/-!
# The row solver's fuel (J4 2b, step 1a)

`solveRowsB` takes fuel; `solveRows` gives it `R² + |A| + 1`, where `R` is the number of rows in
the input (`solverRows`). This file proves that this is enough: with more fuel the result is the
same (`solveRows_fuel`), so the completeness proof can ignore fuel.

The argument: every row equation the solver meets is a pair of input rows (`RowOk`), because
the rows' fields come from the input or from bindings, whose fields came from the input
(`FieldOk`). Each step either solves a row equation that is not yet solved (`pushNew` keeps the
queue and the solved list `D` free of duplicates), or consumes a request. So the measure
`(R² - |D|) + |A|` drops at each step.
-/

namespace RowModules

section
variable (Rows : List Row2)

/-- All rows reachable from `r` are input rows. -/
def RowOk (r : Row2) : Prop := ∀ x ∈ (Sig2.str r).rowsIn, x ∈ Rows

/-- All rows reachable from the field's component are input rows. -/
def FieldOk (p : Label × Sig2) : Prop := ∀ x ∈ p.2.rowsIn, x ∈ Rows

/-- The solver's invariant. -/
structure SolveInv (φ : RBind) (Q D : List (Row2 × Row2))
    (A : List (Nat × List (Label × Sig2) × Option Nat)) : Prop where
  rows : ∀ e ∈ Q ++ D, RowOk Rows e.1 ∧ RowOk Rows e.2
  nodup : (Q ++ D).Nodup
  bind : ∀ b ∈ φ, ∀ p ∈ b.2.1, FieldOk Rows p
  req : ∀ a ∈ A, ∀ p ∈ a.2.1, FieldOk Rows p

end

/-! ## Rows of fields -/

theorem Row2.rowsIn_fields : ∀ (r : Row2) (p : Label × Sig2), p ∈ r.fields →
    ∀ x ∈ p.2.rowsIn, x ∈ r.rowsInF
  | .nil, _, h, _, _ => by simp [Row2.fields] at h
  | .cons l s r, p, h, x, hx => by
      simp only [Row2.fields, List.mem_cons] at h
      simp only [Row2.rowsInF, List.mem_append]
      rcases h with rfl | h
      · exact .inl hx
      · exact .inr (Row2.rowsIn_fields r p h x hx)
  | .tail (.var _), _, h, _, _ => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), p, h, x, hx => by
      simp only [Row2.fields, Tail2.fields] at h
      simp only [Row2.rowsInF]
      exact Row2.rowsIn_fields r p h x hx

theorem RowOk.field {Rows : List Row2} {r : Row2} (h : RowOk Rows r) {p : Label × Sig2}
    (hp : p ∈ r.fields) : FieldOk Rows p := fun x hx =>
  h x (by simp only [Sig2.rowsIn, List.mem_cons]; exact .inr (Row2.rowsIn_fields r p hp x hx))

/-! ## The solver's steps keep the invariant -/

theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
      simp only [List.lookup] at h
      split at h
      · rename_i he
        simp only [Option.some.injEq] at h
        subst h
        rw [beq_iff_eq.mp he]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

theorem resolveR_fields {φ : RBind} :
    ∀ (k : Nat) (fs : List (Label × Sig2)) (t : Option Nat) (p : Label × Sig2),
      p ∈ (resolveR φ k fs t).1 → p ∈ fs ∨ ∃ b ∈ φ, p ∈ b.2.1
  | 0, _, _, _, h => .inl h
  | _ + 1, _, none, _, h => .inl h
  | k + 1, fs, some v, p, h => by
      simp only [resolveR] at h
      split at h
      · rename_i fs' t' hl
        rcases resolveR_fields k _ _ p h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr ⟨(v, fs', t'), mem_of_lookup_eq_some hl, h⟩
        · exact .inr h
      · exact .inl h

theorem resolve_fieldOk {Rows : List Row2} {φ : RBind} {fs : List (Label × Sig2)} {t : Option Nat}
    (hφ : ∀ b ∈ φ, ∀ p ∈ b.2.1, FieldOk Rows p) (hfs : ∀ p ∈ fs, FieldOk Rows p) :
    ∀ p ∈ (φ.resolve fs t).1, FieldOk Rows p := fun p hp =>
  (resolveR_fields _ _ _ p hp).elim (hfs p) fun ⟨b, hb, h⟩ => hφ b hb p h

theorem unifyRowsB_ok {Rows : List Row2} {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat}
    {a b : List (Label × Sig2) × Option Nat} {ps : List (Sig2 × Sig2)}
    (hφ : ∀ x ∈ φ, ∀ p ∈ x.2.1, FieldOk Rows p) (ha : ∀ p ∈ a.1, FieldOk Rows p)
    (hb : ∀ p ∈ b.1, FieldOk Rows p) (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    (∀ x ∈ φ', ∀ p ∈ x.2.1, FieldOk Rows p) ∧
      ∀ q ∈ ps, (∀ x ∈ q.1.rowsIn, x ∈ Rows) ∧ (∀ x ∈ q.2.rowsIn, x ∈ Rows) := by
  have h₁ := resolve_fieldOk (t := a.2) hφ ha
  have h₂ := resolve_fieldOk (t := b.2) hφ hb
  simp only [unifyRowsB] at h
  generalize φ.resolve a.1 a.2 = R₁ at h h₁
  generalize φ.resolve b.1 b.2 = R₂ at h h₂
  obtain ⟨f₁, t₁⟩ := R₁
  obtain ⟨f₂, t₂⟩ := R₂
  have hps : ∀ q ∈ f₁.filterMap (fun (x : Label × Sig2) => (f₂.lookup x.1).map (x.2, ·)),
      (∀ x ∈ q.1.rowsIn, x ∈ Rows) ∧ (∀ x ∈ q.2.rowsIn, x ∈ Rows) := by
    intro q hq
    obtain ⟨⟨l, s₁⟩, hm, he⟩ := List.mem_filterMap.mp hq
    cases hl : f₂.lookup l with
    | none => simp [hl] at he
    | some s₂ =>
      simp only [hl, Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨h₁ _ hm, h₂ (l, s₂) (mem_of_lookup_eq_some hl)⟩
  have hd₁ : ∀ p ∈ f₁.filter (fun p => p.1 ∉ f₂.map Prod.fst), FieldOk Rows p :=
    fun p hp => h₁ p (List.mem_filter.mp hp).1
  have hd₂ : ∀ p ∈ f₂.filter (fun p => p.1 ∉ f₁.map Prod.fst), FieldOk Rows p :=
    fun p hp => h₂ p (List.mem_filter.mp hp).1
  have leaf : ∀ x ∈ φ', ∀ p ∈ x.2.1, FieldOk Rows p := by
    simp only at h
    revert h
    repeat' split
    all_goals intro h
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨rfl, -, -⟩ := h
         intro x hx
         try simp only [List.mem_cons] at hx
         repeat' (rcases (hx : _ ∨ _) with rfl | hx; first | exact hd₁ | exact hd₂)
         exact hφ x hx)
      | cases h
  refine ⟨leaf, ?_⟩
  simp only at h
  revert h
  repeat' split
  all_goals intro h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl, -⟩ := h
       exact hps)
    | cases h

theorem pairWork_rows {Rows : List Row2} : ∀ {ps : List (Sig2 × Sig2)},
    (∀ q ∈ ps, (∀ x ∈ q.1.rowsIn, x ∈ Rows) ∧ (∀ x ∈ q.2.rowsIn, x ∈ Rows)) →
      ∀ e ∈ (pairWork ps).1, RowOk Rows e.1 ∧ RowOk Rows e.2
  | [], _, e, he => by simp [pairWork] at he
  | (a, b) :: ps, h, e, he => by
      have ih := pairWork_rows (ps := ps) (fun q hq => h q (List.mem_cons_of_mem _ hq))
      have hab := h (a, b) List.mem_cons_self
      simp only [pairWork] at he
      split at he
      · rename_i r₁ r₂
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hab.1, hab.2⟩
        · exact ih e he
      · rename_i r₁ r₂
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨fun x hx => hab.1 x (by simpa [Sig2.rowsIn] using hx),
            fun x hx => hab.2 x (by simpa [Sig2.rowsIn] using hx)⟩
        · exact ih e he
      · exact ih e he

theorem pushNew_mem {D Q : List (Row2 × Row2)} :
    ∀ {es : List (Row2 × Row2)} {x}, x ∈ pushNew D es Q → x ∈ es ∨ x ∈ Q
  | [], _, h => .inr h
  | e :: es, x, h => by
      simp only [pushNew] at h
      split at h
      · rcases pushNew_mem h with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl List.mem_cons_self
        · rcases pushNew_mem h with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr h

theorem pushNew_nodup {D Q : List (Row2 × Row2)} (h : (Q ++ D).Nodup) :
    ∀ es : List (Row2 × Row2), (pushNew D es Q ++ D).Nodup
  | [] => h
  | e :: es => by
      have ih := pushNew_nodup h es
      simp only [pushNew]
      split
      · exact ih
      · rename_i hn
        simp only [not_or] at hn
        simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
        exact ⟨hn, ih⟩

/-! ## The measure -/

theorem sum_map_const {α : Type} (k : Nat) : ∀ R : List α, (R.map fun _ => k).sum = R.length * k
  | [] => by simp
  | _ :: R => by simp only [List.map_cons, List.sum_cons, sum_map_const k R, List.length_cons, Nat.succ_mul]; omega

theorem solved_length_le {Rows : List Row2} {D : List (Row2 × Row2)} (hn : D.Nodup)
    (h : ∀ e ∈ D, e.1 ∈ Rows ∧ e.2 ∈ Rows) : D.length ≤ Rows.length * Rows.length := by
  have hs : D ⊆ Rows.flatMap (fun a => Rows.map (a, ·)) := fun e he => by
    obtain ⟨h₁, h₂⟩ := h e he
    exact List.mem_flatMap.mpr ⟨e.1, h₁, List.mem_map.mpr ⟨e.2, h₂, rfl⟩⟩
  have := List.Nodup.length_le_of_subset hn hs
  simp only [List.length_flatMap, List.length_map] at this
  rwa [sum_map_const] at this

theorem RowOk.mem {Rows : List Row2} {r : Row2} (h : RowOk Rows r) : r ∈ Rows :=
  h r (by simp [Sig2.rowsIn])

/-- The measure: unsolved row pairs, plus requests. -/
def solveMeasure (Rows : List Row2) (D : List (Row2 × Row2)) (A : List α) : Nat :=
  (Rows.length * Rows.length - D.length) + A.length

/-- A row-equation step keeps the invariant and lowers the measure. -/
theorem SolveInv.stepQ {Rows : List Row2} {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat}
    {r₁ r₂ : Row2} {Q D : List (Row2 × Row2)} {A : List (Nat × List (Label × Sig2) × Option Nat)}
    {ps : List (Sig2 × Sig2)} (hi : SolveInv Rows φ ((r₁, r₂) :: Q) D A)
    (hu : unifyRowsB flex φ c (r₁.fields, r₁.tailVar) (r₂.fields, r₂.tailVar) = some (φ', ps, c')) :
    SolveInv Rows φ' (pushNew ((r₁, r₂) :: D) (pairWork ps).1 Q) ((r₁, r₂) :: D) A ∧
      solveMeasure Rows ((r₁, r₂) :: D) A < solveMeasure Rows D A := by
  have hr := hi.rows (r₁, r₂) List.mem_cons_self
  obtain ⟨hφ', hps⟩ := unifyRowsB_ok hi.bind (fun p hp => hr.1.field hp)
    (fun p hp => hr.2.field hp) hu
  have hQ := pairWork_rows hps
  have hnd : (Q ++ (r₁, r₂) :: D).Nodup := by
    have := hi.nodup
    rw [List.cons_append] at this
    exact (List.perm_middle.nodup_iff).mpr this
  have hD : ((r₁, r₂) :: D).length ≤ Rows.length * Rows.length := by
    refine solved_length_le (List.Nodup.sublist (List.sublist_append_right Q _) hnd)
      (fun e he => ?_)
    have := hi.rows e (by
      rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_append_right _ he)
    exact ⟨this.1.mem, this.2.mem⟩
  refine ⟨⟨fun e he => ?_, pushNew_nodup hnd _, hφ', hi.req⟩, ?_⟩
  · rcases List.mem_append.mp he with he | he
    · rcases pushNew_mem he with he | he
      · exact hQ e he
      · exact hi.rows e (List.mem_append_left _ (List.mem_cons_of_mem _ he))
    · rcases List.mem_cons.mp he with rfl | he
      · exact hr
      · exact hi.rows e (List.mem_append_right _ he)
  · simp only [solveMeasure, List.length_cons] at hD ⊢; omega

/-- A request step keeps the invariant and lowers the measure. -/
theorem SolveInv.stepA {Rows : List Row2} {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat}
    {v : Nat} {k : List (Label × Sig2)} {t : Option Nat} {D : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} {ps : List (Sig2 × Sig2)}
    (hi : SolveInv Rows φ [] D ((v, k, t) :: A))
    (hu : unifyRowsB flex φ c ([], some v) (k, t) = some (φ', ps, c')) :
    SolveInv Rows φ' (pushNew D (pairWork ps).1 []) D A ∧
      solveMeasure Rows D A < solveMeasure Rows D ((v, k, t) :: A) := by
  obtain ⟨hφ', hps⟩ := unifyRowsB_ok hi.bind (fun p hp => by simp at hp)
    (hi.req (v, k, t) List.mem_cons_self) hu
  have hQ := pairWork_rows hps
  refine ⟨⟨fun e he => ?_, pushNew_nodup hi.nodup _, hφ',
    fun a ha => hi.req a (List.mem_cons_of_mem _ ha)⟩, ?_⟩
  · rcases List.mem_append.mp he with he | he
    · rcases pushNew_mem he with he | he
      · exact hQ e he
      · simp at he
    · exact hi.rows e he
  · simp only [solveMeasure, List.length_cons]; omega

/-- **Fuel.** With the invariant, any fuel above the measure gives the same result. -/
theorem solveRowsB_fuel {Rows : List Row2} {flex : Nat → Bool} :
    ∀ (f f' : Nat) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2)),
      SolveInv Rows φ Q D A → solveMeasure Rows D A < f → solveMeasure Rows D A < f' →
      solveRowsB flex f φ c Q D A E = solveRowsB flex f' φ c Q D A E
  | 0, _, _, _, _, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, f' + 1, φ, c, (r₁, r₂) :: Q, D, A, E, hi, hf, hf' => by
      simp only [solveRowsB]
      cases hu : unifyRowsB flex φ c (r₁.fields, r₁.tailVar) (r₂.fields, r₂.tailVar) with
      | none => rfl
      | some res =>
        obtain ⟨φ', ps, c'⟩ := res
        obtain ⟨hi', hm⟩ := hi.stepQ hu
        exact solveRowsB_fuel f f' _ _ _ _ _ _ hi' (by omega) (by omega)
  | f + 1, f' + 1, φ, c, [], D, (v, k, t) :: A, E, hi, hf, hf' => by
      simp only [solveRowsB]
      cases hu : unifyRowsB flex φ c ([], some v) (k, t) with
      | none => rfl
      | some res =>
        obtain ⟨φ', ps, c'⟩ := res
        obtain ⟨hi', hm⟩ := hi.stepA hu
        exact solveRowsB_fuel f f' _ _ _ _ _ _ hi' (by omega) (by omega)
  | _ + 1, _ + 1, _, _, [], _, [], _, _, _, _ => by simp only [solveRowsB]

theorem solverRows_inv (Q : List (Row2 × Row2)) (A : List (Nat × List (Label × Sig2) × Option Nat)) :
    SolveInv (solverRows Q A) [] (pushNew [] Q []) [] A := by
  refine ⟨fun e he => ?_, pushNew_nodup (by simp) Q, fun _ h => by simp at h, fun a ha p hp => ?_⟩
  · rw [List.append_nil] at he
    rcases pushNew_mem he with he | he
    · refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
      · simp only [solverRows, List.mem_append, List.mem_flatMap]
        exact .inl ⟨e, he, by simp [hx]⟩
    · simp at he
  · intro x hx
    simp only [solverRows, List.mem_append, List.mem_flatMap]
    exact .inr ⟨a, ha, p, hp, hx⟩

/-- **Fuel for the solver.** Any fuel above `solveRows`'s gives its result. -/
theorem solveRows_fuel {flex : Nat → Bool} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} {f : Nat}
    (hf : (solverRows Q A).length * (solverRows Q A).length + A.length < f) :
    solveRows flex c Q A = solveRowsB flex f [] c (pushNew [] Q []) [] A [] :=
  solveRowsB_fuel _ _ _ _ _ _ _ _ (solverRows_inv Q A) (by simp [solveMeasure]) (by simpa [solveMeasure])

end RowModules
