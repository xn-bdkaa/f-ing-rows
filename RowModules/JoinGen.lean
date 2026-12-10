import RowModules.NormalFormN1

/-!
# The join on all signatures (step 5d; spec §4, J1–J3)

For every well-formed signature of the kind-Ω fragment (nested `[= Ξ]` and functors included):

* **J1** `ASig.join_sub`: the join is well-formed and below both operands.
* **J2** `ASig.join_glb`: anything below both operands is below the join.
* **J3** `ASig.join_defined`: if some `Ξ` is below both operands, the meet and the unification
  never fail, and the join is defined **exactly when** the shared functor components are
  equivalent under the computed solution `θ`. (Functor components are checked, not unified:
  unifying through them would break J2, see `JoinTests`.) Without shared functor components,
  a common lower bound makes the join defined.

Structure: equations under binders (`structEqs`, `unl`, `unifyD`), then the meet lemmas, then
the ∃-prefix bookkeeping of `JoinFacts`.
-/

namespace RowModules

/-! ## Shifts and lifts -/

theorem Ty.shift_zero : ∀ t : Ty, t.shift 0 = t
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      show Ty.arr (a.shift 0) (b.shift 0) = _
      rw [Ty.shift_zero a, Ty.shift_zero b]

theorem Ty.shift_shift (a b : Nat) : ∀ t : Ty, (t.shift a).shift b = t.shift (a + b)
  | .var _ => by simp [Ty.shift, Ty.rename]; omega
  | .int => rfl
  | .base _ => rfl
  | .arr x y => by
      have hx := Ty.shift_shift a b x
      have hy := Ty.shift_shift a b y
      simp only [Ty.shift] at hx hy ⊢
      simp [Ty.rename, hx, hy]

theorem Subst.lift_zero (σ : Subst) (i : Nat) : σ.lift 0 i = σ i := by
  simp [Subst.lift, Ty.shift_zero]

theorem Subst.lift_lift (σ : Subst) (d n : Nat) (i : Nat) :
    (σ.lift d).lift n i = σ.lift (d + n) i := by
  simp only [Subst.lift]
  by_cases h₁ : i < n
  · simp [h₁, show i < d + n by omega]
  · by_cases h₂ : i - n < d
    · simp [h₁, h₂, show i < d + n by omega, Ty.shift, Ty.rename]; omega
    · simp only [h₁, h₂, ite_false, show ¬ (i < d + n) by omega, Ty.shift_shift]
      rw [show i - n - d = i - (d + n) by omega, Nat.add_comm d n]

/-! ## Equations under binders -/

/-- σ solves every equation, each under its own number of binders. -/
def DHolds (σ : Subst) (E : List DEqn) : Prop :=
  ∀ e ∈ E, e.1.subst (σ.lift e.2.2) = e.2.1.subst (σ.lift e.2.2)

theorem DHolds.append {σ : Subst} {E E' : List DEqn} :
    DHolds σ (E ++ E') ↔ DHolds σ E ∧ DHolds σ E' := by
  simp only [DHolds, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem DHolds.nil (σ : Subst) : DHolds σ [] := fun _ h => by simp at h

theorem DHolds.single {σ : Subst} {a b : Ty} {d : Nat} :
    DHolds σ [(a, b, d)] ↔ a.subst (σ.lift d) = b.subst (σ.lift d) := by
  simp [DHolds]

theorem DHolds.single0 {σ : Subst} {a b : Ty} :
    DHolds σ [(a, b, 0)] ↔ a.subst σ = b.subst σ := by
  rw [DHolds.single, Ty.subst_ext (Subst.lift_zero σ), Ty.subst_ext (Subst.lift_zero σ)]

mutual
  theorem Sig.structEqs_sound : ∀ (d : Nat) (s t : Sig) (E : List DEqn) (σ : Subst),
      Sig.structEqs d s t = some E → DHolds σ E → s.subst (σ.lift d) = t.subst (σ.lift d)
    | d, .val a, .val b, E, σ, h, hE => by
        simp [Sig.structEqs] at h; subst h
        simp only [Sig.subst, DHolds.single.mp hE]
    | d, .typ a, .typ b, E, σ, h, hE => by
        simp [Sig.structEqs] at h; subst h
        simp only [Sig.subst, DHolds.single.mp hE]
    | d, .sig x, .sig y, E, σ, h, hE => by
        simp only [Sig.structEqs] at h
        simp only [Sig.subst, ASig.structEqs_sound d x y E σ h hE]
    | d, .str r, .str r', E, σ, h, hE => by
        simp only [Sig.structEqs] at h
        simp only [Sig.subst, Fields.structEqs_sound d r r' E σ h hE]
    | d, .fct n s x, .fct m s' x', E, σ, h, hE => by
        simp only [Sig.structEqs] at h
        split at h
        · rename_i hnm; cases hnm
          cases h₁ : Sig.structEqs (d + n) s s' with
          | none => simp [h₁] at h
          | some E₁ =>
            cases h₂ : ASig.structEqs (d + n) x x' with
            | none => simp [h₁, h₂] at h
            | some E₂ =>
              simp only [h₁, h₂, Option.some.injEq] at h; subst h
              obtain ⟨k₁, k₂⟩ := DHolds.append.mp hE
              simp only [Sig.subst]
              rw [Sig.subst_ext (Subst.lift_lift σ d n), Sig.subst_ext (Subst.lift_lift σ d n),
                ASig.subst_ext (Subst.lift_lift σ d n), ASig.subst_ext (Subst.lift_lift σ d n),
                Sig.structEqs_sound _ s s' E₁ σ h₁ k₁, ASig.structEqs_sound _ x x' E₂ σ h₂ k₂]
        · cases h
    | _, .val _, .typ _, _, _, h, _ | _, .val _, .sig _, _, _, h, _ | _, .val _, .str _, _, _, h, _
    | _, .val _, .fct _ _ _, _, _, h, _ | _, .typ _, .val _, _, _, h, _ | _, .typ _, .sig _, _, _, h, _
    | _, .typ _, .str _, _, _, h, _ | _, .typ _, .fct _ _ _, _, _, h, _ | _, .sig _, .val _, _, _, h, _
    | _, .sig _, .typ _, _, _, h, _ | _, .sig _, .str _, _, _, h, _ | _, .sig _, .fct _ _ _, _, _, h, _
    | _, .str _, .val _, _, _, h, _ | _, .str _, .typ _, _, _, h, _ | _, .str _, .sig _, _, _, h, _
    | _, .str _, .fct _ _ _, _, _, h, _ | _, .fct _ _ _, .val _, _, _, h, _
    | _, .fct _ _ _, .typ _, _, _, h, _ | _, .fct _ _ _, .sig _, _, _, h, _
    | _, .fct _ _ _, .str _, _, _, h, _ => by simp [Sig.structEqs] at h
  theorem ASig.structEqs_sound : ∀ (d : Nat) (x y : ASig) (E : List DEqn) (σ : Subst),
      ASig.structEqs d x y = some E → DHolds σ E → x.subst (σ.lift d) = y.subst (σ.lift d)
    | d, .ex n s, .ex m s', E, σ, h, hE => by
        simp only [ASig.structEqs] at h
        split at h
        · rename_i hnm; cases hnm
          simp only [ASig.subst]
          rw [Sig.subst_ext (Subst.lift_lift σ d n), Sig.subst_ext (Subst.lift_lift σ d n),
            Sig.structEqs_sound _ s s' E σ h hE]
        · cases h
  theorem Fields.structEqs_sound : ∀ (d : Nat) (r r' : Fields) (E : List DEqn) (σ : Subst),
      Fields.structEqs d r r' = some E → DHolds σ E → r.subst (σ.lift d) = r'.subst (σ.lift d)
    | _, .nil, .nil, _, _, _, _ => rfl
    | d, .cons l s r, .cons l' s' r', E, σ, h, hE => by
        simp only [Fields.structEqs] at h
        split at h
        · rename_i hll; cases hll
          cases h₁ : Sig.structEqs d s s' with
          | none => simp [h₁] at h
          | some E₁ =>
            cases h₂ : Fields.structEqs d r r' with
            | none => simp [h₁, h₂] at h
            | some E₂ =>
              simp only [h₁, h₂, Option.some.injEq] at h; subst h
              obtain ⟨k₁, k₂⟩ := DHolds.append.mp hE
              simp only [Fields.subst, Sig.structEqs_sound d s s' E₁ σ h₁ k₁,
                Fields.structEqs_sound d r r' E₂ σ h₂ k₂]
        · cases h
    | _, .nil, .cons _ _ _, _, _, h, _ | _, .cons _ _ _, .nil, _, _, h, _ => by
        simp [Fields.structEqs] at h
end

mutual
  theorem Sig.structEqs_complete : ∀ (d : Nat) (s t : Sig) (σ : Subst),
      s.subst (σ.lift d) = t.subst (σ.lift d) → ∃ E, Sig.structEqs d s t = some E ∧ DHolds σ E
    | d, .val a, t, σ, h => by
        cases t with
        | val b => simp only [Sig.subst, Sig.val.injEq] at h; exact ⟨_, rfl, DHolds.single.mpr h⟩
        | _ => simp [Sig.subst] at h
    | d, .typ a, t, σ, h => by
        cases t with
        | typ b => simp only [Sig.subst, Sig.typ.injEq] at h; exact ⟨_, rfl, DHolds.single.mpr h⟩
        | _ => simp [Sig.subst] at h
    | d, .sig x, t, σ, h => by
        cases t with
        | sig y =>
            simp only [Sig.subst, Sig.sig.injEq] at h
            obtain ⟨E, hE, k⟩ := ASig.structEqs_complete d x y σ h
            exact ⟨E, by simp [Sig.structEqs, hE], k⟩
        | _ => simp [Sig.subst] at h
    | d, .str r, t, σ, h => by
        cases t with
        | str r' =>
            simp only [Sig.subst, Sig.str.injEq] at h
            obtain ⟨E, hE, k⟩ := Fields.structEqs_complete d r r' σ h
            exact ⟨E, by simp [Sig.structEqs, hE], k⟩
        | _ => simp [Sig.subst] at h
    | d, .fct n s x, t, σ, h => by
        cases t with
        | fct m s' x' =>
            simp only [Sig.subst, Sig.fct.injEq] at h
            obtain ⟨rfl, h₁, h₂⟩ := h
            rw [Sig.subst_ext (Subst.lift_lift σ d n), Sig.subst_ext (Subst.lift_lift σ d n)] at h₁
            rw [ASig.subst_ext (Subst.lift_lift σ d n), ASig.subst_ext (Subst.lift_lift σ d n)] at h₂
            obtain ⟨E₁, e₁, k₁⟩ := Sig.structEqs_complete _ s s' σ h₁
            obtain ⟨E₂, e₂, k₂⟩ := ASig.structEqs_complete _ x x' σ h₂
            exact ⟨E₁ ++ E₂, by simp [Sig.structEqs, e₁, e₂], DHolds.append.mpr ⟨k₁, k₂⟩⟩
        | _ => simp [Sig.subst] at h
  theorem ASig.structEqs_complete : ∀ (d : Nat) (x y : ASig) (σ : Subst),
      x.subst (σ.lift d) = y.subst (σ.lift d) → ∃ E, ASig.structEqs d x y = some E ∧ DHolds σ E
    | d, .ex n s, .ex m s', σ, h => by
        simp only [ASig.subst, ASig.ex.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [Sig.subst_ext (Subst.lift_lift σ d n), Sig.subst_ext (Subst.lift_lift σ d n)] at h
        obtain ⟨E, e, k⟩ := Sig.structEqs_complete _ s s' σ h
        exact ⟨E, by simp [ASig.structEqs, e], k⟩
  theorem Fields.structEqs_complete : ∀ (d : Nat) (r r' : Fields) (σ : Subst),
      r.subst (σ.lift d) = r'.subst (σ.lift d) → ∃ E, Fields.structEqs d r r' = some E ∧ DHolds σ E
    | _, .nil, .nil, _, _ => ⟨[], rfl, DHolds.nil _⟩
    | d, .cons l s r, .cons l' s' r', σ, h => by
        simp only [Fields.subst, Fields.cons.injEq] at h
        obtain ⟨rfl, h₁, h₂⟩ := h
        obtain ⟨E₁, e₁, k₁⟩ := Sig.structEqs_complete d s s' σ h₁
        obtain ⟨E₂, e₂, k₂⟩ := Fields.structEqs_complete d r r' σ h₂
        exact ⟨E₁ ++ E₂, by simp [Fields.structEqs, e₁, e₂], DHolds.append.mpr ⟨k₁, k₂⟩⟩
    | _, .nil, .cons _ _ _, _, h | _, .cons _ _ _, .nil, _, h => by simp [Fields.subst] at h
end

/-! ## Solving equations under binders: `unifyD` -/

theorem Ty.le_maxVar {j : Nat} : ∀ {t : Ty}, j ∈ t.fv → j ≤ t.maxVar
  | .var i, h => by simp [Ty.fv] at h; simp [Ty.maxVar, h]
  | .int, h => by simp [Ty.fv] at h
  | .base _, h => by simp [Ty.fv] at h
  | .arr a b, h => by
      simp only [Ty.fv, List.mem_append] at h
      simp only [Ty.maxVar]
      rcases h with h | h
      · have := Ty.le_maxVar h; omega
      · have := Ty.le_maxVar h; omega

theorem le_sum_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | [], h => by simp at h
  | y :: l, h => by
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := le_sum_of_mem h; omega

theorem DEqn.le_bound {E : List DEqn} {a b : Ty} {d : Nat} (he : (a, b, d) ∈ E) :
    a.maxVar ≤ DEqn.bound E ∧ b.maxVar ≤ DEqn.bound E := by
  have := le_sum_of_mem (List.mem_map.mpr ⟨(a, b, d), he, rfl⟩ :
    max a.maxVar b.maxVar ∈ E.map fun e => max e.1.maxVar e.2.1.maxVar)
  simp only [DEqn.bound]; omega

/-- Back from the top level to under `d` binders: constants `≥ R` return to bound variables. -/
def relift (R d : Nat) : Subst := fun j => if R ≤ j then .var (j - R) else .var (j + d)

theorem Ty.subst_relift {R d : Nat} : ∀ {t : Ty}, (∀ j ∈ t.fv, j < R) → t.subst (relift R d) = t.shift d
  | .var j, h => by
      have := h j (by simp [Ty.fv])
      simp [Ty.subst, relift, show ¬ R ≤ j by omega, Ty.shift, Ty.rename]
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.subst, Ty.shift, Ty.rename]
      rw [Ty.subst_relift fun j hj => h j (by simp [Ty.fv, hj]),
        Ty.subst_relift fun j hj => h j (by simp [Ty.fv, hj])]; rfl

/-- `unl` is sound: a solution of the moved equation, avoiding the constants, solves the
original one under its binders. -/
theorem unl_sound {N R d : Nat} {θ : Subst} {a : Ty} (hNR : N ≤ R)
    (esc : ∀ x, x < N → ∀ j ∈ (θ x).fv, j < R) (rig : ∀ i, N ≤ i → θ i = .var i)
    (ha : ∀ i ∈ a.fv, i < R) :
    a.subst (θ.lift d) = ((unl R d a).subst θ).subst (relift R d) := by
  unfold unl
  rw [Ty.subst_comp, Ty.subst_comp]
  apply Ty.subst_ext_fv; intro i hi
  have hiR := ha i hi
  show Subst.lift θ d i =
    (if i < d then Ty.var (R + i) else Ty.var (i - d)).subst (θ.comp (relift R d))
  by_cases hd : i < d
  · simp only [hd, ite_true, Ty.subst, Subst.lift, Subst.comp]
    rw [rig _ (by omega)]
    simp [Ty.subst, relift]
  · simp only [hd, ite_false, Ty.subst, Subst.lift, Subst.comp]
    by_cases hN : i - d < N
    · rw [Ty.subst_relift (esc _ hN)]
    · rw [rig _ (by omega)]
      simp only [Ty.subst, relift, show ¬ R ≤ i - d by omega, ite_false, Ty.shift, Ty.rename]

/-- The solution extended to the constants: below `R` as `ρ`, the constants to fresh
variables from `B` on. -/
def extendConst (R B : Nat) (ρ : Subst) : Subst := fun j => if j < R then ρ j else .var (B + (j - R))

/-- Undo `unl`'s constants on the `ρ`-side. -/
def unconst (B d : Nat) : Subst := fun j => if j < d then .var (B + j) else .var (j - d)

theorem Ty.shift_subst_unconst (B d : Nat) : ∀ t : Ty, (t.shift d).subst (unconst B d) = t
  | .var j => by simp [Ty.shift, Ty.rename, Ty.subst, unconst, show ¬ (j + d < d) by omega]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.shift_subst_unconst B d a
      have hb := Ty.shift_subst_unconst B d b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.subst, ha, hb]

/-- `unl` is complete: a solution of the original equation solves the moved one. -/
theorem unl_complete {R B d : Nat} {ρ : Subst} {a : Ty} (ha : ∀ i ∈ a.fv, i < R) :
    (unl R d a).subst (extendConst R B ρ) = (a.subst (ρ.lift d)).subst (unconst B d) := by
  unfold unl
  rw [Ty.subst_comp, Ty.subst_comp]
  apply Ty.subst_ext_fv; intro i hi
  have hiR := ha i hi
  simp only [Subst.comp, Subst.lift]
  by_cases hd : i < d
  · simp [hd, Ty.subst, extendConst, unconst, show ¬ (R + i < R) by omega]
  · simp only [hd, ite_false, Ty.subst, Ty.shift_subst_unconst]
    simp [extendConst, show i - d < R by omega]

/-- What a successful `unifyD` guarantees. -/
structure UnifyDSpec (N : Nat) (E : List DEqn) (θ : Subst) : Prop where
  sound : DHolds θ E
  rigid : ∀ i, N ≤ i → θ i = .var i
  mgu : ∀ ρ, DHolds ρ E → ∀ i, (θ i).subst ρ = ρ i

theorem unl_fv {E : List DEqn} {a b : Ty} {d : Nat} (he : (a, b, d) ∈ E) (N : Nat) :
    (∀ i ∈ a.fv, i < N + 1 + DEqn.bound E) ∧ (∀ i ∈ b.fv, i < N + 1 + DEqn.bound E) := by
  have := DEqn.le_bound he
  exact ⟨fun i hi => by have := Ty.le_maxVar hi; omega, fun i hi => by have := Ty.le_maxVar hi; omega⟩

/-- A solution of the equations under binders solves the moved equations. -/
theorem moved_unifies {N B : Nat} {E : List DEqn} {ρ : Subst} (hρ : DHolds ρ E) :
    Unifies (extendConst (N + 1 + DEqn.bound E) B ρ)
      (E.map fun (a, b, d) => (unl (N + 1 + DEqn.bound E) d a, unl (N + 1 + DEqn.bound E) d b)) := by
  intro e he
  obtain ⟨⟨a, b, d⟩, hmem, rfl⟩ := List.mem_map.mp he
  obtain ⟨fa, fb⟩ := unl_fv hmem N
  show (unl _ d a).subst _ = (unl _ d b).subst _
  rw [unl_complete fa, unl_complete fb, hρ _ hmem]

theorem unifyD_spec {N : Nat} {E : List DEqn} {θ : Subst} (h : unifyD N E = some θ) :
    UnifyDSpec N E θ := by
  simp only [unifyD] at h
  generalize hR : N + 1 + DEqn.bound E = R at h
  cases hu : unify N (E.map fun (a, b, d) => (unl R d a, unl R d b)) with
  | none => simp [hu] at h
  | some θ' =>
    simp only [hu] at h
    split at h
    · rename_i hc
      cases h
      have spec := unify_spec _ _ _ hu
      have esc : ∀ x, x < N → ∀ j ∈ (θ x).fv, j < R := by
        intro x hx j hj
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
        exact hc x hx j hj
      have hNR : N ≤ R := by omega
      refine ⟨fun e he => ?_, spec.rigid, fun ρ hρ i => ?_⟩
      · obtain ⟨a, b, d⟩ := e
        obtain ⟨fa, fb⟩ := unl_fv he N
        rw [hR] at fa fb
        show a.subst _ = b.subst _
        rw [unl_sound hNR esc spec.rigid fa, unl_sound hNR esc spec.rigid fb]
        congr 1
        exact spec.sound _ (List.mem_map.mpr ⟨(a, b, d), he, rfl⟩)
      · have hm := spec.mgu (extendConst R 0 ρ) (hR ▸ moved_unifies (B := 0) hρ) i
        by_cases hi : i < N
        · rw [Ty.subst_ext_fv (τ := ρ) fun j hj => by simp [extendConst, esc i hi j hj]] at hm
          rw [hm]; simp [extendConst, show i < R by omega]
        · rw [spec.rigid i (by omega)]; rfl
    · cases h

theorem unifyD_complete {N c : Nat} {E : List DEqn} {ρ : Subst} (hρ : DHolds ρ E)
    (rig : ∀ j, N ≤ j → ρ j = .var (j - N + c)) : ∃ θ, unifyD N E = some θ := by
  generalize hR : N + 1 + DEqn.bound E = R
  let B := R + c + 1 + ((List.range N).map fun x => (ρ x).maxVar).sum
  have hB : ∀ x, x < N → (ρ x).maxVar < B := by
    intro x hx
    have := le_sum_of_mem (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩ :
      (ρ x).maxVar ∈ (List.range N).map fun x => (ρ x).maxVar)
    simp only [B]; omega
  let ρx := extendConst R B ρ
  have hinj : RigidInj N ρx := by
    refine ⟨fun j hj => ?_, fun j j' hj hj' e => ?_⟩
    · by_cases h : j < R
      · exact ⟨j - N + c, by simp [ρx, extendConst, h, rig j hj]⟩
      · exact ⟨B + (j - R), by simp [ρx, extendConst, h]⟩
    · simp only [ρx, extendConst] at e
      by_cases h : j < R <;> by_cases h' : j' < R <;>
        simp only [h, h', ite_true, ite_false, rig j hj, rig j' hj', Ty.var.injEq] at e <;> omega
  have hu := moved_unifies (N := N) (B := B) hρ
  rw [hR] at hu
  obtain ⟨θ, hθ⟩ := unify_complete N ρx hinj _ hu
  have spec := unify_spec _ _ _ hθ
  have esc : (List.range N).all (fun x => (θ x).fv.all (· < R)) = true := by
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro x hx j hj
    refine Classical.byContradiction fun hjR => ?_
    have hm := spec.mgu ρx hu x
    have hx' : ρx x = ρ x := by simp [ρx, extendConst, show x < R by omega]
    rw [hx'] at hm
    have hmem : B + (j - R) ∈ (ρ x).fv := by
      rw [← hm, Ty.fv_subst']
      exact List.mem_flatMap.mpr ⟨j, hj, by simp [ρx, extendConst, hjR, Ty.fv]⟩
    have := Ty.le_maxVar hmem
    have := hB x hx
    omega
  refine ⟨θ, ?_⟩
  simp only [unifyD, hR, hθ, esc, ite_true]

/-! ## Unfolding the meet -/

theorem Sig.meet_str (r₁ r₂ : Fields) :
    Sig.meet (.str r₁) (.str r₂) = (Fields.meet r₁ r₂).map fun (m, E, C) => (.str m, E, C) := by
  simp only [Sig.meet, Fields.meet]
  cases Fields.meetL r₁ r₂ <;> rfl

theorem Fields.meetL_cons_some {k : Label} {s : Sig} {r r₂ m : Fields} {E : List DEqn}
    {C : List (Sig × Sig)} (h : Fields.meetL (.cons k s r) r₂ = some (m, E, C)) :
    ∃ m' E₀ C₀, Fields.meetL r r₂ = some (m', E₀, C₀) ∧
      ((r₂.lookup k = none ∧ m = .cons k s m' ∧ E = E₀ ∧ C = C₀) ∨
       (∃ s' ms E' C', r₂.lookup k = some s' ∧ Sig.meet s s' = some (ms, E', C') ∧
          m = .cons k ms m' ∧ E = E' ++ E₀ ∧ C = C' ++ C₀)) := by
  simp only [Fields.meetL] at h
  cases h₀ : Fields.meetL r r₂ with
  | none => simp [h₀] at h
  | some p =>
    obtain ⟨m', E₀, C₀⟩ := p
    refine ⟨m', E₀, C₀, rfl, ?_⟩
    cases hk : r₂.lookup k with
    | none =>
      simp only [h₀, hk, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩
    | some s' =>
      cases hms : Sig.meet s s' with
      | none => simp [h₀, hk, hms] at h
      | some q =>
        obtain ⟨ms, E', C'⟩ := q
        simp only [h₀, hk, hms, Option.some.injEq, Prod.mk.injEq] at h
        exact .inr ⟨s', ms, E', C', rfl, hms, h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem Fields.meetL_labels : ∀ {r₁ r₂ m : Fields} {E : List DEqn} {C : List (Sig × Sig)},
    Fields.meetL r₁ r₂ = some (m, E, C) → m.labels = r₁.labels
  | .nil, _, _, _, _, h => by simp [Fields.meetL] at h; rw [← h.1]
  | .cons k s r, r₂, m, E, C, h => by
      obtain ⟨m', E₀, C₀, h₀, h⟩ := Fields.meetL_cons_some h
      have ih := Fields.meetL_labels h₀
      rcases h with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, rfl, _⟩ <;> simp [Fields.labels, ih]

/-! ## Well-formedness of the meet; the functor pairs are well-formed -/

/-- Everything `meet` returns is well-formed: the result, and both sides of every functor pair. -/
def MeetWF (m : Sig) (C : List (Sig × Sig)) : Prop := m.WF ∧ ∀ p ∈ C, p.1.WF ∧ p.2.WF

mutual
  theorem Sig.meet_WF : ∀ (s₁ s₂ m : Sig) (E : List DEqn) (C : List (Sig × Sig)),
      Sig.meet s₁ s₂ = some (m, E, C) → s₁.WF → s₂.WF → MeetWF m C
    | .val a, .val b, m, E, C, h, _, _ => by
        simp [Sig.meet] at h; obtain ⟨rfl, _, rfl⟩ := h; exact ⟨trivial, by simp⟩
    | .typ a, .typ b, m, E, C, h, _, _ => by
        simp [Sig.meet] at h; obtain ⟨rfl, _, rfl⟩ := h; exact ⟨trivial, by simp⟩
    | .str r₁, .str r₂, m, E, C, h, w₁, w₂ => by
        rw [Sig.meet_str] at h
        obtain ⟨⟨M, E', C'⟩, hM, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Fields.meet] at hM
        obtain ⟨⟨mL, E₀, C₀⟩, hL, hM⟩ := Option.map_eq_some_iff.mp hM
        simp only [Prod.mk.injEq] at hM; obtain ⟨rfl, rfl, rfl⟩ := hM
        have hlab := Fields.meetL_labels hL
        obtain ⟨wm, wc⟩ := Fields.meetL_WF r₁ r₂ mL E₀ C₀ hL w₁.2 w₂.2
        refine ⟨⟨nodup_append (hlab ▸ w₁.1) ?_ ?_, Fields.WF_append _ _ wm ?_⟩, wc⟩
        · exact (Fields.labels_removeAll_sublist _ r₂).nodup w₂.1
        · intro l hl h'
          exact Fields.not_mem_of_mem_labels_removeAll _ r₂ h' (hlab ▸ hl)
        · exact Fields.WF_removeAll _ r₂ w₂.2
    | .sig x, .sig y, m, E, C, h, w₁, _ => by
        simp only [Sig.meet] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, rfl⟩ := h
          exact ⟨w₁, by simp⟩
        · cases h
    | .fct n s x, .fct n' s' x', m, E, C, h, w₁, w₂ => by
        simp only [Sig.meet, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, _, rfl⟩ := h
        exact ⟨w₁, by simp; exact ⟨w₁, w₂⟩⟩
    | .val _, .typ _, _, _, _, h, _, _ | .val _, .sig _, _, _, _, h, _, _
    | .val _, .str _, _, _, _, h, _, _ | .val _, .fct _ _ _, _, _, _, h, _, _
    | .typ _, .val _, _, _, _, h, _, _ | .typ _, .sig _, _, _, _, h, _, _
    | .typ _, .str _, _, _, _, h, _, _ | .typ _, .fct _ _ _, _, _, _, h, _, _
    | .sig _, .val _, _, _, _, h, _, _ | .sig _, .typ _, _, _, _, h, _, _
    | .sig _, .str _, _, _, _, h, _, _ | .sig _, .fct _ _ _, _, _, _, h, _, _
    | .str _, .val _, _, _, _, h, _, _ | .str _, .typ _, _, _, _, h, _, _
    | .str _, .sig _, _, _, _, h, _, _ | .str _, .fct _ _ _, _, _, _, h, _, _
    | .fct _ _ _, .val _, _, _, _, h, _, _ | .fct _ _ _, .typ _, _, _, _, h, _, _
    | .fct _ _ _, .sig _, _, _, _, h, _, _ | .fct _ _ _, .str _, _, _, _, h, _, _ => by
        simp [Sig.meet] at h
  theorem Fields.meetL_WF : ∀ (r₁ r₂ m : Fields) (E : List DEqn) (C : List (Sig × Sig)),
      Fields.meetL r₁ r₂ = some (m, E, C) → r₁.WF → r₂.WF → m.WF ∧ ∀ p ∈ C, p.1.WF ∧ p.2.WF
    | .nil, _, m, E, C, h, _, _ => by
        simp [Fields.meetL] at h; obtain ⟨rfl, _, rfl⟩ := h; exact ⟨trivial, by simp⟩
    | .cons k s r, r₂, m, E, C, h, w₁, w₂ => by
        obtain ⟨m', E₀, C₀, h₀, h⟩ := Fields.meetL_cons_some h
        obtain ⟨ih, ihc⟩ := Fields.meetL_WF r r₂ m' E₀ C₀ h₀ w₁.2 w₂
        rcases h with ⟨_, rfl, _, rfl⟩ | ⟨s', ms, E', C', hk, hms, rfl, _, rfl⟩
        · exact ⟨⟨w₁.1, ih⟩, ihc⟩
        · obtain ⟨wm, wc⟩ := Sig.meet_WF s s' ms E' C' hms w₁.1
            (Fields.WF_of_mem w₂ (Fields.mem_of_lookup hk))
          refine ⟨⟨wm, ih⟩, fun p hp => ?_⟩
          rcases List.mem_append.mp hp with hp | hp
          · exact wc p hp
          · exact ihc p hp
end

/-! ## J1 core: the meet is below both operands -/

/-- The functor pairs are equivalent under θ (their normal forms agree). -/
def Checks (θ : Subst) (C : List (Sig × Sig)) : Prop :=
  ∀ p ∈ C, (p.1.subst θ).sorted = (p.2.subst θ).sorted

theorem Checks.append {θ : Subst} {C C' : List (Sig × Sig)} :
    Checks θ (C ++ C') ↔ Checks θ C ∧ Checks θ C' := by
  simp only [Checks, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

/-- Equal sorted forms give subtyping. -/
theorem Sub.of_sorted_eq {s t : Sig} (ws : s.WF) (wt : t.WF) (e : s.sorted = t.sorted) : Sub s t := by
  obtain ⟨_, s₁, _⟩ := Sig.sorted_good s ws
  obtain ⟨_, _, t₂⟩ := Sig.sorted_good t wt
  rw [e] at s₁
  exact Sub.trans _ _ _ s₁ t₂

mutual
  theorem Sig.meet_lower : ∀ (s₁ s₂ m : Sig) (E : List DEqn) (C : List (Sig × Sig)) (θ : Subst),
      Sig.meet s₁ s₂ = some (m, E, C) → s₁.WF → s₂.WF → DHolds θ E → Checks θ C →
      Sub (m.subst θ) (s₁.subst θ) ∧ Sub (m.subst θ) (s₂.subst θ)
    | .val a, .val b, m, E, C, θ, h, _, _, hu, _ => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Sig.subst, DHolds.single0.mp hu]; exact ⟨.val, .val⟩
    | .typ a, .typ b, m, E, C, θ, h, _, _, hu, _ => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Sig.subst, DHolds.single0.mp hu]; exact ⟨.typ, .typ⟩
    | .str r₁, .str r₂, m, E, C, θ, h, w₁, w₂, hu, hc => by
        rw [Sig.meet_str] at h
        obtain ⟨⟨M, E', C'⟩, hM, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Fields.meet] at hM
        obtain ⟨⟨mL, E₀, C₀⟩, hL, hM⟩ := Option.map_eq_some_iff.mp hM
        simp only [Prod.mk.injEq] at hM; obtain ⟨rfl, rfl, rfl⟩ := hM
        have hlab := Fields.meetL_labels hL
        have key := Fields.meetL_lower r₁ r₂ mL _ _ θ hL w₁.2 w₂.2 hu hc
        have look₁ : ∀ l s, r₁.lookup l = some s → ∃ ms,
            ((mL.append (r₂.removeAll r₁.labels)).subst θ).lookup l = some (ms.subst θ) ∧
            ((r₂.lookup l = none ∧ ms = s) ∨
              ∃ s', r₂.lookup l = some s' ∧ Sub (ms.subst θ) (s.subst θ) ∧
                Sub (ms.subst θ) (s'.subst θ)) := by
          intro l s hs
          obtain ⟨ms, hms, hrel⟩ := key l s hs
          exact ⟨ms, by rw [Fields.lookup_subst, Fields.lookup_append, hms]; rfl, hrel⟩
        simp only [Sig.subst]
        refine ⟨.str (FSub.of_forall fun l t ht => ?_), .str (FSub.of_forall fun l t ht => ?_)⟩
        · obtain ⟨s, hs, rfl⟩ := Fields.mem_toList_subst ht
          obtain ⟨ms, hlk, hrel⟩ := look₁ l s (Fields.lookup_of_mem w₁.1 hs)
          refine ⟨_, hlk, ?_⟩
          rcases hrel with ⟨_, rfl⟩ | ⟨_, _, h, _⟩
          · exact Sub.refl _ (Sig.WF_subst θ _ (Fields.WF_of_mem w₁.2 hs))
          · exact h
        · obtain ⟨s', hs', rfl⟩ := Fields.mem_toList_subst ht
          have hl₂ := Fields.lookup_of_mem w₂.1 hs'
          by_cases hl : l ∈ r₁.labels
          · obtain ⟨s, hs⟩ := Fields.exists_lookup_of_mem_labels hl
            obtain ⟨ms, hlk, hrel⟩ := look₁ l s hs
            refine ⟨_, hlk, ?_⟩
            rcases hrel with ⟨h, _⟩ | ⟨s'', h, _, h'⟩
            · rw [hl₂] at h; cases h
            · rw [hl₂] at h; cases h; exact h'
          · refine ⟨s'.subst θ, ?_, Sub.refl _ (Sig.WF_subst θ _ (Fields.WF_of_mem w₂.2 hs'))⟩
            rw [Fields.lookup_subst, Fields.lookup_append, Fields.lookup_eq_none (hlab ▸ hl),
              Fields.lookup_removeAll hl, hl₂]; rfl
    | .sig x, .sig y, m, E, C, θ, h, w₁, w₂, hu, _ => by
        simp only [Sig.meet] at h
        split at h
        · rename_i E' hE
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          have e := ASig.structEqs_sound 0 x.nf y.nf _ θ hE hu
          rw [ASig.subst_ext (Subst.lift_zero θ), ASig.subst_ext (Subst.lift_zero θ),
            ← ASig.nf_subst, ← ASig.nf_subst] at e
          obtain ⟨k₁, k₂⟩ := ASig.equiv_of_nf (ASig.WF_subst θ x w₁) (ASig.WF_subst θ y w₂) e
          have r := Sub.refl _ (Sig.WF_subst θ _ w₁)
          exact ⟨r, by simp only [Sig.subst]; exact .sig k₁ k₂⟩
        · cases h
    | .fct n s x, .fct n' s' x', m, E, C, θ, h, w₁, w₂, _, hc => by
        simp only [Sig.meet, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        have e := hc _ (List.mem_singleton_self _)
        exact ⟨Sub.refl _ (Sig.WF_subst θ _ w₁),
          Sub.of_sorted_eq (Sig.WF_subst θ _ w₁) (Sig.WF_subst θ _ w₂) e⟩
    | .val _, .typ _, _, _, _, _, h, _, _, _, _ | .val _, .sig _, _, _, _, _, h, _, _, _, _
    | .val _, .str _, _, _, _, _, h, _, _, _, _ | .val _, .fct _ _ _, _, _, _, _, h, _, _, _, _
    | .typ _, .val _, _, _, _, _, h, _, _, _, _ | .typ _, .sig _, _, _, _, _, h, _, _, _, _
    | .typ _, .str _, _, _, _, _, h, _, _, _, _ | .typ _, .fct _ _ _, _, _, _, _, h, _, _, _, _
    | .sig _, .val _, _, _, _, _, h, _, _, _, _ | .sig _, .typ _, _, _, _, _, h, _, _, _, _
    | .sig _, .str _, _, _, _, _, h, _, _, _, _ | .sig _, .fct _ _ _, _, _, _, _, h, _, _, _, _
    | .str _, .val _, _, _, _, _, h, _, _, _, _ | .str _, .typ _, _, _, _, _, h, _, _, _, _
    | .str _, .sig _, _, _, _, _, h, _, _, _, _ | .str _, .fct _ _ _, _, _, _, _, h, _, _, _, _
    | .fct _ _ _, .val _, _, _, _, _, h, _, _, _, _ | .fct _ _ _, .typ _, _, _, _, _, h, _, _, _, _
    | .fct _ _ _, .sig _, _, _, _, _, h, _, _, _, _ | .fct _ _ _, .str _, _, _, _, _, h, _, _, _, _ => by
        simp [Sig.meet] at h
  theorem Fields.meetL_lower : ∀ (r₁ r₂ m : Fields) (E : List DEqn) (C : List (Sig × Sig))
      (θ : Subst), Fields.meetL r₁ r₂ = some (m, E, C) → r₁.WF → r₂.WF → DHolds θ E → Checks θ C →
      ∀ l s, r₁.lookup l = some s → ∃ ms, m.lookup l = some ms ∧
        ((r₂.lookup l = none ∧ ms = s) ∨
          ∃ s', r₂.lookup l = some s' ∧ Sub (ms.subst θ) (s.subst θ) ∧
            Sub (ms.subst θ) (s'.subst θ))
    | .nil, _, _, _, _, _, _, _, _, _, _, l, s, hs => by simp [Fields.lookup] at hs
    | .cons k s r, r₂, m, E, C, θ, h, w₁, w₂, hu, hc, l, s₀, hs => by
        obtain ⟨m', E₀, C₀, h₀, h⟩ := Fields.meetL_cons_some h
        rcases h with ⟨hk, rfl, rfl, rfl⟩ | ⟨s', ms, E', C', hk, hms, rfl, rfl, rfl⟩
        · simp only [Fields.lookup] at hs ⊢
          by_cases e : l = k
          · subst e; simp at hs; subst hs; exact ⟨_, by simp, .inl ⟨hk, rfl⟩⟩
          · simp only [e, ite_false] at hs ⊢
            exact Fields.meetL_lower r r₂ m' _ _ θ h₀ w₁.2 w₂ hu hc l s₀ hs
        · obtain ⟨hu', hu₀⟩ := DHolds.append.mp hu
          obtain ⟨hc', hc₀⟩ := Checks.append.mp hc
          simp only [Fields.lookup] at hs ⊢
          by_cases e : l = k
          · subst e; simp at hs; subst hs
            exact ⟨_, by simp, .inr ⟨s', hk, Sig.meet_lower _ _ ms E' C' θ hms w₁.1
              (Fields.WF_of_mem w₂ (Fields.mem_of_lookup hk)) hu' hc'⟩⟩
          · simp only [e, ite_false] at hs ⊢
            exact Fields.meetL_lower r r₂ m' E₀ C₀ θ h₀ w₁.2 w₂ hu₀ hc₀ l s₀ hs
end

/-! ## J2 core: anything below both operands is below the meet, and solves its equations -/

/-- Two shared `[= Ξ]` components with a common lower bound are equivalent under ρ, so their
structural equations hold. -/
theorem sig_common {x y : ASig} {ρ : Subst} {Z : Sig} (wx : x.WF) (wy : y.WF)
    (h₁ : Sub Z ((Sig.sig x).subst ρ)) (h₂ : Sub Z ((Sig.sig y).subst ρ)) :
    ∃ E, ASig.structEqs 0 x.nf y.nf = some E ∧ DHolds ρ E := by
  simp only [Sig.subst] at h₁ h₂
  obtain ⟨z, rfl, a₁, a₂⟩ := Sub.inv_sig h₁
  obtain ⟨z', e, b₁, b₂⟩ := Sub.inv_sig h₂
  simp only [Sig.sig.injEq] at e; subst e
  have e := ASig.nf_unique (ASig.WF_subst ρ x wx) (ASig.WF_subst ρ y wy)
    (ASub.trans _ _ _ a₂ b₁) (ASub.trans _ _ _ b₂ a₁)
  rw [ASig.nf_subst, ASig.nf_subst, ← ASig.subst_ext (Subst.lift_zero ρ),
    ← ASig.subst_ext (Subst.lift_zero ρ)] at e
  exact ASig.structEqs_complete 0 _ _ ρ e

mutual
  theorem Sig.meet_glb : ∀ (s₁ s₂ m : Sig) (E : List DEqn) (C : List (Sig × Sig)) (ρ : Subst)
      (Z : Sig), Sig.meet s₁ s₂ = some (m, E, C) → s₁.WF → s₂.WF →
      Sub Z (s₁.subst ρ) → Sub Z (s₂.subst ρ) → DHolds ρ E ∧ Sub Z (m.subst ρ)
    | .val a, .val b, m, E, C, ρ, Z, h, _, _, h₁, h₂ => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Sig.subst] at h₁ h₂ ⊢
        have e₁ := Sub.inv_val h₁; subst e₁
        have e₂ := Sub.inv_val h₂; simp only [Sig.val.injEq] at e₂
        exact ⟨DHolds.single0.mpr e₂, .val⟩
    | .typ a, .typ b, m, E, C, ρ, Z, h, _, _, h₁, h₂ => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Sig.subst] at h₁ h₂ ⊢
        have e₁ := Sub.inv_typ h₁; subst e₁
        have e₂ := Sub.inv_typ h₂; simp only [Sig.typ.injEq] at e₂
        exact ⟨DHolds.single0.mpr e₂, .typ⟩
    | .str r₁, .str r₂, m, E, C, ρ, Z, h, w₁, w₂, h₁, h₂ => by
        rw [Sig.meet_str] at h
        obtain ⟨⟨M, E', C'⟩, hM, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Fields.meet] at hM
        obtain ⟨⟨mL, E₀, C₀⟩, hL, hM⟩ := Option.map_eq_some_iff.mp hM
        simp only [Prod.mk.injEq] at hM; obtain ⟨rfl, rfl, rfl⟩ := hM
        simp only [Sig.subst] at h₁ h₂ ⊢
        obtain ⟨σ, rfl, f₁⟩ := Sub.inv_str h₁
        obtain ⟨σ', e, f₂⟩ := Sub.inv_str h₂
        simp only [Sig.str.injEq] at e; subst e
        obtain ⟨hu, key⟩ := Fields.meetL_glb r₁ r₂ mL _ _ ρ σ hL w₁.2 w₂.2 f₁ f₂
        refine ⟨hu, .str (FSub.of_forall fun l t ht => ?_)⟩
        obtain ⟨m₀, hm₀, rfl⟩ := Fields.mem_toList_subst ht
        rw [Fields.toList_append, List.mem_append] at hm₀
        rcases hm₀ with hm₀ | hm₀
        · exact key l m₀ hm₀
        · exact FSub.inv f₂ (Fields.mem_toList_subst' (Fields.mem_removeAll _ _ _ _ hm₀).1)
    | .sig x, .sig y, m, E, C, ρ, Z, h, w₁, w₂, h₁, h₂ => by
        simp only [Sig.meet] at h
        split at h
        · rename_i E' hE
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨E'', hE', hu⟩ := sig_common w₁ w₂ h₁ h₂
          rw [hE] at hE'; cases hE'
          exact ⟨hu, h₁⟩
        · cases h
    | .fct n s x, .fct n' s' x', m, E, C, ρ, Z, h, _, _, h₁, _ => by
        simp only [Sig.meet, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨DHolds.nil _, h₁⟩
    | .val _, .typ _, _, _, _, _, _, h, _, _, _, _ | .val _, .sig _, _, _, _, _, _, h, _, _, _, _
    | .val _, .str _, _, _, _, _, _, h, _, _, _, _ | .val _, .fct _ _ _, _, _, _, _, _, h, _, _, _, _
    | .typ _, .val _, _, _, _, _, _, h, _, _, _, _ | .typ _, .sig _, _, _, _, _, _, h, _, _, _, _
    | .typ _, .str _, _, _, _, _, _, h, _, _, _, _ | .typ _, .fct _ _ _, _, _, _, _, _, h, _, _, _, _
    | .sig _, .val _, _, _, _, _, _, h, _, _, _, _ | .sig _, .typ _, _, _, _, _, _, h, _, _, _, _
    | .sig _, .str _, _, _, _, _, _, h, _, _, _, _ | .sig _, .fct _ _ _, _, _, _, _, _, h, _, _, _, _
    | .str _, .val _, _, _, _, _, _, h, _, _, _, _ | .str _, .typ _, _, _, _, _, _, h, _, _, _, _
    | .str _, .sig _, _, _, _, _, _, h, _, _, _, _ | .str _, .fct _ _ _, _, _, _, _, _, h, _, _, _, _
    | .fct _ _ _, .val _, _, _, _, _, _, h, _, _, _, _ | .fct _ _ _, .typ _, _, _, _, _, _, h, _, _, _, _
    | .fct _ _ _, .sig _, _, _, _, _, _, h, _, _, _, _ | .fct _ _ _, .str _, _, _, _, _, _, h, _, _, _, _ => by
        simp [Sig.meet] at h
  theorem Fields.meetL_glb : ∀ (r₁ r₂ m : Fields) (E : List DEqn) (C : List (Sig × Sig))
      (ρ : Subst) (σ : Fields), Fields.meetL r₁ r₂ = some (m, E, C) → r₁.WF → r₂.WF →
      FSub σ (r₁.subst ρ) → FSub σ (r₂.subst ρ) →
      DHolds ρ E ∧ ∀ l ms, (l, ms) ∈ m.toList → ∃ s, σ.lookup l = some s ∧ Sub s (ms.subst ρ)
    | .nil, _, m, E, C, _, _, h, _, _, _, _ => by
        simp [Fields.meetL] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨DHolds.nil _, fun _ _ h => by simp [Fields.toList] at h⟩
    | .cons k s r, r₂, m, E, C, ρ, σ, h, w₁, w₂, h₁, h₂ => by
        obtain ⟨m', E₀, C₀, h₀, h⟩ := Fields.meetL_cons_some h
        simp only [Fields.subst] at h₁
        obtain ⟨hu₀, key⟩ := Fields.meetL_glb r r₂ m' E₀ C₀ ρ σ h₀ w₁.2 w₂ h₁.tail h₂
        obtain ⟨σk, hσk, hsub⟩ := FSub.inv h₁ (Fields.head_mem _ _ _)
        rcases h with ⟨_, rfl, rfl, rfl⟩ | ⟨s', ms, E', C', hk, hms, rfl, rfl, rfl⟩
        · refine ⟨hu₀, fun l t ht => ?_⟩
          simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩ | ht
          · exact ⟨σk, hσk, hsub⟩
          · exact key l t ht
        · obtain ⟨σk', hσk', hsub'⟩ := FSub.inv h₂ (Fields.mem_toList_subst' (Fields.mem_of_lookup hk))
          rw [hσk] at hσk'; cases hσk'
          obtain ⟨hu', hms'⟩ := Sig.meet_glb s s' ms E' C' ρ σk hms w₁.1
            (Fields.WF_of_mem w₂ (Fields.mem_of_lookup hk)) hsub hsub'
          refine ⟨DHolds.append.mpr ⟨hu', hu₀⟩, fun l t ht => ?_⟩
          simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩ | ht
          · exact ⟨σk, hσk, hms'⟩
          · exact key l t ht
end

/-! ## J3 core: a common lower bound makes the meet defined -/

theorem Fields.meetL_cons_of {k : Label} {s : Sig} {r r₂ m' : Fields} {E₀ : List DEqn}
    {C₀ : List (Sig × Sig)} (h₀ : Fields.meetL r r₂ = some (m', E₀, C₀))
    (h : r₂.lookup k = none ∨ ∃ s' q, r₂.lookup k = some s' ∧ Sig.meet s s' = some q) :
    ∃ p, Fields.meetL (.cons k s r) r₂ = some p := by
  rcases h with hk | ⟨s', ⟨ms, E', C'⟩, hk, hms⟩
  · exact ⟨(.cons k s m', E₀, C₀), by simp [Fields.meetL, h₀, hk]⟩
  · exact ⟨(.cons k ms m', E' ++ E₀, C' ++ C₀), by simp [Fields.meetL, h₀, hk, hms]⟩

mutual
  theorem Sig.meet_defined : ∀ (s₁ s₂ : Sig) (ρ : Subst) (Z : Sig), s₁.WF → s₂.WF →
      Sub Z (s₁.subst ρ) → Sub Z (s₂.subst ρ) → ∃ p, Sig.meet s₁ s₂ = some p
    | .val a, s₂, ρ, Z, _, _, h₁, h₂ => by
        simp only [Sig.subst] at h₁; rw [Sub.inv_val h₁] at h₂
        cases s₂ with
        | val b => exact ⟨_, rfl⟩
        | _ => simp only [Sig.subst] at h₂; cases h₂
    | .typ a, s₂, ρ, Z, _, _, h₁, h₂ => by
        simp only [Sig.subst] at h₁; rw [Sub.inv_typ h₁] at h₂
        cases s₂ with
        | typ b => exact ⟨_, rfl⟩
        | _ => simp only [Sig.subst] at h₂; cases h₂
    | .str r₁, s₂, ρ, Z, w₁, w₂, h₁, h₂ => by
        simp only [Sig.subst] at h₁
        obtain ⟨σ, rfl, g₁⟩ := Sub.inv_str h₁
        cases s₂ with
        | str r₂ =>
            simp only [Sig.subst] at h₂
            obtain ⟨σ', e, g₂⟩ := Sub.inv_str h₂
            simp only [Sig.str.injEq] at e; subst e
            obtain ⟨⟨mL, E, C⟩, hL⟩ := Fields.meetL_defined r₁ r₂ ρ σ w₁.2 w₂.2 g₁ g₂
            exact ⟨(.str (mL.append (r₂.removeAll r₁.labels)), E, C), by simp [Sig.meet, hL]⟩
        | _ => simp only [Sig.subst] at h₂; cases h₂
    | .sig x, s₂, ρ, Z, w₁, w₂, h₁, h₂ => by
        cases s₂ with
        | sig y =>
            obtain ⟨E, hE, _⟩ := sig_common w₁ w₂ h₁ h₂
            exact ⟨(.sig x, E, []), by simp [Sig.meet, hE]⟩
        | _ =>
            simp only [Sig.subst] at h₁ h₂
            obtain ⟨_, rfl, _, _⟩ := Sub.inv_sig h₁
            cases h₂
    | .fct n s x, s₂, ρ, Z, w₁, w₂, h₁, h₂ => by
        cases s₂ with
        | fct m s' x' => exact ⟨_, rfl⟩
        | _ =>
            simp only [Sig.subst] at h₁ h₂
            obtain ⟨_, _, _, _, rfl, _, _⟩ := Sub.inv_fct h₁
            cases h₂
  theorem Fields.meetL_defined : ∀ (r₁ r₂ : Fields) (ρ : Subst) (σ : Fields), r₁.WF → r₂.WF →
      FSub σ (r₁.subst ρ) → FSub σ (r₂.subst ρ) → ∃ p, Fields.meetL r₁ r₂ = some p
    | .nil, _, _, _, _, _, _, _ => ⟨_, rfl⟩
    | .cons k s r, r₂, ρ, σ, w₁, w₂, h₁, h₂ => by
        simp only [Fields.subst] at h₁
        obtain ⟨⟨m', E₀, C₀⟩, h₀⟩ := Fields.meetL_defined r r₂ ρ σ w₁.2 w₂ h₁.tail h₂
        refine Fields.meetL_cons_of h₀ ?_
        cases hk : r₂.lookup k with
        | none => exact .inl rfl
        | some s' =>
          obtain ⟨σk, hσk, hsub⟩ := FSub.inv h₁ (Fields.head_mem _ _ _)
          obtain ⟨σk', hσk', hsub'⟩ :=
            FSub.inv h₂ (Fields.mem_toList_subst' (Fields.mem_of_lookup hk))
          rw [hσk] at hσk'; cases hσk'
          obtain ⟨q, hq⟩ := Sig.meet_defined s s' ρ σk w₁.1
            (Fields.WF_of_mem w₂ (Fields.mem_of_lookup hk)) hsub hsub'
          exact .inr ⟨s', q, rfl, hq⟩
end

/-! ## Decidable equality is reflexive -/

mutual
  theorem Sig.beq_refl : ∀ s : Sig, Sig.beq s s = true
    | .val _ => by simp [Sig.beq]
    | .typ _ => by simp [Sig.beq]
    | .sig x => by simp [Sig.beq, ASig.beq_refl x]
    | .str r => by simp [Sig.beq, Fields.beq_refl r]
    | .fct n s x => by simp [Sig.beq, Sig.beq_refl s, ASig.beq_refl x]
  theorem ASig.beq_refl : ∀ x : ASig, ASig.beq x x = true
    | .ex n s => by simp [ASig.beq, Sig.beq_refl s]
  theorem Fields.beq_refl : ∀ r : Fields, Fields.beq r r = true
    | .nil => rfl
    | .cons l s r => by simp [Fields.beq, Sig.beq_refl s, Fields.beq_refl r]
end

theorem checks_iff {θ : Subst} {C : List (Sig × Sig)} :
    (C.all fun (F₁, F₂) => Sig.beq (F₁.subst θ).sorted (F₂.subst θ).sorted) = true ↔ Checks θ C := by
  simp only [List.all_eq_true, Checks]
  constructor
  · intro h p hp; exact Sig.eq_of_beq (h p hp)
  · intro h p hp; rw [h p hp]; exact Sig.beq_refl _

/-! ## J1–J3 -/

/-- Unfolding a successful join. -/
theorem ASig.join_some {S₁ S₂ J : ASig} (h : S₁.join S₂ = some J) :
    ∃ n₁ r₁ n₂ r₂ M E C θ, S₁ = .ex n₁ (.str r₁) ∧ S₂ = .ex n₂ (.str r₂) ∧
      Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) = some (M, E, C) ∧
      unifyD (n₁ + n₂) E = some θ ∧ Checks θ C ∧ J = .ex (n₁ + n₂) (.str (M.subst θ)) := by
  obtain ⟨n₁, s₁⟩ := S₁
  obtain ⟨n₂, s₂⟩ := S₂
  cases s₁ <;> cases s₂ <;> first | (simp [ASig.join] at h; done) | skip
  rename_i r₁ r₂
  cases hM : Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) with
  | none => simp [ASig.join, hM] at h
  | some p =>
    obtain ⟨M, E, C⟩ := p
    cases hθ : unifyD (n₁ + n₂) E with
    | none => simp [ASig.join, hM, hθ] at h
    | some θ =>
      simp only [ASig.join, hM, hθ] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        exact ⟨n₁, r₁, n₂, r₂, M, E, C, θ, rfl, rfl, hM, hθ, checks_iff.mp hc, h.symm⟩
      · cases h

theorem meet_of_fields {r₁ r₂ M : Fields} {E : List DEqn} {C : List (Sig × Sig)}
    (hM : Fields.meet r₁ r₂ = some (M, E, C)) : Sig.meet (.str r₁) (.str r₂) = some (.str M, E, C) := by
  rw [Sig.meet_str, hM]; rfl

/-- **J1** (and W1 for join): the join is well-formed and below both operands. -/
theorem ASig.join_sub {S₁ S₂ J : ASig} (w₁ : S₁.WF) (w₂ : S₂.WF) (h : S₁.join S₂ = some J) :
    J.WF ∧ ASub J S₁ ∧ ASub J S₂ := by
  obtain ⟨n₁, r₁, n₂, r₂, M, E, C, θ, rfl, rfl, hM, hθ, hc, rfl⟩ := ASig.join_some h
  have spec := unifyD_spec hθ
  have hmeet := meet_of_fields hM
  have v₁ := Sig.WF_subst (Subst.shiftBy n₂) (.str r₁) w₁
  have v₂ := Sig.WF_subst (Subst.liftShift n₂ n₁) (.str r₂) w₂
  obtain ⟨A, B⟩ := Sig.meet_lower _ _ _ E C θ hmeet v₁ v₂ spec.sound hc
  have hrig : ∀ i, n₁ + n₂ ≤ i → θ i = .var (i - (n₁ + n₂) + (n₁ + n₂)) := fun i hi => by
    rw [spec.rigid i hi]; congr 1; omega
  refine ⟨Sig.WF_subst θ _ (Sig.meet_WF _ _ _ _ _ hmeet v₁ v₂).1, .ex (fun j => θ (j + n₂)) ?_,
    .ex θ ?_⟩
  · rw [← Sig.subst_ext (Subst.comp_shiftBy hrig), ← Sig.subst_comp]; exact A
  · rw [← Sig.subst_ext (Subst.comp_liftShift hrig), ← Sig.subst_comp]; exact B

/-- **J2**: the join is the greatest lower bound. -/
theorem ASig.join_glb {S₁ S₂ J Ξ : ASig} (w₁ : S₁.WF) (w₂ : S₂.WF) (h₁ : ASub Ξ S₁)
    (h₂ : ASub Ξ S₂) (h : S₁.join S₂ = some J) : ASub Ξ J := by
  obtain ⟨n₁, r₁, n₂, r₂, M, E, C, θ, rfl, rfl, hM, hθ, _, rfl⟩ := ASig.join_some h
  obtain ⟨k, Z⟩ := Ξ
  cases h₁ with | ex ts₁ h₁ =>
  cases h₂ with | ex ts₂ h₂ =>
  obtain ⟨g₁, g₂⟩ := glb_setup h₁ h₂
  have v₁ := Sig.WF_subst (Subst.shiftBy n₂) (.str r₁) w₁
  have v₂ := Sig.WF_subst (Subst.liftShift n₂ n₁) (.str r₂) w₂
  obtain ⟨hu, hZ⟩ := Sig.meet_glb _ _ _ E C _ Z (meet_of_fields hM) v₁ v₂ g₁ g₂
  have mgu := (unifyD_spec hθ).mgu _ hu
  refine .ex (glbWitness n₂ ts₁ ts₂) ?_
  show Sub Z (((Sig.str M).subst θ).subst _)
  rw [Sig.subst_comp, Sig.subst_ext (σ := θ.comp _) (τ := _) mgu]; exact hZ

/-- **J3**: if some `Ξ` is below both structures, the meet and the unification succeed, and the
join is defined exactly when the shared functor components are equivalent under the solution. -/
theorem ASig.join_defined {n₁ n₂ : Nat} {r₁ r₂ : Fields} (w₁ : (ASig.ex n₁ (.str r₁)).WF)
    (w₂ : (ASig.ex n₂ (.str r₂)).WF) {Ξ : ASig}
    (h₁ : ASub Ξ (.ex n₁ (.str r₁))) (h₂ : ASub Ξ (.ex n₂ (.str r₂))) :
    ∃ M E C θ, Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) =
        some (M, E, C) ∧ unifyD (n₁ + n₂) E = some θ ∧
      ((ASig.ex n₁ (.str r₁)).join (.ex n₂ (.str r₂)) = some (.ex (n₁ + n₂) (.str (M.subst θ))) ↔
        ∀ p ∈ C, Sub (p.1.subst θ) (p.2.subst θ) ∧ Sub (p.2.subst θ) (p.1.subst θ)) := by
  obtain ⟨k, Z⟩ := Ξ
  cases h₁ with | ex ts₁ h₁ =>
  cases h₂ with | ex ts₂ h₂ =>
  obtain ⟨g₁, g₂⟩ := glb_setup h₁ h₂
  have v₁ := Sig.WF_subst (Subst.shiftBy n₂) (.str r₁) w₁
  have v₂ := Sig.WF_subst (Subst.liftShift n₂ n₁) (.str r₂) w₂
  obtain ⟨⟨m, E, C⟩, hm⟩ := Sig.meet_defined _ _ _ Z v₁ v₂ g₁ g₂
  simp only [Sig.subst] at hm
  rw [Sig.meet_str] at hm
  obtain ⟨⟨M, E', C'⟩, hM, e⟩ := Option.map_eq_some_iff.mp hm
  simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
  obtain ⟨hu, _⟩ := Sig.meet_glb _ _ _ E' C' _ Z (meet_of_fields hM) v₁ v₂ g₁ g₂
  obtain ⟨θ, hθ⟩ := unifyD_complete hu (inst_glbWitness_rigid n₁ n₂ k ts₁ ts₂)
  have wc := (Sig.meet_WF _ _ _ _ _ (meet_of_fields hM) v₁ v₂).2
  refine ⟨M, E', C', θ, hM, hθ, ?_⟩
  have hjoin : (ASig.ex n₁ (.str r₁)).join (.ex n₂ (.str r₂)) =
      if (C'.all fun (F₁, F₂) => Sig.beq (F₁.subst θ).sorted (F₂.subst θ).sorted)
      then some (.ex (n₁ + n₂) (.str (M.subst θ))) else none := by
    simp only [ASig.join, hM, hθ]
  rw [hjoin]
  constructor
  · intro h p hp
    split at h
    · rename_i hc
      have e := checks_iff.mp hc p hp
      obtain ⟨wp₁, wp₂⟩ := wc p hp
      exact ⟨Sub.of_sorted_eq (Sig.WF_subst θ _ wp₁) (Sig.WF_subst θ _ wp₂) e,
        Sub.of_sorted_eq (Sig.WF_subst θ _ wp₂) (Sig.WF_subst θ _ wp₁) e.symm⟩
    · cases h
  · intro h
    have hc : Checks θ C' := fun p hp => by
      obtain ⟨wp₁, wp₂⟩ := wc p hp
      exact Sig.sorted_canonical _ _ (Sig.WF_subst θ _ wp₁) (Sig.WF_subst θ _ wp₂) (h p hp).1 (h p hp).2
    simp only [checks_iff.mpr hc, ite_true]

/-- J3 without shared functor components: a common lower bound makes the join defined. -/
theorem ASig.join_defined_noFunctors {n₁ n₂ : Nat} {r₁ r₂ : Fields}
    (w₁ : (ASig.ex n₁ (.str r₁)).WF) (w₂ : (ASig.ex n₂ (.str r₂)).WF) {Ξ : ASig}
    (h₁ : ASub Ξ (.ex n₁ (.str r₁))) (h₂ : ASub Ξ (.ex n₂ (.str r₂)))
    (nf : ∀ M E C, Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) =
      some (M, E, C) → C = []) :
    ∃ J, (ASig.ex n₁ (.str r₁)).join (.ex n₂ (.str r₂)) = some J := by
  obtain ⟨M, E, C, θ, hM, _, hiff⟩ := ASig.join_defined w₁ w₂ h₁ h₂
  have := nf M E C hM; subst this
  exact ⟨_, hiff.mpr fun _ h => by simp at h⟩

end RowModules
