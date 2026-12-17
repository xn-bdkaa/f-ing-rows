import RowModules.Subst

/-!
# First-order unification on core types (shared core)

Robinson's algorithm with eager substitution (`unifyP`, with a predicate choosing the flexible
variables; `unify` makes the variables `< N` flexible), and equations under binders solved by
moving bound variables to fresh rigid constants (`unifyD`). Specifications:
* `unifyP_spec`/`unify_spec`: sound, the identity on rigid variables, most general;
* `unifyP_complete`/`unify_complete`: succeeds when some unifier maps rigid variables injectively
  to variables;
* `unifyD_spec`, `unifyD_complete`: the same for equations under binders (`DHolds`).

Termination: each step either eliminates a flexible variable from the problem or keeps the set
of flexible variables and shrinks the problem. Also the composition of substitutions and basic
shift/lift lemmas on core types. (Moved from Layer 1's `Rows`, `Join`, `UnifyFacts`, `JoinGen`
and `Metatheory` when Layer 1 was retired.)
-/

namespace RowModules


namespace Subst

/-- Shift every index by `k`. -/
def shiftBy (k : Nat) : Subst := fun i => .var (i + k)

/-- Keep the `n` bound indices, shift outer ones by `k`. -/
def liftShift (n k : Nat) : Subst := fun i => if i < n then .var i else .var (i + k)

end Subst

/-- Free indices, adjusted under binders, in left-to-right order of occurrence. -/
def Ty.fv : Ty → List Nat
  | .var i => [i]
  | .int => []
  | .base _ => []
  | .arr a b => a.fv ++ b.fv

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => x :: (dedupNat xs).filter (· ≠ x)


/-- An equation between core types. -/
abbrev Eqn := Ty × Ty

/-- An equation between core types under `d` binders (`a`, `b`, `d`). -/
abbrev DEqn := Ty × Ty × Nat


/-! ## First-order unification -/

/-- Substitute `t` for variable `x`, leaving the others. -/
def Subst.single (x : Nat) (t : Ty) : Subst := fun i => if i = x then t else .var i

def Ty.size : Ty → Nat
  | .arr a b => a.size + b.size + 1
  | _ => 1

/-- Does flexible variable `x` occur in the problem? -/
def Eqn.occurs (x : Nat) (E : List Eqn) : Bool := E.any fun (a, b) => x ∈ a.fv || x ∈ b.fv

/-- Number of flexible variables (`< M` and satisfying `p`) occurring in `E`. -/
def Eqn.flexCount (M : Nat) (p : Nat → Bool) (E : List Eqn) : Nat :=
  ((List.range M).filter fun x => p x && Eqn.occurs x E).length

def Eqn.size (E : List Eqn) : Nat := (E.map fun (a, b) => a.size + b.size).sum

def Eqn.subst (σ : Subst) (E : List Eqn) : List Eqn := E.map fun (a, b) => (a.subst σ, b.subst σ)

/-! ### Termination lemmas -/

theorem Ty.fv_subst {σ : Subst} {y : Nat} : ∀ {t : Ty}, y ∈ (t.subst σ).fv → ∃ i ∈ t.fv, y ∈ (σ i).fv
  | .var i, h => ⟨i, by simp [Ty.fv], h⟩
  | .int, h => by simp [Ty.subst, Ty.fv] at h
  | .base _, h => by simp [Ty.subst, Ty.fv] at h
  | .arr a b, h => by
      simp only [Ty.subst, Ty.fv, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨i, hi, h⟩ := Ty.fv_subst h; exact ⟨i, by simp [Ty.fv, hi], h⟩
      · obtain ⟨i, hi, h⟩ := Ty.fv_subst h; exact ⟨i, by simp [Ty.fv, hi], h⟩

theorem filter_length_le {α} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x → q x) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | x :: l, h => by
      have ih := filter_length_le (l := l) fun y hy => h y (by simp [hy])
      have hx := h x (by simp)
      simp only [List.filter_cons]
      by_cases hp : p x <;> by_cases hq : q x <;> simp_all <;> omega

theorem filter_length_lt {α} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x → q x) → (∃ x ∈ l, q x ∧ ¬ p x) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, h, _⟩ => by simp at h
  | x :: l, h, ⟨y, hy, hq, hp⟩ => by
      have hle := filter_length_le (l := l) fun z hz => h z (by simp [hz])
      have hx := h x (by simp)
      simp only [List.filter_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · simp_all; omega
      · have ih := filter_length_lt (l := l) (fun z hz => h z (by simp [hz])) ⟨y, hy, hq, hp⟩
        by_cases hpx : p x <;> by_cases hqx : q x <;> simp_all <;> omega

theorem Eqn.occurs_cons (x : Nat) (a b : Ty) (E : List Eqn) :
    Eqn.occurs x ((a, b) :: E) = (x ∈ a.fv || x ∈ b.fv || Eqn.occurs x E) := by
  simp [Eqn.occurs, Bool.or_assoc]

theorem Eqn.occurs_subst_single {x y : Nat} {t : Ty} {E : List Eqn}
    (h : Eqn.occurs y (Eqn.subst (Subst.single x t) E) = true) :
    Eqn.occurs y E = true ∨ y ∈ t.fv := by
  simp only [Eqn.occurs, Eqn.subst, List.any_map, List.any_eq_true, Function.comp,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, hab, h⟩ := h
  have key : ∀ c : Ty, y ∈ (c.subst (Subst.single x t)).fv → y ∈ c.fv ∨ y ∈ t.fv := by
    intro c hc
    obtain ⟨i, hi, hy⟩ := Ty.fv_subst hc
    unfold Subst.single at hy
    split at hy
    · exact .inr hy
    · simp [Ty.fv] at hy; subst hy; exact .inl hi
  rcases h with h | h
  · rcases key a h with h | h
    · left; simp only [Eqn.occurs, List.any_eq_true]; exact ⟨(a, b), hab, by simp [h]⟩
    · exact .inr h
  · rcases key b h with h | h
    · left; simp only [Eqn.occurs, List.any_eq_true]; exact ⟨(a, b), hab, by simp [h]⟩
    · exact .inr h

theorem Eqn.not_occurs_subst_single {x : Nat} {t : Ty} (hx : x ∉ t.fv) (E : List Eqn) :
    Eqn.occurs x (Eqn.subst (Subst.single x t) E) = false := by
  cases h : Eqn.occurs x (Eqn.subst (Subst.single x t) E)
  · rfl
  · exfalso
    simp only [Eqn.occurs, Eqn.subst, List.any_map, List.any_eq_true, Function.comp,
      Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨a, b⟩, _, h⟩ := h
    have key : ∀ c : Ty, x ∉ (c.subst (Subst.single x t)).fv := by
      intro c hc
      obtain ⟨i, _, hy⟩ := Ty.fv_subst hc
      unfold Subst.single at hy
      split at hy
      · exact hx hy
      · simp [Ty.fv] at hy; omega
    rcases h with h | h
    · exact key a h
    · exact key b h

/-- Binding a flexible variable eliminates it. -/
theorem Eqn.flexCount_bind {M : Nat} {p : Nat → Bool} {x : Nat} {t : Ty} {E : List Eqn}
    {a b : Ty} (hxN : x < M ∧ p x = true)
    (hx : x ∉ t.fv) (hocc : x ∈ a.fv ∨ x ∈ b.fv) (ht : ∀ y ∈ t.fv, y ∈ a.fv ∨ y ∈ b.fv) :
    Eqn.flexCount M p (Eqn.subst (Subst.single x t) E) < Eqn.flexCount M p ((a, b) :: E) := by
  unfold Eqn.flexCount
  apply filter_length_lt
  · intro y _ hy
    simp only [Bool.and_eq_true] at hy ⊢
    refine ⟨hy.1, ?_⟩
    rw [Eqn.occurs_cons]
    rcases Eqn.occurs_subst_single hy.2 with h | h
    · simp [h]
    · rcases ht y h with h | h <;> simp [h]
  · refine ⟨x, List.mem_range.mpr hxN.1, ?_, ?_⟩
    · simp only [Bool.and_eq_true, hxN.2, true_and]
      rw [Eqn.occurs_cons]; rcases hocc with h | h <;> simp [h]
    · simp [Eqn.not_occurs_subst_single hx]

theorem Eqn.flexCount_le_of {M : Nat} {p : Nat → Bool} {E E' : List Eqn}
    (h : ∀ x, Eqn.occurs x E' = true → Eqn.occurs x E = true) :
    Eqn.flexCount M p E' ≤ Eqn.flexCount M p E :=
  filter_length_le fun x _ hx => by
    simp only [Bool.and_eq_true] at hx ⊢; exact ⟨hx.1, h x hx.2⟩

theorem lex_of_le_lt {a a' b b' : Nat} (ha : a' ≤ a) (hb : b' < b) :
    Prod.Lex (· < ·) (· < ·) (a', b') (a, b) := by
  rcases Nat.lt_or_eq_of_le ha with h | rfl
  · exact .left _ _ h
  · exact .right _ hb

theorem Ty.size_pos (t : Ty) : 0 < t.size := by cases t <;> simp [Ty.size]

set_option linter.unusedVariables false in
/-- Robinson unification. The flexible variables are those `x < M` with `p x`; all others are
rigid. The result is a substitution on all indices (identity on rigid ones). The `h…` names are
used by `decreasing_by`. -/
def unifyP (M : Nat) (p : Nat → Bool) : List Eqn → Option Subst
  | [] => some Ty.var
  | (a, b) :: E =>
    if a = b then unifyP M p E
    else
      match a, b with
      | .var x, t =>
        if hxN : x < M ∧ p x = true then
          if hx : x ∈ t.fv then none
          else (unifyP M p (Eqn.subst (Subst.single x t) E)).map
            fun θ i => (Subst.single x t i).subst θ
        else
          match t with
          | .var y =>
            if hyN : y < M ∧ p y = true then
              (unifyP M p (Eqn.subst (Subst.single y (.var x)) E)).map
                fun θ i => (Subst.single y (.var x) i).subst θ
            else none
          | _ => none
      | t, .var y =>
        if hyN : y < M ∧ p y = true then
          if hy : y ∈ t.fv then none
          else (unifyP M p (Eqn.subst (Subst.single y t) E)).map
            fun θ i => (Subst.single y t i).subst θ
        else none
      | .arr a₁ a₂, .arr b₁ b₂ => unifyP M p ((a₁, b₁) :: (a₂, b₂) :: E)
      | _, _ => none
termination_by E => (Eqn.flexCount M p E, Eqn.size E)
decreasing_by
  · -- delete
    refine lex_of_le_lt (Eqn.flexCount_le_of fun y hy => ?_) ?_
    · rw [Eqn.occurs_cons]; simp [hy]
    · simp only [Eqn.size, List.map_cons, List.sum_cons]
      have := Ty.size_pos a; omega
  · -- bind x := t
    exact .left _ _ (Eqn.flexCount_bind hxN hx (.inl (by simp [Ty.fv]))
      fun y hy => .inr hy)
  · -- bind y := var x (x rigid)
    exact .left _ _ (Eqn.flexCount_bind hyN
      (fun h => hxN (by simp only [Ty.fv, List.mem_singleton] at h; subst h; exact hyN))
      (.inr (by simp [Ty.fv])) fun z hz => .inl hz)
  · -- bind y := t
    exact .left _ _ (Eqn.flexCount_bind hyN hy (.inr (by simp [Ty.fv]))
      fun z hz => .inl hz)
  · -- decompose
    refine lex_of_le_lt (Eqn.flexCount_le_of fun y hy => ?_) ?_
    · simp only [Eqn.occurs_cons, Ty.fv, List.mem_append, Bool.or_eq_true,
        decide_eq_true_eq] at hy ⊢
      rcases hy with (h | h) | (h | h) | h <;> simp [h]
    · simp only [Eqn.size, List.map_cons, List.sum_cons, Ty.size]; omega

/-- Robinson unification with the variables `< N` flexible. -/
def unify (N : Nat) : List Eqn → Option Subst := unifyP N fun _ => true

/-! ## Equations under binders -/

def Ty.maxVar : Ty → Nat
  | .var i => i
  | .arr a b => max a.maxVar b.maxVar
  | _ => 0

/-- An upper bound on every variable index occurring in the equations. -/
def DEqn.bound (E : List DEqn) : Nat := (E.map fun e => max e.1.maxVar e.2.1.maxVar).sum

/-- Move an equation from under `d` binders to the top: the bound variables become the rigid
constants `R, R+1, …`, the free ones move down by `d`. -/
def unl (R d : Nat) (t : Ty) : Ty := t.subst fun i => if i < d then .var (R + i) else .var (i - d)

/-- Solve equations under binders: variables `< N` are flexible, and a solution may not mention
the constants that stand for bound variables. -/
def unifyD (N : Nat) (E : List DEqn) : Option Subst :=
  let R := N + 1 + DEqn.bound E
  match unify N (E.map fun (a, b, d) => (unl R d a, unl R d b)) with
  | none => none
  | some θ => if (List.range N).all (fun x => (θ x).fv.all (· < R)) then some θ else none

/-! ## Composition of substitutions -/

/-- `σ ; τ`: first σ, then τ. -/
def Subst.comp (σ τ : Subst) : Subst := fun i => (σ i).subst τ

theorem Ty.subst_comp (σ τ : Subst) : ∀ t : Ty, (t.subst σ).subst τ = t.subst (σ.comp τ)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.subst, Ty.subst_comp σ τ a, Ty.subst_comp σ τ b]

theorem Ty.shift_subst_lift (τ : Subst) (n : Nat) : ∀ t : Ty,
    (t.shift n).subst (τ.lift n) = (t.subst τ).shift n
  | .var j => by
      simp only [Ty.shift, Ty.rename, Ty.subst, Subst.lift]
      simp only [show ¬ (j + n < n) by omega, ite_false, Nat.add_sub_cancel]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.shift_subst_lift τ n a
      have hb := Ty.shift_subst_lift τ n b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.subst, ha, hb]

theorem Subst.lift_comp (σ τ : Subst) (n : Nat) (i : Nat) :
    (σ.lift n).comp (τ.lift n) i = (σ.comp τ).lift n i := by
  unfold Subst.comp Subst.lift
  by_cases h : i < n
  · simp [h, Ty.subst]
  · simp only [h, ite_false]
    exact Ty.shift_subst_lift τ n (σ (i - n))

mutual
  theorem Sig.subst_comp : ∀ (σ τ : Subst) (s : Sig), (s.subst σ).subst τ = s.subst (σ.comp τ)
    | σ, τ, .val t => by simp [Sig.subst, Ty.subst_comp]
    | σ, τ, .typ t => by simp [Sig.subst, Ty.subst_comp]
    | σ, τ, .sig x => by simp [Sig.subst, ASig.subst_comp σ τ x]
    | σ, τ, .str r => by simp [Sig.subst, Fields.subst_comp σ τ r]
    | σ, τ, .fct n s x => by
        simp only [Sig.subst]
        rw [Sig.subst_comp _ _ s, ASig.subst_comp _ _ x,
          Sig.subst_ext (Subst.lift_comp σ τ n) s, ASig.subst_ext (Subst.lift_comp σ τ n) x]
  theorem ASig.subst_comp : ∀ (σ τ : Subst) (x : ASig), (x.subst σ).subst τ = x.subst (σ.comp τ)
    | σ, τ, .ex n s => by
        simp only [ASig.subst]
        rw [Sig.subst_comp _ _ s, Sig.subst_ext (Subst.lift_comp σ τ n) s]
  theorem Fields.subst_comp : ∀ (σ τ : Subst) (r : Fields),
      (r.subst σ).subst τ = r.subst (σ.comp τ)
    | _, _, .nil => rfl
    | σ, τ, .cons l s r => by simp [Fields.subst, Sig.subst_comp σ τ s, Fields.subst_comp σ τ r]
end

/-! ## Unifiers -/

def Unifies (ρ : Subst) (E : List Eqn) : Prop := ∀ e ∈ E, e.1.subst ρ = e.2.subst ρ

/-- ρ maps rigid variables (`≥ N`) injectively to variables. -/
def RigidInj (N : Nat) (ρ : Subst) : Prop :=
  (∀ i, N ≤ i → ∃ j, ρ i = .var j) ∧ (∀ i i', N ≤ i → N ≤ i' → ρ i = ρ i' → i = i')

/-- `x` is flexible: below `M` and satisfying `p`. -/
abbrev Flex (M : Nat) (p : Nat → Bool) (x : Nat) : Prop := x < M ∧ p x = true

/-- ρ maps rigid variables injectively to variables (general flexibility predicate). -/
def RigidInjP (M : Nat) (p : Nat → Bool) (ρ : Subst) : Prop :=
  (∀ i, ¬ Flex M p i → ∃ j, ρ i = .var j) ∧
  (∀ i i', ¬ Flex M p i → ¬ Flex M p i' → ρ i = ρ i' → i = i')

theorem RigidInj.toP {N : Nat} {ρ : Subst} (h : RigidInj N ρ) : RigidInjP N (fun _ => true) ρ :=
  ⟨fun i hi => h.1 i (by simp [Flex] at hi; omega),
   fun i i' hi hi' e => h.2 i i' (by simp [Flex] at hi; omega) (by simp [Flex] at hi'; omega) e⟩

theorem Unifies.cons {ρ : Subst} {a b : Ty} {E : List Eqn} :
    Unifies ρ ((a, b) :: E) ↔ a.subst ρ = b.subst ρ ∧ Unifies ρ E := by
  simp [Unifies]

theorem Unifies.append {ρ : Subst} {E E' : List Eqn} :
    Unifies ρ (E ++ E') ↔ Unifies ρ E ∧ Unifies ρ E' := by
  simp only [Unifies, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun e he => h e (.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem Unifies.subst {σ ρ : Subst} {E : List Eqn} :
    Unifies ρ (Eqn.subst σ E) ↔ Unifies (σ.comp ρ) E := by
  constructor
  · intro h e he
    have := h (e.1.subst σ, e.2.subst σ) (List.mem_map.mpr ⟨e, he, rfl⟩)
    simpa [Ty.subst_comp] using this
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    simpa [Ty.subst_comp] using h e' he'

theorem Ty.subst_single_of_not_mem {x : Nat} {u : Ty} :
    ∀ {t : Ty}, x ∉ t.fv → t.subst (Subst.single x u) = t
  | .var i, h => by
      simp only [Ty.fv, List.mem_singleton] at h
      simp [Ty.subst, Subst.single, Ne.symm h]
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.fv, List.mem_append, not_or] at h
      simp [Ty.subst, Ty.subst_single_of_not_mem h.1, Ty.subst_single_of_not_mem h.2]

/-- If ρ solves `x = t`, then `single x t ; ρ = ρ`. -/
theorem Subst.single_comp {x : Nat} {t : Ty} {ρ : Subst} (h : ρ x = t.subst ρ) (i : Nat) :
    (Subst.single x t).comp ρ i = ρ i := by
  unfold Subst.comp Subst.single
  split
  · subst_vars; exact h.symm
  · rfl

theorem Ty.size_le_of_mem {ρ : Subst} {x : Nat} :
    ∀ {t : Ty}, x ∈ t.fv → (ρ x).size ≤ (t.subst ρ).size
  | .var i, h => by simp [Ty.fv] at h; subst h; exact Nat.le_refl _
  | .int, h => by simp [Ty.fv] at h
  | .base _, h => by simp [Ty.fv] at h
  | .arr a b, h => by
      simp only [Ty.fv, List.mem_append] at h
      simp only [Ty.subst, Ty.size]
      rcases h with h | h
      · have := Ty.size_le_of_mem (ρ := ρ) h; omega
      · have := Ty.size_le_of_mem (ρ := ρ) h; omega

/-- Occurs check: `x = t` has no solution when x occurs properly in t. -/
theorem Ty.occurs_no_unifier {ρ : Subst} {x : Nat} {t : Ty} (hx : x ∈ t.fv)
    (hne : Ty.var x ≠ t) : ρ x ≠ t.subst ρ := by
  intro h
  cases t with
  | var i => simp [Ty.fv] at hx; exact hne (by rw [hx])
  | int => simp [Ty.fv] at hx
  | base _ => simp [Ty.fv] at hx
  | arr a b =>
      simp only [Ty.fv, List.mem_append] at hx
      have hlt : (ρ x).size < ((Ty.arr a b).subst ρ).size := by
        simp only [Ty.subst, Ty.size]
        rcases hx with hx | hx
        · have := Ty.size_le_of_mem (ρ := ρ) hx; omega
        · have := Ty.size_le_of_mem (ρ := ρ) hx; omega
      rw [h] at hlt; exact Nat.lt_irrefl _ hlt

/-! ## The specification of `unify` -/

/-- What a successful `unify N E = some θ` guarantees. -/
structure UnifySpec (N : Nat) (E : List Eqn) (θ : Subst) : Prop where
  sound : Unifies θ E
  rigid : ∀ i, N ≤ i → θ i = .var i
  mgu : ∀ ρ, Unifies ρ E → ∀ i, (θ i).subst ρ = ρ i

/-- The same, for a general flexibility predicate. -/
structure UnifySpecP (M : Nat) (p : Nat → Bool) (E : List Eqn) (θ : Subst) : Prop where
  sound : Unifies θ E
  rigid : ∀ i, ¬ Flex M p i → θ i = .var i
  mgu : ∀ ρ, Unifies ρ E → ∀ i, (θ i).subst ρ = ρ i

/-- The bind step preserves the specification, for any equation equivalent to `x = t`. -/
theorem UnifySpecP.bind {M : Nat} {p : Nat → Bool} {x : Nat} {t a b : Ty} {E : List Eqn}
    {θ' : Subst} (hxN : Flex M p x)
    (hx : x ∉ t.fv) (heq : ∀ ρ : Subst, a.subst ρ = b.subst ρ ↔ ρ x = t.subst ρ)
    (ih : UnifySpecP M p (Eqn.subst (Subst.single x t) E) θ') :
    UnifySpecP M p ((a, b) :: E) ((Subst.single x t).comp θ') where
  sound := by
    refine Unifies.cons.mpr ⟨(heq _).mpr ?_, Unifies.subst.mp ih.sound⟩
    show (Subst.single x t x).subst θ' = t.subst ((Subst.single x t).comp θ')
    rw [← Ty.subst_comp, Ty.subst_single_of_not_mem hx]
    simp [Subst.single]
  rigid := fun i hi => by
    show (Subst.single x t i).subst θ' = _
    simp only [Subst.single, show i ≠ x from fun e => hi (e ▸ hxN), ite_false]
    exact ih.rigid i hi
  mgu := fun ρ hρ i => by
    obtain ⟨h₁, hE⟩ := Unifies.cons.mp hρ
    have hx' := (heq ρ).mp h₁
    have hE' : Unifies ρ (Eqn.subst (Subst.single x t) E) :=
      Unifies.subst.mpr (fun e he => by
        rw [Ty.subst_ext (Subst.single_comp hx') e.1, Ty.subst_ext (Subst.single_comp hx') e.2]
        exact hE e he)
    show ((Subst.single x t i).subst θ').subst ρ = ρ i
    rw [Ty.subst_comp, Ty.subst_ext (σ := θ'.comp ρ) (τ := ρ) (ih.mgu ρ hE')]
    exact Subst.single_comp hx' i

theorem unifyP_spec (M : Nat) (p : Nat → Bool) :
    ∀ E θ, unifyP M p E = some θ → UnifySpecP M p E θ := by
  intro E
  induction E using unifyP.induct (M := M) (p := p) with
  | case1 =>
      intro θ h
      simp [unifyP] at h; subst h
      exact ⟨fun _ h => by simp at h, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | case2 b E ih =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [ite_true] at h
      have s := ih θ h
      exact ⟨Unifies.cons.mpr ⟨rfl, s.sound⟩, s.rigid,
        fun ρ hρ => s.mgu ρ (Unifies.cons.mp hρ).2⟩
  | case3 E x t hxN hx hne =>
      intro θ h
      rw [unifyP.eq_def] at h; simp [hne, hxN, hx] at h
  | case4 E x t hxN hx hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, hxN, hx, ite_false, dite_true, dite_false] at h
      obtain ⟨θ', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact UnifySpecP.bind hxN hx (fun ρ => by simp [Ty.subst]) (ih θ' h')
  | case5 E x hxN y hyN hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, hxN, hyN, ite_false, dite_true, dite_false] at h
      obtain ⟨θ', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact UnifySpecP.bind hyN
        (fun h => hxN (by simp only [Ty.fv, List.mem_singleton] at h; subst h; exact hyN))
        (fun ρ => by simp [Ty.subst]; exact eq_comm)
        (ih θ' h')
  | case6 E x hxN y hyN hne =>
      intro θ h
      rw [unifyP.eq_def] at h; simp [hne, hxN, hyN] at h
  | case7 E x t hxN ht hne =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, hxN, ite_false, dite_false] at h
      cases t with
      | var y => exact absurd rfl (ht y)
      | _ => simp at h
  | case8 E t y ht hyN hy hne =>
      intro θ h
      rw [unifyP.eq_def] at h
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ => simp [hne, hyN, hy] at h
  | case9 E t y ht hyN hy hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ =>
        simp only [hne, hyN, hy, ite_false, dite_true, dite_false] at h
        obtain ⟨θ', h', rfl⟩ := Option.map_eq_some_iff.mp h
        exact UnifySpecP.bind hyN hy (fun ρ => by simp [Ty.subst]; exact eq_comm) (ih θ' h')
  | case10 E t y ht hyN hne =>
      intro θ h
      rw [unifyP.eq_def] at h
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ => simp [hne, hyN] at h
  | case11 E a₁ a₂ b₁ b₂ hne ih =>
      intro θ h
      rw [unifyP.eq_def] at h; simp only [hne, ite_false] at h
      have s := ih θ h
      obtain ⟨h₁, h₂⟩ := Unifies.cons.mp s.sound
      obtain ⟨h₂, hE⟩ := Unifies.cons.mp h₂
      refine ⟨Unifies.cons.mpr ⟨by simp [Ty.subst, h₁, h₂], hE⟩, s.rigid, fun ρ hρ => s.mgu ρ ?_⟩
      obtain ⟨h, hE⟩ := Unifies.cons.mp hρ
      simp only [Ty.subst, Ty.arr.injEq] at h
      exact Unifies.cons.mpr ⟨h.1, Unifies.cons.mpr ⟨h.2, hE⟩⟩
  | case12 a b E hne ha hb hab =>
      intro θ h
      exfalso
      rw [unifyP.eq_def] at h
      cases a with
      | var x => exact ha x rfl
      | arr a₁ a₂ =>
          cases b with
          | var y => exact hb y rfl
          | arr b₁ b₂ => exact hab _ _ _ _ rfl rfl
          | _ => simp_all
      | _ =>
          cases b with
          | var y => exact hb y rfl
          | _ => simp_all

/-! ## Completeness -/

theorem Ty.subst_ne_var_of_not_var {ρ : Subst} {t : Ty} (ht : ∀ y, t ≠ .var y) (j : Nat) :
    t.subst ρ ≠ .var j := by
  cases t with
  | var y => exact absurd rfl (ht y)
  | _ => simp [Ty.subst]

theorem unifyP_complete (M : Nat) (p : Nat → Bool) (ρ : Subst) (hρ : RigidInjP M p ρ) :
    ∀ E, Unifies ρ E → ∃ θ, unifyP M p E = some θ := by
  intro E
  induction E using unifyP.induct (M := M) (p := p) with
  | case1 => intro _; exact ⟨Ty.var, by rw [unifyP.eq_def]⟩
  | case2 b E ih =>
      intro h
      rw [unifyP.eq_def]; simp only [ite_true]
      exact ih (Unifies.cons.mp h).2
  | case3 E x t hxN hx hne =>
      intro h
      exact absurd (by simpa [Ty.subst] using (Unifies.cons.mp h).1) (Ty.occurs_no_unifier hx hne)
  | case4 E x t hxN hx hne ih =>
      intro h
      obtain ⟨h₁, hE⟩ := Unifies.cons.mp h
      have hx' : ρ x = t.subst ρ := by simpa [Ty.subst] using h₁
      obtain ⟨θ', h'⟩ := ih (Unifies.subst.mpr fun e he => by
        rw [Ty.subst_ext (Subst.single_comp hx') e.1, Ty.subst_ext (Subst.single_comp hx') e.2]
        exact hE e he)
      rw [unifyP.eq_def]; simp only [hne, hxN, hx, ite_false, dite_true, dite_false, h']
      exact ⟨_, rfl⟩
  | case5 E x hxN y hyN hne ih =>
      intro h
      obtain ⟨h₁, hE⟩ := Unifies.cons.mp h
      have hy' : ρ y = (Ty.var x).subst ρ := by simpa [Ty.subst] using h₁.symm
      obtain ⟨θ', h'⟩ := ih (Unifies.subst.mpr fun e he => by
        rw [Ty.subst_ext (Subst.single_comp hy') e.1, Ty.subst_ext (Subst.single_comp hy') e.2]
        exact hE e he)
      rw [unifyP.eq_def]; simp only [hne, hxN, hyN, ite_false, dite_true, dite_false, h']
      exact ⟨_, rfl⟩
  | case6 E x hxN y hyN hne =>
      intro h
      have h₁ : ρ x = ρ y := by simpa [Ty.subst] using (Unifies.cons.mp h).1
      exact absurd (by rw [hρ.2 x y hxN hyN h₁]) hne
  | case7 E x t hxN ht hne =>
      intro h
      have h₁ : ρ x = t.subst ρ := by simpa [Ty.subst] using (Unifies.cons.mp h).1
      obtain ⟨j, hj⟩ := hρ.1 x hxN
      exact absurd (hj ▸ h₁).symm (Ty.subst_ne_var_of_not_var (fun y e => ht y e) j)
  | case8 E t y ht hyN hy hne =>
      intro h
      have h₁ : ρ y = t.subst ρ := by simpa [Ty.subst] using (Unifies.cons.mp h).1.symm
      exact absurd h₁ (Ty.occurs_no_unifier hy (Ne.symm hne))
  | case9 E t y ht hyN hy hne ih =>
      intro h
      obtain ⟨h₁, hE⟩ := Unifies.cons.mp h
      have hy' : ρ y = t.subst ρ := by simpa [Ty.subst] using h₁.symm
      obtain ⟨θ', h'⟩ := ih (Unifies.subst.mpr fun e he => by
        rw [Ty.subst_ext (Subst.single_comp hy') e.1, Ty.subst_ext (Subst.single_comp hy') e.2]
        exact hE e he)
      rw [unifyP.eq_def]
      cases t with
      | var x => exact absurd rfl (ht x)
      | _ =>
        simp only [hne, hyN, hy, ite_false, dite_true, dite_false, h']
        exact ⟨_, rfl⟩
  | case10 E t y ht hyN hne =>
      intro h
      have h₁ : t.subst ρ = ρ y := by simpa [Ty.subst] using (Unifies.cons.mp h).1
      obtain ⟨j, hj⟩ := hρ.1 y hyN
      exact absurd (hj ▸ h₁) (Ty.subst_ne_var_of_not_var (fun y e => ht y e) j)
  | case11 E a₁ a₂ b₁ b₂ hne ih =>
      intro h
      obtain ⟨h₁, hE⟩ := Unifies.cons.mp h
      simp only [Ty.subst, Ty.arr.injEq] at h₁
      rw [unifyP.eq_def]; simp only [hne, ite_false]
      exact ih (Unifies.cons.mpr ⟨h₁.1, Unifies.cons.mpr ⟨h₁.2, hE⟩⟩)
  | case12 a b E hne ha hb hab =>
      intro h
      have h₁ := (Unifies.cons.mp h).1
      exfalso
      cases a with
      | var x => exact ha x rfl
      | arr a₁ a₂ =>
          cases b with
          | var y => exact hb y rfl
          | arr b₁ b₂ => exact hab _ _ _ _ rfl rfl
          | _ => simp [Ty.subst] at h₁
      | _ =>
          cases b with
          | var y => exact hb y rfl
          | _ => simp_all [Ty.subst]

/-! ## The special case: variables `< N` flexible -/

theorem unify_spec (N : Nat) (E : List Eqn) (θ : Subst) (h : unify N E = some θ) :
    UnifySpec N E θ :=
  let s := unifyP_spec N (fun _ => true) E θ h
  ⟨s.sound, fun i hi => s.rigid i (by simp [Flex]; omega), s.mgu⟩

theorem unify_complete (N : Nat) (ρ : Subst) (hρ : RigidInj N ρ) (E : List Eqn)
    (h : Unifies ρ E) : ∃ θ, unify N E = some θ :=
  unifyP_complete N (fun _ => true) ρ hρ.toP E h

/-! ## Free variables -/

theorem Ty.subst_ext_fv {σ τ : Subst} : ∀ {t : Ty}, (∀ i ∈ t.fv, σ i = τ i) → t.subst σ = t.subst τ
  | .var i, h => h i (by simp [Ty.fv])
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.subst]
      rw [Ty.subst_ext_fv fun i hi => h i (by simp [Ty.fv, hi]),
        Ty.subst_ext_fv fun i hi => h i (by simp [Ty.fv, hi])]

theorem Ty.fv_subst' (σ : Subst) : ∀ t : Ty, (t.subst σ).fv = t.fv.flatMap fun i => (σ i).fv
  | .var i => by simp [Ty.subst, Ty.fv]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.subst, Ty.fv, Ty.fv_subst' σ a, Ty.fv_subst' σ b]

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

theorem Ty.shift_inj {k : Nat} : ∀ {t t' : Ty}, t.shift k = t'.shift k → t = t'
  | .var i, .var j, h => by simp [Ty.shift, Ty.rename] at h; rw [h]
  | .int, .int, _ => rfl
  | .base a, .base b, h => by simp [Ty.shift, Ty.rename] at h; rw [h]
  | .arr a b, .arr a' b', h => by
      simp only [Ty.shift, Ty.rename, Ty.arr.injEq] at h
      rw [Ty.shift_inj (k := k) h.1, Ty.shift_inj (k := k) h.2]
  | .var _, .int, h | .var _, .base _, h | .var _, .arr _ _, h
  | .int, .var _, h | .int, .base _, h | .int, .arr _ _, h
  | .base _, .var _, h | .base _, .int, h | .base _, .arr _ _, h
  | .arr _ _, .var _, h | .arr _ _, .int, h | .arr _ _, .base _, h => by
      simp [Ty.shift, Ty.rename] at h


theorem Ty.shift_eq_subst (m : Nat) (t : Ty) : t.shift m = t.subst (Subst.shiftBy m) := by
  induction t with
  | var => rfl
  | int => rfl
  | base => rfl
  | arr a b iha ihb => simp only [Ty.shift] at iha ihb ⊢; simp [Ty.rename, Ty.subst, iha, ihb]

end RowModules
