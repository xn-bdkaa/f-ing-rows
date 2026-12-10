import RowModules.Rows

/-!
# Join: meet of rows and first-order unification (spec §4, formal, executable)

`join (∃n₁.{r₁}) (∃n₂.{r₂})` combines the prefixes as `ext` does (Σ₂'s variables at
`0 … n₂-1`, Σ₁'s at `n₂ … N-1`, `N = n₁ + n₂`), takes the **meet** of the two rows (which emits
type equations at shared labels), solves the equations by **first-order unification** with the
`N` prefix variables flexible and everything else rigid, and applies the solution.

Choices against the spec text, all within the kind-Ω fragment:

* Solved variables are **not** removed from the prefix: the raw result is
  `∃N. θ(meet r₁ r₂)`, where solved variables simply no longer occur. `nf` collects them as
  garbage. This keeps the prefix bookkeeping identical to `ext`.
* Shared `[= Ξ]` components emit **structural equations** between their normal forms. The
  equations live under binders; they are solved by moving bound variables to fresh rigid
  constants (`unl`) and rejecting solutions in which a prefix variable mentions one (escape).
* Shared **functor** components do **not** take part in unification (doing so would break the
  glb property J2, see `layer1-spec.md` §9). They are *checked* after unification: the two
  components must be equivalent, i.e. have equal normal forms.
* Errors are `none` (no messages).

The unifier is Robinson's algorithm with eager substitution. Termination: each step either
eliminates a flexible variable from the problem or keeps the set of flexible variables and
shrinks the problem.
-/

namespace RowModules

/-! ## Decidable equality of signatures (for shared `[= Ξ]`/functor components) -/

mutual
  def Sig.beq : Sig → Sig → Bool
    | .val a, .val b => a == b
    | .typ a, .typ b => a == b
    | .sig x, .sig y => ASig.beq x y
    | .str r, .str r' => Fields.beq r r'
    | .fct n s x, .fct m s' x' => n == m && Sig.beq s s' && ASig.beq x x'
    | _, _ => false
  def ASig.beq : ASig → ASig → Bool
    | .ex n s, .ex m s' => n == m && Sig.beq s s'
  def Fields.beq : Fields → Fields → Bool
    | .nil, .nil => true
    | .cons l s r, .cons l' s' r' => l == l' && Sig.beq s s' && Fields.beq r r'
    | _, _ => false
end

mutual
  theorem Sig.eq_of_beq : ∀ {s t : Sig}, Sig.beq s t = true → s = t
    | .val a, .val b, h => by simp [Sig.beq] at h; rw [h]
    | .typ a, .typ b, h => by simp [Sig.beq] at h; rw [h]
    | .sig x, .sig y, h => by simp [Sig.beq] at h; rw [ASig.eq_of_beq h]
    | .str r, .str r', h => by simp [Sig.beq] at h; rw [Fields.eq_of_beq h]
    | .fct n s x, .fct m s' x', h => by
        simp only [Sig.beq, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
        rw [Sig.eq_of_beq h₁, ASig.eq_of_beq h₂]
    | .val _, .typ _, h | .val _, .sig _, h | .val _, .str _, h | .val _, .fct _ _ _, h
    | .typ _, .val _, h | .typ _, .sig _, h | .typ _, .str _, h | .typ _, .fct _ _ _, h
    | .sig _, .val _, h | .sig _, .typ _, h | .sig _, .str _, h | .sig _, .fct _ _ _, h
    | .str _, .val _, h | .str _, .typ _, h | .str _, .sig _, h | .str _, .fct _ _ _, h
    | .fct _ _ _, .val _, h | .fct _ _ _, .typ _, h | .fct _ _ _, .sig _, h
    | .fct _ _ _, .str _, h => by simp [Sig.beq] at h
  theorem ASig.eq_of_beq : ∀ {x y : ASig}, ASig.beq x y = true → x = y
    | .ex n s, .ex m s', h => by
        simp only [ASig.beq, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [Sig.eq_of_beq h]
  theorem Fields.eq_of_beq : ∀ {r r' : Fields}, Fields.beq r r' = true → r = r'
    | .nil, .nil, _ => rfl
    | .cons l s r, .cons l' s' r', h => by
        simp only [Fields.beq, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
        rw [Sig.eq_of_beq h₁, Fields.eq_of_beq h₂]
    | .nil, .cons _ _ _, h | .cons _ _ _, .nil, h => by simp [Fields.beq] at h
end

/-! ## Meet (spec §4) -/

/-- An equation between core types. -/
abbrev Eqn := Ty × Ty

/-- An equation between core types under `d` binders (`a`, `b`, `d`). -/
abbrev DEqn := Ty × Ty × Nat

mutual
  /-- Equations making two signatures syntactically equal, recording binder depth. `none` if
  their shapes differ (constructors, labels and their order, binder arities). -/
  def Sig.structEqs (d : Nat) : Sig → Sig → Option (List DEqn)
    | .val a, .val b => some [(a, b, d)]
    | .typ a, .typ b => some [(a, b, d)]
    | .sig x, .sig y => ASig.structEqs d x y
    | .str r, .str r' => Fields.structEqs d r r'
    | .fct n s x, .fct m s' x' =>
        if n = m then
          match Sig.structEqs (d + n) s s', ASig.structEqs (d + n) x x' with
          | some E, some E' => some (E ++ E')
          | _, _ => none
        else none
    | _, _ => none
  def ASig.structEqs (d : Nat) : ASig → ASig → Option (List DEqn)
    | .ex n s, .ex m s' => if n = m then Sig.structEqs (d + n) s s' else none
  def Fields.structEqs (d : Nat) : Fields → Fields → Option (List DEqn)
    | .nil, .nil => some []
    | .cons l s r, .cons l' s' r' =>
        if l = l' then
          match Sig.structEqs d s s', Fields.structEqs d r r' with
          | some E, some E' => some (E ++ E')
          | _, _ => none
        else none
    | _, _ => none
end

/-- Result of a meet: the component, its equations, and the functor pairs to check. -/
abbrev MeetRes (α : Type) := α × List DEqn × List (Sig × Sig)

mutual
  /-- `meetΣ`: the meet of two components. -/
  def Sig.meet : Sig → Sig → Option (MeetRes Sig)
    | .val a, .val b => some (.val a, [(a, b, 0)], [])
    | .typ a, .typ b => some (.typ a, [(a, b, 0)], [])
    | .str r₁, .str r₂ =>
        match Fields.meetL r₁ r₂ with
        | some (m, E, C) => some (.str (m.append (r₂.removeAll r₁.labels)), E, C)
        | none => none
    | .sig x, .sig y =>
        match ASig.structEqs 0 x.nf y.nf with
        | some E => some (.sig x, E, [])
        | none => none
    | .fct n s x, .fct m s' x' => some (.fct n s x, [], [(.fct n s x, .fct m s' x')])
    | _, _ => none
  /-- The part of `meet r₁ r₂` on `dom r₁`, in `r₁`'s order. -/
  def Fields.meetL : Fields → Fields → Option (MeetRes Fields)
    | .nil, _ => some (.nil, [], [])
    | .cons l s r, r₂ =>
        match Fields.meetL r r₂ with
        | none => none
        | some (m, E, C) =>
          match r₂.lookup l with
          | none => some (.cons l s m, E, C)
          | some s' =>
            match Sig.meet s s' with
            | some (ms, E', C') => some (.cons l ms m, E' ++ E, C' ++ C)
            | none => none
end

/-- `meet(r₁, r₂)`: `r₁`'s labels (met with `r₂` where shared), then `r₂`'s other labels. -/
def Fields.meet (r₁ r₂ : Fields) : Option (MeetRes Fields) :=
  (Fields.meetL r₁ r₂).map fun (m, E, C) => (m.append (r₂.removeAll r₁.labels), E, C)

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

/-! ## Join (spec §3/§4, raw) -/

/-- `join(S₁, S₂) = ∃N. θ(meet(r₁, r₂))` with `θ` the most general solution of the meet's
equations, provided the shared functor components are equivalent under `θ`. Prefixes are
combined as in `ext`. -/
def ASig.join : ASig → ASig → Option ASig
  | .ex n₁ (.str r₁), .ex n₂ (.str r₂) =>
      match Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) with
      | none => none
      | some (m, E, C) =>
        match unifyD (n₁ + n₂) E with
        | none => none
        | some θ =>
          if C.all fun (F₁, F₂) => Sig.beq (F₁.subst θ).sorted (F₂.subst θ).sorted
          then some (.ex (n₁ + n₂) (.str (m.subst θ)))
          else none
  | _, _ => none

end RowModules
