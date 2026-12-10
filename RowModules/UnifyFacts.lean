import RowModules.Join

/-!
# Correctness of the unifier (step 4b.2)

For `unify N E = some θ`:
* **sound**: θ unifies E;
* **rigid**: θ is the identity on rigid variables (`≥ N`);
* **most general**: every unifier ρ of E factors through θ, as `ρ = θ ; ρ` pointwise.

**Complete**: if E has a unifier ρ that maps rigid variables injectively to variables, then
`unify N E` succeeds. (Matching and the glb argument only produce such ρ: rigid variables are
the outer context, which subtyping shifts but never instantiates.)

Also: composition of substitutions on signatures (needed by the join proofs).
-/

namespace RowModules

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

end RowModules
