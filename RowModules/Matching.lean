import RowModules.JoinFacts

/-!
# Matching with unrooted variables (step 4b.4; spec §7.3, M1)

`ASig.subCheck (∃k.Σ) (∃n.Σ')` decides `∃k.Σ ≤ ∃n.Σ'` and computes the witnesses for the `n`
target variables, **whether or not they are rooted**. All `n` variables are flexible in one
unification problem. A rooted `α` gets its witness from the equation that `[= τ] ≤ [= α]` emits,
so step 1 of spec §7.3 (lookup) is a special case of step 2 and needs no separate code.

Combined context: the `n` target variables at `0 … n-1`, then the source context (the `k`
source variables and the outer context) shifted by `n`.

Results (target in the first-order fragment `Sig.FO`; the source is arbitrary):
* **soundness** `ASig.subCheck_sound`: a computed witness really proves `ASub`;
* **completeness** `ASig.subCheck_complete`: if `ASub` holds, the check succeeds;
* **unique witnesses** `Sub.witness_unique`: any two witnesses agree on every variable that
  occurs in the target. With no core subtyping, matching is deterministic.
-/

namespace RowModules

/-! ## Equations of a subtyping problem -/

mutual
  /-- The equations under which `s ≤ t` holds (width/depth on records, equality on types).
  `none` if the shapes do not fit. Defined on first-order targets only. -/
  def Sig.subEqs : Sig → Sig → Option (List Eqn)
    | .val a, .val b => some [(a, b)]
    | .typ a, .typ b => some [(a, b)]
    | .str r, .str r' => Fields.subEqs r r'
    | _, _ => none
  def Fields.subEqs (r : Fields) : Fields → Option (List Eqn)
    | .nil => some []
    | .cons l t rest =>
        match r.lookup l, Fields.subEqs r rest with
        | some s, some E => (Sig.subEqs s t).map (· ++ E)
        | _, _ => none
end

/-- Undo the shift by `n` (the `n` target variables are mapped to an arbitrary type). -/
def Subst.unshift (n : Nat) : Subst := fun i => if i < n then .int else .var (i - n)

/-- `∃k.Σ ≤ ∃n.Σ'`: the witnesses for the `n` variables, if any. -/
def ASig.subCheck : ASig → ASig → Option (Nat → Ty)
  | .ex k s, .ex n t =>
      match Sig.subEqs (s.subst (Subst.shiftBy n)) (t.subst (Subst.liftShift n k)) with
      | none => none
      | some E => (unify n E).map fun θ i => (θ i).subst (Subst.unshift n)

/-! ## Soundness of the equations -/

mutual
  theorem Sig.subEqs_sound : ∀ (s t : Sig) (E : List Eqn) (θ : Subst),
      Sig.subEqs s t = some E → Unifies θ E → Sub (s.subst θ) (t.subst θ)
    | .val a, .val b, E, θ, h, hu => by
        simp [Sig.subEqs] at h; subst h
        simp only [Sig.subst, (Unifies.cons.mp hu).1]; exact .val
    | .typ a, .typ b, E, θ, h, hu => by
        simp [Sig.subEqs] at h; subst h
        simp only [Sig.subst, (Unifies.cons.mp hu).1]; exact .typ
    | .str r, .str r', E, θ, h, hu => by
        simp only [Sig.subEqs] at h
        exact .str (Fields.subEqs_sound r r' E θ h hu)
    | .val _, .typ _, _, _, h, _ | .val _, .str _, _, _, h, _ | .val _, .sig _, _, _, h, _
    | .val _, .fct _ _ _, _, _, h, _ | .typ _, .val _, _, _, h, _ | .typ _, .str _, _, _, h, _
    | .typ _, .sig _, _, _, h, _ | .typ _, .fct _ _ _, _, _, h, _ | .str _, .val _, _, _, h, _
    | .str _, .typ _, _, _, h, _ | .str _, .sig _, _, _, h, _ | .str _, .fct _ _ _, _, _, h, _
    | .sig _, _, _, _, h, _ | .fct _ _ _, _, _, _, h, _ => by
        simp [Sig.subEqs] at h
  theorem Fields.subEqs_sound : ∀ (r r' : Fields) (E : List Eqn) (θ : Subst),
      Fields.subEqs r r' = some E → Unifies θ E → FSub (r.subst θ) (r'.subst θ)
    | _, .nil, _, _, _, _ => .nil
    | r, .cons l t rest, E, θ, h, hu => by
        simp only [Fields.subEqs] at h
        cases hl : r.lookup l with
        | none => simp [hl] at h
        | some s =>
          cases hr : Fields.subEqs r rest with
          | none => simp [hl, hr] at h
          | some E₀ =>
            simp only [hl, hr] at h
            obtain ⟨E', hs, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨hu', hu₀⟩ := Unifies.append.mp hu
            simp only [Fields.subst]
            exact .cons (by rw [Fields.lookup_subst, hl]; rfl) (Sig.subEqs_sound s t E' θ hs hu')
              (Fields.subEqs_sound r rest E₀ θ hr hu₀)
end

/-! ## Completeness of the equations -/

mutual
  theorem Sig.subEqs_complete : ∀ (s t : Sig) (ρ : Subst), t.FO →
      Sub (s.subst ρ) (t.subst ρ) → ∃ E, Sig.subEqs s t = some E ∧ Unifies ρ E
    | s, .val b, ρ, _, h => by
        simp only [Sig.subst] at h
        have e := Sub.inv_val h
        cases s with
        | val a =>
            simp only [Sig.subst, Sig.val.injEq] at e
            exact ⟨_, rfl, Unifies.cons.mpr ⟨e, fun _ h => by simp at h⟩⟩
        | _ => simp [Sig.subst] at e
    | s, .typ b, ρ, _, h => by
        simp only [Sig.subst] at h
        have e := Sub.inv_typ h
        cases s with
        | typ a =>
            simp only [Sig.subst, Sig.typ.injEq] at e
            exact ⟨_, rfl, Unifies.cons.mpr ⟨e, fun _ h => by simp at h⟩⟩
        | _ => simp [Sig.subst] at e
    | s, .str r', ρ, f, h => by
        simp only [Sig.subst] at h
        obtain ⟨σ, e, g⟩ := Sub.inv_str h
        cases s with
        | str r =>
            simp only [Sig.subst, Sig.str.injEq] at e; subst e
            exact Fields.subEqs_complete r r' ρ f g
        | _ => simp [Sig.subst] at e
    | _, .sig _, _, f, _ => f.elim
    | _, .fct _ _ _, _, f, _ => f.elim
  theorem Fields.subEqs_complete : ∀ (r r' : Fields) (ρ : Subst), r'.FO →
      FSub (r.subst ρ) (r'.subst ρ) → ∃ E, Fields.subEqs r r' = some E ∧ Unifies ρ E
    | _, .nil, _, _, _ => ⟨[], rfl, fun _ h => by simp at h⟩
    | r, .cons l t rest, ρ, f, h => by
        simp only [Fields.subst] at h
        obtain ⟨x, hx, hsub⟩ := FSub.inv h (Fields.head_mem _ _ _)
        rw [Fields.lookup_subst] at hx
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
        obtain ⟨E', hE', hu'⟩ := Sig.subEqs_complete s t ρ f.1 hsub
        obtain ⟨E₀, hE₀, hu₀⟩ := Fields.subEqs_complete r rest ρ f.2 h.tail
        exact ⟨E' ++ E₀, by simp [Fields.subEqs, hs, hE₀, hE'],
          Unifies.append.mpr ⟨hu', hu₀⟩⟩
end

/-! ## Subtyping into a first-order target is stable under substitution -/

mutual
  theorem Sub.subst_FO : ∀ (t s : Sig) (u : Subst), t.FO → Sub s t → Sub (s.subst u) (t.subst u)
    | .val _, s, u, _, h => by rw [Sub.inv_val h]; exact .val
    | .typ _, s, u, _, h => by rw [Sub.inv_typ h]; exact .typ
    | .str r', s, u, f, h => by
        obtain ⟨r, rfl, g⟩ := Sub.inv_str h
        exact .str (FSub.subst_FO r' r u f g)
    | .sig _, _, _, f, _ => f.elim
    | .fct _ _ _, _, _, f, _ => f.elim
  theorem FSub.subst_FO : ∀ (r' r : Fields) (u : Subst), r'.FO → FSub r r' →
      FSub (r.subst u) (r'.subst u)
    | .nil, _, _, _, _ => .nil
    | .cons l t rest, r, u, f, h => by
        obtain ⟨s, hs, hsub⟩ := FSub.inv h (Fields.head_mem _ _ _)
        exact .cons (by rw [Fields.lookup_subst, hs]; rfl) (Sub.subst_FO t s u f.1 hsub)
          (FSub.subst_FO rest r u f.2 h.tail)
end

/-! ## M1 -/

theorem Subst.shiftBy_unshift (n : Nat) (i : Nat) :
    (Subst.shiftBy n).comp (Subst.unshift n) i = .var i := by
  simp [Subst.comp, Subst.shiftBy, Subst.unshift, Ty.subst]

/-- **M1, soundness.** -/
theorem ASig.subCheck_sound {k n : Nat} {s t : Sig} {ts : Nat → Ty} (f : t.FO)
    (h : ASig.subCheck (.ex k s) (.ex n t) = some ts) : ASub (.ex k s) (.ex n t) := by
  simp only [ASig.subCheck] at h
  cases hE : Sig.subEqs (s.subst (Subst.shiftBy n)) (t.subst (Subst.liftShift n k)) with
  | none => simp [hE] at h
  | some E =>
    simp only [hE] at h
    obtain ⟨θ, hθ, rfl⟩ := Option.map_eq_some_iff.mp h
    have spec := unify_spec _ _ _ hθ
    have h₁ := Sig.subEqs_sound _ _ E θ hE spec.sound
    have h₂ := Sub.subst_FO _ _ (Subst.unshift n) (Sig.FO_subst θ _ (Sig.FO_subst _ t f)) h₁
    refine .ex (fun i => (θ i).subst (Subst.unshift n)) ?_
    -- the source side: shift, then θ (identity there), then unshift is the identity
    have es : ((s.subst (Subst.shiftBy n)).subst θ).subst (Subst.unshift n) = s := by
      rw [Sig.subst_comp, Sig.subst_comp]
      conv => rhs; rw [← Sig.subst_var s]
      apply Sig.subst_ext; intro i
      simp only [Subst.comp, Subst.shiftBy, Ty.subst]
      rw [spec.rigid _ (by omega)]; simp [Ty.subst, Subst.unshift]
    -- the target side: lift-shift, θ, unshift is `inst n k ts`
    have et : ((t.subst (Subst.liftShift n k)).subst θ).subst (Subst.unshift n) =
        t.subst (Subst.inst n k fun i => (θ i).subst (Subst.unshift n)) := by
      rw [Sig.subst_comp, Sig.subst_comp]
      apply Sig.subst_ext; intro i
      simp only [Subst.comp, Subst.liftShift, Subst.inst]
      split
      · rfl
      · show ((θ (i + k)).subst (Subst.unshift n)) = _
        rw [spec.rigid (i + k) (by omega)]
        simp only [Ty.subst, Subst.unshift, show ¬ (i + k < n) by omega, ite_false]
        congr 1; omega
    rw [es, et] at h₂; exact h₂

/-- **M1, completeness.** -/
theorem ASig.subCheck_complete {k n : Nat} {s t : Sig} (f : t.FO)
    (h : ASub (.ex k s) (.ex n t)) : ∃ ts, ASig.subCheck (.ex k s) (.ex n t) = some ts := by
  cases h with | ex ts h =>
  -- the combined witness substitution
  let ρ := Subst.inst n 0 ts
  have es : (s.subst (Subst.shiftBy n)).subst ρ = s := by
    rw [Sig.subst_comp]; conv => rhs; rw [← Sig.subst_var s]
    apply Sig.subst_ext; intro i
    simp only [Subst.comp, Subst.shiftBy, Ty.subst, ρ, Subst.inst]
    split <;> first | omega | (congr 1; omega) | rfl
  have et : (t.subst (Subst.liftShift n k)).subst ρ = t.subst (Subst.inst n k ts) := by
    rw [Sig.subst_comp]; apply Sig.subst_ext; intro i
    simp only [Subst.comp, Subst.liftShift, ρ, Subst.inst]
    split
    · simp [Ty.subst, Subst.inst, *]
    · simp [Ty.subst, Subst.inst, show ¬ (i + k < n) by omega]; omega
  rw [← es, ← et] at h
  obtain ⟨E, hE, hu⟩ := Sig.subEqs_complete _ _ ρ (Sig.FO_subst _ t f) h
  have hinj : RigidInj n ρ := by
    refine ⟨fun i hi => ⟨i - n + 0, by simp [ρ, Subst.inst, show ¬ i < n by omega]⟩,
      fun i i' hi hi' e => ?_⟩
    simp only [ρ, Subst.inst, show ¬ i < n by omega, show ¬ i' < n by omega, ite_false,
      Ty.var.injEq] at e
    omega
  obtain ⟨θ, hθ⟩ := unify_complete _ _ hinj E hu
  exact ⟨fun i => (θ i).subst (Subst.unshift n), by simp [ASig.subCheck, hE, hθ]⟩

/-! ## Unique witnesses -/

theorem Ty.eq_on_fv {ρ ρ' : Subst} : ∀ {a : Ty}, a.subst ρ = a.subst ρ' → ∀ i ∈ a.fv, ρ i = ρ' i
  | .var j, h, i, hi => by simp [Ty.fv] at hi; subst hi; exact h
  | .int, _, _, hi => by simp [Ty.fv] at hi
  | .base _, _, _, hi => by simp [Ty.fv] at hi
  | .arr a b, h, i, hi => by
      simp only [Ty.subst, Ty.arr.injEq] at h
      simp only [Ty.fv, List.mem_append] at hi
      rcases hi with hi | hi
      · exact Ty.eq_on_fv h.1 i hi
      · exact Ty.eq_on_fv h.2 i hi

mutual
  /-- **M1, uniqueness.** Two witnesses for the same subtyping into a first-order target agree
  on every variable occurring in the target. -/
  theorem Sub.witness_unique : ∀ (t : Sig) (s : Sig) (ρ ρ' : Subst), t.FO →
      Sub s (t.subst ρ) → Sub s (t.subst ρ') → ∀ i ∈ t.fv, ρ i = ρ' i
    | .val a, s, ρ, ρ', _, h, h', i, hi => by
        simp only [Sig.subst] at h h'
        rw [Sub.inv_val h] at h'
        have e := Sub.inv_val h'; simp only [Sig.val.injEq] at e
        exact Ty.eq_on_fv e i hi
    | .typ a, s, ρ, ρ', _, h, h', i, hi => by
        simp only [Sig.subst] at h h'
        rw [Sub.inv_typ h] at h'
        have e := Sub.inv_typ h'; simp only [Sig.typ.injEq] at e
        exact Ty.eq_on_fv e i hi
    | .str r', s, ρ, ρ', f, h, h', i, hi => by
        simp only [Sig.subst] at h h'
        obtain ⟨r, rfl, g⟩ := Sub.inv_str h
        obtain ⟨_, e, g'⟩ := Sub.inv_str h'
        simp only [Sig.str.injEq] at e; subst e
        exact FSub.witness_unique r' r ρ ρ' f g g' i hi
    | .sig _, _, _, _, f, _, _, _, _ => f.elim
    | .fct _ _ _, _, _, _, f, _, _, _, _ => f.elim
  theorem FSub.witness_unique : ∀ (r' r : Fields) (ρ ρ' : Subst), r'.FO →
      FSub r (r'.subst ρ) → FSub r (r'.subst ρ') → ∀ i ∈ r'.fv, ρ i = ρ' i
    | .nil, _, _, _, _, _, _, i, hi => by simp [Fields.fv] at hi
    | .cons l t rest, r, ρ, ρ', f, h, h', i, hi => by
        simp only [Fields.subst] at h h'
        simp only [Fields.fv, List.mem_append] at hi
        rcases hi with hi | hi
        · obtain ⟨x, hx, hs⟩ := FSub.inv h (Fields.head_mem _ _ _)
          obtain ⟨x', hx', hs'⟩ := FSub.inv h' (Fields.head_mem _ _ _)
          rw [hx] at hx'; cases hx'
          exact Sub.witness_unique t x ρ ρ' f.1 hs hs' i hi
        · exact FSub.witness_unique rest r ρ ρ' f.2 h.tail h'.tail i hi
end

/-! ## Tests (the prototype's matching examples) -/

namespace MatchingTests

def rec (xs : List (Label × Sig)) : Sig := .str (Fields.ofList xs)
def v (i : Nat) : Ty := .var i

-- `COUNTER − t`: `∃a. {zero : [a], incr : [a → a], get : [a → int]}`; `a` is unrooted. -/
def counterNoT : ASig := .ex 1 (rec [("zero", .val (v 0)), ("incr", .val (.arr (v 0) (v 0))),
  ("get", .val (.arr (v 0) .int))])

def impl (zeroTy : Ty) : ASig := .ex 0 (rec [("t", .typ .int), ("zero", .val zeroTy),
  ("incr", .val (.arr .int .int)), ("get", .val (.arr .int .int))])

-- E1: the witness for the unrooted `a` is found (`int`).
#guard ((ASig.subCheck (impl .int) counterNoT).map (· 0)) == some .int
-- E1: an inconsistent implementation is rejected.
#guard ((ASig.subCheck (impl (.base "bool")) counterNoT).map (· 0)) == none
-- A rooted variable is solved by the same mechanism.
#guard ((ASig.subCheck (.ex 0 (rec [("t", .typ .int), ("x", .val .int)]))
    (.ex 1 (rec [("t", .typ (v 0))]))).map (· 0)) == some .int
-- Abstract source: `∃b.{t = b, x : b} ≤ ∃a.{x : a}` with witness `b` (index 0 of the source).
#guard ((ASig.subCheck (.ex 1 (rec [("t", .typ (v 0)), ("x", .val (v 0))]))
    (.ex 1 (rec [("x", .val (v 0))]))).map (· 0)) == some (.var 0)
-- The source's abstract type cannot be equated with `int`.
#guard ((ASig.subCheck (.ex 1 (rec [("x", .val (v 0))]))
    (.ex 0 (rec [("x", .val .int)]))).isSome) == false

end MatchingTests

end RowModules
