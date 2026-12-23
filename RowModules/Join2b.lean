import RowModules.Join2

/-!
# Join with row sharing, stage 2b (spec §5.2) and J1

    join(∃ks₁.{r₁}, ∃ks₂.{r₂}) = nf(∃ks. σ(meet(r₁, r₂)))

The operands' prefixes, now including `∃`-bound rows, are flexible. The meet and the row solver
work in the context `ks₂ ++ ks₁ ++ Γ` and draw fresh rows from above Γ, so a fresh row never
meets an operand's variable and their number needs no bound. The result's prefix is
`fresh(B) ++ ks₂ ++ ks₁` (`joinOut` moves the variables there; unused ones are collected by `nf`).

**The meet** (`Sig2.meetB`) follows §5.2's tail table: a flexible tail absorbs the other side's
extra fields, with a fresh tail unless the other side's tail is rigid. Besides the type equations
and the component checks, it emits:
* *absorption requests* `(ρ, K, t)` and *row equations* `r₁ ≐ r₂` (from shared `[= r]`), the
  input of the row solver;
* *tail obligations* `(R, k)`: the meet row `R` must, after the solution σ, contain every field
  that σ puts behind the operand's tail `k`, and end in the same tail. These are exactly what
  J1 needs at a record.

**The solver** (`solveRowsB`) is Rémy's row unification. It skips an equation it has already
queued or solved, so it runs at most one step per pair of input rows and one per request;
`solveRows` gives it that much fuel, and `Join2bFuel.lean` proves that more changes nothing. Sharing is exact (§5.2, decided
2026-12-12): a request `(ρ, K, t)` is the equation `ρ ≐ (K ; t)`, and a lacks violation makes the
join undefined. It is not trusted: the join checks
its result (type equations by `unifyD`, component checks by `nf` equality, tail obligations,
and the lacks constraints of every row witness). So **J1** (`ASig2.joinB_sub`) holds whatever
the solver returns; the solver matters only for when the join is defined.

**K2 for the join.** When neither prefix binds a row, `joinB` is the stage 2a join, `join`.
-/

namespace RowModules

/-! ## The meet with flexible rows -/

/-- What the 2b meet emits besides the meet itself. -/
structure MeetOut where
  /-- Type equations (under binders). -/
  eqs : List DEqn := []
  /-- Pairs whose normal forms must agree after the solution (functors, `[= Ξ]`, `[= r]`). -/
  checks : List (Sig2 × Sig2) := []
  /-- Tail obligations `(R, k)`. -/
  obls : List (Row2 × Nat) := []
  /-- Absorption requests `(ρ, K, t)`: ρ should become `(K' ; t)` for the part `K'` of `K` it
  may contain. -/
  absorb : List (Nat × List (Label × Sig2) × Option Nat) := []
  /-- Exact row equations (shared row components). -/
  roweqs : List (Row2 × Row2) := []

def MeetOut.app (a b : MeetOut) : MeetOut :=
  ⟨a.eqs ++ b.eqs, a.checks ++ b.checks, a.obls ++ b.obls, a.absorb ++ b.absorb,
    a.roweqs ++ b.roweqs⟩

/-- The tail of a record meet (§5.2's table). Returns the tail, the absorption requests and the
next fresh index. `flex k`: `k` is a flexible row. -/
def meetTail (Γ : Ctx2) (flex : Nat → Bool) (c : Nat) (K₁ K₂ : List Label)
    (k₁ k₂ : List (Label × Sig2)) :
    Option Nat → Option Nat → Option (Option Nat × List (Nat × List (Label × Sig2) × Option Nat) × Nat)
  | none, none => some (none, [], c)
  | some k, none =>
      if flex k then some (some c, [(k, k₂, some c)], c + 1)
      else if Ctx2.lacksB Γ k K₂ then some (some k, [], c) else none
  | none, some k =>
      if flex k then some (some c, [(k, k₁, some c)], c + 1)
      else if Ctx2.lacksB Γ k K₁ then some (some k, [], c) else none
  | some k, some k' =>
      match flex k, flex k' with
      | true, true => some (some c, [(k, k₂, some c), (k', k₁, some c)], c + 1)
      | true, false => if Ctx2.lacksB Γ k' K₁ then some (some k', [(k, k₂, some k')], c) else none
      | false, true => if Ctx2.lacksB Γ k K₂ then some (some k, [(k', k₁, some k)], c) else none
      | false, false =>
          if k = k' ∧ Ctx2.lacksB Γ k (K₁ ++ K₂) then some (some k, [], c) else none

mutual
  /-- The meet (§5.2) with flexible rows, threading the next fresh row index. -/
  def Sig2.meetB (Γ : Ctx2) (flex : Nat → Bool) (c : Nat) :
      Sig2 → Sig2 → Option (Sig2 × MeetOut × Nat)
    | .val a, .val b => some (.val a, ⟨[(a, b, 0)], [], [], [], []⟩, c)
    | .typ a, .typ b => some (.typ a, ⟨[(a, b, 0)], [], [], [], []⟩, c)
    | .str r₁, .str r₂ =>
        match Row2.meetLB Γ flex c r₁ r₂ with
        | some (fs, o, c₁) =>
            match meetTail Γ flex c₁ (r₁.labels.filter (· ∉ r₂.labels))
                (r₂.labels.filter (· ∉ r₁.labels)) (r₁.fields.filter (·.1 ∉ r₂.labels))
                (r₂.fields.filter (·.1 ∉ r₁.labels)) r₁.tailVar r₂.tailVar with
            | some (t, A, c₂) =>
                let R := Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t
                let O : List (Row2 × Nat) := (r₁.tailVar.toList ++ r₂.tailVar.toList).map fun k => (R, k)
                some (.str R, o.app ⟨[], [], O, A, []⟩, c₂)
            | none => none
        | none => none
    | s₁@(.sig _), s₂@(.sig _) =>
        some (s₁, ⟨(Sig2.structEqs 0 s₁.nf s₂.nf).getD [], [(s₁, s₂)], [], [], []⟩, c)
    | s₁@(.rcomp r₁), s₂@(.rcomp r₂) =>
        some (s₁, ⟨(Sig2.structEqs 0 s₁.nf s₂.nf).getD [], [(s₁, s₂)], [], [], [(r₁, r₂)]⟩, c)
    | s₁@(.fct _ _ _), s₂@(.fct _ _ _) => some (s₁, ⟨[], [(s₁, s₂)], [], [], []⟩, c)
    | _, _ => none
  /-- The part of the meet on the left row's fields, through nested tails, in order. -/
  def Row2.meetLB (Γ : Ctx2) (flex : Nat → Bool) (c : Nat) :
      Row2 → Row2 → Option (List (Label × Sig2) × MeetOut × Nat)
    | .nil, _ => some ([], ⟨[], [], [], [], []⟩, c)
    | .cons l s r, r₂ =>
        match Row2.meetLB Γ flex c r r₂ with
        | none => none
        | some (m, o, c₁) =>
          match r₂.lookup l with
          | none => some ((l, s) :: m, o, c₁)
          | some s' =>
            match Sig2.meetB Γ flex c₁ s s' with
            | some (ms, o', c₂) => some ((l, ms) :: m, o'.app o, c₂)
            | none => none
    | .tail (.var _), _ => some ([], ⟨[], [], [], [], []⟩, c)
    | .tail (.nest r), r₂ => Row2.meetLB Γ flex c r r₂
end

/-! ## The meet is below both sides, under any solution that passes the checks -/

/-- Tail obligation, decidably. Components are compared by normal form, so the check does not
depend on field order inside them (2026-12-16: comparing them syntactically made the join
depend on field order, see `Join2bTests.lean`). -/
def oblB (σ : Subst2) (o : Row2 × Nat) : Bool :=
  (σ.row o.2).fields.all (fun p => (o.1.subst σ).fields.any fun q =>
      decide (q.1 = p.1) && decide (q.2.nf = p.2.nf)) &&
    ((σ.row o.2).tailVar.isNone || (σ.row o.2).tailVar == (o.1.subst σ).tailVar)

/-- Tail obligation `(R, k)` under σ: each field σ puts behind tail `k` has a field of `R` with
the same label and normal form, and the tails agree. -/
def OblOk (σ : Subst2) (o : Row2 × Nat) : Prop :=
  (∀ p ∈ (σ.row o.2).fields, ∃ q ∈ (o.1.subst σ).fields, q.1 = p.1 ∧ q.2.nf = p.2.nf) ∧
    ((σ.row o.2).tailVar = none ∨ (σ.row o.2).tailVar = (o.1.subst σ).tailVar)

theorem oblB_sound {σ : Subst2} {o : Row2 × Nat} (h : oblB σ o = true) : OblOk σ o := by
  simp only [oblB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  exact ⟨fun p hp => by obtain ⟨q, hq, e₁, e₂⟩ := h.1 p hp; exact ⟨q, hq, e₁, e₂⟩, h.2⟩

mutual
  theorem Sig2.meetB_lower {Γ Γ' Δ : Ctx2} {flex : Nat → Bool} {σ : Subst2} :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        s₂.WF Δ → Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → DHolds σ.ty o.eqs →
        Checks2 σ o.checks → (∀ x ∈ o.obls, OblOk σ x) →
        Sub2 Γ' (m.subst σ) (s₁.subst σ) ∧ Sub2 Γ' (m.subst σ) (s₂.subst σ)
    | c, .val a, .val b, m, o, c', _, h, hu, _, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have e := DHolds.single0.mp hu
        refine ⟨Sub2.refl _ _, ?_⟩
        simp only [Sig2.subst] at e ⊢
        rw [e]; exact Sub2.refl _ _
    | c, .typ a, .typ b, m, o, c', _, h, hu, _, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have e := DHolds.single0.mp hu
        refine ⟨Sub2.refl _ _, ?_⟩
        simp only [Sig2.subst] at e ⊢
        rw [e]; exact Sub2.refl _ _
    | c, .str r₁, .str r₂, m, o, c', hw, h, hu, hc, ho => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ _
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨⟨hnd, -⟩, -, hrw⟩ := hw
            generalize hR : Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t = R at ho
            have hu₀ : DHolds σ.ty o₀.eqs := (DHolds.append.mp hu).1
            have hc₀ : Checks2 σ o₀.checks := (Checks2.append_iff.mp hc).1
            have ho₀ : ∀ x ∈ o₀.obls, OblOk σ x := fun x hx =>
              ho x (List.mem_append_left _ hx)
            have hoR : ∀ k, (r₁.tailVar = some k ∨ r₂.tailVar = some k) → OblOk σ (R, k) :=
              fun k hk => ho _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, by
                rcases hk with hk | hk <;> simp [hk], rfl⟩))
            have key := Row2.meetLB_lower (Γ' := Γ') c r₁ r₂ fs o₀ c₁ hnd hrw hm hu₀ hc₀ ho₀
            have memR : ∀ q ∈ fs ++ r₂.fields.filter (·.1 ∉ r₁.labels),
                (q.1, q.2.subst σ) ∈ (R.subst σ).fields := by
              intro q hq
              rw [Row2.subst_fields, ← hR, Row2.ofFlat_fields]
              exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
            have side : ∀ r : Row2, (∀ k, r.tailVar = some k → OblOk σ (R, k)) →
                (∀ p ∈ r.fields, ∃ s₁, (p.1, s₁) ∈ (R.subst σ).fields ∧
                  Sub2 Γ' s₁ (p.2.subst σ)) →
                Sub2 Γ' (.str (R.subst σ)) (.str (r.subst σ)) := by
              intro r hob hf
              obtain ⟨n, g⟩ := FSubH.of_all (Γ := Γ') (r := R.subst σ) (r.subst σ).fields (by
                intro p hp
                rw [Row2.subst_fields] at hp
                rcases List.mem_append.mp hp with hp | hp
                · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
                  exact hf q hq
                · cases htv : r.tailVar with
                  | none => simp [htv] at hp
                  | some k =>
                      simp only [htv] at hp
                      obtain ⟨q, hq, e₁, e₂⟩ := (hob k htv).1 p hp
                      exact ⟨q.2, e₁ ▸ hq, Sub2.of_nf_eq e₂⟩)
              refine ⟨n + 1, .str g ?_⟩
              simp only [Row2.TailLe]
              rw [Row2.subst_tailVar σ r]
              cases htv : r.tailVar with
              | none => exact Or.inl rfl
              | some k => exact (hob k htv).2
            refine ⟨side r₁ (fun k hk => hoR k (Or.inl hk)) ?_,
              side r₂ (fun k hk => hoR k (Or.inr hk)) ?_⟩
            · intro p hp
              obtain ⟨s₀, hm₀, h₁, -⟩ := key p.1 p.2 hp
              exact ⟨s₀.subst σ, memR (p.1, s₀) (List.mem_append_left _ hm₀), h₁⟩
            · intro p hp
              by_cases hl : p.1 ∈ r₁.labels
              · obtain ⟨⟨l₁, s⟩, hm₁, e⟩ := List.mem_map.mp hl
                simp only at e
                obtain ⟨s₀, hm₀, -, h₂⟩ := key l₁ s hm₁
                refine ⟨s₀.subst σ, e ▸ memR (l₁, s₀) (List.mem_append_left _ hm₀), ?_⟩
                exact h₂ p.2 (e ▸ Row2.lookup_of_mem hnd hp)
              · exact ⟨p.2.subst σ, memR p (List.mem_append_right _
                  (List.mem_filter.mpr ⟨hp, by simpa using hl⟩)), Sub2.refl _ _⟩
          · cases h
        · cases h
    | c, .sig x, .sig y, m, o, c', _, h, _, hc, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Sub2.refl _ _, Sub2.of_nf_eq (hc _ (List.mem_singleton_self _))⟩
    | c, .rcomp r, .rcomp r', m, o, c', _, h, _, hc, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Sub2.refl _ _, Sub2.of_nf_eq (hc _ (List.mem_singleton_self _))⟩
    | c, .fct ks s x, .fct ks' s' x', m, o, c', _, h, _, hc, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨Sub2.refl _ _, Sub2.of_nf_eq (hc _ (List.mem_singleton_self _))⟩
    | _, .val _, .typ _, _, _, _, _, h, _, _, _ | _, .val _, .str _, _, _, _, _, h, _, _, _
    | _, .val _, .sig _, _, _, _, _, h, _, _, _ | _, .val _, .rcomp _, _, _, _, _, h, _, _, _
    | _, .val _, .fct _ _ _, _, _, _, _, h, _, _, _ | _, .typ _, .val _, _, _, _, _, h, _, _, _
    | _, .typ _, .str _, _, _, _, _, h, _, _, _ | _, .typ _, .sig _, _, _, _, _, h, _, _, _
    | _, .typ _, .rcomp _, _, _, _, _, h, _, _, _ | _, .typ _, .fct _ _ _, _, _, _, _, h, _, _, _
    | _, .str _, .val _, _, _, _, _, h, _, _, _ | _, .str _, .typ _, _, _, _, _, h, _, _, _
    | _, .str _, .sig _, _, _, _, _, h, _, _, _ | _, .str _, .rcomp _, _, _, _, _, h, _, _, _
    | _, .str _, .fct _ _ _, _, _, _, _, h, _, _, _ | _, .sig _, .val _, _, _, _, _, h, _, _, _
    | _, .sig _, .typ _, _, _, _, _, h, _, _, _ | _, .sig _, .str _, _, _, _, _, h, _, _, _
    | _, .sig _, .rcomp _, _, _, _, _, h, _, _, _ | _, .sig _, .fct _ _ _, _, _, _, _, h, _, _, _
    | _, .rcomp _, .val _, _, _, _, _, h, _, _, _ | _, .rcomp _, .typ _, _, _, _, _, h, _, _, _
    | _, .rcomp _, .str _, _, _, _, _, h, _, _, _ | _, .rcomp _, .sig _, _, _, _, _, h, _, _, _
    | _, .rcomp _, .fct _ _ _, _, _, _, _, h, _, _, _ | _, .fct _ _ _, .val _, _, _, _, _, h, _, _, _
    | _, .fct _ _ _, .typ _, _, _, _, _, h, _, _, _ | _, .fct _ _ _, .str _, _, _, _, _, h, _, _, _
    | _, .fct _ _ _, .sig _, _, _, _, _, h, _, _, _
    | _, .fct _ _ _, .rcomp _, _, _, _, _, h, _, _, _ => by
        simp [Sig2.meetB] at h
  /-- Each field of the left row has a field in the meet below it, and below the right row's
  field with the same label. -/
  theorem Row2.meetLB_lower {Γ Γ' Δ : Ctx2} {flex : Nat → Bool} {σ : Subst2} :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        r₂.labels.Nodup → r₂.WF Δ → Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
        DHolds σ.ty o.eqs → Checks2 σ o.checks → (∀ x ∈ o.obls, OblOk σ x) →
        ∀ l s, (l, s) ∈ r₁.fields → ∃ s₀, (l, s₀) ∈ fs ∧
          Sub2 Γ' (s₀.subst σ) (s.subst σ) ∧
          ∀ s', r₂.lookup l = some s' → Sub2 Γ' (s₀.subst σ) (s'.subst σ)
    | _, .nil, _, _, _, _, _, _, _, _, _, _, l, s, hm => by simp [Row2.fields] at hm
    | c, .cons k s r, r₂, fs, o, c', hnd, hw, h, hu, hc, ho, l, s₁, hm => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rcases hm with ⟨rfl, rfl⟩ | hm
            · exact ⟨_, by simp, Sub2.refl _ _, fun c' h' => by rw [hl] at h'; cases h'⟩
            · obtain ⟨s₀, h₀, h₁, h₂⟩ := Row2.meetLB_lower c r r₂ m _ _ hnd hw hr hu hc ho l s₁ hm
              exact ⟨s₀, by simp [h₀], h₁, h₂⟩
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hu', hu₀⟩ := DHolds.append.mp hu
              obtain ⟨hc', hc₀⟩ := Checks2.append_iff.mp hc
              have ho' : ∀ x ∈ o'.obls, OblOk σ x := fun x hx => ho x (List.mem_append_left _ hx)
              have ho₀ : ∀ x ∈ o₀.obls, OblOk σ x := fun x hx => ho x (List.mem_append_right _ hx)
              rcases hm with ⟨rfl, rfl⟩ | hm
              · obtain ⟨h₁, h₂⟩ := Sig2.meetB_lower (Γ' := Γ') _ _ s' ms o' c₂
                  (Row2.WF_of_mem hw (List.mem_of_lookup hl)) hms hu' hc' ho'
                exact ⟨ms, by simp, h₁, fun c' h' => by rw [hl] at h'; cases h'; exact h₂⟩
              · obtain ⟨s₀, h₀, h₁, h₂⟩ :=
                  Row2.meetLB_lower c r r₂ m o₀ c₁ hnd hw hr hu₀ hc₀ ho₀ l s₁ hm
                exact ⟨s₀, by simp [h₀], h₁, h₂⟩
            · cases h
    | _, .tail (.var _), _, _, _, _, _, _, _, _, _, _, l, s, hm => by
        simp [Row2.fields, Tail2.fields] at hm
    | c, .tail (.nest r), r₂, fs, o, c', hnd, hw, h, hu, hc, ho, l, s, hm => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_lower c r r₂ fs o c' hnd hw h hu hc ho l s
          (by simpa [Row2.fields, Tail2.fields] using hm)
end

/-! ## The row solver (Rémy), not trusted -/

instance : DecidableEq Row2 := fun a b => decidable_of_iff (Sig2.str a = Sig2.str b) (by simp)

/-- Row bindings `ρ ↦ (K ; t)`. -/
abbrev RBind := List (Nat × List (Label × Sig2) × Option Nat)

/-- Follow the bindings from a tail. -/
def resolveR (φ : RBind) : Nat → List (Label × Sig2) → Option Nat → List (Label × Sig2) × Option Nat
  | 0, fs, t => (fs, t)
  | _ + 1, fs, none => (fs, none)
  | f + 1, fs, some v =>
      match φ.lookup v with
      | some (fs', t') => resolveR φ f (fs ++ fs') t'
      | none => (fs, some v)

def RBind.resolve (φ : RBind) (fs : List (Label × Sig2)) (t : Option Nat) :
    List (Label × Sig2) × Option Nat :=
  resolveR φ (φ.length + 1) fs t

/-- Unify `(F₁ ; t₁) ≐ (F₂ ; t₂)` over the flexible rows (one tail per record, D4). Returns the
new bindings, the component pairs at shared labels, and the next fresh index. -/
def unifyRowsB (flex : Nat → Bool) (φ : RBind) (c : Nat)
    (a b : List (Label × Sig2) × Option Nat) : Option (RBind × List (Sig2 × Sig2) × Nat) :=
  let (f₁, t₁) := φ.resolve a.1 a.2
  let (f₂, t₂) := φ.resolve b.1 b.2
  let pairs := f₁.filterMap fun (l, c₁) => (f₂.lookup l).map (c₁, ·)
  let d₁ := f₁.filter fun p => p.1 ∉ f₂.map Prod.fst
  let d₂ := f₂.filter fun p => p.1 ∉ f₁.map Prod.fst
  let isFlex : Option Nat → Bool := fun t => match t with | some v => flex v | none => false
  let occurs : Nat → List (Label × Sig2) → Option Nat → Bool := fun v k t =>
    k.any (fun p => v ∈ p.2.rowFv) || t == some v
  if t₁ == t₂ then
    if d₁.isEmpty && d₂.isEmpty then some (φ, pairs, c) else none
  else if isFlex t₁ then
    let v := t₁.getD 0
    if d₁.isEmpty then
      if occurs v d₂ t₂ then none else some ((v, d₂, t₂) :: φ, pairs, c)
    else if isFlex t₂ then
      let w := t₂.getD 0
      if occurs v d₂ (some c) || occurs w d₁ (some c) then none
      else some ((w, d₁, some c) :: (v, d₂, some c) :: φ, pairs, c + 1)
    else none
  else if isFlex t₂ then
    let w := t₂.getD 0
    if d₂.isEmpty then
      if occurs w d₁ t₁ then none else some ((w, d₁, t₁) :: φ, pairs, c)
    else none
  else none

mutual
  /-- The flat-sorted form: every row rebuilt from its flat view, fields sorted by label,
  recursively (also under binders). Two signatures have the same flat-sorted form when they
  are equal up to field order and tail nesting: flat-view equality, which defines sharing
  (J4 2b, decided 2026-12-12). -/
  def Sig2.flatSort : Sig2 → Sig2
    | .val t => .val t
    | .typ t => .typ t
    | .sig x => .sig x.flatSort
    | .str r => .str (Row2.ofFlat (sortF r.fsFields) r.tailVar)
    | .rcomp r => .rcomp (Row2.ofFlat (sortF r.fsFields) r.tailVar)
    | .fct ks s x => .fct ks s.flatSort x.flatSort
  def ASig2.flatSort : ASig2 → ASig2
    | .ex ks s => .ex ks s.flatSort
  /-- The flat view's fields, each flat-sorted. -/
  def Row2.fsFields : Row2 → List (Label × Sig2)
    | .nil => []
    | .cons l s r => (l, s.flatSort) :: r.fsFields
    | .tail t => t.fsFields
  def Tail2.fsFields : Tail2 → List (Label × Sig2)
    | .var _ => []
    | .nest r => r.fsFields
end

/-- Component pairs of unified rows: rows give new row equations, the rest are kept as pairs.
The join derives their type equations (`pairEqs`) and checks them by normal form, like the
meet's component checks (2026-12-16: functor and `[= Ξ]` pairs give no row equations, so they
must be checked; the definedness exception covers them). -/
def pairWork : List (Sig2 × Sig2) → List (Row2 × Row2) × List (Sig2 × Sig2)
  | [] => ([], [])
  | (a, b) :: ps =>
      let (Q, P) := pairWork ps
      match a, b with
      | .str r₁, .str r₂ => ((r₁, r₂) :: Q, P)
      | .rcomp r₁, .rcomp r₂ => ((r₁, r₂) :: Q, P)
      | _, _ => (Q, (a, b) :: P)

/-- The type equations of the solver's component pairs (positional, on flat-sorted forms). -/
def pairEqs (P : List (Sig2 × Sig2)) : List DEqn :=
  P.flatMap fun q => (Sig2.structEqs 0 q.1.flatSort q.2.flatSort).getD []

/-- Queue the row equations `es` in front of `Q`, skipping those already queued or solved (`D`).
A solved equation stays solved as the bindings grow, so skipping it loses nothing; it bounds
the run by the number of row pairs. -/
def pushNew (D : List (Row2 × Row2)) : List (Row2 × Row2) → List (Row2 × Row2) → List (Row2 × Row2)
  | [], Q => Q
  | e :: es, Q =>
      let Q' := pushNew D es Q
      if e ∈ Q' ∨ e ∈ D then Q' else e :: Q'

/-- Solve the row equations, then the absorption requests, by Rémy's unification. Sharing is
exact (decided 2026-12-12): a request `(ρ, K, t)` is the equation `ρ ≐ (K ; t)`, so the two
views of a shared record are unified. Lacks constraints are not consulted here: the join checks
them on the result (`witFitsB`), which is complete since every unifier is an instance of the
most general one. `D`: the equations solved so far. -/
def solveRowsB (flex : Nat → Bool) :
    Nat → RBind → Nat → List (Row2 × Row2) → List (Row2 × Row2) →
      List (Nat × List (Label × Sig2) × Option Nat) → List (Sig2 × Sig2) →
        Option (RBind × List (Sig2 × Sig2) × Nat)
  | 0, _, _, _, _, _, _ => none
  | f + 1, φ, c, (r₁, r₂) :: Q, D, A, E =>
      match unifyRowsB flex φ c (r₁.fields, r₁.tailVar) (r₂.fields, r₂.tailVar) with
      | none => none
      | some (φ', ps, c') =>
          let (Q', E') := pairWork ps
          solveRowsB flex f φ' c' (pushNew ((r₁, r₂) :: D) Q' Q) ((r₁, r₂) :: D) A (E ++ E')
  | f + 1, φ, c, [], D, (v, k, t) :: A, E =>
      match unifyRowsB flex φ c ([], some v) (k, t) with
      | none => none
      | some (φ', ps, c') =>
          let (Q', E') := pairWork ps
          solveRowsB flex f φ' c' (pushNew D Q' []) D A (E ++ E')
  | _ + 1, φ, c, [], _, [], E => some (φ, E, c)

mutual
  /-- The rows of records and row components reachable through fields (not under binders):
  every row equation the solver meets is a pair of these. -/
  def Sig2.rowsIn : Sig2 → List Row2
    | .str r => r :: r.rowsInF
    | .rcomp r => r :: r.rowsInF
    | _ => []
  def Row2.rowsInF : Row2 → List Row2
    | .nil => []
    | .cons _ s r => s.rowsIn ++ r.rowsInF
    | .tail (.var _) => []
    | .tail (.nest r) => r.rowsInF
end

/-- The rows of the solver's input. -/
def solverRows (Q : List (Row2 × Row2)) (A : List (Nat × List (Label × Sig2) × Option Nat)) :
    List Row2 :=
  Q.flatMap (fun e => (Sig2.str e.1).rowsIn ++ (Sig2.str e.2).rowsIn) ++
    A.flatMap fun a => a.2.1.flatMap fun p => p.2.rowsIn

/-- The solver with its fuel: one step per row pair (each is solved at most once), one per
request, and the last. -/
def solveRows (flex : Nat → Bool) (c : Nat) (Q : List (Row2 × Row2))
    (A : List (Nat × List (Label × Sig2) × Option Nat)) : Option (RBind × List (Sig2 × Sig2) × Nat) :=
  let R := (solverRows Q A).length
  solveRowsB flex (R * R + A.length + 1) [] c (pushNew [] Q []) [] A []

/-! ## The solution as a substitution -/

/-- A row substitution from resolved rows; rigid rows stay. -/
def rowsSubst (flex : Nat → Bool) (θ : Subst) (rows : List (Nat × Row2)) : Subst2 where
  ty := θ
  row := fun v => if flex v then (match rows.lookup v with | some r => .nest r | none => .var v)
    else .var v

/-- The bindings with resolved tails. -/
def RBind.rows₀ (φ : RBind) : List (Nat × Row2) :=
  φ.map fun (v, _, _) =>
    let (fs, t) := φ.resolve [] (some v)
    (v, Row2.ofFlat fs t)

/-- Resolve the bindings: tails by `resolve`, then components by iterating
`rs ↦ rows₀[rs]` (each round substitutes into the resolved bindings, so a fixpoint `rs`
satisfies `rs = rows₀[rs]`, i.e. the solution satisfies the bindings). -/
def RBind.rows (flex : Nat → Bool) (φ : RBind) : List (Nat × Row2) :=
  (List.range (φ.length + 1)).foldl
    (fun rs _ => φ.rows₀.map fun (v, r) => (v, r.subst (rowsSubst flex Ty.var rs))) φ.rows₀

/-! ## Lacks constraints of the result -/

mutual
  /-- Labels next to tail `i` (shifted under binders). -/
  def Sig2.adj (i : Nat) : Sig2 → List Label
    | .val _ => []
    | .typ _ => []
    | .sig x => x.adj i
    | .str r => (if r.tailVar = some i then r.labels else []) ++ r.adjF i
    | .rcomp r => (if r.tailVar = some i then r.labels else []) ++ r.adjF i
    | .fct ks s x => s.adj (i + ks.length) ++ x.adj (i + ks.length)
  def ASig2.adj (i : Nat) : ASig2 → List Label
    | .ex ks s => s.adj (i + ks.length)
  def Row2.adjF (i : Nat) : Row2 → List Label
    | .nil => []
    | .cons _ s r => s.adj i ++ r.adjF i
    | .tail (.var _) => []
    | .tail (.nest r) => r.adjF i
end

/-- The kinds of the result's prefix: an unsolved row keeps its constraint and inherits those of
the rows resolving to it, their labels, and the labels next to it in the body. `solved`: the
solved rows' positions in `ks`; `sol`: each solved row's constraint and solution; `lvOf`: the
level of an unsolved row, from its position and its own level (`joinLv`). -/
def joinKinds (ks : List Kind2) (solved : List Nat) (sol : List (List Label × Tail2))
    (lvOf : Nat → Nat → Nat) (body : Sig2) : List Kind2 :=
  ks.mapIdx fun i k =>
    match k with
    | .ty => .ty
    | .row L =>
        if i ∈ solved then .row L else
        let inh := sol.flatMap fun (L', t) => if t.tailVar = some i then L' ++ t.labels else []
        .row ⟨(L.lacks ++ inh ++ body.adj i).eraseDups, lvOf i L.lv⟩

/-- The level of an unsolved row `i` of own level `n`: the least of `n` and the levels of the
solved rows whose solution mentions `i`. Each solution must fit its row's level. -/
def joinLv (sol : List (Nat × Tail2)) (i n : Nat) : Nat :=
  sol.foldr (fun e m => if i ∈ e.2.rowFv then min e.1 m else m) n

/-- The highest level of a row in `ks`: the starting level of the solver's fresh rows. -/
def maxLv (ks : List Kind2) : Nat :=
  ks.foldr (fun k m => match k with | .row K => max K.lv m | .ty => m) 0

/-! ## The join -/

def Kind2.isRowO : Option Kind2 → Bool
  | some (.row _) => true
  | _ => false

def Kind2.rowLabels : Option Kind2 → List Label
  | some (.row L) => L.lacks
  | _ => []

def Kind2.rowLv : Option Kind2 → Nat
  | some (.row L) => L.lv
  | _ => 0

/-- `joinLv` for the solved rows of `φ`: a row of `ks` has its own level, a fresh one `maxLv`. -/
def joinLvs (ks : List Kind2) (φ : RBind) (σ : Subst2) : Nat → Nat → Nat :=
  joinLv (φ.map fun e => (if e.1 < ks.length then Kind2.rowLv ks[e.1]? else maxLv ks, σ.row e.1))

/-- The left operand in the solver's context `ks₂ ++ ks₁ ++ Γ`. -/
def joinLeft (n₂ : Nat) : Nat → Nat := (· + n₂)

/-- The right operand in the solver's context. -/
def joinRight (n₁ n₂ : Nat) : Nat → Nat := fun i => if i < n₂ then i else i + n₁

/-- From the solver's context to the result's. The solver works in `ks₂ ++ ks₁ ++ Γ` (`n` binders,
`g` = |Γ|) and draws fresh rows from `n + g` on, above Γ, so they never meet the operands'
variables; the result's prefix is `fresh(B) ++ ks₂ ++ ks₁`. -/
def joinOut (n g B : Nat) : Nat → Nat := fun k => if k < n + g then k + B else k - (n + g)

/-! ## Well-formedness, decidably -/

mutual
  def Sig2.wfB (Γ : Ctx2) : Sig2 → Bool
    | .val _ => true
    | .typ _ => true
    | .sig x => x.wfB Γ
    | .str r => decide r.labels.Nodup && decide (tailLabel ∉ r.labels) &&
        (match r.tailVar with | some j => Γ.lacksB j r.labels | none => true) && r.wfB Γ
    | .rcomp r => decide r.labels.Nodup && decide (tailLabel ∉ r.labels) &&
        (match r.tailVar with | some j => Γ.lacksB j r.labels | none => true) && r.wfB Γ
    | .fct ks s x => s.rootsAllB ks && s.wfB (ks ++ Γ) && x.wfB (ks ++ Γ)
  def ASig2.wfB (Γ : Ctx2) : ASig2 → Bool
    | .ex ks s => s.rootsAllB ks && s.wfB (ks ++ Γ)
  def Row2.wfB (Γ : Ctx2) : Row2 → Bool
    | .nil => true
    | .cons _ s r => s.wfB Γ && r.wfB Γ
    | .tail t => t.wfB Γ
  def Tail2.wfB (Γ : Ctx2) : Tail2 → Bool
    | .var _ => true
    | .nest r => r.wfB Γ
end

/-- The join with flexible rows, given the bodies' rows. -/
def ASig2.joinFlex (Γ : Ctx2) (ks₁ ks₂ : List Kind2) (r₁ r₂ : Row2) : Option ASig2 :=
  let ks := ks₂ ++ ks₁
  let n := ks.length
  let g := Γ.length
  let flex : Nat → Bool := fun k => (decide (k < n) && Kind2.isRowO ks[k]?) || decide (n + g ≤ k)
  match Sig2.meetB (ks ++ Γ) flex (n + g) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) with
  | none => none
  | some (m, o, c) =>
    match solveRows flex c o.roweqs o.absorb with
    | none => none
    | some (φ, E', c') =>
      match unifyD n (o.eqs ++ pairEqs E') with
      | none => none
      | some θ =>
        let B := c' - (n + g)
        let σ := (rowsSubst flex θ ((φ.rows flex).map fun (v, r) => (v, r.subst (Subst2.ofTy θ)))).postRen
          (joinOut n g B)
        if (o.checks ++ E').all (fun p => (p.1.subst σ).nf = (p.2.subst σ).nf) &&
            o.obls.all (oblB σ) then
          let body := m.subst σ
          let ks' := joinKinds (List.replicate B (.row ⟨[], maxLv ks⟩) ++ ks) (φ.map fun e => joinOut n g B e.1)
            (φ.map fun e => (Kind2.rowLabels ks[e.1]?, σ.row e.1))
            (joinLvs ks φ σ) body
          if witFitsB (ks' ++ Γ) ks₁ (fun i => σ.row (joinLeft ks₂.length i)) &&
              witFitsB (ks' ++ Γ) ks₂ (fun i => σ.row (joinRight ks₁.length ks₂.length i)) then
            -- the result must be well-formed (user decision 2026-12-17: checked, not proved)
            if ((ASig2.ex ks' body).nf).wfB Γ then some (ASig2.ex ks' body).nf else none
          else none
        else none

/-- `join(Ξ₁, Ξ₂)` (§5.2) with row sharing. Without `∃`-bound rows, it is the stage 2a join. -/
def ASig2.joinB (Γ : Ctx2) (x y : ASig2) : Option ASig2 :=
  match x, y with
  | .ex ks₁ (.str r₁), .ex ks₂ (.str r₂) =>
      if Kind2.allTy ks₁ && Kind2.allTy ks₂ then ASig2.join Γ x y
      else ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂
  | _, _ => none

/-! ## J1 -/

theorem Ty.subst_postRen_lift (σ : Subst2) (f : Nat → Nat) (d : Nat) (t : Ty) :
    t.subst (Subst.lift (σ.postRen f).ty d) = (t.subst (Subst.lift σ.ty d)).rename (Ren.lift f d) := by
  rw [Ty.rename_eq_subst, Ty.subst_comp]
  refine Ty.subst_ext (fun i => ?_) t
  have := (Subst2.lift_postRen σ f d).1 i
  simp only [Subst2.lift, Subst2.postRen] at this
  exact this.trans (by rw [Ty.rename_eq_subst]; rfl)

theorem joinRight_renOk (ks₁ ks₂ : List Kind2) (Γ : Ctx2) :
    Ctx2.RenOk (joinRight ks₁.length ks₂.length) (ks₂ ++ Γ) (ks₂ ++ ks₁ ++ Γ) := by
  intro i k hi
  simp only [joinRight]
  split
  · rename_i h
    rw [List.getElem?_append_left h] at hi
    rw [List.append_assoc, List.getElem?_append_left h]
    exact hi
  · rename_i h
    rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append]
    rw [show i + ks₁.length - (ks₂.length + ks₁.length) = i - ks₂.length by omega]
    exact hi

theorem joinLeft_renOk (ks₁ ks₂ : List Kind2) (Γ : Ctx2) :
    Ctx2.RenOk (joinLeft ks₂.length) (ks₁ ++ Γ) (ks₂ ++ ks₁ ++ Γ) := by
  intro i k hi
  simp only [joinLeft]
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  exact hi

theorem lt_of_getElem?_eq_some {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    i < l.length := by
  rcases Nat.lt_or_ge i l.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

/-- The variables of a well-kinded signature are in scope. -/
theorem Sig2.fv_lt {Γ : Ctx2} {s : Sig2} (h : s.WK Γ) :
    (∀ i ∈ s.tyFv, i < Γ.length) ∧ (∀ j ∈ s.rowFv, j < Γ.length) := by
  obtain ⟨a, b⟩ := Sig2.WK_fv s h
  exact ⟨fun i hi => lt_of_getElem?_eq_some (a i hi),
    fun j hj => by obtain ⟨_, e⟩ := b j hj; exact lt_of_getElem?_eq_some e⟩

/-- **J1 for the join with flexible rows.** Whatever the row solver returns, a defined join is
below both operands: the checks it passes are what the meet lemma and the witnesses need. -/
theorem ASig2.joinFlex_sub {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {z : ASig2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hy : (Sig2.str r₂).WF (ks₂ ++ Γ)) (h : ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ = some z) :
    ASub2 Γ z (.ex ks₁ (.str r₁)) ∧ ASub2 Γ z (.ex ks₂ (.str r₂)) := by
  simp only [ASig2.joinFlex] at h
  have wb := Sig2.WF_rename (joinRight_renOk ks₁ ks₂ Γ) (.str r₂) hy
  have fx := Sig2.fv_lt hkx
  have fy := Sig2.fv_lt hky
  simp only [List.length_append] at fx fy
  split at h
  · cases h
  · rename_i m o c hm
    split at h
    · cases h
    · rename_i φ E' c' _
      split at h
      · cases h
      · rename_i θ hθ
        have spec := unifyD_spec hθ
        generalize c' - ((ks₂ ++ ks₁).length + Γ.length) = B at h
        generalize hσ : Subst2.postRen _ (joinOut (ks₂ ++ ks₁).length Γ.length B) = σ at h
        split at h
        · rename_i hcs
          simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcs
          split at h
          · rename_i hwf
            simp only [Bool.and_eq_true] at hwf
            split at h
            · simp only [Option.some.injEq] at h
              subst h
              have hn : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
              -- rigid variables (the operands' context Γ) go to their place in the result
              have hty : ∀ k, (ks₂ ++ ks₁).length ≤ k → k < (ks₂ ++ ks₁).length + Γ.length →
                  σ.ty k = .var (k + B) := by
                intro k h₁ h₂
                rw [← hσ]
                simp only [Subst2.postRen, rowsSubst]
                rw [spec.rigid _ h₁]
                simp only [Ty.rename, joinOut, h₂, ite_true]
              have hrow : ∀ k, (ks₂ ++ ks₁).length ≤ k → k < (ks₂ ++ ks₁).length + Γ.length →
                  σ.row k = .var (k + B) := by
                intro k h₁ h₂
                rw [← hσ]
                simp only [Subst2.postRen, rowsSubst]
                have hf : ((decide (k < (ks₂ ++ ks₁).length) && Kind2.isRowO (ks₂ ++ ks₁)[k]?) ||
                    decide ((ks₂ ++ ks₁).length + Γ.length ≤ k)) = false := by simp; omega
                simp only [hf, Bool.false_eq_true, ite_false, Tail2.rename, joinOut, h₂, ite_true]
              have hu : DHolds σ.ty o.eqs := by
                have e := (DHolds.append.mp spec.sound).1
                rw [← hσ]
                intro x hx
                rw [Ty.subst_postRen_lift, Ty.subst_postRen_lift]
                exact congrArg _ (e x hx)
              have hc : Checks2 σ o.checks := fun p hp => hcs.1 p (List.mem_append_left _ hp)
              have ho : ∀ x ∈ o.obls, OblOk σ x := fun x hx => oblB_sound (hcs.2 x hx)
              generalize hks' : joinKinds _ _ _ _ (m.subst σ) = ks' at *
              have hN' : ks'.length = B + (ks₂.length + ks₁.length) := by
                rw [← hks']; simp [joinKinds, List.length_mapIdx]
              obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ :=
                Sig2.meetB_lower (Γ' := ks' ++ Γ) _ _ _ m o c wb hm hu hc ho
              suffices hs : ASub2 Γ (.ex ks' (m.subst σ)) (.ex ks₁ (.str r₁)) ∧
                  ASub2 Γ (.ex ks' (m.subst σ)) (.ex ks₂ (.str r₂)) from
                ⟨ASub2.trans (ASig2.nf_eqv _ Γ).2 hs.1, ASub2.trans (ASig2.nf_eqv _ Γ).2 hs.2⟩
              refine ⟨⟨n₁ + 1, .ex (fun i => σ.ty (joinLeft ks₂.length i))
                (fun i => σ.row (joinLeft ks₂.length i)) (witFitsB_sound hwf.1) ?_⟩,
                ⟨n₂ + 1, .ex (fun i => σ.ty (joinRight ks₁.length ks₂.length i))
                (fun i => σ.row (joinRight ks₁.length ks₂.length i))
                (witFitsB_sound hwf.2) ?_⟩⟩
              · rw [Sig2.subst_rename] at h₁
                have e : (Sig2.str r₁).subst (σ.precomp (joinLeft ks₂.length)) =
                    (Sig2.str r₁).subst (Subst2.inst ks₁.length ks'.length
                      (fun i => σ.ty (joinLeft ks₂.length i)) (fun i => σ.row (joinLeft ks₂.length i))) := by
                  refine Sig2.subst_ext_fv _ (fun i hi => ?_) (fun i hi => ?_)
                  · have := fx.1 i hi
                    simp only [Subst2.precomp, Subst2.inst]
                    split
                    · rfl
                    · rw [hty _ (by simp [joinLeft]; omega) (by simp [joinLeft]; omega)]
                      simp only [joinLeft, hN']; congr 1; omega
                  · have := fx.2 i hi
                    simp only [Subst2.precomp, Subst2.inst]
                    split
                    · rfl
                    · rw [hrow _ (by simp [joinLeft]; omega) (by simp [joinLeft]; omega)]
                      simp only [joinLeft, hN']; congr 1; omega
                rwa [e] at h₁
              · rw [Sig2.subst_rename] at h₂
                have e : (Sig2.str r₂).subst (σ.precomp (joinRight ks₁.length ks₂.length)) =
                    (Sig2.str r₂).subst (Subst2.inst ks₂.length ks'.length
                      (fun i => σ.ty (joinRight ks₁.length ks₂.length i))
                      (fun i => σ.row (joinRight ks₁.length ks₂.length i))) := by
                  refine Sig2.subst_ext_fv _ (fun i hi => ?_) (fun i hi => ?_)
                  · have := fy.1 i hi
                    simp only [Subst2.precomp, Subst2.inst]
                    split
                    · rfl
                    · rename_i hlt
                      rw [hty _ (by simp [joinRight, hlt]; omega) (by simp [joinRight, hlt]; omega)]
                      simp only [joinRight, hlt, ite_false, hN']; congr 1; omega
                  · have := fy.2 i hi
                    simp only [Subst2.precomp, Subst2.inst]
                    split
                    · rfl
                    · rename_i hlt
                      rw [hrow _ (by simp [joinRight, hlt]; omega) (by simp [joinRight, hlt]; omega)]
                      simp only [joinRight, hlt, ite_false, hN']; congr 1; omega
                rwa [e] at h₂
            · cases h
          · cases h
        · cases h

/-- **J1** (stages 2a and 2b): the join is below both operands. -/
theorem ASig2.joinB_sub {Γ : Ctx2} {x y z : ASig2} (hkx : x.WK Γ) (hky : y.WK Γ)
    (hx : x.WF Γ) (hy : y.WF Γ) (h : ASig2.joinB Γ x y = some z) : ASub2 Γ z x ∧ ASub2 Γ z y := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.joinB, reduceCtorEq] at h
  split at h
  · exact ASig2.join_sub hx hy h
  · exact ASig2.joinFlex_sub hkx hky hy.2 h

/-- K2 for the join: without row binders, the 2b join is the 2a join. -/
theorem ASig2.joinB_allTy {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2}
    (h₁ : Kind2.allTy ks₁ = true) (h₂ : Kind2.allTy ks₂ = true) :
    ASig2.joinB Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) =
      ASig2.join Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) := by
  simp [ASig2.joinB, h₁, h₂]

end RowModules
