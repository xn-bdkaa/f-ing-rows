import RowModules.Join2

/-!
# Join with row sharing, stage 2b (spec §5.2) and J1

    join(∃ks₁.{r₁}, ∃ks₂.{r₂}) = nf(∃ks. σ(meet(r₁, r₂)))

The operands' prefixes, now including `∃`-bound rows, are flexible. The combined prefix is
`ks = fresh ++ ks₂ ++ ks₁`, where `fresh` is a block of `B` row variables the meet and the row
solver draw fresh tails from (unused ones are collected by `nf`).

**The meet** (`Sig2.meetB`) follows §5.2's tail table: a flexible tail absorbs the other side's
extra fields, with a fresh tail unless the other side's tail is rigid. Besides the type equations
and the component checks, it emits:
* *absorption requests* `(ρ, K, t)` and *row equations* `r₁ ≐ r₂` (from shared `[= r]`), the
  input of the row solver;
* *tail obligations* `(R, k)`: the meet row `R` must, after the solution σ, contain every field
  that σ puts behind the operand's tail `k`, and end in the same tail. These are exactly what
  J1 needs at a record.

**The solver** (`solveRowsB`) is Rémy's row unification with the refinements of §5.2 (exact
equations first; a row absorbs only labels it may contain). It is not trusted: the join checks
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

/-- Tail obligation, decidably. -/
def oblB (σ : Subst2) (o : Row2 × Nat) : Bool :=
  (σ.row o.2).fields.all (fun p => decide (p ∈ (o.1.subst σ).fields)) &&
    ((σ.row o.2).tailVar.isNone || (σ.row o.2).tailVar == (o.1.subst σ).tailVar)

/-- Tail obligation `(R, k)` under σ: the fields σ puts behind tail `k` are fields of `R`, and
the tails agree. -/
def OblOk (σ : Subst2) (o : Row2 × Nat) : Prop :=
  (∀ p ∈ (σ.row o.2).fields, p ∈ (o.1.subst σ).fields) ∧
    ((σ.row o.2).tailVar = none ∨ (σ.row o.2).tailVar = (o.1.subst σ).tailVar)

theorem oblB_sound {σ : Subst2} {o : Row2 × Nat} (h : oblB σ o = true) : OblOk σ o := by
  simp only [oblB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Option.isNone_iff_eq_none, beq_iff_eq] at h
  exact h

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
                      exact ⟨p.2, (hob k htv).1 p hp, Sub2.refl _ _⟩)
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

/-- Component pairs of unified rows: rows give new row equations, the rest type equations. -/
def pairWork : List (Sig2 × Sig2) → List (Row2 × Row2) × List DEqn
  | [] => ([], [])
  | (a, b) :: ps =>
      let (Q, E) := pairWork ps
      match a, b with
      | .str r₁, .str r₂ => ((r₁, r₂) :: Q, E)
      | .rcomp r₁, .rcomp r₂ => ((r₁, r₂) :: Q, E)
      | _, _ => (Q, (Sig2.structEqs 0 a.nf b.nf).getD [] ++ E)

/-- Solve the row equations first, then the absorption requests. `lacksOf k`: the packed lacks
constraint of flexible row `k`; `flexs`: the flexible rows. A request `(ρ, K, t)` absorbs only
the labels ρ already has, or, if its resolved tail is still open, the labels not excluded by
the constraint of any row resolving to that tail (§5.2, "What a row absorbs"). -/
def solveRowsB (flex : Nat → Bool) (lacksOf : Nat → List Label) (flexs : List Nat) :
    Nat → RBind → Nat → List (Row2 × Row2) → List (Nat × List (Label × Sig2) × Option Nat) →
      List DEqn → Option (RBind × List DEqn × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, φ, c, (r₁, r₂) :: Q, A, E =>
      match unifyRowsB flex φ c (r₁.fields, r₁.tailVar) (r₂.fields, r₂.tailVar) with
      | none => none
      | some (φ', ps, c') =>
          let (Q', E') := pairWork ps
          solveRowsB flex lacksOf flexs f φ' c' (Q' ++ Q) A (E ++ E')
  | f + 1, φ, c, [], (v, k, t) :: A, E =>
      let (fv, tv) := φ.resolve [] (some v)
      let eff := (flexs.filter fun x => (φ.resolve [] (some x)).2 == tv).flatMap lacksOf
      let has : Label → Bool := fun l => l ∈ fv.map Prod.fst
      let open_ : Bool := match tv with | some u => flex u | none => false
      let k' := if open_ then k.filter (fun p => has p.1 || p.1 ∉ eff) else k.filter (fun p => has p.1)
      match unifyRowsB flex φ c ([], some v) (k', t) with
      | none => none
      | some (φ', ps, c') =>
          let (Q', E') := pairWork ps
          solveRowsB flex lacksOf flexs f φ' c' Q' A (E ++ E')
  | _ + 1, φ, c, [], [], E => some (φ, E, c)

/-! ## The solution as a substitution -/

/-- A row substitution from resolved rows (`N`: size of the flexible prefix). -/
def rowsSubst (N : Nat) (θ : Subst) (rows : List (Nat × Row2)) : Subst2 where
  ty := θ
  row := fun v => if v < N then (match rows.lookup v with | some r => .nest r | none => .var v)
    else .var v

/-- Resolve the bindings: tails by `resolve`, then components by repeated substitution. -/
def RBind.rows (N : Nat) (φ : RBind) : List (Nat × Row2) :=
  let r₀ : List (Nat × Row2) := φ.map fun (v, _, _) =>
    let (fs, t) := φ.resolve [] (some v)
    (v, Row2.ofFlat fs t)
  (List.range (φ.length + 1)).foldl
    (fun rs _ => rs.map fun (v, r) => (v, r.subst (rowsSubst N Ty.var rs))) r₀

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
the rows resolving to it, their labels, and the labels next to it in the body. -/
def joinKinds (ks : List Kind2) (σ : Subst2) (solved : List Nat) (body : Sig2) : List Kind2 :=
  ks.mapIdx fun i k =>
    match k with
    | .ty => .ty
    | .row L =>
        if i ∈ solved then .row L else
        let inh := solved.flatMap fun v =>
          if (σ.row v).tailVar = some i then
            (match ks[v]? with | some (.row L') => L' | _ => []) ++ (σ.row v).labels
          else []
        .row (L ++ inh ++ body.adj i).eraseDups

/-! ## The join -/

mutual
  /-- Rows and fields, for the size of the fresh block. -/
  def Sig2.rowCount : Sig2 → Nat
    | .str r => r.rowCount + 1
    | .rcomp r => r.rowCount + 1
    | _ => 0
  def Row2.rowCount : Row2 → Nat
    | .nil => 0
    | .cons _ s r => s.rowCount + r.rowCount + 1
    | .tail (.var _) => 0
    | .tail (.nest r) => r.rowCount
end

def Kind2.isRowO : Option Kind2 → Bool
  | some (.row _) => true
  | _ => false

/-- The left operand in the combined context `fresh(B) ++ ks₂ ++ ks₁`. -/
def joinLeft (B n₂ : Nat) : Nat → Nat := (· + (n₂ + B))

/-- The right operand in the combined context. -/
def joinRight (B n₁ n₂ : Nat) : Nat → Nat := fun i => if i < n₂ then i + B else i + B + n₁

/-- The join with flexible rows, given the bodies' rows. -/
def ASig2.joinFlex (Γ : Ctx2) (ks₁ ks₂ : List Kind2) (r₁ r₂ : Row2) : Option ASig2 :=
  let B := 2 * (r₁.rowCount + r₂.rowCount) + 2
  let ks : List Kind2 := List.replicate B (.row []) ++ ks₂ ++ ks₁
  let N := ks.length
  let flex : Nat → Bool := fun k => decide (k < N) && Kind2.isRowO ks[k]?
  let lacksOf : Nat → List Label := fun k => match ks[k]? with | some (.row L) => L | _ => []
  let flexs := (List.range N).filter flex
  match Sig2.meetB (ks ++ Γ) flex 0 ((Sig2.str r₁).rename (joinLeft B ks₂.length))
      ((Sig2.str r₂).rename (joinRight B ks₁.length ks₂.length)) with
  | none => none
  | some (m, o, c) =>
    match solveRowsB flex lacksOf flexs 10000 [] c o.roweqs o.absorb [] with
    | none => none
    | some (φ, E', c') =>
      if c' ≤ B then
        match unifyD N (o.eqs ++ E') with
        | none => none
        | some θ =>
          let σ := rowsSubst N θ ((φ.rows N).map fun (v, r) => (v, r.subst (Subst2.ofTy θ)))
          if o.checks.all (fun p => (p.1.subst σ).nf = (p.2.subst σ).nf) && o.obls.all (oblB σ) then
            let body := m.subst σ
            let ks' := joinKinds ks σ (φ.map (·.1)) body
            if witFitsB (ks' ++ Γ) ks₁ (fun i => σ.row (joinLeft B ks₂.length i)) &&
                witFitsB (ks' ++ Γ) ks₂ (fun i => σ.row (joinRight B ks₁.length ks₂.length i)) then
              some (ASig2.ex ks' body).nf
            else none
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

theorem joinRight_renOk (B : Nat) (ks₁ ks₂ : List Kind2) (Γ : Ctx2) :
    Ctx2.RenOk (joinRight B ks₁.length ks₂.length) (ks₂ ++ Γ)
      (List.replicate B (.row []) ++ ks₂ ++ ks₁ ++ Γ) := by
  intro i k hi
  simp only [joinRight]
  split
  · rename_i h
    rw [List.getElem?_append_left h] at hi
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
      List.length_replicate, Nat.add_sub_cancel, ← List.append_assoc,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left h]
    exact hi
  · rename_i h
    rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate]
    rw [show i + B + ks₁.length - (B + ks₂.length + ks₁.length) = i - ks₂.length by omega]
    exact hi

theorem joinLeft_renOk (B : Nat) (ks₁ ks₂ : List Kind2) (Γ : Ctx2) :
    Ctx2.RenOk (joinLeft B ks₂.length) (ks₁ ++ Γ)
      (List.replicate B (.row []) ++ ks₂ ++ ks₁ ++ Γ) := by
  intro i k hi
  simp only [joinLeft]
  rw [List.append_assoc (List.replicate B _ ++ ks₂) ks₁ Γ,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate]
  rw [show i + (ks₂.length + B) - (B + ks₂.length) = i by omega]
  exact hi

/-- **J1 for the join with flexible rows.** Whatever the row solver returns, a defined join is
below both operands: the checks it passes are what the meet lemma and the witnesses need. -/
theorem ASig2.joinFlex_sub {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {z : ASig2}
    (hy : (Sig2.str r₂).WF (ks₂ ++ Γ)) (h : ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ = some z) :
    ASub2 Γ z (.ex ks₁ (.str r₁)) ∧ ASub2 Γ z (.ex ks₂ (.str r₂)) := by
  simp only [ASig2.joinFlex] at h
  generalize 2 * (r₁.rowCount + r₂.rowCount) + 2 = B at h
  have wb := Sig2.WF_rename (joinRight_renOk B ks₁ ks₂ Γ) (.str r₂) hy
  generalize hks : List.replicate B (Kind2.row []) ++ ks₂ ++ ks₁ = ks at h wb
  have hN : ks.length = B + ks₂.length + ks₁.length := by
    rw [← hks]; simp; omega
  split at h
  · cases h
  · rename_i m o c hm
    split at h
    · cases h
    · rename_i φ E' c' _
      split at h
      · split at h
        · cases h
        · rename_i θ hθ
          have spec := unifyD_spec hθ
          split at h
          · rename_i hcs
            simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcs
            split at h
            · rename_i hwf
              simp only [Bool.and_eq_true] at hwf
              simp only [Option.some.injEq] at h
              subst h
              generalize hσ : rowsSubst ks.length θ
                ((φ.rows ks.length).map fun (v, r) => (v, r.subst (Subst2.ofTy θ))) = σ at *
              have hty : σ.ty = θ := by rw [← hσ]; rfl
              have hrow : ∀ i, ks.length ≤ i → σ.row i = .var i := by
                intro i hi; rw [← hσ]; simp only [rowsSubst]; split
                · omega
                · rfl
              have hu : DHolds σ.ty o.eqs := hty ▸ (DHolds.append.mp spec.sound).1
              have hc : Checks2 σ o.checks := fun p hp => hcs.1 p hp
              have ho : ∀ x ∈ o.obls, OblOk σ x := fun x hx => oblB_sound (hcs.2 x hx)
              generalize hks' : joinKinds ks σ (φ.map (·.1)) (m.subst σ) = ks' at *
              have hN' : ks'.length = ks.length := by rw [← hks']; exact List.length_mapIdx
              obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ :=
                Sig2.meetB_lower (Γ' := ks' ++ Γ) _ _ _ m o c wb hm hu hc ho
              suffices hs : ASub2 Γ (.ex ks' (m.subst σ)) (.ex ks₁ (.str r₁)) ∧
                  ASub2 Γ (.ex ks' (m.subst σ)) (.ex ks₂ (.str r₂)) from
                ⟨ASub2.trans (ASig2.nf_eqv _ Γ).2 hs.1, ASub2.trans (ASig2.nf_eqv _ Γ).2 hs.2⟩
              refine ⟨⟨n₁ + 1, .ex (fun i => θ (joinLeft B ks₂.length i))
                (fun i => σ.row (joinLeft B ks₂.length i)) (witFitsB_sound hwf.1) ?_⟩,
                ⟨n₂ + 1, .ex (fun i => θ (joinRight B ks₁.length ks₂.length i))
                (fun i => σ.row (joinRight B ks₁.length ks₂.length i))
                (witFitsB_sound hwf.2) ?_⟩⟩
              · rw [Sig2.subst_rename] at h₁
                have e : (σ.precomp (joinLeft B ks₂.length)).Eqv (Subst2.inst ks₁.length ks'.length
                    (fun i => θ (joinLeft B ks₂.length i)) (fun i => σ.row (joinLeft B ks₂.length i))) := by
                  refine ⟨fun i => ?_, fun i => ?_⟩
                  · by_cases hi : i < ks₁.length
                    · simp [Subst2.inst, Subst2.precomp, hty, hi]
                    · simp only [Subst2.inst, Subst2.precomp, hty, joinLeft, hN', hi, ite_false]
                      rw [spec.rigid _ (by omega)]; congr 1; omega
                  · by_cases hi : i < ks₁.length
                    · simp [Subst2.inst, Subst2.precomp, hi]
                    · simp only [Subst2.inst, Subst2.precomp, joinLeft, hN', hi, ite_false]
                      rw [hrow _ (by omega)]; congr 1; omega
                rwa [Sig2.subst_ext e] at h₁
              · rw [Sig2.subst_rename] at h₂
                have e : (σ.precomp (joinRight B ks₁.length ks₂.length)).Eqv
                    (Subst2.inst ks₂.length ks'.length (fun i => θ (joinRight B ks₁.length ks₂.length i))
                      (fun i => σ.row (joinRight B ks₁.length ks₂.length i))) := by
                  refine ⟨fun i => ?_, fun i => ?_⟩
                  · by_cases hi : i < ks₂.length
                    · simp [Subst2.inst, Subst2.precomp, hty, hi]
                    · simp only [Subst2.inst, Subst2.precomp, hty, joinRight, hN', hi, ite_false]
                      rw [spec.rigid _ (by omega)]; congr 1; omega
                  · by_cases hi : i < ks₂.length
                    · simp [Subst2.inst, Subst2.precomp, hi]
                    · simp only [Subst2.inst, Subst2.precomp, joinRight, hN', hi, ite_false]
                      rw [hrow _ (by omega)]; congr 1; omega
                rwa [Sig2.subst_ext e] at h₂
            · cases h
          · cases h
      · cases h

/-- **J1** (stages 2a and 2b): the join is below both operands. -/
theorem ASig2.joinB_sub {Γ : Ctx2} {x y z : ASig2} (hx : x.WF Γ) (hy : y.WF Γ)
    (h : ASig2.joinB Γ x y = some z) : ASub2 Γ z x ∧ ASub2 Γ z y := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.joinB, reduceCtorEq] at h
  split at h
  · exact ASig2.join_sub hx hy h
  · exact ASig2.joinFlex_sub hy.2 h

/-- K2 for the join: without row binders, the 2b join is the 2a join. -/
theorem ASig2.joinB_allTy {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2}
    (h₁ : Kind2.allTy ks₁ = true) (h₂ : Kind2.allTy ks₂ = true) :
    ASig2.joinB Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) =
      ASig2.join Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) := by
  simp [ASig2.joinB, h₁, h₂]

end RowModules
