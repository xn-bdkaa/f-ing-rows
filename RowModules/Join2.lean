import RowModules.Ops2
import RowModules.UnifyFacts
import RowModules.NormalForm2Equiv

/-!
# Join with tails, stage 2a (spec §5.2) and J1

    join(∃ks₁.{r₁}, ∃ks₂.{r₂}) = ∃(ks₂ ++ ks₁). θ(meet(r₁, r₂))

Generalizes Layer 1's `ASig.join`. Prefixes combine as in `ext`; the meet of the two flat views
emits type equations at shared value and type components; `θ` is their most general unifier
with the prefix variables flexible (Layer 1's `unify`, core types being unchanged).

**Tails (stage 2a).** Following the spec's table for rigid tails: `∅`/`∅` gives `∅`; the same
rigid ρ on both sides needs `ρ # K₁ ∪ K₂`; ρ on one side only needs `ρ # K` of the other side's
extra labels; different tails are an error. Flexible (`∃`-bound) rows are stage 2b's row
sharing, not done here: the join requires both prefixes to bind only types.

**Shared components** `[= Ξ]`, row components and functors (after `θ`) must have equal normal
forms (`NormalForm2.lean`), as in Layer 1; the result is normalised. Equal normal forms imply
equivalence (`Sig2.nf_eqv`), which is what J1 uses. J2/J3 also need the converse (N1 extended).

**J1** (`ASig2.join_sub`): the join is below both operands, for well-formed operands.
-/

namespace RowModules

/-- Equations and functor pairs a meet produces. -/
abbrev Meet2 (α : Type) := α × List Eqn × List (Sig2 × Sig2)

mutual
  def Sig2.meet (Γ : Ctx2) : Sig2 → Sig2 → Option (Meet2 Sig2)
    | .val a, .val b => some (.val a, [(a, b)], [])
    | .typ a, .typ b => some (.typ a, [(a, b)], [])
    | .str r₁, .str r₂ =>
        match Row2.meetL Γ r₁ r₂ with
        | some (fs, E, C) =>
            let K₁ := r₁.labels.filter (· ∉ r₂.labels)
            let K₂ := r₂.labels.filter (· ∉ r₁.labels)
            let tl : Option (Option Nat) := match r₁.tailVar, r₂.tailVar with
              | none, none => some none
              | some k, some k' => if k = k' ∧ Ctx2.lacksB Γ k (K₁ ++ K₂) then some (some k) else none
              | some k, none => if Ctx2.lacksB Γ k K₂ then some (some k) else none
              | none, some k => if Ctx2.lacksB Γ k K₁ then some (some k) else none
            tl.map fun t =>
              (.str (Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t), E, C)
        | none => none
    | s₁@(.sig _), s₂@(.sig _) => if s₁.nf = s₂.nf then some (s₁, [], []) else none
    | s₁@(.rcomp _), s₂@(.rcomp _) => if s₁.nf = s₂.nf then some (s₁, [], []) else none
    | s₁@(.fct _ _ _), s₂@(.fct _ _ _) => some (s₁, [], [(s₁, s₂)])
    | _, _ => none
  /-- The part of the meet on the left row's fields, through nested tails, in order. -/
  def Row2.meetL (Γ : Ctx2) : Row2 → Row2 → Option (Meet2 (List (Label × Sig2)))
    | .nil, _ => some ([], [], [])
    | .cons l s r, r₂ =>
        match Row2.meetL Γ r r₂ with
        | none => none
        | some (m, E, C) =>
          match r₂.lookup l with
          | none => some ((l, s) :: m, E, C)
          | some s' =>
            match Sig2.meet Γ s s' with
            | some (ms, E', C') => some ((l, ms) :: m, E' ++ E, C' ++ C)
            | none => none
    | .tail (.var _), _ => some ([], [], [])
    | .tail (.nest r), r₂ => Row2.meetL Γ r r₂
end

/-- Stage 2a: the prefix binds only types. -/
def Kind2.allTy (ks : List Kind2) : Bool := ks.all (· == .ty)

def ASig2.join (Γ : Ctx2) : ASig2 → ASig2 → Option ASig2
  | .ex ks₁ (.str r₁), .ex ks₂ (.str r₂) =>
      if Kind2.allTy ks₁ && Kind2.allTy ks₂ then
        let ks := ks₂ ++ ks₁
        match Sig2.meet (ks ++ Γ) (.str (ASig2.left ks₂.length r₁))
            (.str (ASig2.right ks₁.length ks₂.length r₂)) with
        | some (m, E, C) =>
          match unify ks.length E with
          | some θ =>
              let σ := Subst2.ofTy θ
              if C.all fun (F₁, F₂) => (F₁.subst σ).nf = (F₂.subst σ).nf then
                some (ASig2.ex ks (m.subst σ)).nf
              else none
          | none => none
        | none => none
      else none
  | _, _ => none

/-! ## The meet is below both sides -/

/-- Type substitutions leave flat views' shape alone. -/
theorem Row2.subst_ofTy_fields (θ : Subst) (r : Row2) :
    (r.subst (Subst2.ofTy θ)).fields = r.fields.map fun p => (p.1, p.2.subst (Subst2.ofTy θ)) := by
  rw [Row2.subst_fields]
  cases r.tailVar <;> simp [Subst2.ofTy, Tail2.fields]

theorem Row2.subst_ofTy_tailVar (θ : Subst) (r : Row2) :
    (r.subst (Subst2.ofTy θ)).tailVar = r.tailVar := by
  rw [Row2.subst_tailVar]
  cases r.tailVar <;> simp [Subst2.ofTy, Tail2.tailVar]

/-- The functor pairs have equal normal forms after the substitution. -/
def Checks2 (σ : Subst2) (C : List (Sig2 × Sig2)) : Prop :=
  ∀ p ∈ C, (p.1.subst σ).nf = (p.2.subst σ).nf

/-- Equal normal forms give subtyping. -/
theorem Sub2.of_nf_eq {Γ : Ctx2} {a b : Sig2} (e : a.nf = b.nf) : Sub2 Γ a b :=
  Sub2.trans (Sig2.nf_eqv a Γ).1 (e ▸ (Sig2.nf_eqv b Γ).2)

/-- A type substitution respects lacks constraints. -/
theorem Subst2.ofTy_lok (θ : Subst) (Γ : Ctx2) : (Subst2.ofTy θ).LOk Γ Γ :=
  fun _ _ hi => Tail2.var_fits hi

theorem Unifies.append_iff {θ : Subst} {E E' : List Eqn} :
    Unifies θ (E ++ E') ↔ Unifies θ E ∧ Unifies θ E' := by
  simp only [Unifies, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem Checks2.append_iff {σ : Subst2} {C C' : List (Sig2 × Sig2)} :
    Checks2 σ (C ++ C') ↔ Checks2 σ C ∧ Checks2 σ C' := by
  simp only [Checks2, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

mutual
  /-- The meet is below both components, under any unifier of its equations that passes its
  functor checks. -/
  theorem Sig2.meet_lower {Γ Δ : Ctx2} {θ : Subst} :
      ∀ (s₁ s₂ m : Sig2) (E : List Eqn) (C : List (Sig2 × Sig2)),
        s₂.WF Δ → Sig2.meet Γ s₁ s₂ = some (m, E, C) → Unifies θ E →
        Checks2 (Subst2.ofTy θ) C →
        Sub2 Γ (m.subst (.ofTy θ)) (s₁.subst (.ofTy θ)) ∧
          Sub2 Γ (m.subst (.ofTy θ)) (s₂.subst (.ofTy θ))
    | .val a, .val b, m, E, C, _, h, hu, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have e := hu (a, b) (by simp)
        refine ⟨Sub2.refl _ _, ?_⟩
        simp only [Sig2.subst, Subst2.ofTy] at e ⊢
        rw [e]; exact Sub2.refl _ _
    | .typ a, .typ b, m, E, C, _, h, hu, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have e := hu (a, b) (by simp)
        refine ⟨Sub2.refl _ _, ?_⟩
        simp only [Sig2.subst, Subst2.ofTy] at e ⊢
        rw [e]; exact Sub2.refl _ _
    | .str r₁, .str r₂, m, E, C, hw, h, hu, hc => by
        simp only [Sig2.meet] at h
        split at h
        · rename_i fs E₀ C₀ hm
          obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨⟨hnd, -⟩, -, hrw⟩ := hw
          have key := Row2.meetL_lower r₁ r₂ fs _ _ hnd hrw hm hu hc
          -- the tail of the meet
          have htl : (t = r₁.tailVar ∨ r₁.tailVar = none) ∧ (t = r₂.tailVar ∨ r₂.tailVar = none) := by
            split at ht
            · simp at ht; subst ht; simp_all
            · split at ht
              · rename_i k k' hk
                simp at ht; subst ht
                obtain ⟨rfl, -⟩ := hk
                simp_all
              · simp at ht
            · split at ht
              · simp at ht; subst ht; simp_all
              · simp at ht
            · split at ht
              · simp at ht; subst ht; simp_all
              · simp at ht
          obtain ⟨R, hR⟩ : ∃ R, R = Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t :=
            ⟨_, rfl⟩
          rw [← hR]
          have hRf : (R.subst (Subst2.ofTy θ)).fields =
              (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)).map
                fun p => (p.1, p.2.subst (Subst2.ofTy θ)) := by
            rw [Row2.subst_ofTy_fields, hR, Row2.ofFlat_fields]
          have tl : ∀ r : Row2, (t = r.tailVar ∨ r.tailVar = none) →
              (R.subst (Subst2.ofTy θ)).TailLe (r.subst (Subst2.ofTy θ)) := by
            intro r hr
            simp only [Row2.TailLe, Row2.subst_ofTy_tailVar, hR, Row2.ofFlat_tailVar]
            rcases hr with hr | hr
            · exact Or.inr hr.symm
            · exact Or.inl hr
          refine ⟨?_, ?_⟩
          · obtain ⟨n, g⟩ := FSubH.of_all (Γ := Γ) (r := R.subst (Subst2.ofTy θ))
              (r₁.subst (Subst2.ofTy θ)).fields (by
                intro p hp
                rw [Row2.subst_ofTy_fields] at hp
                obtain ⟨⟨l, c⟩, hlc, rfl⟩ := List.mem_map.mp hp
                obtain ⟨c₀, hm₀, h₁, -⟩ := key l c hlc
                exact ⟨c₀.subst (Subst2.ofTy θ),
                  hRf ▸ List.mem_map.mpr ⟨(l, c₀), List.mem_append_left _ hm₀, rfl⟩, h₁⟩)
            exact ⟨n + 1, .str g (tl r₁ htl.1)⟩
          · obtain ⟨n, g⟩ := FSubH.of_all (Γ := Γ) (r := R.subst (Subst2.ofTy θ))
              (r₂.subst (Subst2.ofTy θ)).fields (by
                intro p hp
                rw [Row2.subst_ofTy_fields] at hp
                obtain ⟨⟨l, c'⟩, hlc, rfl⟩ := List.mem_map.mp hp
                by_cases hl : l ∈ r₁.labels
                · obtain ⟨⟨l₁, c⟩, hm₁, e⟩ := List.mem_map.mp hl
                  simp only at e; subst e
                  obtain ⟨c₀, hm₀, -, h₂⟩ := key l₁ c hm₁
                  exact ⟨c₀.subst (Subst2.ofTy θ),
                    hRf ▸ List.mem_map.mpr ⟨(l₁, c₀), List.mem_append_left _ hm₀, rfl⟩,
                    h₂ c' (Row2.lookup_of_mem hnd hlc)⟩
                · exact ⟨c'.subst (Subst2.ofTy θ),
                    hRf ▸ List.mem_map.mpr ⟨(l, c'), List.mem_append_right _
                      (List.mem_filter.mpr ⟨hlc, by simpa using hl⟩), rfl⟩, Sub2.refl _ _⟩)
            exact ⟨n + 1, .str g (tl r₂ htl.2)⟩
        · cases h
    | .sig x, .sig y, m, E, C, _, h, _, _ => by
        simp only [Sig2.meet] at h
        split at h
        · rename_i e; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨Sub2.refl _ _, Sub2.subst (Subst2.ofTy_lok θ Γ) (Sub2.of_nf_eq e)⟩
        · cases h
    | .rcomp r, .rcomp r', m, E, C, _, h, _, _ => by
        simp only [Sig2.meet] at h
        split at h
        · rename_i e; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨Sub2.refl _ _, Sub2.subst (Subst2.ofTy_lok θ Γ) (Sub2.of_nf_eq e)⟩
        · cases h
    | .fct ks s x, .fct ks' s' x', m, E, C, _, h, _, hc => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have := hc (Sig2.fct ks s x, Sig2.fct ks' s' x') (by simp)
        exact ⟨Sub2.refl _ _, Sub2.of_nf_eq this⟩
    | .val _, .typ _, _, _, _, _, h, _, _ | .val _, .str _, _, _, _, _, h, _, _
    | .val _, .sig _, _, _, _, _, h, _, _ | .val _, .rcomp _, _, _, _, _, h, _, _
    | .val _, .fct _ _ _, _, _, _, _, h, _, _ | .typ _, .val _, _, _, _, _, h, _, _
    | .typ _, .str _, _, _, _, _, h, _, _ | .typ _, .sig _, _, _, _, _, h, _, _
    | .typ _, .rcomp _, _, _, _, _, h, _, _ | .typ _, .fct _ _ _, _, _, _, _, h, _, _
    | .str _, .val _, _, _, _, _, h, _, _ | .str _, .typ _, _, _, _, _, h, _, _
    | .str _, .sig _, _, _, _, _, h, _, _ | .str _, .rcomp _, _, _, _, _, h, _, _
    | .str _, .fct _ _ _, _, _, _, _, h, _, _ | .sig _, .val _, _, _, _, _, h, _, _
    | .sig _, .typ _, _, _, _, _, h, _, _ | .sig _, .str _, _, _, _, _, h, _, _
    | .sig _, .rcomp _, _, _, _, _, h, _, _ | .sig _, .fct _ _ _, _, _, _, _, h, _, _
    | .rcomp _, .val _, _, _, _, _, h, _, _ | .rcomp _, .typ _, _, _, _, _, h, _, _
    | .rcomp _, .str _, _, _, _, _, h, _, _ | .rcomp _, .sig _, _, _, _, _, h, _, _
    | .rcomp _, .fct _ _ _, _, _, _, _, h, _, _ | .fct _ _ _, .val _, _, _, _, _, h, _, _
    | .fct _ _ _, .typ _, _, _, _, _, h, _, _ | .fct _ _ _, .str _, _, _, _, _, h, _, _
    | .fct _ _ _, .sig _, _, _, _, _, h, _, _ | .fct _ _ _, .rcomp _, _, _, _, _, h, _, _ => by
        simp [Sig2.meet] at h
  /-- Each field of the left row has a field in the meet below it, and below the right row's
  field with the same label. -/
  theorem Row2.meetL_lower {Γ Δ : Ctx2} {θ : Subst} :
      ∀ (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (E : List Eqn) (C : List (Sig2 × Sig2)),
        r₂.labels.Nodup → r₂.WF Δ → Row2.meetL Γ r₁ r₂ = some (fs, E, C) → Unifies θ E →
        Checks2 (Subst2.ofTy θ) C →
        ∀ l c, (l, c) ∈ r₁.fields → ∃ c₀, (l, c₀) ∈ fs ∧
          Sub2 Γ (c₀.subst (.ofTy θ)) (c.subst (.ofTy θ)) ∧
          ∀ c', r₂.lookup l = some c' → Sub2 Γ (c₀.subst (.ofTy θ)) (c'.subst (.ofTy θ))
    | .nil, _, _, _, _, _, _, _, _, _, l, c, hm => by simp [Row2.fields] at hm
    | .cons k s r, r₂, fs, E, C, hnd, hw, h, hu, hc, l, c, hm => by
        simp only [Row2.meetL] at h
        split at h
        · cases h
        · rename_i m E₀ C₀ hr
          simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rcases hm with ⟨rfl, rfl⟩ | hm
            · exact ⟨c, by simp, Sub2.refl _ _, fun c' h' => by rw [hl] at h'; cases h'⟩
            · obtain ⟨c₀, h₀, h₁, h₂⟩ := Row2.meetL_lower r r₂ m _ _ hnd hw hr hu hc l c hm
              exact ⟨c₀, by simp [h₀], h₁, h₂⟩
          · rename_i s' hl
            split at h
            · rename_i ms E' C' hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              obtain ⟨hu', hu₀⟩ := Unifies.append_iff.mp hu
              obtain ⟨hc', hc₀⟩ := Checks2.append_iff.mp hc
              rcases hm with ⟨rfl, rfl⟩ | hm
              · obtain ⟨h₁, h₂⟩ := Sig2.meet_lower _ s' ms E' C'
                  (Row2.WF_of_mem hw (List.mem_of_lookup hl)) hms hu' hc'
                exact ⟨ms, by simp, h₁, fun c' h' => by rw [hl] at h'; cases h'; exact h₂⟩
              · obtain ⟨c₀, h₀, h₁, h₂⟩ := Row2.meetL_lower r r₂ m E₀ C₀ hnd hw hr hu₀ hc₀ l c hm
                exact ⟨c₀, by simp [h₀], h₁, h₂⟩
            · cases h
    | .tail (.var _), _, _, _, _, _, _, _, _, _, l, c, hm => by simp [Row2.fields, Tail2.fields] at hm
    | .tail (.nest r), r₂, fs, E, C, hnd, hw, h, hu, hc, l, c, hm => by
        simp only [Row2.meetL] at h
        exact Row2.meetL_lower r r₂ fs E C hnd hw h hu hc l c
          (by simpa [Row2.fields, Tail2.fields] using hm)
end

/-! ## J1 -/

theorem Kind2.allTy_spec {ks : List Kind2} (h : Kind2.allTy ks = true) :
    ∀ i (hi : i < ks.length), ks[i] = .ty := by
  intro i hi
  have := List.all_eq_true.mp h ks[i] (List.getElem_mem hi)
  simpa using this

theorem WitFits.of_allTy {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2}
    (h : Kind2.allTy ks = true) : WitFits Γ ks rs := by
  intro i hi L hk
  rw [Kind2.allTy_spec h i hi] at hk; cases hk

/-- **J1 (stage 2a).** The join is below both operands. -/
theorem ASig2.join_sub {Γ : Ctx2} {x y z : ASig2} (hx : x.WF Γ) (hy : y.WF Γ)
    (h : ASig2.join Γ x y = some z) : ASub2 Γ z x ∧ ASub2 Γ z y := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.join, reduceCtorEq] at h
  rename_i r₁ r₂
  split at h
  · rename_i hty
    simp only [Bool.and_eq_true] at hty
    split at h
    · rename_i m E C hm
      split at h
      · rename_i θ hθ
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h
          subst h
          refine (fun (p : ASub2 Γ _ _ ∧ ASub2 Γ _ _) => ⟨ASub2.trans (ASig2.nf_eqv _ Γ).2 p.1,
            ASub2.trans (ASig2.nf_eqv _ Γ).2 p.2⟩) ?_
          have spec := unify_spec _ _ _ hθ
          have hcs : Checks2 (Subst2.ofTy θ) C := fun p hp => by
            simpa using List.all_eq_true.mp hc p hp
          have wb := ASig2.right_wf (ks₁ := ks₁) hy.2
          obtain ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩ := Sig2.meet_lower _ _ m E C wb hm spec.sound hcs
          have hN : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
          refine ⟨⟨n₁ + 1, .ex (fun i => θ (i + ks₂.length)) (fun i => .var (i + ks₂.length))
            (WitFits.of_allTy hty.1) ?_⟩, ⟨n₂ + 1, .ex (fun i => θ i) Tail2.var
            (WitFits.of_allTy hty.2) ?_⟩⟩
          · have e : (Sig2.str r₁).subst (Subst2.inst ks₁.length (ks₂ ++ ks₁).length
                (fun i => θ (i + ks₂.length)) (fun i => .var (i + ks₂.length))) =
                (Sig2.str (ASig2.left ks₂.length r₁)).subst (Subst2.ofTy θ) := by
              show _ = ((Sig2.str r₁).rename (· + ks₂.length)).subst (Subst2.ofTy θ)
              rw [Sig2.subst_rename]
              refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ _
              · simp only [Subst2.inst, Subst2.precomp, Subst2.ofTy, hN]
                split
                · rfl
                · rw [spec.rigid _ (by omega)]; congr 1; omega
              · simp only [Subst2.inst, Subst2.precomp, Subst2.ofTy, hN]
                split
                · rfl
                · congr 1; omega
            rw [e]; exact h₁
          · have e : (Sig2.str r₂).subst (Subst2.inst ks₂.length (ks₂ ++ ks₁).length
                (fun i => θ i) Tail2.var) =
                (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).subst (Subst2.ofTy θ) := by
              show _ = ((Sig2.str r₂).rename (Ren.lift (· + ks₁.length) ks₂.length)).subst
                (Subst2.ofTy θ)
              rw [Sig2.subst_rename]
              refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ _
              · simp only [Subst2.inst, Subst2.precomp, Subst2.ofTy, Ren.lift, hN]
                split
                · rfl
                · rw [spec.rigid _ (by omega)]; congr 1; omega
              · simp only [Subst2.inst, Subst2.precomp, Subst2.ofTy, Ren.lift, hN]
                split
                · rfl
                · congr 1; omega
            rw [e]; exact h₂
        · cases h
      · cases h
    · cases h
  · cases h

end RowModules
