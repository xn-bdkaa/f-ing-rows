import RowModules.UnifyFacts
import RowModules.Layer1Facts

/-!
# The join is a greatest lower bound (step 4b.3; spec §4, J1–J3)

* **J1** `join S₁ S₂ = some J` ⇒ `J` is well-formed and `J ≤ S₁`, `J ≤ S₂`.
* **J2** `Ξ ≤ S₁` and `Ξ ≤ S₂` and `join S₁ S₂ = some J` ⇒ `Ξ ≤ J`.
* **J3** in the first-order fragment (no `[= Ξ]` or functor components): if some `Ξ` is below
  both `S₁` and `S₂`, the join is defined.

J1 and J2 hold for all well-formed signatures. J3 needs the fragment because shared
`[= Ξ]`/functor components are only accepted when syntactically equal (`Join.lean`).

Proof structure: one lemma per property on `Sig.meet`/`Fields.meetL` (by structural recursion),
then the ∃-prefix bookkeeping, then the unifier facts of `UnifyFacts`.
-/

namespace RowModules

/-! ## Row helpers -/

namespace Fields

theorem lookup_subst (θ : Subst) (l : Label) :
    ∀ r : Fields, (r.subst θ).lookup l = (r.lookup l).map (Sig.subst θ)
  | .nil => rfl
  | .cons k s r => by
      simp only [Fields.subst, Fields.lookup]
      split <;> simp [lookup_subst θ l r]

theorem mem_toList_subst {θ : Subst} {l : Label} {t : Sig} :
    ∀ {r : Fields}, (l, t) ∈ (r.subst θ).toList → ∃ s, (l, s) ∈ r.toList ∧ t = s.subst θ
  | .nil, h => by simp [Fields.subst, Fields.toList] at h
  | .cons k s r, h => by
      simp only [Fields.subst, Fields.toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨s, by simp [Fields.toList], rfl⟩
      · obtain ⟨s', h', e⟩ := mem_toList_subst h
        exact ⟨s', by simp [Fields.toList, h'], e⟩

theorem lookup_append (l : Label) :
    ∀ r₁ r₂ : Fields, (r₁.append r₂).lookup l = (r₁.lookup l).or (r₂.lookup l)
  | .nil, _ => by simp [Fields.append, Fields.lookup]
  | .cons k s r, r₂ => by
      simp only [Fields.append, Fields.lookup]
      split <;> simp [lookup_append l r r₂]

theorem lookup_eq_none {l : Label} : ∀ {r : Fields}, l ∉ r.labels → r.lookup l = none
  | .nil, _ => rfl
  | .cons k s r, h => by
      simp only [Fields.labels, List.mem_cons, not_or] at h
      simp [Fields.lookup, h.1, lookup_eq_none h.2]

theorem mem_labels_of_lookup {l : Label} {s : Sig} :
    ∀ {r : Fields}, r.lookup l = some s → l ∈ r.labels
  | .nil, h => by simp [Fields.lookup] at h
  | .cons k t r, h => by
      simp only [Fields.lookup] at h
      split at h
      · subst_vars; simp [Fields.labels]
      · simp [Fields.labels, mem_labels_of_lookup h]

theorem exists_lookup_of_mem_labels {l : Label} :
    ∀ {r : Fields}, l ∈ r.labels → ∃ s, r.lookup l = some s
  | .nil, h => by simp [Fields.labels] at h
  | .cons k t r, h => by
      simp only [Fields.lookup]
      by_cases e : l = k
      · exact ⟨t, by simp [e]⟩
      · simp only [Fields.labels, List.mem_cons, e, false_or] at h
        simpa [e] using exists_lookup_of_mem_labels h

theorem lookup_removeAll {L : List Label} {l : Label} (hl : l ∉ L) :
    ∀ r : Fields, (r.removeAll L).lookup l = r.lookup l
  | .nil => rfl
  | .cons k s r => by
      simp only [Fields.removeAll]
      split
      · have : l ≠ k := fun e => hl (e ▸ ‹k ∈ L›)
        simp [Fields.lookup, this, lookup_removeAll hl r]
      · simp only [Fields.lookup]; split <;> simp [lookup_removeAll hl r]

end Fields

/-! ## Inversion of subtyping -/

theorem Sub.inv_val {s : Sig} {t : Ty} (h : Sub s (.val t)) : s = .val t := by cases h; rfl
theorem Sub.inv_typ {s : Sig} {t : Ty} (h : Sub s (.typ t)) : s = .typ t := by cases h; rfl
theorem Sub.inv_str {s : Sig} {r : Fields} (h : Sub s (.str r)) : ∃ σ, s = .str σ ∧ FSub σ r := by
  cases h with
  | str h => exact ⟨_, rfl, h⟩

theorem FSub.inv {σ : Fields} : ∀ {r' : Fields}, FSub σ r' →
    ∀ {l t}, (l, t) ∈ r'.toList → ∃ s, σ.lookup l = some s ∧ Sub s t
  | .nil, _, _, _, h => by simp [Fields.toList] at h
  | .cons _ _ _, .cons hl hs hrest, _, _, h => by
      simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨_, hl, hs⟩
      · exact FSub.inv hrest h

/-! ## Unfolding the meet -/

theorem Sig.meet_str (r₁ r₂ : Fields) :
    Sig.meet (.str r₁) (.str r₂) = (Fields.meet r₁ r₂).map fun (m, E) => (.str m, E) := by
  simp only [Sig.meet, Fields.meet]
  cases Fields.meetL r₁ r₂ <;> rfl

theorem Fields.meetL_cons_some {k : Label} {s : Sig} {r r₂ m : Fields} {E : List Eqn}
    (h : Fields.meetL (.cons k s r) r₂ = some (m, E)) :
    ∃ m' E₀, Fields.meetL r r₂ = some (m', E₀) ∧
      ((r₂.lookup k = none ∧ m = .cons k s m' ∧ E = E₀) ∨
       (∃ s' ms E', r₂.lookup k = some s' ∧ Sig.meet s s' = some (ms, E') ∧
          m = .cons k ms m' ∧ E = E' ++ E₀)) := by
  simp only [Fields.meetL] at h
  cases h₀ : Fields.meetL r r₂ with
  | none => simp [h₀] at h
  | some p =>
    obtain ⟨m', E₀⟩ := p
    refine ⟨m', E₀, rfl, ?_⟩
    cases hk : r₂.lookup k with
    | none =>
      simp only [h₀, hk, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    | some s' =>
      cases hms : Sig.meet s s' with
      | none => simp [h₀, hk, hms] at h
      | some q =>
        obtain ⟨ms, E'⟩ := q
        simp only [h₀, hk, hms, Option.some.injEq, Prod.mk.injEq] at h
        exact .inr ⟨s', ms, E', rfl, hms, h.1.symm, h.2.symm⟩

theorem Fields.meetL_labels : ∀ {r₁ r₂ m : Fields} {E : List Eqn},
    Fields.meetL r₁ r₂ = some (m, E) → m.labels = r₁.labels
  | .nil, _, _, _, h => by simp [Fields.meetL] at h; rw [← h.1]
  | .cons k s r, r₂, m, E, h => by
      obtain ⟨m', E₀, h₀, h⟩ := Fields.meetL_cons_some h
      have ih := Fields.meetL_labels h₀
      rcases h with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩ <;> simp [Fields.labels, ih]

/-! ## Well-formedness of the meet -/

mutual
  theorem Sig.meet_WF : ∀ (s₁ s₂ m : Sig) (E : List Eqn),
      Sig.meet s₁ s₂ = some (m, E) → s₁.WF → s₂.WF → m.WF
    | .val a, .val b, m, E, h, _, _ => by simp [Sig.meet] at h; rw [← h.1]; trivial
    | .typ a, .typ b, m, E, h, _, _ => by simp [Sig.meet] at h; rw [← h.1]; trivial
    | .str r₁, .str r₂, m, E, h, w₁, w₂ => by
        rw [Sig.meet_str] at h
        obtain ⟨⟨M, E'⟩, hM, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h; rw [← h.1]
        simp only [Fields.meet] at hM
        obtain ⟨⟨mL, E₀⟩, hL, hM⟩ := Option.map_eq_some_iff.mp hM
        simp only [Prod.mk.injEq] at hM; rw [← hM.1]
        have hlab := Fields.meetL_labels hL
        refine ⟨nodup_append (hlab ▸ w₁.1) ?_ ?_, Fields.WF_append _ _ ?_ ?_⟩
        · exact (Fields.labels_removeAll_sublist _ r₂).nodup w₂.1
        · intro l hl h'
          exact Fields.not_mem_of_mem_labels_removeAll _ r₂ h' (hlab ▸ hl)
        · exact Fields.meetL_WF r₁ r₂ mL E₀ hL w₁.2 w₂.2
        · exact Fields.WF_removeAll _ r₂ w₂.2
    | .sig x, .sig y, m, E, h, w₁, _ => by
        simp only [Sig.meet] at h; split at h
        · simp at h; rw [← h.1]; exact w₁
        · cases h
    | .fct n s x, .fct n' s' x', m, E, h, w₁, _ => by
        simp only [Sig.meet] at h; split at h
        · simp at h; rw [← h.1]; exact w₁
        · cases h
    | .val _, .typ _, _, _, h, _, _ | .val _, .sig _, _, _, h, _, _
    | .val _, .str _, _, _, h, _, _ | .val _, .fct _ _ _, _, _, h, _, _
    | .typ _, .val _, _, _, h, _, _ | .typ _, .sig _, _, _, h, _, _
    | .typ _, .str _, _, _, h, _, _ | .typ _, .fct _ _ _, _, _, h, _, _
    | .sig _, .val _, _, _, h, _, _ | .sig _, .typ _, _, _, h, _, _
    | .sig _, .str _, _, _, h, _, _ | .sig _, .fct _ _ _, _, _, h, _, _
    | .str _, .val _, _, _, h, _, _ | .str _, .typ _, _, _, h, _, _
    | .str _, .sig _, _, _, h, _, _ | .str _, .fct _ _ _, _, _, h, _, _
    | .fct _ _ _, .val _, _, _, h, _, _ | .fct _ _ _, .typ _, _, _, h, _, _
    | .fct _ _ _, .sig _, _, _, h, _, _ | .fct _ _ _, .str _, _, _, h, _, _ => by
        simp [Sig.meet] at h
  theorem Fields.meetL_WF : ∀ (r₁ r₂ m : Fields) (E : List Eqn),
      Fields.meetL r₁ r₂ = some (m, E) → r₁.WF → r₂.WF → m.WF
    | .nil, _, m, E, h, _, _ => by simp [Fields.meetL] at h; rw [← h.1]; trivial
    | .cons k s r, r₂, m, E, h, w₁, w₂ => by
        obtain ⟨m', E₀, h₀, h⟩ := Fields.meetL_cons_some h
        have ih := Fields.meetL_WF r r₂ m' E₀ h₀ w₁.2 w₂
        rcases h with ⟨_, rfl, _⟩ | ⟨s', ms, E', hk, hms, rfl, _⟩
        · exact ⟨w₁.1, ih⟩
        · exact ⟨Sig.meet_WF s s' ms E' hms w₁.1
            (Fields.WF_of_mem w₂ (Fields.mem_of_lookup hk)), ih⟩
end

/-! ## J1 core: the meet is below both operands, under any unifier of its equations -/

mutual
  theorem Sig.meet_lower : ∀ (s₁ s₂ m : Sig) (E : List Eqn) (θ : Subst),
      Sig.meet s₁ s₂ = some (m, E) → s₁.WF → s₂.WF → Unifies θ E →
      Sub (m.subst θ) (s₁.subst θ) ∧ Sub (m.subst θ) (s₂.subst θ)
    | .val a, .val b, m, E, θ, h, _, _, hu => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl⟩ := h
        have := (Unifies.cons.mp hu).1
        simp only [Sig.subst, this]; exact ⟨.val, .val⟩
    | .typ a, .typ b, m, E, θ, h, _, _, hu => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl⟩ := h
        have := (Unifies.cons.mp hu).1
        simp only [Sig.subst, this]; exact ⟨.typ, .typ⟩
    | .str r₁, .str r₂, m, E, θ, h, w₁, w₂, hu => by
        rw [Sig.meet_str] at h
        obtain ⟨⟨M, E'⟩, hM, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [Fields.meet] at hM
        obtain ⟨⟨mL, E₀⟩, hL, hM⟩ := Option.map_eq_some_iff.mp hM
        simp only [Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
        have hlab := Fields.meetL_labels hL
        have key := Fields.meetL_lower r₁ r₂ mL _ θ hL w₁.2 w₂.2 hu
        -- lookup in the result at a label of r₁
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
    | .sig x, .sig y, m, E, θ, h, w₁, _, _ => by
        simp only [Sig.meet] at h; split at h
        · rename_i hb
          simp at h; obtain ⟨rfl, rfl⟩ := h
          rw [← ASig.eq_of_beq hb]
          have := Sub.refl _ (Sig.WF_subst θ _ w₁); exact ⟨this, this⟩
        · cases h
    | .fct n s x, .fct n' s' x', m, E, θ, h, w₁, _, _ => by
        simp only [Sig.meet] at h; split at h
        · rename_i hb
          simp at h; obtain ⟨rfl, rfl⟩ := h
          rw [← Sig.eq_of_beq hb]
          have := Sub.refl _ (Sig.WF_subst θ _ w₁); exact ⟨this, this⟩
        · cases h
    | .val _, .typ _, _, _, _, h, _, _, _ | .val _, .sig _, _, _, _, h, _, _, _
    | .val _, .str _, _, _, _, h, _, _, _ | .val _, .fct _ _ _, _, _, _, h, _, _, _
    | .typ _, .val _, _, _, _, h, _, _, _ | .typ _, .sig _, _, _, _, h, _, _, _
    | .typ _, .str _, _, _, _, h, _, _, _ | .typ _, .fct _ _ _, _, _, _, h, _, _, _
    | .sig _, .val _, _, _, _, h, _, _, _ | .sig _, .typ _, _, _, _, h, _, _, _
    | .sig _, .str _, _, _, _, h, _, _, _ | .sig _, .fct _ _ _, _, _, _, h, _, _, _
    | .str _, .val _, _, _, _, h, _, _, _ | .str _, .typ _, _, _, _, h, _, _, _
    | .str _, .sig _, _, _, _, h, _, _, _ | .str _, .fct _ _ _, _, _, _, h, _, _, _
    | .fct _ _ _, .val _, _, _, _, h, _, _, _ | .fct _ _ _, .typ _, _, _, _, h, _, _, _
    | .fct _ _ _, .sig _, _, _, _, h, _, _, _ | .fct _ _ _, .str _, _, _, _, h, _, _, _ => by
        simp [Sig.meet] at h
  /-- Row version: at each label of `r₁`, the meet has a component below `r₁`'s (and below
  `r₂`'s, if shared). -/
  theorem Fields.meetL_lower : ∀ (r₁ r₂ m : Fields) (E : List Eqn) (θ : Subst),
      Fields.meetL r₁ r₂ = some (m, E) → r₁.WF → r₂.WF → Unifies θ E →
      ∀ l s, r₁.lookup l = some s → ∃ ms, m.lookup l = some ms ∧
        ((r₂.lookup l = none ∧ ms = s) ∨
          ∃ s', r₂.lookup l = some s' ∧ Sub (ms.subst θ) (s.subst θ) ∧
            Sub (ms.subst θ) (s'.subst θ))
    | .nil, _, _, _, _, _, _, _, _, l, s, hs => by simp [Fields.lookup] at hs
    | .cons k s r, r₂, m, E, θ, h, w₁, w₂, hu, l, s₀, hs => by
        obtain ⟨m', E₀, h₀, h⟩ := Fields.meetL_cons_some h
        rcases h with ⟨hk, rfl, rfl⟩ | ⟨s', ms, E', hk, hms, rfl, rfl⟩
        · simp only [Fields.lookup] at hs ⊢
          by_cases e : l = k
          · subst e; simp at hs; subst hs; exact ⟨_, by simp, .inl ⟨hk, rfl⟩⟩
          · simp only [e, ite_false] at hs ⊢
            exact Fields.meetL_lower r r₂ m' _ θ h₀ w₁.2 w₂ hu l s₀ hs
        · obtain ⟨hu', hu₀⟩ := Unifies.append.mp hu
          simp only [Fields.lookup] at hs ⊢
          by_cases e : l = k
          · subst e; simp at hs; subst hs
            exact ⟨_, by simp, .inr ⟨s', hk, Sig.meet_lower _ _ ms E' θ hms w₁.1
              (Fields.WF_of_mem w₂ (Fields.mem_of_lookup hk)) hu'⟩⟩
          · simp only [e, ite_false] at hs ⊢
            exact Fields.meetL_lower r r₂ m' E₀ θ h₀ w₁.2 w₂ hu₀ l s₀ hs
end

/-! ## J2 core: anything below both operands is below the meet, and unifies its equations -/

theorem Fields.mem_toList_subst' {θ : Subst} {l : Label} {s : Sig} :
    ∀ {r : Fields}, (l, s) ∈ r.toList → (l, s.subst θ) ∈ (r.subst θ).toList
  | .nil, h => by simp [Fields.toList] at h
  | .cons k t r, h => by
      simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [Fields.subst, Fields.toList]
      · simp [Fields.subst, Fields.toList, Fields.mem_toList_subst' h]

theorem FSub.tail {σ : Fields} {l : Label} {t : Sig} {rest : Fields}
    (h : FSub σ (.cons l t rest)) : FSub σ rest := by cases h; assumption

theorem Fields.head_mem (l : Label) (s : Sig) (r : Fields) : (l, s) ∈ (Fields.cons l s r).toList := by
  simp [Fields.toList]

mutual
  theorem Sig.meet_glb : ∀ (s₁ s₂ m : Sig) (E : List Eqn) (ρ : Subst) (Z : Sig),
      Sig.meet s₁ s₂ = some (m, E) → Sub Z (s₁.subst ρ) → Sub Z (s₂.subst ρ) →
      Unifies ρ E ∧ Sub Z (m.subst ρ)
    | .val a, .val b, m, E, ρ, Z, h, h₁, h₂ => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [Sig.subst] at h₁ h₂ ⊢
        have e₁ := Sub.inv_val h₁; subst e₁
        have e₂ := Sub.inv_val h₂; simp only [Sig.val.injEq] at e₂
        exact ⟨Unifies.cons.mpr ⟨e₂, fun _ h => by simp at h⟩, .val⟩
    | .typ a, .typ b, m, E, ρ, Z, h, h₁, h₂ => by
        simp [Sig.meet] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [Sig.subst] at h₁ h₂ ⊢
        have e₁ := Sub.inv_typ h₁; subst e₁
        have e₂ := Sub.inv_typ h₂; simp only [Sig.typ.injEq] at e₂
        exact ⟨Unifies.cons.mpr ⟨e₂, fun _ h => by simp at h⟩, .typ⟩
    | .str r₁, .str r₂, m, E, ρ, Z, h, h₁, h₂ => by
        rw [Sig.meet_str] at h
        obtain ⟨⟨M, E'⟩, hM, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        simp only [Fields.meet] at hM
        obtain ⟨⟨mL, E₀⟩, hL, hM⟩ := Option.map_eq_some_iff.mp hM
        simp only [Prod.mk.injEq] at hM; obtain ⟨rfl, rfl⟩ := hM
        simp only [Sig.subst] at h₁ h₂ ⊢
        obtain ⟨σ, rfl, f₁⟩ := Sub.inv_str h₁
        obtain ⟨σ', e, f₂⟩ := Sub.inv_str h₂
        simp only [Sig.str.injEq] at e; subst e
        obtain ⟨hu, key⟩ := Fields.meetL_glb r₁ r₂ mL _ ρ σ hL f₁ f₂
        refine ⟨hu, .str (FSub.of_forall fun l t ht => ?_)⟩
        obtain ⟨m₀, hm₀, rfl⟩ := Fields.mem_toList_subst ht
        rw [Fields.toList_append, List.mem_append] at hm₀
        rcases hm₀ with hm₀ | hm₀
        · exact key l m₀ hm₀
        · exact FSub.inv f₂ (Fields.mem_toList_subst' (Fields.mem_removeAll _ _ _ _ hm₀).1)
    | .sig x, .sig y, m, E, ρ, Z, h, h₁, _ => by
        simp only [Sig.meet] at h; split at h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ h => by simp at h, h₁⟩
        · cases h
    | .fct n s x, .fct n' s' x', m, E, ρ, Z, h, h₁, _ => by
        simp only [Sig.meet] at h; split at h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ h => by simp at h, h₁⟩
        · cases h
    | .val _, .typ _, _, _, _, _, h, _, _ | .val _, .sig _, _, _, _, _, h, _, _
    | .val _, .str _, _, _, _, _, h, _, _ | .val _, .fct _ _ _, _, _, _, _, h, _, _
    | .typ _, .val _, _, _, _, _, h, _, _ | .typ _, .sig _, _, _, _, _, h, _, _
    | .typ _, .str _, _, _, _, _, h, _, _ | .typ _, .fct _ _ _, _, _, _, _, h, _, _
    | .sig _, .val _, _, _, _, _, h, _, _ | .sig _, .typ _, _, _, _, _, h, _, _
    | .sig _, .str _, _, _, _, _, h, _, _ | .sig _, .fct _ _ _, _, _, _, _, h, _, _
    | .str _, .val _, _, _, _, _, h, _, _ | .str _, .typ _, _, _, _, _, h, _, _
    | .str _, .sig _, _, _, _, _, h, _, _ | .str _, .fct _ _ _, _, _, _, _, h, _, _
    | .fct _ _ _, .val _, _, _, _, _, h, _, _ | .fct _ _ _, .typ _, _, _, _, _, h, _, _
    | .fct _ _ _, .sig _, _, _, _, _, h, _, _ | .fct _ _ _, .str _, _, _, _, _, h, _, _ => by
        simp [Sig.meet] at h
  theorem Fields.meetL_glb : ∀ (r₁ r₂ m : Fields) (E : List Eqn) (ρ : Subst) (σ : Fields),
      Fields.meetL r₁ r₂ = some (m, E) → FSub σ (r₁.subst ρ) → FSub σ (r₂.subst ρ) →
      Unifies ρ E ∧ ∀ l ms, (l, ms) ∈ m.toList → ∃ s, σ.lookup l = some s ∧ Sub s (ms.subst ρ)
    | .nil, _, m, E, _, _, h, _, _ => by
        simp [Fields.meetL] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun _ h => by simp at h, fun _ _ h => by simp [Fields.toList] at h⟩
    | .cons k s r, r₂, m, E, ρ, σ, h, h₁, h₂ => by
        obtain ⟨m', E₀, h₀, h⟩ := Fields.meetL_cons_some h
        simp only [Fields.subst] at h₁
        obtain ⟨hu₀, key⟩ := Fields.meetL_glb r r₂ m' E₀ ρ σ h₀ h₁.tail h₂
        obtain ⟨σk, hσk, hsub⟩ := FSub.inv h₁ (Fields.head_mem _ _ _)
        rcases h with ⟨_, rfl, rfl⟩ | ⟨s', ms, E', hk, hms, rfl, rfl⟩
        · refine ⟨hu₀, fun l t ht => ?_⟩
          simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩ | ht
          · exact ⟨σk, hσk, hsub⟩
          · exact key l t ht
        · obtain ⟨σk', hσk', hsub'⟩ := FSub.inv h₂ (Fields.mem_toList_subst' (Fields.mem_of_lookup hk))
          rw [hσk] at hσk'; cases hσk'
          obtain ⟨hu', hms'⟩ := Sig.meet_glb s s' ms E' ρ σk hms hsub hsub'
          refine ⟨Unifies.append.mpr ⟨hu', hu₀⟩, fun l t ht => ?_⟩
          simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩ | ht
          · exact ⟨σk, hσk, hms'⟩
          · exact key l t ht
end

/-! ## J3 core: in the first-order fragment, a common lower bound makes the meet defined -/

mutual
  /-- First-order signatures: no `[= Ξ]` or functor components. -/
  def Sig.FO : Sig → Prop
    | .val _ => True
    | .typ _ => True
    | .str r => r.FO
    | .sig _ => False
    | .fct _ _ _ => False
  def Fields.FO : Fields → Prop
    | .nil => True
    | .cons _ s r => s.FO ∧ r.FO
end

mutual
  theorem Sig.FO_subst (ρ : Subst) : ∀ s : Sig, s.FO → (s.subst ρ).FO
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .str r, h => Fields.FO_subst ρ r h
    | .sig _, h => h.elim
    | .fct _ _ _, h => h.elim
  theorem Fields.FO_subst (ρ : Subst) : ∀ r : Fields, r.FO → (r.subst ρ).FO
    | .nil, _ => trivial
    | .cons _ s r, h => ⟨Sig.FO_subst ρ s h.1, Fields.FO_subst ρ r h.2⟩
end

theorem Fields.FO_of_lookup {l : Label} {s : Sig} : ∀ {r : Fields}, r.FO → r.lookup l = some s → s.FO
  | .nil, _, h => by simp [Fields.lookup] at h
  | .cons k t r, f, h => by
      simp only [Fields.lookup] at h
      split at h
      · cases h; exact f.1
      · exact Fields.FO_of_lookup f.2 h

theorem Fields.meetL_cons_of {k : Label} {s : Sig} {r r₂ m' : Fields} {E₀ : List Eqn}
    (h₀ : Fields.meetL r r₂ = some (m', E₀))
    (h : r₂.lookup k = none ∨ ∃ s' q, r₂.lookup k = some s' ∧ Sig.meet s s' = some q) :
    ∃ p, Fields.meetL (.cons k s r) r₂ = some p := by
  rcases h with hk | ⟨s', ⟨ms, E'⟩, hk, hms⟩
  · exact ⟨(.cons k s m', E₀), by simp [Fields.meetL, h₀, hk]⟩
  · exact ⟨(.cons k ms m', E' ++ E₀), by simp [Fields.meetL, h₀, hk, hms]⟩

mutual
  theorem Sig.meet_defined : ∀ (s₁ s₂ : Sig) (ρ : Subst) (Z : Sig), s₁.FO → s₂.FO →
      Sub Z (s₁.subst ρ) → Sub Z (s₂.subst ρ) → ∃ p, Sig.meet s₁ s₂ = some p
    | .val a, s₂, ρ, Z, _, f₂, h₁, h₂ => by
        simp only [Sig.subst] at h₁; rw [Sub.inv_val h₁] at h₂
        cases s₂ with
        | val b => exact ⟨_, rfl⟩
        | sig _ => exact f₂.elim
        | fct _ _ _ => exact f₂.elim
        | _ => simp only [Sig.subst] at h₂; cases h₂
    | .typ a, s₂, ρ, Z, _, f₂, h₁, h₂ => by
        simp only [Sig.subst] at h₁; rw [Sub.inv_typ h₁] at h₂
        cases s₂ with
        | typ b => exact ⟨_, rfl⟩
        | sig _ => exact f₂.elim
        | fct _ _ _ => exact f₂.elim
        | _ => simp only [Sig.subst] at h₂; cases h₂
    | .str r₁, s₂, ρ, Z, f₁, f₂, h₁, h₂ => by
        simp only [Sig.subst] at h₁
        obtain ⟨σ, rfl, g₁⟩ := Sub.inv_str h₁
        cases s₂ with
        | str r₂ =>
            simp only [Sig.subst] at h₂
            obtain ⟨σ', e, g₂⟩ := Sub.inv_str h₂
            simp only [Sig.str.injEq] at e; subst e
            obtain ⟨⟨mL, E⟩, hL⟩ := Fields.meetL_defined r₁ r₂ ρ σ f₁ f₂ g₁ g₂
            exact ⟨(.str (mL.append (r₂.removeAll r₁.labels)), E), by simp [Sig.meet, hL]⟩
        | sig _ => exact f₂.elim
        | fct _ _ _ => exact f₂.elim
        | _ => simp only [Sig.subst] at h₂; cases h₂
    | .sig _, _, _, _, f₁, _, _, _ => f₁.elim
    | .fct _ _ _, _, _, _, f₁, _, _, _ => f₁.elim
  theorem Fields.meetL_defined : ∀ (r₁ r₂ : Fields) (ρ : Subst) (σ : Fields), r₁.FO → r₂.FO →
      FSub σ (r₁.subst ρ) → FSub σ (r₂.subst ρ) → ∃ p, Fields.meetL r₁ r₂ = some p
    | .nil, _, _, _, _, _, _, _ => ⟨_, rfl⟩
    | .cons k s r, r₂, ρ, σ, f₁, f₂, h₁, h₂ => by
        simp only [Fields.subst] at h₁
        obtain ⟨⟨m', E₀⟩, h₀⟩ := Fields.meetL_defined r r₂ ρ σ f₁.2 f₂ h₁.tail h₂
        refine Fields.meetL_cons_of h₀ ?_
        cases hk : r₂.lookup k with
        | none => exact .inl rfl
        | some s' =>
          obtain ⟨σk, hσk, hsub⟩ := FSub.inv h₁ (Fields.head_mem _ _ _)
          obtain ⟨σk', hσk', hsub'⟩ :=
            FSub.inv h₂ (Fields.mem_toList_subst' (Fields.mem_of_lookup hk))
          rw [hσk] at hσk'; cases hσk'
          exact .inr ⟨s', Sig.meet_defined s s' ρ σk f₁.1 (Fields.FO_of_lookup f₂ hk) hsub hsub'
            |>.choose, rfl, (Sig.meet_defined s s' ρ σk f₁.1 (Fields.FO_of_lookup f₂ hk) hsub hsub').choose_spec⟩
end

/-! ## Prefix bookkeeping -/

/-- Witnesses for `S₁` from a substitution on the combined prefix. -/
theorem Subst.comp_shiftBy {n₁ n₂ k : Nat} {ρ : Subst} (hρ : ∀ i, n₁ + n₂ ≤ i → ρ i = .var (i - (n₁ + n₂) + k)) (i : Nat) :
    (Subst.shiftBy n₂).comp ρ i = Subst.inst n₁ k (fun j => ρ (j + n₂)) i := by
  simp only [Subst.comp, Subst.shiftBy, Ty.subst, Subst.inst]
  split
  · rfl
  · rw [hρ _ (by omega)]; congr 1; omega

theorem Subst.comp_liftShift {n₁ n₂ k : Nat} {ρ : Subst} (hρ : ∀ i, n₁ + n₂ ≤ i → ρ i = .var (i - (n₁ + n₂) + k)) (i : Nat) :
    (Subst.liftShift n₂ n₁).comp ρ i = Subst.inst n₂ k ρ i := by
  simp only [Subst.comp, Subst.liftShift, Subst.inst]
  split
  · rfl
  · simp only [Ty.subst]; rw [hρ _ (by omega)]; congr 1; omega

/-! ## J1–J3 -/

/-- Unfolding a successful join. -/
theorem ASig.join_some {S₁ S₂ J : ASig} (h : S₁.join S₂ = some J) :
    ∃ n₁ r₁ n₂ r₂ M E θ, S₁ = .ex n₁ (.str r₁) ∧ S₂ = .ex n₂ (.str r₂) ∧
      Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) = some (M, E) ∧
      unify (n₁ + n₂) E = some θ ∧ J = .ex (n₁ + n₂) (.str (M.subst θ)) := by
  obtain ⟨n₁, s₁⟩ := S₁
  obtain ⟨n₂, s₂⟩ := S₂
  cases s₁ <;> cases s₂ <;> first | (simp [ASig.join] at h; done) | skip
  rename_i r₁ r₂
  cases hM : Fields.meet (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁)) with
  | none => simp [ASig.join, hM] at h
  | some p =>
    obtain ⟨M, E⟩ := p
    cases hθ : unify (n₁ + n₂) E with
    | none => simp [ASig.join, hM, hθ] at h
    | some θ =>
      simp only [ASig.join, hM, hθ, Option.some.injEq] at h
      exact ⟨n₁, r₁, n₂, r₂, M, E, θ, rfl, rfl, hM, hθ, h.symm⟩

/-- **J1** (and W1 for join): the join is well-formed and below both operands. -/
theorem ASig.join_sub {S₁ S₂ J : ASig} (w₁ : S₁.WF) (w₂ : S₂.WF) (h : S₁.join S₂ = some J) :
    J.WF ∧ ASub J S₁ ∧ ASub J S₂ := by
  obtain ⟨n₁, r₁, n₂, r₂, M, E, θ, rfl, rfl, hM, hθ, rfl⟩ := ASig.join_some h
  have spec := unify_spec _ _ _ hθ
  have hmeet : Sig.meet (.str (r₁.subst (Subst.shiftBy n₂))) (.str (r₂.subst (Subst.liftShift n₂ n₁)))
      = some (.str M, E) := by rw [Sig.meet_str, hM]; rfl
  have v₁ := Sig.WF_subst (Subst.shiftBy n₂) (.str r₁) w₁
  have v₂ := Sig.WF_subst (Subst.liftShift n₂ n₁) (.str r₂) w₂
  obtain ⟨A, B⟩ := Sig.meet_lower _ _ _ E θ hmeet v₁ v₂ spec.sound
  have hrig : ∀ i, n₁ + n₂ ≤ i → θ i = .var (i - (n₁ + n₂) + (n₁ + n₂)) := fun i hi => by
    rw [spec.rigid i hi]; congr 1; omega
  refine ⟨Sig.WF_subst θ _ (Sig.meet_WF _ _ _ _ hmeet v₁ v₂), .ex (fun j => θ (j + n₂)) ?_, .ex θ ?_⟩
  · rw [← Sig.subst_ext (Subst.comp_shiftBy hrig), ← Sig.subst_comp]; exact A
  · rw [← Sig.subst_ext (Subst.comp_liftShift hrig), ← Sig.subst_comp]; exact B

/-- The combined witnesses of a common lower bound `∃k.Σ`. -/
def glbWitness (n₂ : Nat) (ts₁ ts₂ : Nat → Ty) : Nat → Ty :=
  fun i => if i < n₂ then ts₂ i else ts₁ (i - n₂)

theorem inst_glbWitness_rigid (n₁ n₂ k : Nat) (ts₁ ts₂ : Nat → Ty) (i : Nat) (hi : n₁ + n₂ ≤ i) :
    Subst.inst (n₁ + n₂) k (glbWitness n₂ ts₁ ts₂) i = .var (i - (n₁ + n₂) + k) := by
  simp [Subst.inst, show ¬ i < n₁ + n₂ by omega]

theorem inst_glbWitness_left (n₁ n₂ k : Nat) (ts₁ ts₂ : Nat → Ty) (i : Nat) :
    Subst.inst n₁ k (fun j => Subst.inst (n₁ + n₂) k (glbWitness n₂ ts₁ ts₂) (j + n₂)) i =
      Subst.inst n₁ k ts₁ i := by
  simp only [Subst.inst, glbWitness]
  split
  · simp [show i + n₂ < n₁ + n₂ by omega, show ¬ (i + n₂ < n₂) by omega]
  · rfl

theorem inst_glbWitness_right (n₁ n₂ k : Nat) (ts₁ ts₂ : Nat → Ty) (i : Nat) :
    Subst.inst n₂ k (Subst.inst (n₁ + n₂) k (glbWitness n₂ ts₁ ts₂)) i = Subst.inst n₂ k ts₂ i := by
  simp only [Subst.inst, glbWitness]
  split
  · simp [show i < n₁ + n₂ by omega, *]
  · rfl

/-- Rewrite a common lower bound's two subtyping facts into the combined prefix. -/
theorem glb_setup {n₁ n₂ k : Nat} {r₁ r₂ : Fields} {Z : Sig} {ts₁ ts₂ : Nat → Ty}
    (h₁ : Sub Z ((Sig.str r₁).subst (Subst.inst n₁ k ts₁)))
    (h₂ : Sub Z ((Sig.str r₂).subst (Subst.inst n₂ k ts₂))) :
    let ρ := Subst.inst (n₁ + n₂) k (glbWitness n₂ ts₁ ts₂)
    Sub Z ((Sig.str (r₁.subst (Subst.shiftBy n₂))).subst ρ) ∧
    Sub Z ((Sig.str (r₂.subst (Subst.liftShift n₂ n₁))).subst ρ) := by
  intro ρ
  have hρ := inst_glbWitness_rigid n₁ n₂ k ts₁ ts₂
  refine ⟨?_, ?_⟩
  · have e : (Sig.str (r₁.subst (Subst.shiftBy n₂))).subst ρ = (Sig.str r₁).subst (Subst.inst n₁ k ts₁) := by
      show ((Sig.str r₁).subst (Subst.shiftBy n₂)).subst ρ = _
      rw [Sig.subst_comp, Sig.subst_ext (Subst.comp_shiftBy hρ),
        Sig.subst_ext (inst_glbWitness_left n₁ n₂ k ts₁ ts₂)]
    rw [e]; exact h₁
  · have e : (Sig.str (r₂.subst (Subst.liftShift n₂ n₁))).subst ρ = (Sig.str r₂).subst (Subst.inst n₂ k ts₂) := by
      show ((Sig.str r₂).subst (Subst.liftShift n₂ n₁)).subst ρ = _
      rw [Sig.subst_comp, Sig.subst_ext (Subst.comp_liftShift hρ),
        Sig.subst_ext (inst_glbWitness_right n₁ n₂ k ts₁ ts₂)]
    rw [e]; exact h₂

/-- **J2**: the join is the greatest lower bound. -/
theorem ASig.join_glb {S₁ S₂ J Ξ : ASig} (h₁ : ASub Ξ S₁) (h₂ : ASub Ξ S₂)
    (h : S₁.join S₂ = some J) : ASub Ξ J := by
  obtain ⟨n₁, r₁, n₂, r₂, M, E, θ, rfl, rfl, hM, hθ, rfl⟩ := ASig.join_some h
  obtain ⟨k, Z⟩ := Ξ
  cases h₁ with | ex ts₁ h₁ =>
  cases h₂ with | ex ts₂ h₂ =>
  obtain ⟨g₁, g₂⟩ := glb_setup h₁ h₂
  have hmeet : Sig.meet (.str (r₁.subst (Subst.shiftBy n₂))) (.str (r₂.subst (Subst.liftShift n₂ n₁)))
      = some (.str M, E) := by rw [Sig.meet_str, hM]; rfl
  obtain ⟨hu, hZ⟩ := Sig.meet_glb _ _ _ E _ Z hmeet g₁ g₂
  have mgu := (unify_spec _ _ _ hθ).mgu _ hu
  refine .ex (glbWitness n₂ ts₁ ts₂) ?_
  show Sub Z (((Sig.str M).subst θ).subst _)
  rw [Sig.subst_comp, Sig.subst_ext (σ := θ.comp _) (τ := _) mgu]; exact hZ

/-- **J3** (first-order fragment): if some `Ξ` is below both structures, their join is defined. -/
theorem ASig.join_defined {n₁ n₂ : Nat} {r₁ r₂ : Fields} (f₁ : r₁.FO) (f₂ : r₂.FO) {Ξ : ASig}
    (h₁ : ASub Ξ (.ex n₁ (.str r₁))) (h₂ : ASub Ξ (.ex n₂ (.str r₂))) :
    ∃ J, (ASig.ex n₁ (.str r₁)).join (.ex n₂ (.str r₂)) = some J := by
  obtain ⟨k, Z⟩ := Ξ
  cases h₁ with | ex ts₁ h₁ =>
  cases h₂ with | ex ts₂ h₂ =>
  obtain ⟨g₁, g₂⟩ := glb_setup h₁ h₂
  obtain ⟨⟨m, E⟩, hm⟩ := Sig.meet_defined (.str _) (.str _) _ Z (Fields.FO_subst _ r₁ f₁) (Fields.FO_subst _ r₂ f₂) g₁ g₂
  rw [Sig.meet_str] at hm
  obtain ⟨⟨M, E'⟩, hM, e⟩ := Option.map_eq_some_iff.mp hm
  simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
  have hmeet : Sig.meet (.str (r₁.subst (Subst.shiftBy n₂))) (.str (r₂.subst (Subst.liftShift n₂ n₁)))
      = some (.str M, E') := by rw [Sig.meet_str, hM]; rfl
  obtain ⟨hu, _⟩ := Sig.meet_glb _ _ _ E' _ Z hmeet g₁ g₂
  have hinj : RigidInj (n₁ + n₂) (Subst.inst (n₁ + n₂) k (glbWitness n₂ ts₁ ts₂)) := by
    refine ⟨fun i hi => ⟨_, inst_glbWitness_rigid n₁ n₂ k ts₁ ts₂ i hi⟩, fun i i' hi hi' e => ?_⟩
    rw [inst_glbWitness_rigid _ _ _ _ _ i hi, inst_glbWitness_rigid _ _ _ _ _ i' hi'] at e
    simp only [Ty.var.injEq] at e; omega
  obtain ⟨θ, hθ⟩ := unify_complete _ _ hinj E' hu
  exact ⟨.ex (n₁ + n₂) (.str (M.subst θ)), by simp [ASig.join, hM, hθ]⟩

end RowModules
