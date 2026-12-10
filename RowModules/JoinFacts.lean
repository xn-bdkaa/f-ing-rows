import RowModules.UnifyFacts
import RowModules.Layer1Facts

/-!
# Lemmas for the join and matching proofs

Row helpers, inversion of subtyping, the first-order fragment `Sig.FO`, and the bookkeeping that
moves a common lower bound's witnesses into the combined prefix of a join. The join theorems
themselves (J1–J3) are in `JoinGen.lean`, after N1, which they use.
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

/-! ## More row helpers -/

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

/-! ## The first-order fragment -/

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

end RowModules
