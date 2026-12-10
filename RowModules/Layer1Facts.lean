import RowModules.Rows

/-!
# Layer 1 facts (step 4a.3): W1–W3 and O1 of `docs/layer1-spec.md` §8

All theorems are about the **raw** operations of `Rows` (no normal form).
-/

namespace RowModules

/-! ## Row infrastructure -/

namespace Fields

theorem mem_labels_of_mem : ∀ {r : Fields} {l : Label} {s : Sig},
    (l, s) ∈ r.toList → l ∈ r.labels
  | .nil, _, _, h => by simp [toList] at h
  | .cons k t r, l, s, h => by
      simp only [toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [labels]
      · simp [labels, mem_labels_of_mem h]

theorem lookup_of_mem : ∀ {r : Fields}, r.labels.Nodup → ∀ {l : Label} {s : Sig},
    (l, s) ∈ r.toList → r.lookup l = some s
  | .nil, _, _, _, h => by simp [toList] at h
  | .cons k t r, hnd, l, s, h => by
      simp only [labels, List.nodup_cons] at hnd
      simp only [toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [lookup]
      · have hne : l ≠ k := fun e => hnd.1 (e ▸ mem_labels_of_mem h)
        simp [lookup, hne, lookup_of_mem hnd.2 h]

theorem WF_of_mem : ∀ {r : Fields}, r.WF → ∀ {l : Label} {s : Sig},
    (l, s) ∈ r.toList → s.WF
  | .nil, _, _, _, h => by simp [toList] at h
  | .cons k t r, hwf, l, s, h => by
      simp only [toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact hwf.1
      · exact WF_of_mem hwf.2 h

end Fields

/-- Width/depth characterisation: it suffices that every entry of `r'` is found in `r` at a
subtype. -/
theorem FSub.of_forall {r : Fields} :
    ∀ {r' : Fields}, (∀ l s', (l, s') ∈ r'.toList → ∃ s, r.lookup l = some s ∧ Sub s s') →
      FSub r r'
  | .nil, _ => .nil
  | .cons l s' rest, h => by
      obtain ⟨s, hl, hs⟩ := h l s' (by simp [Fields.toList])
      exact .cons hl hs (FSub.of_forall fun k t hk => h k t (by simp [Fields.toList, hk]))

/-- **The general width fact.** A row whose entries are among the entries of a well-formed row
`r` is a supertype of `r`. -/
theorem Sub.of_entries {r r' : Fields} (hnd : r.labels.Nodup) (hwf : r.WF)
    (h : ∀ l s, (l, s) ∈ r'.toList → (l, s) ∈ r.toList) : Sub (.str r) (.str r') :=
  .str (FSub.of_forall fun l s' hm =>
    ⟨s', Fields.lookup_of_mem hnd (h l s' hm), Sub.refl s' (Fields.WF_of_mem hwf (h l s' hm))⟩)

/-! ## Lemmas about the row helpers -/

namespace Fields

theorem mem_of_lookup : ∀ {r : Fields} {l : Label} {s : Sig}, r.lookup l = some s → (l, s) ∈ r.toList
  | .nil, _, _, h => by simp [lookup] at h
  | .cons k t r, l, s, h => by
      by_cases hk : l = k
      · subst hk; simp [lookup] at h; subst h; simp [toList]
      · simp [lookup, hk] at h; simp [toList, mem_of_lookup h]

theorem mem_removeAll (L : List Label) (l : Label) (s : Sig) :
    ∀ r : Fields, (l, s) ∈ (r.removeAll L).toList → (l, s) ∈ r.toList ∧ l ∉ L
  | .nil, h => by simp [removeAll, toList] at h
  | .cons k t r, h => by
      by_cases hk : k ∈ L
      · simp only [removeAll, hk, ite_true] at h
        have := mem_removeAll L l s r h
        exact ⟨by simp [toList, this.1], this.2⟩
      · simp only [removeAll, hk, ite_false, toList, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact ⟨by simp [toList], hk⟩
        · have := mem_removeAll L l s r h
          exact ⟨by simp [toList, this.1], this.2⟩

theorem labels_removeAll_sublist (L : List Label) : ∀ r : Fields, (r.removeAll L).labels.Sublist r.labels
  | .nil => by simp [removeAll, labels]
  | .cons k t r => by
      by_cases hk : k ∈ L
      · simp only [removeAll, hk, ite_true, labels]
        exact (labels_removeAll_sublist L r).cons k
      · simp only [removeAll, hk, ite_false, labels]
        exact (labels_removeAll_sublist L r).cons_cons k

theorem not_mem_of_mem_labels_removeAll (L : List Label) :
    ∀ (r : Fields) {l : Label}, l ∈ (r.removeAll L).labels → l ∉ L
  | .nil, _, h => by simp [removeAll, labels] at h
  | .cons k t r, l, h => by
      by_cases hk : k ∈ L
      · simp only [removeAll, hk, ite_true] at h
        exact not_mem_of_mem_labels_removeAll L r h
      · simp only [removeAll, hk, ite_false, labels, List.mem_cons] at h
        rcases h with rfl | h
        · exact hk
        · exact not_mem_of_mem_labels_removeAll L r h

theorem WF_removeAll (L : List Label) : ∀ r : Fields, r.WF → (r.removeAll L).WF
  | .nil, _ => by simp [removeAll, Fields.WF]
  | .cons k t r, ⟨ht, hr⟩ => by
      by_cases hk : k ∈ L
      · simp only [removeAll, hk, ite_true]; exact WF_removeAll L r hr
      · simp only [removeAll, hk, ite_false]; exact ⟨ht, WF_removeAll L r hr⟩

theorem toList_append : ∀ r₁ r₂ : Fields, (r₁.append r₂).toList = r₁.toList ++ r₂.toList
  | .nil, _ => by simp [append, toList]
  | .cons l s r, r₂ => by simp [append, toList, toList_append r r₂]

theorem labels_append : ∀ r₁ r₂ : Fields, (r₁.append r₂).labels = r₁.labels ++ r₂.labels
  | .nil, _ => by simp [append, labels]
  | .cons l s r, r₂ => by simp [append, labels, labels_append r r₂]

theorem WF_append : ∀ r₁ r₂ : Fields, r₁.WF → r₂.WF → (r₁.append r₂).WF
  | .nil, _, _, h₂ => by simpa [append] using h₂
  | .cons l s r, r₂, ⟨hs, hr⟩, h₂ => ⟨hs, WF_append r r₂ hr h₂⟩

theorem labels_update (l : Label) (s' : Sig) : ∀ r : Fields, (r.update l s').labels = r.labels
  | .nil => rfl
  | .cons k t r => by
      by_cases hk : k = l
      · simp [update, hk, labels]
      · simp [update, hk, labels, labels_update l s' r]

theorem WF_update (l : Label) (s' : Sig) (hs' : s'.WF) : ∀ r : Fields, r.WF → (r.update l s').WF
  | .nil, _ => by simp [update, Fields.WF]
  | .cons k t r, ⟨ht, hr⟩ => by
      by_cases hk : k = l
      · simp only [update, hk, ite_true]; exact ⟨hs', hr⟩
      · simp only [update, hk, ite_false]; exact ⟨ht, WF_update l s' hs' r hr⟩

theorem mem_update (l : Label) (s' : Sig) :
    ∀ (r : Fields), r.labels.Nodup → ∀ {k : Label} {t : Sig}, (k, t) ∈ (r.update l s').toList →
      (k = l ∧ t = s') ∨ (k ≠ l ∧ (k, t) ∈ r.toList)
  | .nil, _, _, _, h => by simp [update, toList] at h
  | .cons j u r, hnd, k, t, h => by
      simp only [labels, List.nodup_cons] at hnd
      by_cases hj : j = l
      · subst hj
        simp only [update, ite_true, toList, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact .inl ⟨rfl, rfl⟩
        · have hk : k ≠ j := fun e => hnd.1 (e ▸ mem_labels_of_mem h)
          exact .inr ⟨hk, by simp [toList, h]⟩
      · simp only [update, hj, ite_false, toList, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact .inr ⟨hj, by simp [toList]⟩
        · rcases mem_update l s' r hnd.2 h with h' | ⟨hne, hm⟩
          · exact .inl h'
          · exact .inr ⟨hne, by simp [toList, hm]⟩

end Fields

/-! ## Substitution preserves labels and well-formedness -/

theorem Fields.labels_subst (σ : Subst) : ∀ r : Fields, (r.subst σ).labels = r.labels
  | .nil => rfl
  | .cons l s r => by simp [Fields.subst, Fields.labels, Fields.labels_subst σ r]

mutual
  theorem Sig.WF_subst : ∀ (σ : Subst) (s : Sig), s.WF → (s.subst σ).WF
    | _, .val _, _ => trivial
    | _, .typ _, _ => trivial
    | σ, .sig x, h => ASig.WF_subst σ x h
    | σ, .str r, ⟨hnd, hr⟩ => ⟨by rw [Fields.labels_subst]; exact hnd, Fields.WF_subst σ r hr⟩
    | σ, .fct n s x, ⟨hs, hx⟩ => ⟨Sig.WF_subst _ s hs, ASig.WF_subst _ x hx⟩
  theorem ASig.WF_subst : ∀ (σ : Subst) (x : ASig), x.WF → (x.subst σ).WF
    | σ, .ex n s, h => Sig.WF_subst _ s h
  theorem Fields.WF_subst : ∀ (σ : Subst) (r : Fields), r.WF → (r.subst σ).WF
    | _, .nil, _ => trivial
    | σ, .cons l s r, ⟨hs, hr⟩ => ⟨Sig.WF_subst σ s hs, Fields.WF_subst σ r hr⟩
end

/-! ## W2: width facts on rows (one ∃ prefix) -/

/-- `{r} ≤ {r ∖ L}`. -/
theorem Sub.removeAll {r : Fields} (hnd : r.labels.Nodup) (hwf : r.WF) (L : List Label) :
    Sub (.str r) (.str (r.removeAll L)) :=
  Sub.of_entries hnd hwf fun l s h => (Fields.mem_removeAll L l s r h).1

theorem nodup_append {r₁ r₂ : Fields} (h₁ : r₁.labels.Nodup) (h₂ : r₂.labels.Nodup)
    (hd : ∀ l ∈ r₁.labels, l ∉ r₂.labels) : (r₁.append r₂).labels.Nodup := by
  rw [Fields.labels_append, List.nodup_append]
  exact ⟨h₁, h₂, fun a ha b hb e => hd a ha (e ▸ hb)⟩

/-- `{r₁ ⊎ r₂} ≤ {r₁}` and `≤ {r₂}`. -/
theorem Sub.append_left {r₁ r₂ : Fields} (hnd : (r₁.append r₂).labels.Nodup)
    (hwf : (r₁.append r₂).WF) : Sub (.str (r₁.append r₂)) (.str r₁) :=
  Sub.of_entries hnd hwf fun l s h => by rw [Fields.toList_append]; exact List.mem_append_left _ h

theorem Sub.append_right {r₁ r₂ : Fields} (hnd : (r₁.append r₂).labels.Nodup)
    (hwf : (r₁.append r₂).WF) : Sub (.str (r₁.append r₂)) (.str r₂) :=
  Sub.of_entries hnd hwf fun l s h => by rw [Fields.toList_append]; exact List.mem_append_right _ h

/-- Override is well-formed and below its left operand: `{r₁ // r₂} ≤ {r₁}`. -/
theorem Fields.override_wf {r₁ r₂ : Fields} (h₁ : r₁.labels.Nodup) (h₂ : r₂.labels.Nodup)
    (w₁ : r₁.WF) (w₂ : r₂.WF) :
    (Fields.override r₁ r₂).labels.Nodup ∧ (Fields.override r₁ r₂).WF :=
  ⟨nodup_append h₁ ((Fields.labels_removeAll_sublist _ r₂).nodup h₂)
      (fun l hl hl' => Fields.not_mem_of_mem_labels_removeAll _ r₂ hl' hl),
   Fields.WF_append _ _ w₁ (Fields.WF_removeAll _ r₂ w₂)⟩

theorem Sub.override_left {r₁ r₂ : Fields} (h₁ : r₁.labels.Nodup) (h₂ : r₂.labels.Nodup)
    (w₁ : r₁.WF) (w₂ : r₂.WF) : Sub (.str (Fields.override r₁ r₂)) (.str r₁) :=
  let ⟨hnd, hwf⟩ := Fields.override_wf h₁ h₂ w₁ w₂
  Sub.append_left hnd hwf

/-! ## W1 and W3: removal at a path is well-formed and a supertype -/

/-- Removal at a path yields a well-formed supertype. -/
theorem Sig.removePath_sub : ∀ (p : List Label) (s s' : Sig), s.WF → s.removePath p = some s' →
    s'.WF ∧ Sub s s'
  | [l], .str r, s', ⟨hnd, hwf⟩, h => by
      simp only [Sig.removePath] at h
      split at h
      · cases h
        exact ⟨⟨(Fields.labels_removeAll_sublist _ r).nodup hnd, Fields.WF_removeAll _ r hwf⟩,
               Sub.removeAll hnd hwf _⟩
      · cases h
  | l :: m :: q, .str r, s', ⟨hnd, hwf⟩, h => by
      simp only [Sig.removePath] at h
      split at h
      · rename_i s₁ hl
        cases h₁ : s₁.removePath (m :: q) with
        | none => rw [h₁] at h; cases h
        | some s₁' =>
            rw [h₁] at h; cases h
            have hs₁ : s₁.WF := Fields.WF_of_mem hwf (Fields.mem_of_lookup hl)
            obtain ⟨hw₁', hsub₁⟩ := Sig.removePath_sub (m :: q) s₁ s₁' hs₁ h₁
            refine ⟨⟨by rw [Fields.labels_update]; exact hnd, Fields.WF_update _ _ hw₁' r hwf⟩, ?_⟩
            refine .str (FSub.of_forall fun k t hm => ?_)
            rcases Fields.mem_update l s₁' r hnd hm with ⟨rfl, rfl⟩ | ⟨_, hm'⟩
            · exact ⟨s₁, hl, hsub₁⟩
            · exact ⟨t, Fields.lookup_of_mem hnd hm', Sub.refl t (Fields.WF_of_mem hwf hm')⟩
      · cases h
  | [], _, _, _, h => by simp [Sig.removePath] at h
  | _ :: _, .val _, _, _, h => by simp [Sig.removePath] at h
  | _ :: _, .typ _, _, _, h => by simp [Sig.removePath] at h
  | _ :: _, .sig _, _, _, h => by simp [Sig.removePath] at h
  | _ :: _, .fct _ _ _, _, _, h => by simp [Sig.removePath] at h

/-! ## ∃-level statements (W1–W3 of `layer1-spec.md` §8 for abstract signatures) -/

theorem Subst.inst_shiftBy (n₁ n₂ : Nat) (i : Nat) :
    Subst.inst n₁ (n₁ + n₂) (fun j => .var (j + n₂)) i = Subst.shiftBy n₂ i := by
  unfold Subst.inst Subst.shiftBy; split <;> first | rfl | (congr 1; omega)

theorem Subst.inst_liftShift (n₁ n₂ : Nat) (i : Nat) :
    Subst.inst n₂ (n₁ + n₂) Ty.var i = Subst.liftShift n₂ n₁ i := by
  unfold Subst.inst Subst.liftShift; split <;> first | rfl | (congr 1; omega)

/-- W3: removal at a path is a well-formed supertype, under the same ∃ prefix. -/
theorem ASig.remove_sub {x y : ASig} (p : List Label) (hx : x.WF) (h : x.remove p = some y) :
    y.WF ∧ ASub x y := by
  obtain ⟨n, s⟩ := x
  simp only [ASig.remove, Option.map_eq_some_iff] at h
  obtain ⟨s', hs', rfl⟩ := h
  obtain ⟨hw, hsub⟩ := Sig.removePath_sub p s s' hx hs'
  exact ⟨hw, .ex Ty.var (by rw [Sig.subst_inst_self]; exact hsub)⟩

/-- W2 (difference): `S₁ \\ S₂` is a well-formed supertype of S₁. -/
theorem ASig.diff_sub {x y z : ASig} (hx : x.WF) (h : x.diff y = some z) : z.WF ∧ ASub x z := by
  obtain ⟨n, s₁⟩ := x; obtain ⟨m, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig.diff, reduceCtorEq] at h
  rename_i r₁ r₂
  cases h
  obtain ⟨hnd, hwf⟩ := hx
  refine ⟨⟨(Fields.labels_removeAll_sublist _ r₁).nodup hnd, Fields.WF_removeAll _ r₁ hwf⟩, ?_⟩
  exact .ex Ty.var (by rw [Sig.subst_inst_self]; exact Sub.removeAll hnd hwf _)

/-- W1 + W2 (extension): `S₁ + S₂` is well-formed and below both operands. -/
theorem ASig.ext_sub {x y z : ASig} (hx : x.WF) (hy : y.WF) (h : x.ext y = some z) :
    z.WF ∧ ASub z x ∧ ASub z y := by
  obtain ⟨n₁, s₁⟩ := x; obtain ⟨n₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig.ext, reduceCtorEq] at h
  rename_i r₁ r₂
  split at h
  · rename_i hd
    cases h
    obtain ⟨h₁, w₁⟩ := hx; obtain ⟨h₂, w₂⟩ := hy
    simp only [Fields.disjoint, List.all_eq_true, decide_eq_true_eq] at hd
    have hnd : ((r₁.subst (Subst.shiftBy n₂)).append (r₂.subst (Subst.liftShift n₂ n₁))).labels.Nodup :=
      nodup_append (by rw [Fields.labels_subst]; exact h₁) (by rw [Fields.labels_subst]; exact h₂)
        (by rw [Fields.labels_subst, Fields.labels_subst]; exact hd)
    have hwf := Fields.WF_append (r₁.subst (Subst.shiftBy n₂)) (r₂.subst (Subst.liftShift n₂ n₁))
      (Fields.WF_subst (Subst.shiftBy n₂) r₁ w₁) (Fields.WF_subst (Subst.liftShift n₂ n₁) r₂ w₂)
    refine ⟨⟨hnd, hwf⟩, .ex (fun j => .var (j + n₂)) ?_, .ex Ty.var ?_⟩
    · simp only [Sig.subst]
      rw [Fields.subst_ext (Subst.inst_shiftBy n₁ n₂) r₁]
      exact Sub.append_left hnd hwf
    · simp only [Sig.subst]
      rw [Fields.subst_ext (Subst.inst_liftShift n₁ n₂) r₂]
      exact Sub.append_right hnd hwf
  · cases h

/-- W1 + W2 (override): `S₁ // S₂` is well-formed and below its left operand. -/
theorem ASig.override_sub {x y z : ASig} (hx : x.WF) (hy : y.WF) (h : x.override y = some z) :
    z.WF ∧ ASub z x := by
  obtain ⟨n₁, s₁⟩ := x; obtain ⟨n₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig.override, reduceCtorEq, Option.some.injEq] at h
  rename_i r₁ r₂
  subst h
  obtain ⟨h₁, w₁⟩ := hx; obtain ⟨h₂, w₂⟩ := hy
  have h₁' : (r₁.subst (Subst.shiftBy n₂)).labels.Nodup := by rw [Fields.labels_subst]; exact h₁
  have h₂' : (r₂.subst (Subst.liftShift n₂ n₁)).labels.Nodup := by rw [Fields.labels_subst]; exact h₂
  have w₁' := Fields.WF_subst (Subst.shiftBy n₂) r₁ w₁
  have w₂' := Fields.WF_subst (Subst.liftShift n₂ n₁) r₂ w₂
  refine ⟨Fields.override_wf h₁' h₂' w₁' w₂', .ex (fun j => .var (j + n₂)) ?_⟩
  simp only [Sig.subst]
  rw [Fields.subst_ext (Subst.inst_shiftBy n₁ n₂) r₁]
  exact Sub.override_left h₁' h₂' w₁' w₂'

/-! ## O1: override is strictly more abstract than `where type` (spec §8) -/

namespace O1

/-- `∃α. {t : [= int], f : [α → α]}`: the result of overriding `t` in `∃α.{t : [= α], f : [α → α]}`. -/
def overS : ASig :=
  .ex 1 (.str (.cons "t" (.typ .int) (.cons "f" (.val (.arr (.var 0) (.var 0))) .nil)))

/-- `{t : [= int], f : [int → int]}`: the result of `where type t = int`. -/
def whereS : ASig :=
  .ex 0 (.str (.cons "t" (.typ .int) (.cons "f" (.val (.arr .int .int)) .nil)))

/-- The original signature `∃α. {t : [= α], f : [α → α]}`. -/
def S : ASig :=
  .ex 1 (.str (.cons "t" (.typ (.var 0)) (.cons "f" (.val (.arr (.var 0) (.var 0))) .nil)))

/-- The operations really compute these signatures. -/
theorem override_computes :
    (ASig.ex 0 (.str (.cons "t" (.typ .int) .nil))).override S =
      some (.ex 1 (.str (.cons "t" (.typ .int) (.cons "f" (.val (.arr (.var 0) (.var 0))) .nil)))) := by
  rfl

theorem where_computes : S.whereType ["t"] .int = some whereS := by rfl

/-- The `where` version is below the override version. -/
theorem where_le_override : ASub whereS overS := by
  refine .ex (fun _ => .int) ?_
  simp only [Sig.subst, Fields.subst, Ty.subst, Subst.inst]
  exact Sub.refl _ (by simp [Sig.WF, Fields.WF, Fields.labels])

/-- … but not the other way round: a client of the override version cannot apply `f` to an
`int`. -/
theorem not_override_le_where : ¬ ASub overS whereS := by
  intro h
  cases h with
  | ex ts hs =>
    simp only [Sig.subst, Fields.subst, Ty.subst] at hs
    cases hs with
    | str hf =>
      cases hf with
      | cons _ _ hrest =>
        cases hrest with
        | cons hl hsub _ =>
          simp [Fields.lookup] at hl
          subst hl
          cases hsub

end O1

end RowModules
