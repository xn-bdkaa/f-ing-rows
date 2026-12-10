import RowModules.Matching
import RowModules.RowsTests

/-!
# The normal form is canonical (step 4b.5; spec §5, N1)

**N1** (first-order fragment). If `S ≤ S'` and `S' ≤ S` then `nf S = nf S'`.

Proof outline:
1. *Sorting is canonical.* Mutual subtyping between two well-formed first-order signatures in
   the same context makes their sorted forms equal: same labels at every level (width both
   ways), equal types (no core subtyping), and a sorted row is determined by its lookups.
2. *The witnesses are inverse renamings.* With `ρ`, `ρ'` the witnesses of the two directions,
   `ρ' ; ρ` is the identity on the variables of `Σ` (by M1's uniqueness of witnesses), and
   symmetrically. So `ρ` maps the used variables of `Σ'` injectively to variables, bound to
   bound and outer to outer (shifted), and `sorted Σ = (sorted Σ')[ρ]`.
3. *The prefix order and the canonical renaming are invariant under such a renaming*:
   `order(Σ'[ρ]) = ρ(order Σ')`, so both normal forms rename to the same body.
-/

namespace RowModules

/-! ## Rows: insertion and sorting -/

namespace Fields

theorem mem_labels_insertSorted (l : Label) (s : Sig) (k : Label) :
    ∀ r : Fields, k ∈ (r.insertSorted l s).labels ↔ k = l ∨ k ∈ r.labels
  | .nil => by simp [insertSorted, labels]
  | .cons k' t r => by
      simp only [insertSorted]
      split
      · simp [labels]
      · simp only [labels, List.mem_cons, mem_labels_insertSorted l s k r]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem lookup_insertSorted (l : Label) (s : Sig) (k : Label) :
    ∀ r : Fields, l ∉ r.labels → (r.insertSorted l s).lookup k = if k = l then some s else r.lookup k
  | .nil, _ => by simp [insertSorted, lookup]
  | .cons k' t r, h => by
      simp only [labels, List.mem_cons, not_or] at h
      simp only [insertSorted]
      split
      · simp [lookup]
      · simp only [lookup, lookup_insertSorted l s k r h.2]
        by_cases e₁ : k = k'
        · subst e₁; simp [Ne.symm h.1]
        · simp [e₁]

theorem pairwise_insertSorted (l : Label) (s : Sig) :
    ∀ r : Fields, r.labels.Pairwise (· < ·) → l ∉ r.labels →
      (r.insertSorted l s).labels.Pairwise (· < ·)
  | .nil, _, _ => by simp [insertSorted, labels]
  | .cons k t r, hp, hn => by
      simp only [labels, List.mem_cons, not_or] at hn
      simp only [labels, List.pairwise_cons] at hp
      simp only [insertSorted]
      split
      · rename_i hle
        have hlt : l < k := Std.lt_of_le_of_ne hle hn.1
        simp only [labels, List.pairwise_cons, List.mem_cons]
        refine ⟨?_, hp.1, hp.2⟩
        rintro x (rfl | hx)
        · exact hlt
        · exact Std.lt_trans hlt (hp.1 x hx)
      · rename_i hle
        have hlt : k < l := Std.not_le.mp hle
        simp only [labels, List.pairwise_cons]
        refine ⟨fun x hx => ?_, pairwise_insertSorted l s r hp.2 hn.2⟩
        rcases (mem_labels_insertSorted l s x r).mp hx with rfl | hx
        · exact hlt
        · exact hp.1 x hx

theorem subst_insertSorted (σ : Subst) (l : Label) (s : Sig) :
    ∀ r : Fields, (r.insertSorted l s).subst σ = (r.subst σ).insertSorted l (s.subst σ)
  | .nil => rfl
  | .cons k t r => by
      simp only [insertSorted, Fields.subst]
      split <;> simp [Fields.subst, subst_insertSorted σ l s r]

theorem mem_fv_insertSorted (l : Label) (s : Sig) (i : Nat) :
    ∀ r : Fields, i ∈ (r.insertSorted l s).fv ↔ i ∈ s.fv ∨ i ∈ r.fv
  | .nil => by simp [insertSorted, Fields.fv]
  | .cons k t r => by
      simp only [insertSorted]
      split
      · simp [Fields.fv]
      · simp only [Fields.fv, List.mem_append, mem_fv_insertSorted l s i r]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem FO_insertSorted (l : Label) (s : Sig) (hs : s.FO) :
    ∀ r : Fields, r.FO → (r.insertSorted l s).FO
  | .nil, _ => ⟨hs, trivial⟩
  | .cons k t r, h => by
      simp only [insertSorted]
      split
      · exact ⟨hs, h⟩
      · exact ⟨h.1, FO_insertSorted l s hs r h.2⟩

/-- Rows with strictly increasing labels are determined by their lookups. -/
theorem eq_of_lookup : ∀ {r r' : Fields}, r.labels.Pairwise (· < ·) → r'.labels.Pairwise (· < ·) →
    (∀ k, r.lookup k = r'.lookup k) → r = r'
  | .nil, .nil, _, _, _ => rfl
  | .nil, .cons k t r', _, _, h => by have := h k; simp [lookup] at this
  | .cons k t r, .nil, _, _, h => by have := h k; simp [lookup] at this
  | .cons k t r, .cons k' t' r', hp, hp', h => by
      simp only [labels, List.pairwise_cons] at hp hp'
      -- the heads are the least labels, so they coincide
      have hk : k = k' := by
        have h₁ := h k
        have h₂ := h k'
        simp only [lookup, ite_true] at h₁ h₂
        refine Classical.byContradiction fun hne => ?_
        have m₁ : k ∈ r'.labels := by
          rw [if_neg hne] at h₁; exact mem_labels_of_lookup h₁.symm
        have m₂ : k' ∈ r.labels := by
          rw [if_neg (Ne.symm hne)] at h₂; exact mem_labels_of_lookup h₂
        exact String.lt_asymm (hp.1 _ m₂) (hp'.1 _ m₁)
      subst hk
      have ht : t = t' := by have := h k; simp [lookup] at this; exact this
      subst ht
      have notin : k ∉ r.labels := fun hm => String.lt_irrefl k (hp.1 k hm)
      have notin' : k ∉ r'.labels := fun hm => String.lt_irrefl k (hp'.1 k hm)
      rw [eq_of_lookup hp.2 hp'.2 fun j => ?_]
      by_cases e : j = k
      · subst e; rw [lookup_eq_none notin, lookup_eq_none notin']
      · have := h j; simp only [lookup, e, ite_false] at this; exact this

end Fields

/-! ## Sorting (on the first-order fragment) -/

mutual
  theorem Sig.FO_sorted : ∀ s : Sig, s.FO → s.sorted.FO
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .str r, h => Fields.FO_sorted r h
    | .sig _, h => h.elim
    | .fct _ _ _, h => h.elim
  theorem Fields.FO_sorted : ∀ r : Fields, r.FO → r.sorted.FO
    | .nil, _ => trivial
    | .cons l s r, h => by
        simp only [Fields.sorted]
        exact Fields.FO_insertSorted l _ (Sig.FO_sorted s h.1) _ (Fields.FO_sorted r h.2)
end

mutual
  theorem Sig.sorted_subst (σ : Subst) : ∀ s : Sig, s.FO → (s.subst σ).sorted = s.sorted.subst σ
    | .val _, _ => rfl
    | .typ _, _ => rfl
    | .str r, h => by simp [Sig.subst, Sig.sorted, Fields.sorted_subst σ r h]
    | .sig _, h => h.elim
    | .fct _ _ _, h => h.elim
  theorem Fields.sorted_subst (σ : Subst) : ∀ r : Fields, r.FO → (r.subst σ).sorted = r.sorted.subst σ
    | .nil, _ => rfl
    | .cons l s r, h => by
        simp only [Fields.subst, Fields.sorted]
        rw [Sig.sorted_subst σ s h.1, Fields.sorted_subst σ r h.2, Fields.subst_insertSorted]
end

mutual
  theorem Sig.mem_fv_sorted (i : Nat) : ∀ s : Sig, s.FO → (i ∈ s.sorted.fv ↔ i ∈ s.fv)
    | .val _, _ => Iff.rfl
    | .typ _, _ => Iff.rfl
    | .str r, h => by simp only [Sig.sorted, Sig.fv]; exact Fields.mem_fv_sorted i r h
    | .sig _, h => h.elim
    | .fct _ _ _, h => h.elim
  theorem Fields.mem_fv_sorted (i : Nat) : ∀ r : Fields, r.FO → (i ∈ r.sorted.fv ↔ i ∈ r.fv)
    | .nil, _ => Iff.rfl
    | .cons l s r, h => by
        simp only [Fields.sorted, Fields.fv, List.mem_append]
        rw [Fields.mem_fv_insertSorted, Sig.mem_fv_sorted i s h.1, Fields.mem_fv_sorted i r h.2]
end

theorem Fields.labels_sorted_mem (k : Label) : ∀ r : Fields, k ∈ r.sorted.labels ↔ k ∈ r.labels
  | .nil => Iff.rfl
  | .cons l s r => by
      simp only [Fields.sorted, Fields.labels, List.mem_cons]
      rw [Fields.mem_labels_insertSorted, Fields.labels_sorted_mem k r]

theorem Fields.pairwise_sorted : ∀ r : Fields, r.labels.Nodup → r.sorted.labels.Pairwise (· < ·)
  | .nil, _ => by simp [Fields.sorted, Fields.labels]
  | .cons l s r, h => by
      simp only [Fields.labels, List.nodup_cons] at h
      simp only [Fields.sorted]
      exact Fields.pairwise_insertSorted l _ _ (Fields.pairwise_sorted r h.2)
        (fun hm => h.1 ((Fields.labels_sorted_mem l r).mp hm))

theorem Fields.lookup_sorted (k : Label) : ∀ r : Fields, r.labels.Nodup →
    r.sorted.lookup k = (r.lookup k).map Sig.sorted
  | .nil, _ => rfl
  | .cons l s r, h => by
      simp only [Fields.labels, List.nodup_cons] at h
      simp only [Fields.sorted, Fields.lookup]
      rw [Fields.lookup_insertSorted _ _ _ _ (fun hm => h.1 ((Fields.labels_sorted_mem l r).mp hm)),
        Fields.lookup_sorted k r h.2]
      split <;> simp

/-! ## Step 1: mutual subtyping makes sorted forms equal -/

theorem Sub.inv_val' {a : Ty} {t : Sig} (h : Sub (.val a) t) : t = .val a := by cases h; rfl
theorem Sub.inv_typ' {a : Ty} {t : Sig} (h : Sub (.typ a) t) : t = .typ a := by cases h; rfl

mutual
  theorem Sig.sorted_eq : ∀ (s t : Sig), s.FO → t.FO → s.WF → t.WF → Sub s t → Sub t s →
      s.sorted = t.sorted
    | .val a, t, _, _, _, _, h, _ => by rw [Sub.inv_val' h]
    | .typ a, t, _, _, _, _, h, _ => by rw [Sub.inv_typ' h]
    | .str r, t, f, g, w, v, h, h' => by
        obtain ⟨r', rfl, k'⟩ := Sub.inv_str h'
        have k : FSub r r' := by cases h; assumption
        simp only [Sig.sorted, Sig.str.injEq]
        refine Fields.eq_of_lookup (Fields.pairwise_sorted r w.1) (Fields.pairwise_sorted r' v.1)
          fun l => ?_
        rw [Fields.lookup_sorted l r w.1, Fields.lookup_sorted l r' v.1]
        cases hx : r.lookup l with
        | none =>
            cases hy : r'.lookup l with
            | none => rfl
            | some y =>
                obtain ⟨x, hx', _⟩ := FSub.inv k (Fields.mem_of_lookup hy)
                rw [hx] at hx'; cases hx'
        | some x =>
            obtain ⟨y, hy, hyx⟩ := FSub.inv k' (Fields.mem_of_lookup hx)
            obtain ⟨x', hx', hxy⟩ := FSub.inv k (Fields.mem_of_lookup hy)
            rw [hx] at hx'; cases hx'
            rw [hy]
            simp only [Option.map_some, Option.some.injEq]
            exact Fields.sorted_eq_aux r f w.2 l x hx y (Fields.FO_of_lookup g hy)
              (Fields.WF_of_mem v.2 (Fields.mem_of_lookup hy)) hxy hyx
    | .sig _, _, f, _, _, _, _, _ => f.elim
    | .fct _ _ _, _, f, _, _, _, _, _ => f.elim
  theorem Fields.sorted_eq_aux : ∀ (r : Fields), r.FO → r.WF → ∀ l x, r.lookup l = some x →
      ∀ y : Sig, y.FO → y.WF → Sub x y → Sub y x → x.sorted = y.sorted
    | .nil, _, _, _, _, h, _, _, _, _, _ => by simp [Fields.lookup] at h
    | .cons k s r, f, w, l, x, h, y, g, v, hxy, hyx => by
        simp only [Fields.lookup] at h
        split at h
        · cases h; exact Sig.sorted_eq s y f.1 g w.1 v hxy hyx
        · exact Fields.sorted_eq_aux r f.2 w.2 l x h y g v hxy hyx
end

/-! ## Transitivity into first-order targets -/

mutual
  theorem Sub.trans_FO : ∀ (c a b : Sig), c.FO → Sub a b → Sub b c → Sub a c
    | .val _, a, b, _, h₁, h₂ => by rw [Sub.inv_val h₂] at h₁; rw [Sub.inv_val h₁]; exact .val
    | .typ _, a, b, _, h₁, h₂ => by rw [Sub.inv_typ h₂] at h₁; rw [Sub.inv_typ h₁]; exact .typ
    | .str rc, a, b, f, h₁, h₂ => by
        obtain ⟨rb, rfl, g₂⟩ := Sub.inv_str h₂
        obtain ⟨ra, rfl, g₁⟩ := Sub.inv_str h₁
        exact .str (FSub.trans_FO rc ra rb f g₁ g₂)
    | .sig _, _, _, f, _, _ => f.elim
    | .fct _ _ _, _, _, f, _, _ => f.elim
  theorem FSub.trans_FO : ∀ (rc ra rb : Fields), rc.FO → FSub ra rb → FSub rb rc → FSub ra rc
    | .nil, _, _, _, _, _ => .nil
    | .cons l t rest, ra, rb, f, g₁, g₂ => by
        obtain ⟨y, hy, hyt⟩ := FSub.inv g₂ (Fields.head_mem _ _ _)
        obtain ⟨x, hx, hxy⟩ := FSub.inv g₁ (Fields.mem_of_lookup hy)
        exact .cons hx (Sub.trans_FO t x y f.1 hxy hyt) (FSub.trans_FO rest ra rb f.2 g₁ g₂.tail)
end

/-! ## Free variables, roots and renamings (first-order fragment) -/

theorem Ty.subst_ext_fv {σ τ : Subst} : ∀ {t : Ty}, (∀ i ∈ t.fv, σ i = τ i) → t.subst σ = t.subst τ
  | .var i, h => h i (by simp [Ty.fv])
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.subst]
      rw [Ty.subst_ext_fv fun i hi => h i (by simp [Ty.fv, hi]),
        Ty.subst_ext_fv fun i hi => h i (by simp [Ty.fv, hi])]

mutual
  theorem Sig.subst_ext_fv {σ τ : Subst} : ∀ s : Sig, s.FO → (∀ i ∈ s.fv, σ i = τ i) →
      s.subst σ = s.subst τ
    | .val t, _, h => by simp only [Sig.subst]; rw [Ty.subst_ext_fv h]
    | .typ t, _, h => by simp only [Sig.subst]; rw [Ty.subst_ext_fv h]
    | .str r, f, h => by simp only [Sig.subst]; rw [Fields.subst_ext_fv r f h]
    | .sig _, f, _ => f.elim
    | .fct _ _ _, f, _ => f.elim
  theorem Fields.subst_ext_fv {σ τ : Subst} : ∀ r : Fields, r.FO → (∀ i ∈ r.fv, σ i = τ i) →
      r.subst σ = r.subst τ
    | .nil, _, _ => rfl
    | .cons l s r, f, h => by
        simp only [Fields.subst]
        rw [Sig.subst_ext_fv s f.1 fun i hi => h i (by simp [Fields.fv, hi]),
          Fields.subst_ext_fv r f.2 fun i hi => h i (by simp [Fields.fv, hi])]
end

theorem Ty.fv_subst_rename {ρ : Subst} {g : Nat → Nat} :
    ∀ {t : Ty}, (∀ i ∈ t.fv, ρ i = .var (g i)) → (t.subst ρ).fv = t.fv.map g
  | .var i, h => by simp [Ty.subst, h i (by simp [Ty.fv]), Ty.fv]
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.subst, Ty.fv, List.map_append]
      rw [Ty.fv_subst_rename fun i hi => h i (by simp [Ty.fv, hi]),
        Ty.fv_subst_rename fun i hi => h i (by simp [Ty.fv, hi])]

mutual
  theorem Sig.fv_subst_rename {ρ : Subst} {g : Nat → Nat} : ∀ s : Sig, s.FO →
      (∀ i ∈ s.fv, ρ i = .var (g i)) → (s.subst ρ).fv = s.fv.map g
    | .val t, _, h => Ty.fv_subst_rename h
    | .typ t, _, h => Ty.fv_subst_rename h
    | .str r, f, h => Fields.fv_subst_rename r f h
    | .sig _, f, _ => f.elim
    | .fct _ _ _, f, _ => f.elim
  theorem Fields.fv_subst_rename {ρ : Subst} {g : Nat → Nat} : ∀ r : Fields, r.FO →
      (∀ i ∈ r.fv, ρ i = .var (g i)) → (r.subst ρ).fv = r.fv.map g
    | .nil, _, _ => rfl
    | .cons l s r, f, h => by
        simp only [Fields.subst, Fields.fv, List.map_append]
        rw [Sig.fv_subst_rename s f.1 fun i hi => h i (by simp [Fields.fv, hi]),
          Fields.fv_subst_rename r f.2 fun i hi => h i (by simp [Fields.fv, hi])]
end

theorem Sig.roots_typ (t : Ty) : (Sig.typ t).roots = match t with | .var i => [i] | _ => [] := by
  cases t <;> rfl

mutual
  theorem Sig.roots_subst_rename {ρ : Subst} {g : Nat → Nat} : ∀ s : Sig, s.FO →
      (∀ i ∈ s.fv, ρ i = .var (g i)) → (s.subst ρ).roots = s.roots.map g
    | .val t, _, _ => rfl
    | .typ t, _, h => by
        cases t with
        | var i => simp [Sig.subst, Ty.subst, h i (by simp [Sig.fv, Ty.fv]), Sig.roots]
        | int => rfl
        | base _ => rfl
        | arr _ _ => rfl
    | .str r, f, h => Fields.roots_subst_rename r f h
    | .sig _, f, _ => f.elim
    | .fct _ _ _, f, _ => f.elim
  theorem Fields.roots_subst_rename {ρ : Subst} {g : Nat → Nat} : ∀ r : Fields, r.FO →
      (∀ i ∈ r.fv, ρ i = .var (g i)) → (r.subst ρ).roots = r.roots.map g
    | .nil, _, _ => rfl
    | .cons l s r, f, h => by
        simp only [Fields.subst, Fields.roots, List.map_append]
        rw [Sig.roots_subst_rename s f.1 fun i hi => h i (by simp [Fields.fv, hi]),
          Fields.roots_subst_rename r f.2 fun i hi => h i (by simp [Fields.fv, hi])]
end

mutual
  theorem Sig.roots_sub_fv : ∀ s : Sig, s.FO → ∀ i ∈ s.roots, i ∈ s.fv
    | .val _, _, i, hi => by simp [Sig.roots] at hi
    | .typ t, _, i, hi => by
        cases t with
        | var j => simp [Sig.roots] at hi; simp [Sig.fv, Ty.fv, hi]
        | _ => simp [Sig.roots] at hi
    | .str r, f, i, hi => Fields.roots_sub_fv r f i hi
    | .sig _, f, _, _ => f.elim
    | .fct _ _ _, f, _, _ => f.elim
  theorem Fields.roots_sub_fv : ∀ r : Fields, r.FO → ∀ i ∈ r.roots, i ∈ r.fv
    | .nil, _, i, hi => by simp [Fields.roots] at hi
    | .cons l s r, f, i, hi => by
        simp only [Fields.roots, List.mem_append] at hi
        simp only [Fields.fv, List.mem_append]
        rcases hi with hi | hi
        · exact .inl (Sig.roots_sub_fv s f.1 i hi)
        · exact .inr (Fields.roots_sub_fv r f.2 i hi)
end

/-! ## Lists -/

theorem mem_dedupNat {x : Nat} : ∀ {l : List Nat}, x ∈ dedupNat l ↔ x ∈ l
  | [] => by simp [dedupNat]
  | y :: l => by
      simp only [dedupNat, List.mem_cons, List.mem_filter, mem_dedupNat, decide_eq_true_eq]
      by_cases h : x = y <;> simp [h]

theorem dedupNat_map {g : Nat → Nat} : ∀ {l : List Nat}, (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) →
    dedupNat (l.map g) = (dedupNat l).map g
  | [], _ => rfl
  | x :: l, hinj => by
      simp only [List.map_cons, dedupNat]
      rw [dedupNat_map fun a ha b hb e => hinj a (by simp [ha]) b (by simp [hb]) e, List.filter_map]
      congr 1; congr 1
      apply List.filter_congr
      intro y hy
      have hy' : y ∈ l := mem_dedupNat.mp hy
      simp only [Function.comp, decide_eq_decide]
      constructor
      · intro h e; exact h (by rw [e])
      · intro h e; exact h (hinj y (by simp [hy']) x (by simp) e)

theorem idxOf?_map {g : Nat → Nat} {i : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, g x = g i → x = i) →
    (l.map g).idxOf? (g i) = l.idxOf? i
  | [], _ => rfl
  | x :: l, hinj => by
      simp only [List.map_cons, List.idxOf?_cons]
      rw [idxOf?_map fun a ha e => hinj a (by simp [ha]) e]
      by_cases h : x = i
      · subst h; simp
      · have : g x ≠ g i := fun e => h (hinj x (by simp) e)
        simp [h, this]

/-! ## Step 3: the prefix order and canonical renaming are invariant under renamings -/

/-- The prefix order computed by `nf`. -/
def orderOf (n : Nat) (s : Sig) : List Nat := dedupNat ((s.roots ++ s.fv).filter (· < n))

/-- The canonical renaming computed by `nf`. -/
def canon (n : Nat) (order : List Nat) : Subst :=
  fun i => if i < n then .var ((order.idxOf? i).getD 0) else .var (i - n + order.length)

theorem ASig.nf_eq (n : Nat) (s : Sig) :
    (ASig.ex n s).nf = .ex (orderOf n s.sorted).length (s.sorted.subst (canon n (orderOf n s.sorted))) := by
  simp only [ASig.nf, orderOf]; rfl

theorem mem_orderOf {n : Nat} {u : Sig} (f : u.FO) {i : Nat} (h : i ∈ orderOf n u) : i ∈ u.fv := by
  simp only [orderOf, mem_dedupNat, List.mem_filter, List.mem_append] at h
  rcases h.1 with h | h
  · exact Sig.roots_sub_fv u f i h
  · exact h

/-- A renaming `ρ = g` on the variables of `u`, injective, bound (`< n'`) to bound (`< n`),
outer to outer (shifted by `n - n'`). -/
structure IsRenaming (u : Sig) (n' n : Nat) (ρ : Subst) (g : Nat → Nat) : Prop where
  var : ∀ i ∈ u.fv, ρ i = .var (g i)
  inj : ∀ i ∈ u.fv, ∀ j ∈ u.fv, g i = g j → i = j
  bound : ∀ i ∈ u.fv, (g i < n ↔ i < n')
  outer : ∀ i ∈ u.fv, n' ≤ i → g i = i - n' + n

theorem orderOf_rename {u : Sig} {n' n : Nat} {ρ : Subst} {g : Nat → Nat} (f : u.FO)
    (hr : IsRenaming u n' n ρ g) : orderOf n (u.subst ρ) = (orderOf n' u).map g := by
  simp only [orderOf]
  rw [Sig.roots_subst_rename u f hr.var, Sig.fv_subst_rename u f hr.var, ← List.map_append,
    List.filter_map]
  have hsub : ∀ x ∈ u.roots ++ u.fv, x ∈ u.fv := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Sig.roots_sub_fv u f x hx
    · exact hx
  rw [List.filter_congr (q := (· < n')) fun x hx => by
    simp only [Function.comp, decide_eq_decide]; exact hr.bound x (hsub x hx)]
  apply dedupNat_map
  intro x hx y hy e
  exact hr.inj x (hsub x (List.mem_filter.mp hx).1) y (hsub y (List.mem_filter.mp hy).1) e

theorem body_rename {u : Sig} {n' n : Nat} {ρ : Subst} {g : Nat → Nat} (f : u.FO)
    (hr : IsRenaming u n' n ρ g) :
    (u.subst ρ).subst (canon n ((orderOf n' u).map g)) = u.subst (canon n' (orderOf n' u)) := by
  rw [Sig.subst_comp]
  apply Sig.subst_ext_fv u f
  intro i hi
  simp only [Subst.comp, hr.var i hi, Ty.subst, canon, List.length_map]
  by_cases hb : i < n'
  · rw [if_pos ((hr.bound i hi).mpr hb), if_pos hb,
      idxOf?_map fun x hx e => hr.inj x (mem_orderOf f hx) i hi e]
  · rw [if_neg (fun h => hb ((hr.bound i hi).mp h)), if_neg hb, hr.outer i hi (by omega)]
    congr 1; omega

/-! ## N1 -/

theorem Ty.eq_var_of_subst {σ : Subst} {i : Nat} : ∀ {t : Ty}, t.subst σ = .var i → ∃ j, t = .var j
  | .var j, _ => ⟨j, rfl⟩
  | .int, h => by simp [Ty.subst] at h
  | .base _, h => by simp [Ty.subst] at h
  | .arr _ _, h => by simp [Ty.subst] at h

/-- From the two directions of an equivalence: `ρ' ; ρ` is the identity on `s`. -/
theorem roundtrip {s s' : Sig} {ρ ρ' : Subst} (f : s.FO) (w : s.WF)
    (hs : Sub s (s'.subst ρ)) (hs' : Sub s' (s.subst ρ')) :
    ∀ i ∈ s.fv, (ρ' i).subst ρ = .var i := by
  have h₁ : Sub (s'.subst ρ) ((s.subst ρ').subst ρ) :=
    Sub.subst_FO _ _ ρ (Sig.FO_subst ρ' s f) hs'
  rw [Sig.subst_comp] at h₁
  have h₂ : Sub s (s.subst (ρ'.comp ρ)) := Sub.trans_FO _ _ _ (Sig.FO_subst _ s f) hs h₁
  have h₃ : Sub s (s.subst Ty.var) := by rw [Sig.subst_var]; exact Sub.refl s w
  exact Sub.witness_unique s s (ρ'.comp ρ) Ty.var f h₂ h₃

/-- **N1** (first-order fragment): equivalent signatures have the same normal form. -/
theorem ASig.nf_canonical {n n' : Nat} {s s' : Sig} (f : s.FO) (f' : s'.FO) (w : s.WF)
    (w' : s'.WF) (h : ASub (.ex n s) (.ex n' s')) (h' : ASub (.ex n' s') (.ex n s)) :
    (ASig.ex n s).nf = (ASig.ex n' s').nf := by
  cases h with | ex ts hs =>
  cases h' with | ex ts' hs' =>
  -- ρ : Σ' → Σ and ρ' : Σ → Σ' are inverse on the used variables
  generalize hρ : Subst.inst n' n ts = ρ at hs
  generalize hρ' : Subst.inst n n' ts' = ρ' at hs'
  have ρout : ∀ i, n' ≤ i → ρ i = .var (i - n' + n) := by
    intro i hi; rw [← hρ]; simp [Subst.inst, show ¬ i < n' by omega]
  have ρ'out : ∀ i, n ≤ i → ρ' i = .var (i - n + n') := by
    intro i hi; rw [← hρ']; simp [Subst.inst, show ¬ i < n by omega]
  have rt := roundtrip f w hs hs'
  have rt' := roundtrip f' w' hs' hs
  -- step 1: sorted Σ = (sorted Σ')[ρ]
  have hback : Sub (s'.subst ρ) s := by
    have h₁ : Sub (s'.subst ρ) ((s.subst ρ').subst ρ) :=
      Sub.subst_FO _ _ ρ (Sig.FO_subst ρ' s f) hs'
    rwa [Sig.subst_comp, Sig.subst_ext_fv (σ := ρ'.comp ρ) (τ := Ty.var) s f rt,
      Sig.subst_var] at h₁
  have hsort : s.sorted = s'.sorted.subst ρ := by
    rw [Sig.sorted_eq s (s'.subst ρ) f (Sig.FO_subst ρ s' f') w (Sig.WF_subst ρ s' w') hs hback,
      Sig.sorted_subst ρ s' f']
  -- step 2: ρ is a renaming on the variables of sorted Σ'
  let g : Nat → Nat := fun i => match ρ i with | .var j => j | _ => 0
  have hvar : ∀ i ∈ s'.fv, ρ i = .var (g i) := by
    intro i hi
    obtain ⟨j, hj⟩ := Ty.eq_var_of_subst (rt' i hi)
    simp only [g, hj]
  have back : ∀ i ∈ s'.fv, ρ' (g i) = .var i := by
    intro i hi; have a := rt' i hi; rw [hvar i hi] at a; exact a
  have mem := fun i => (Sig.mem_fv_sorted i s' f').mp
  have hr : IsRenaming s'.sorted n' n ρ g := by
    refine ⟨fun i hi => hvar i (mem i hi), fun i hi j hj e => ?_, fun i hi => ?_, fun i hi hn => ?_⟩
    · have a := back i (mem i hi)
      rw [e, back j (mem j hj)] at a
      simp only [Ty.var.injEq] at a; exact a.symm
    · constructor
      · intro hg
        refine Classical.byContradiction fun hb => ?_
        have a := ρout i (by omega)
        rw [hvar i (mem i hi)] at a; simp only [Ty.var.injEq] at a
        omega
      · intro hb
        refine Classical.byContradiction fun hg => ?_
        have a := back i (mem i hi)
        rw [ρ'out (g i) (by omega)] at a; simp only [Ty.var.injEq] at a
        omega
    · have a := ρout i hn
      rw [hvar i (mem i hi)] at a; simpa using a
  -- step 3: both normal forms rename to the same body
  rw [ASig.nf_eq, ASig.nf_eq, hsort, orderOf_rename (Sig.FO_sorted s' f') hr,
    body_rename (Sig.FO_sorted s' f') hr, List.length_map]

/-! ## Test: two equivalent signatures, different prefix order and field order -/

namespace NormalFormTests
open RowsTests

-- `∃a b. {x : [a → b], t : [= b]}` and `∃b a. {t : [= a], x : [b → a]}`
#guard render (some (.ex 2 (rec [("x", .val (.arr (v 0) (v 1))), ("t", .typ (v 1))]))) ==
  render (some (.ex 2 (rec [("t", .typ (v 0)), ("x", .val (.arr (v 1) (v 0)))])))
#guard render (some (.ex 2 (rec [("x", .val (.arr (v 0) (v 1))), ("t", .typ (v 1))]))) ==
  "∃a b. {t : [= a], x : [b → a]}"

end NormalFormTests

end RowModules
