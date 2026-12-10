import RowModules.Metatheory

/-!
# The normal form on all signatures (step 5b)

For every signature of the kind-Ω fragment, functors and `[= Ξ]` components included:

* `Sig.fv_subst`, `Sig.roots_subst`: free variables and roots after a substitution, as lists;
* `Sig.subst_ext_fv'`: a substitution only matters on the free variables;
* `ASig.nf_subst`: `nf` commutes with substitution, `nf (Ξσ) = (nf Ξ)σ`;
* `ASig.nf_equiv`: `nf Ξ` is well-formed and equivalent to `Ξ` (`Ξ ≤ nf Ξ` and `nf Ξ ≤ Ξ`).
-/

namespace RowModules

/-! ## Lists -/

/-- The map that takes free variables out of a binder of arity `n`. -/
def unbind (n : Nat) : Nat → Option Nat := fun i => if i < n then none else some (i - n)

theorem filterMap_unbind_map_add (n : Nat) (l : List Nat) :
    (l.map (· + n)).filterMap (unbind n) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [unbind, ih]

theorem filter_flatMap_bound {n : Nat} {F : Nat → List Nat} :
    ∀ {l : List Nat}, (∀ i ∈ l, i < n → F i = [i]) → (∀ i ∈ l, n ≤ i → ∀ j ∈ F i, n ≤ j) →
      (l.flatMap F).filter (· < n) = l.filter (· < n)
  | [], _, _ => rfl
  | i :: l, h₁, h₂ => by
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
      rw [filter_flatMap_bound (fun j hj => h₁ j (by simp [hj])) (fun j hj => h₂ j (by simp [hj]))]
      by_cases hi : i < n
      · rw [h₁ i (by simp) hi]; simp [hi]
      · have : (F i).filter (· < n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj; have := h₂ i (by simp) (by omega) j hj; simp; omega
        rw [this]; simp [hi]

/-! ## Free variables and roots after substitution -/

theorem Ty.fv_subst' (σ : Subst) : ∀ t : Ty, (t.subst σ).fv = t.fv.flatMap fun i => (σ i).fv
  | .var i => by simp [Ty.subst, Ty.fv]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.subst, Ty.fv, Ty.fv_subst' σ a, Ty.fv_subst' σ b]

theorem Ty.fv_shift (k : Nat) : ∀ t : Ty, (t.shift k).fv = t.fv.map (· + k)
  | .var i => by simp [Ty.shift, Ty.rename, Ty.fv]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.fv_shift k a
      have hb := Ty.fv_shift k b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.fv, ha, hb]

theorem filterMap_unbind_flatMap_lift (σ : Subst) (n : Nat) : ∀ l : List Nat,
    (l.flatMap fun i => (σ.lift n i).fv).filterMap (unbind n) =
      (l.filterMap (unbind n)).flatMap fun i => (σ i).fv
  | [] => rfl
  | i :: l => by
      simp only [List.flatMap_cons, List.filterMap_append, filterMap_unbind_flatMap_lift σ n l]
      by_cases hi : i < n
      · simp [Subst.lift, hi, Ty.fv, unbind]
      · simp only [Subst.lift, hi, ite_false, Ty.fv_shift, filterMap_unbind_map_add]
        simp [unbind, hi]

mutual
  theorem Sig.fv_subst (σ : Subst) : ∀ s : Sig, (s.subst σ).fv = s.fv.flatMap fun i => (σ i).fv
    | .val t => Ty.fv_subst' σ t
    | .typ t => Ty.fv_subst' σ t
    | .sig x => ASig.fv_subst σ x
    | .str r => Fields.fv_subst σ r
    | .fct n s x => by
        simp only [Sig.subst, Sig.fv]
        rw [Sig.fv_subst _ s, ASig.fv_subst _ x, ← List.flatMap_append]
        exact filterMap_unbind_flatMap_lift σ n _
  theorem ASig.fv_subst (σ : Subst) : ∀ x : ASig, (x.subst σ).fv = x.fv.flatMap fun i => (σ i).fv
    | .ex n s => by
        simp only [ASig.subst, ASig.fv]
        rw [Sig.fv_subst _ s]
        exact filterMap_unbind_flatMap_lift σ n _
  theorem Fields.fv_subst (σ : Subst) : ∀ r : Fields,
      (r.subst σ).fv = r.fv.flatMap fun i => (σ i).fv
    | .nil => rfl
    | .cons l s r => by simp [Fields.subst, Fields.fv, Sig.fv_subst σ s, Fields.fv_subst σ r]
end

/-- The root contributed by a type component `[= t]`. -/
def rootOf : Ty → List Nat
  | .var j => [j]
  | _ => []

mutual
  theorem Sig.roots_subst (σ : Subst) : ∀ s : Sig,
      (s.subst σ).roots = s.roots.flatMap fun i => rootOf (σ i)
    | .val _ => rfl
    | .typ t => by
        cases t with
        | var i => simp only [Sig.subst, Ty.subst, Sig.roots, List.flatMap_singleton]; cases σ i <;> rfl
        | int => rfl
        | base _ => rfl
        | arr _ _ => rfl
    | .sig _ => rfl
    | .str r => Fields.roots_subst σ r
    | .fct _ _ _ => rfl
  theorem Fields.roots_subst (σ : Subst) : ∀ r : Fields,
      (r.subst σ).roots = r.roots.flatMap fun i => rootOf (σ i)
    | .nil => rfl
    | .cons l s r => by simp [Fields.subst, Fields.roots, Sig.roots_subst σ s, Fields.roots_subst σ r]
end

mutual
  theorem Sig.roots_sub_fv' : ∀ s : Sig, ∀ i ∈ s.roots, i ∈ s.fv
    | .val _, i, hi => by simp [Sig.roots] at hi
    | .typ t, i, hi => by
        cases t with
        | var j => simp [Sig.roots] at hi; simp [Sig.fv, Ty.fv, hi]
        | _ => simp [Sig.roots] at hi
    | .str r, i, hi => Fields.roots_sub_fv' r i hi
    | .sig _, i, hi => by simp [Sig.roots] at hi
    | .fct _ _ _, i, hi => by simp [Sig.roots] at hi
  theorem Fields.roots_sub_fv' : ∀ r : Fields, ∀ i ∈ r.roots, i ∈ r.fv
    | .nil, i, hi => by simp [Fields.roots] at hi
    | .cons l s r, i, hi => by
        simp only [Fields.roots, List.mem_append] at hi
        simp only [Fields.fv, List.mem_append]
        rcases hi with hi | hi
        · exact .inl (Sig.roots_sub_fv' s i hi)
        · exact .inr (Fields.roots_sub_fv' r i hi)
end

/-! ## Substitutions only matter on free variables -/

theorem Subst.lift_agree_fv {σ τ : Subst} {n : Nat} {l : List Nat}
    (h : ∀ i ∈ l.filterMap (unbind n), σ i = τ i) : ∀ i ∈ l, σ.lift n i = τ.lift n i := by
  intro i hi
  unfold Subst.lift
  split
  · rfl
  · rw [h (i - n) (List.mem_filterMap.mpr ⟨i, hi, by simp [unbind, *]⟩)]

mutual
  theorem Sig.subst_ext_fv' {σ τ : Subst} : ∀ s : Sig, (∀ i ∈ s.fv, σ i = τ i) →
      s.subst σ = s.subst τ
    | .val t, h => by simp only [Sig.subst]; rw [Ty.subst_ext_fv h]
    | .typ t, h => by simp only [Sig.subst]; rw [Ty.subst_ext_fv h]
    | .sig x, h => by simp only [Sig.subst]; rw [ASig.subst_ext_fv' x h]
    | .str r, h => by simp only [Sig.subst]; rw [Fields.subst_ext_fv' r h]
    | .fct n s x, h => by
        simp only [Sig.fv] at h
        have hl := Subst.lift_agree_fv (n := n) h
        simp only [Sig.subst]
        rw [Sig.subst_ext_fv' s fun i hi => hl i (by simp [hi]),
          ASig.subst_ext_fv' x fun i hi => hl i (by simp [hi])]
  theorem ASig.subst_ext_fv' {σ τ : Subst} : ∀ x : ASig, (∀ i ∈ x.fv, σ i = τ i) →
      x.subst σ = x.subst τ
    | .ex n s, h => by
        simp only [ASig.fv] at h
        simp only [ASig.subst]
        rw [Sig.subst_ext_fv' s (Subst.lift_agree_fv (n := n) h)]
  theorem Fields.subst_ext_fv' {σ τ : Subst} : ∀ r : Fields, (∀ i ∈ r.fv, σ i = τ i) →
      r.subst σ = r.subst τ
    | .nil, _ => rfl
    | .cons l s r, h => by
        simp only [Fields.subst]
        rw [Sig.subst_ext_fv' s fun i hi => h i (by simp [Fields.fv, hi]),
          Fields.subst_ext_fv' r fun i hi => h i (by simp [Fields.fv, hi])]
end

/-! ## The canonical renaming -/

/-- Position of a used variable in the order. -/
theorem idxOf?_of_mem {i : Nat} : ∀ {l : List Nat}, i ∈ l →
    ∃ k, l.idxOf? i = some k ∧ k < l.length ∧ l.getD k 0 = i
  | [], h => by simp at h
  | x :: l, h => by
      rw [List.idxOf?_cons]
      by_cases e : x = i
      · subst e; exact ⟨0, by simp, by simp, by simp⟩
      · have hl : i ∈ l := by simpa [Ne.symm e] using h
        obtain ⟨k, hk, hlt, hg⟩ := idxOf?_of_mem hl
        exact ⟨k + 1, by simp [e, hk], by simp; omega, by simpa using hg⟩

/-- `canon` sends a used bound variable to its position, which is below the new arity. -/
theorem canon_bound {n i : Nat} {order : List Nat} (hi : i < n) (hm : i ∈ order) :
    ∃ k, canon n order i = .var k ∧ k < order.length ∧ order.getD k 0 = i := by
  obtain ⟨k, hk, hlt, hg⟩ := idxOf?_of_mem hm
  exact ⟨k, by simp [canon, hi, hk], hlt, hg⟩

theorem Ty.shift_subst_canon (n : Nat) (order : List Nat) : ∀ t : Ty,
    (t.shift n).subst (canon n order) = t.shift order.length
  | .var j => by simp [Ty.shift, Ty.rename, Ty.subst, canon]; omega
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.shift_subst_canon n order a
      have hb := Ty.shift_subst_canon n order b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.subst, ha, hb]

/-- Substituting outside, then renaming the binder = renaming, then substituting outside. -/
theorem canon_commute (σ : Subst) (n : Nat) (order : List Nat) (i : Nat)
    (h : i < n → i ∈ order) :
    (σ.lift n i).subst (canon n order) = (canon n order i).subst (σ.lift order.length) := by
  by_cases hi : i < n
  · obtain ⟨k, hk, hlt, _⟩ := canon_bound hi (h hi)
    simp [Subst.lift, hi, Ty.subst, hk, hlt]
  · simp only [Subst.lift, hi, ite_false, Ty.shift_subst_canon, canon, Ty.subst]
    simp [show ¬ (i - n + order.length < order.length) by omega]

/-- `canon` followed by the inverse instantiation is the identity on used variables. -/
theorem canon_inverse (n : Nat) (order : List Nat) (i : Nat) (h : i < n → i ∈ order) :
    (canon n order i).subst (Subst.inst order.length n fun k => .var (order.getD k 0)) = .var i := by
  by_cases hi : i < n
  · obtain ⟨k, hk, hlt, hg⟩ := canon_bound hi (h hi)
    rw [hk]; simp only [Ty.subst, Subst.inst, hlt, ite_true, hg]
  · simp only [canon, hi, ite_false, Ty.subst, Subst.inst,
      show ¬ (i - n + order.length < order.length) by omega]
    congr 1; omega

theorem inst_canon (n : Nat) (order : List Nat) (i : Nat) :
    Subst.inst n order.length (fun j => canon n order j) i = canon n order i := by
  simp only [Subst.inst, canon]; split <;> simp

/-! ## The order is unchanged by substitutions that fix the binder -/

/-- `τ` fixes the variables below `n` and maps the others to types over variables `≥ n`. -/
def FixesBelow (n : Nat) (τ : Subst) : Prop :=
  (∀ i, i < n → τ i = .var i) ∧ (∀ i, n ≤ i → ∀ j ∈ (τ i).fv, n ≤ j)

theorem FixesBelow.lift (σ : Subst) (n : Nat) : FixesBelow n (σ.lift n) := by
  refine ⟨fun i hi => by simp [Subst.lift, hi], fun i hi j hj => ?_⟩
  simp only [Subst.lift, show ¬ i < n by omega, ite_false, Ty.fv_shift, List.mem_map] at hj
  obtain ⟨_, _, rfl⟩ := hj; omega

theorem order_fixes {n : Nat} {τ : Subst} (hτ : FixesBelow n τ) (u : Sig) (extra : List Nat)
    (extra' : List Nat) (he : extra'.filter (· < n) = extra.filter (· < n)) :
    ((u.subst τ).roots ++ (u.subst τ).fv ++ extra').filter (· < n) =
      (u.roots ++ u.fv ++ extra).filter (· < n) := by
  simp only [List.filter_append, he, Sig.roots_subst, Sig.fv_subst]
  rw [filter_flatMap_bound (F := fun i => rootOf (τ i))
      (fun i _ hi => by simp [hτ.1 i hi, rootOf])
      (fun i _ hi j hj => by
        revert hj
        cases e : τ i with
        | var k =>
            intro hj; simp only [rootOf, List.mem_singleton] at hj; rw [hj]
            exact hτ.2 i hi k (by rw [e]; simp [Ty.fv])
        | _ => intro hj; simp [rootOf] at hj),
    filter_flatMap_bound (F := fun i => (τ i).fv)
      (fun i _ hi => by simp [hτ.1 i hi, Ty.fv])
      (fun i _ hi j hj => hτ.2 i hi j hj)]

theorem filter_fv_fixes {n : Nat} {τ : Subst} (hτ : FixesBelow n τ) (x : ASig) :
    (x.subst τ).fv.filter (· < n) = x.fv.filter (· < n) := by
  rw [ASig.fv_subst]
  exact filter_flatMap_bound (fun i _ hi => by simp [hτ.1 i hi, Ty.fv]) (fun i _ hi j hj => hτ.2 i hi j hj)

/-! ## `nf` commutes with substitution -/

theorem mem_order_of_fv {n i : Nat} {l : List Nat} (hl : i ∈ l) (hi : i < n) :
    i ∈ dedupNat (l.filter (· < n)) := by
  rw [mem_dedupNat, List.mem_filter]; exact ⟨hl, by simp [hi]⟩

mutual
  theorem Sig.sorted_subst' (σ : Subst) : ∀ s : Sig, (s.subst σ).sorted = s.sorted.subst σ
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig.subst, Sig.sorted, ASig.nf_subst σ x]
    | .str r => by simp [Sig.subst, Sig.sorted, Fields.sorted_subst' σ r]
    | .fct n s x => by
        simp only [Sig.subst, Sig.sorted]
        rw [Sig.sorted_subst' _ s, ASig.nf_subst _ x]
        have ho := order_fixes (FixesBelow.lift σ n) s.sorted x.nf.fv ((x.nf.subst (σ.lift n)).fv)
          (filter_fv_fixes (FixesBelow.lift σ n) x.nf)
        rw [ho]
        simp only [Sig.subst, Sig.fct.injEq, true_and]
        constructor
        · rw [Sig.subst_comp, Sig.subst_comp]
          apply Sig.subst_ext_fv'; intro i hi
          exact canon_commute σ n _ i fun h => mem_order_of_fv (by simp [hi]) h
        · rw [ASig.subst_comp, ASig.subst_comp]
          apply ASig.subst_ext_fv'; intro i hi
          exact canon_commute σ n _ i fun h => mem_order_of_fv (by simp [hi]) h
  theorem ASig.nf_subst (σ : Subst) : ∀ x : ASig, (x.subst σ).nf = x.nf.subst σ
    | .ex n s => by
        simp only [ASig.subst, ASig.nf]
        rw [Sig.sorted_subst' _ s]
        have ho := order_fixes (FixesBelow.lift σ n) s.sorted [] [] rfl
        simp only [List.append_nil] at ho
        rw [ho]
        simp only [ASig.subst, ASig.ex.injEq, true_and]
        rw [Sig.subst_comp, Sig.subst_comp]
        apply Sig.subst_ext_fv'; intro i hi
        exact canon_commute σ n _ i fun h => mem_order_of_fv (by simp [hi]) h
  theorem Fields.sorted_subst' (σ : Subst) : ∀ r : Fields, (r.subst σ).sorted = r.sorted.subst σ
    | .nil => rfl
    | .cons l s r => by
        simp only [Fields.subst, Fields.sorted]
        rw [Sig.sorted_subst' σ s, Fields.sorted_subst' σ r, Fields.subst_insertSorted]
end

/-! ## `nf` is well-formed and equivalent to its input -/

theorem Fields.mem_insertSorted (l : Label) (s : Sig) (e : Label × Sig) :
    ∀ r : Fields, e ∈ (r.insertSorted l s).toList ↔ e = (l, s) ∨ e ∈ r.toList
  | .nil => by simp [Fields.insertSorted, Fields.toList]
  | .cons k t r => by
      simp only [Fields.insertSorted]
      split
      · simp [Fields.toList]
      · simp only [Fields.toList, List.mem_cons, Fields.mem_insertSorted l s e r]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem Fields.mem_sorted {e : Label × Sig} : ∀ {r : Fields}, e ∈ r.sorted.toList →
    ∃ s, (e.1, s) ∈ r.toList ∧ e.2 = s.sorted
  | .nil, h => by simp [Fields.sorted, Fields.toList] at h
  | .cons l s r, h => by
      simp only [Fields.sorted] at h
      rcases (Fields.mem_insertSorted _ _ _ _).mp h with rfl | h
      · exact ⟨s, by simp [Fields.toList], rfl⟩
      · obtain ⟨t, ht, e⟩ := Fields.mem_sorted h
        exact ⟨t, by simp [Fields.toList, ht], e⟩

theorem Fields.mem_sorted_of_mem {l : Label} {s : Sig} : ∀ {r : Fields}, (l, s) ∈ r.toList →
    (l, s.sorted) ∈ r.sorted.toList
  | .nil, h => by simp [Fields.toList] at h
  | .cons k t r, h => by
      simp only [Fields.sorted]
      rw [Fields.mem_insertSorted]
      simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact .inl rfl
      · exact .inr (Fields.mem_sorted_of_mem h)

theorem Fields.WF_iff : ∀ r : Fields, r.WF ↔ ∀ e ∈ r.toList, e.2.WF
  | .nil => by simp [Fields.WF, Fields.toList]
  | .cons l s r => by simp [Fields.WF, Fields.toList, Fields.WF_iff r]

theorem pairwise_lt_nodup : ∀ {l : List Label}, l.Pairwise (· < ·) → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
      rw [List.pairwise_cons] at h
      exact List.nodup_cons.mpr ⟨fun hx => String.lt_irrefl x (h.1 x hx), pairwise_lt_nodup h.2⟩

/-- What `nf` guarantees about a component: well-formed and equivalent. -/
def NfGood (s t : Sig) : Prop := t.WF ∧ Sub s t ∧ Sub t s

mutual
  theorem Sig.sorted_good : ∀ s : Sig, s.WF → NfGood s s.sorted
    | .val _, _ => ⟨trivial, .val, .val⟩
    | .typ _, _ => ⟨trivial, .typ, .typ⟩
    | .sig x, w => by
        obtain ⟨w', h₁, h₂⟩ := ASig.nf_good x w
        exact ⟨w', .sig h₁ h₂, .sig h₂ h₁⟩
    | .str r, w => by
        have aux := Fields.sorted_good r w.2
        have nd := pairwise_lt_nodup (Fields.pairwise_sorted r w.1)
        refine ⟨⟨nd, (Fields.WF_iff _).mpr fun e he => ?_⟩, .str (FSub.of_forall fun l t ht => ?_),
          .str (FSub.of_forall fun l t ht => ?_)⟩
        · obtain ⟨s, hs, he⟩ := Fields.mem_sorted he
          rw [he]; exact (aux _ _ hs).1
        · obtain ⟨s, hs, rfl⟩ := Fields.mem_sorted ht
          exact ⟨s, Fields.lookup_of_mem w.1 hs, (aux _ _ hs).2.1⟩
        · exact ⟨t.sorted, Fields.lookup_of_mem nd (Fields.mem_sorted_of_mem ht), (aux _ _ ht).2.2⟩
    | .fct n a y, w => by
        obtain ⟨wa, a₁, a₂⟩ := Sig.sorted_good a w.1
        obtain ⟨wy, y₁, y₂⟩ := ASig.nf_good y w.2
        simp only [Sig.sorted]
        -- abbreviations for the canonical renaming
        generalize hord : dedupNat ((a.sorted.roots ++ a.sorted.fv ++ y.nf.fv).filter (· < n)) = order
        have hmem : ∀ i, (i ∈ a.sorted.fv ∨ i ∈ y.nf.fv) → i < n → i ∈ order := by
          intro i hi hn; rw [← hord]
          exact mem_order_of_fv (by rcases hi with hi | hi <;> simp [hi]) hn
        refine ⟨⟨Sig.WF_subst _ _ wa, ASig.WF_subst _ _ wy⟩, ?_, ?_⟩
        · refine .fct (fun j => canon n order j) ?_ ?_
          · rw [Sig.subst_ext (inst_canon n order)]; exact Sub.subst _ _ _ a₂
          · rw [ASig.subst_ext (inst_canon n order)]; exact ASub.subst _ _ _ y₁
        · refine .fct (fun k => .var (order.getD k 0)) ?_ ?_
          · rw [Sig.subst_comp, Sig.subst_ext_fv' (σ := (canon n order).comp _) (τ := Ty.var) _
              fun i hi => canon_inverse n order i (hmem i (.inl hi)), Sig.subst_var]
            exact a₁
          · rw [ASig.subst_comp, ASig.subst_ext_fv' (σ := (canon n order).comp _) (τ := Ty.var) _
              fun i hi => canon_inverse n order i (hmem i (.inr hi)), ASig.subst_var]
            exact y₂
  theorem ASig.nf_good : ∀ x : ASig, x.WF → x.nf.WF ∧ ASub x x.nf ∧ ASub x.nf x
    | .ex n s, w => by
        obtain ⟨ws, s₁, s₂⟩ := Sig.sorted_good s w
        simp only [ASig.nf]
        generalize hord : dedupNat ((s.sorted.roots ++ s.sorted.fv).filter (· < n)) = order
        have hmem : ∀ i, i ∈ s.sorted.fv → i < n → i ∈ order := by
          intro i hi hn; rw [← hord]; exact mem_order_of_fv (by simp [hi]) hn
        refine ⟨Sig.WF_subst _ _ ws, .ex (fun k => .var (order.getD k 0)) ?_,
          .ex (fun j => canon n order j) ?_⟩
        · rw [Sig.subst_comp, Sig.subst_ext_fv' (σ := (canon n order).comp _) (τ := Ty.var) _
            fun i hi => canon_inverse n order i (hmem i hi), Sig.subst_var]
          exact s₁
        · rw [Sig.subst_ext (inst_canon n order)]; exact Sub.subst _ _ _ s₂
  /-- Row version: every component of a well-formed row is good. -/
  theorem Fields.sorted_good : ∀ r : Fields, r.WF → ∀ l s, (l, s) ∈ r.toList → NfGood s s.sorted
    | .nil, _, _, _, h => by simp [Fields.toList] at h
    | .cons k t r, w, l, s, h => by
        simp only [Fields.toList, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact Sig.sorted_good s w.1
        · exact Fields.sorted_good r w.2 l s h
end

end RowModules
