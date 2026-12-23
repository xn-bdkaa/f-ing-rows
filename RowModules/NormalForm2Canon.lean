import RowModules.NormalForm2Subst

/-!
# N1 extended: equivalent signatures have equal normal forms

**`Sig2.nf_canonical`.** If `Γ ⊢ S ≤ S'` and `Γ ⊢ S' ≤ S`, both well-kinded and well-formed,
then `nf S = nf S'`.

Since `nf` is idempotent (`Sig2.nf_nf`) and equivalent to its input, it suffices that two
**normal** signatures (`nf S = S`) that are subtypes of each other are equal
(`Sig2.normal_eq`). By induction on the first:
* records: the same labels and tail, fields equal by induction, and both sorted;
* `[= Ξ]`, `[= r]`: as above;
* functors and `∃`: compose the witnesses of the two directions into `u`; by `Sig2.inj` it fixes
  every type binder and sends every row binder to a fieldless row ending in itself (ending in `∅`
  would make it inert, which a normal form excludes). So each direction's witnesses form a
  renaming of the binders, the bodies are equal by induction after renaming, and since both
  binder orders are the identity, so is the renaming.
-/

namespace RowModules

/-! ## Normal forms are flat -/

theorem Subst2.simple_id : (Subst2.simple some some).Eqv Subst2.id :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem Sig2.flatten_nf (s : Sig2) : s.nf.flatten = s.nf := by
  have := Sig2.nf_simple s some some
  rw [Sig2.subst_ext Subst2.simple_id, Sig2.subst_ext Subst2.simple_id, Sig2.subst_id,
    Sig2.subst_id] at this
  exact this.symm

theorem ASig2.flatten_nf (x : ASig2) : x.nf.flatten = x.nf := by
  have := ASig2.nf_simple x some some
  rw [ASig2.subst_ext Subst2.simple_id, ASig2.subst_ext Subst2.simple_id, ASig2.subst_id,
    ASig2.subst_id] at this
  exact this.symm

theorem Subst2.id_lok (Δ : Ctx2) : Subst2.id.LOk Δ Δ := fun _ _ h => Tail2.var_fitsK h

/-! ## Kinds of free variables -/

theorem Ty.WK_fvs {Γ : Ctx2} : ∀ t : Ty, t.WK Γ → ∀ i ∈ t.fvs, Γ[i]? = some .ty
  | .var _, h, i, hi => by simp only [Ty.fvs, List.mem_singleton] at hi; subst hi; exact h
  | .int, _, _, hi => by simp [Ty.fvs] at hi
  | .base _, _, _, hi => by simp [Ty.fvs] at hi
  | .arr a b, h, i, hi => by
      simp only [Ty.fvs, List.mem_append] at hi
      exact hi.elim (Ty.WK_fvs a h.1 i) (Ty.WK_fvs b h.2 i)

theorem getElem?_unbind {ks : List Kind2} {Γ : Ctx2} {i : Nat} :
    (ks ++ Γ)[i + ks.length]? = Γ[i]? := by
  rw [List.getElem?_append_right (by omega)]; simp

mutual
  theorem Sig2.WK_fv {Γ : Ctx2} : ∀ s : Sig2, s.WK Γ →
      (∀ i ∈ s.tyFv, Γ[i]? = some .ty) ∧ (∀ j ∈ s.rowFv, ∃ L, Γ[j]? = some (.row L))
    | .val t, h => ⟨Ty.WK_fvs t h, fun _ hj => by simp [Sig2.rowFv] at hj⟩
    | .typ t, h => ⟨Ty.WK_fvs t h, fun _ hj => by simp [Sig2.rowFv] at hj⟩
    | .sig x, h => ASig2.WK_fv x h
    | .str r, h => Row2.WK_fv r h
    | .rcomp r, h => Row2.WK_fv r h
    | .fct ks s x, h => by
        have a := Sig2.WK_fv s h.1
        have b := ASig2.WK_fv x h.2
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · simp only [Sig2.tyFv, mem_unbind2_iff, List.mem_append] at hi
          rw [← getElem?_unbind (ks := ks)]
          exact hi.elim (a.1 _) (b.1 _)
        · simp only [Sig2.rowFv, mem_unbind2_iff, List.mem_append] at hj
          rw [← getElem?_unbind (ks := ks)]
          exact hj.elim (a.2 _) (b.2 _)
  theorem ASig2.WK_fv {Γ : Ctx2} : ∀ x : ASig2, x.WK Γ →
      (∀ i ∈ x.tyFv, Γ[i]? = some .ty) ∧ (∀ j ∈ x.rowFv, ∃ L, Γ[j]? = some (.row L))
    | .ex ks s, h => by
        have a := Sig2.WK_fv s h
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · simp only [ASig2.tyFv, mem_unbind2_iff] at hi
          rw [← getElem?_unbind (ks := ks)]; exact a.1 _ hi
        · simp only [ASig2.rowFv, mem_unbind2_iff] at hj
          rw [← getElem?_unbind (ks := ks)]; exact a.2 _ hj
  theorem Row2.WK_fv {Γ : Ctx2} : ∀ r : Row2, r.WK Γ →
      (∀ i ∈ r.tyFv, Γ[i]? = some .ty) ∧ (∀ j ∈ r.rowFv, ∃ L, Γ[j]? = some (.row L))
    | .nil, _ => ⟨fun _ h => by simp [Row2.tyFv] at h, fun _ h => by simp [Row2.rowFv] at h⟩
    | .cons _ s r, h => by
        have a := Sig2.WK_fv s h.1
        have b := Row2.WK_fv r h.2
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · simp only [Row2.tyFv, List.mem_append] at hi; exact hi.elim (a.1 _) (b.1 _)
        · simp only [Row2.rowFv, List.mem_append] at hj; exact hj.elim (a.2 _) (b.2 _)
    | .tail t, h => Tail2.WK_fv t h
  theorem Tail2.WK_fv {Γ : Ctx2} : ∀ t : Tail2, t.WK Γ →
      (∀ i ∈ t.tyFv, Γ[i]? = some .ty) ∧ (∀ j ∈ t.rowFv, ∃ L, Γ[j]? = some (.row L))
    | .var _, h => ⟨fun _ hi => by simp [Tail2.tyFv] at hi, fun j hj => by
        simp only [Tail2.rowFv, List.mem_singleton] at hj; subst hj; exact h⟩
    | .nest r, h => Row2.WK_fv r h
end

/-! ## Roots are free variables; a root is a positive occurrence -/

mutual
  theorem Sig2.tyRoots_sub : ∀ s : Sig2, ∀ i ∈ s.tyRoots, i ∈ s.tyFv
    | .typ (.var _), i, h => by simpa [Sig2.tyRoots, Sig2.tyFv, Ty.fvs] using h
    | .str r, i, h => Row2.tyRoots_sub r i h
    | .typ .int, _, h | .typ (.base _), _, h | .typ (.arr _ _), _, h | .val _, _, h
    | .sig _, _, h | .rcomp _, _, h | .fct _ _ _, _, h => by simp [Sig2.tyRoots] at h
  theorem Row2.tyRoots_sub : ∀ r : Row2, ∀ i ∈ r.tyRoots, i ∈ r.tyFv
    | .nil, _, h => by simp [Row2.tyRoots] at h
    | .cons _ s r, i, h => by
        simp only [Row2.tyRoots, Row2.tyFv, List.mem_append] at h ⊢
        exact h.imp (Sig2.tyRoots_sub s i) (Row2.tyRoots_sub r i)
    | .tail t, i, h => Tail2.tyRoots_sub t i h
  theorem Tail2.tyRoots_sub : ∀ t : Tail2, ∀ i ∈ t.tyRoots, i ∈ t.tyFv
    | .var _, _, h => by simp [Tail2.tyRoots] at h
    | .nest r, i, h => Row2.tyRoots_sub r i h
end

theorem Row2.tailVar_mem_rowFv {r : Row2} {j : Nat} (h : r.tailVar = some j) : j ∈ r.rowFv := by
  rw [Row2.rowFv_eq, h]; simp

mutual
  theorem Sig2.compRoots_sub : ∀ s : Sig2, ∀ i ∈ s.compRoots, i ∈ s.rowFv
    | .rcomp r, i, h => by
        simp only [Sig2.compRoots] at h
        cases e : r.tailVar with
        | none => simp [e] at h
        | some j => simp [e] at h; subst h; exact Row2.tailVar_mem_rowFv e
    | .str r, i, h => Row2.compRoots_sub r i h
    | .typ _, _, h | .val _, _, h | .sig _, _, h | .fct _ _ _, _, h => by
        simp [Sig2.compRoots] at h
  theorem Row2.compRoots_sub : ∀ r : Row2, ∀ i ∈ r.compRoots, i ∈ r.rowFv
    | .nil, _, h => by simp [Row2.compRoots] at h
    | .cons _ s r, i, h => by
        simp only [Row2.compRoots, Row2.rowFv, List.mem_append] at h ⊢
        exact h.imp (Sig2.compRoots_sub s i) (Row2.compRoots_sub r i)
    | .tail t, i, h => Tail2.compRoots_sub t i h
  theorem Tail2.compRoots_sub : ∀ t : Tail2, ∀ i ∈ t.compRoots, i ∈ t.rowFv
    | .var _, _, h => by simp [Tail2.compRoots] at h
    | .nest r, i, h => Row2.compRoots_sub r i h
end

mutual
  theorem Sig2.tailRoots_sub : ∀ s : Sig2, ∀ i ∈ s.tailRoots, i ∈ s.rowFv
    | .str r, i, h => by
        simp only [Sig2.tailRoots, List.mem_append] at h
        rcases h with h | h
        · cases e : r.tailVar with
          | none => simp [e] at h
          | some j => simp [e] at h; subst h; exact Row2.tailVar_mem_rowFv e
        · exact Row2.tailRoots_sub r i h
    | .rcomp _, _, h | .typ _, _, h | .val _, _, h | .sig _, _, h | .fct _ _ _, _, h => by
        simp [Sig2.tailRoots] at h
  theorem Row2.tailRoots_sub : ∀ r : Row2, ∀ i ∈ r.tailRoots, i ∈ r.rowFv
    | .nil, _, h => by simp [Row2.tailRoots] at h
    | .cons _ s r, i, h => by
        simp only [Row2.tailRoots, Row2.rowFv, List.mem_append] at h ⊢
        exact h.imp (Sig2.tailRoots_sub s i) (Row2.tailRoots_sub r i)
    | .tail t, i, h => Tail2.tailRoots_sub t i h
  theorem Tail2.tailRoots_sub : ∀ t : Tail2, ∀ i ∈ t.tailRoots, i ∈ t.rowFv
    | .var _, _, h => by simp [Tail2.tailRoots] at h
    | .nest r, i, h => Row2.tailRoots_sub r i h
end

theorem Row2.pol_tail_false {r : Row2} {j : Nat} (h : r.tailVar = some j) :
    r.pol (· == j) false = false := by
  rw [Row2.pol_eq, h]; simp

mutual
  /-- A root is an occurrence at a positive position. -/
  theorem Sig2.pol_of_rooted {j : Nat} : ∀ s : Sig2, s.Rooted j → s.pol (· == j) false = false
    | .str r, h => by
        rcases h with h | h
        · exact Row2.pol_tail_false h
        · exact Row2.pol_of_rootedIn r h
    | .rcomp r, h => by
        simp only [Sig2.Rooted] at h
        simp [Sig2.pol, Row2.pol_tail_false h]
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => by simp [Sig2.Rooted] at h
  theorem Row2.pol_of_rootedIn {j : Nat} : ∀ r : Row2, r.RootedIn j → r.pol (· == j) false = false
    | .nil, h => h.elim
    | .cons _ s r, h => by
        simp only [Row2.pol, Bool.and_eq_false_iff]
        exact h.imp (Sig2.pol_of_rooted s) (Row2.pol_of_rootedIn r)
    | .tail t, h => Tail2.pol_of_rootedIn t h
  theorem Tail2.pol_of_rootedIn {j : Nat} : ∀ t : Tail2, t.RootedIn j →
      t.pol (· == j) false = false
    | .var _, h => h.elim
    | .nest r, h => Row2.pol_of_rootedIn r h
end

/-! ## Sorted lists with the same members are equal -/

theorem List.eq_of_pairwise_lt {α : Type} (f : α → Label) :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (fun a b => f a < f b) → l₂.Pairwise (fun a b => f a < f b) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => by simpa using (hm b).mpr (by simp)
  | a :: _, [], _, _, hm => by simpa using (hm a).mp (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, hm => by
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        refine Classical.byContradiction fun hne => ?_
        have ha : a ∈ l₂ := by
          rcases List.mem_cons.mp ((hm a).mp (by simp)) with e | e
          · exact absurd e hne
          · exact e
        have hb : b ∈ l₁ := by
          rcases List.mem_cons.mp ((hm b).mpr (by simp)) with e | e
          · exact absurd e.symm hne
          · exact e
        exact Std.lt_irrefl (Std.lt_trans (h₁.1 b hb) (h₂.1 a ha))
      subst hab
      congr 1
      refine List.eq_of_pairwise_lt f h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases List.mem_cons.mp ((hm x).mp (by simp [hx])) with e | e
        · subst e; exact absurd (h₁.1 x hx) Std.lt_irrefl
        · exact e
      · rcases List.mem_cons.mp ((hm x).mpr (by simp [hx])) with e | e
        · subst e; exact absurd (h₂.1 x hx) Std.lt_irrefl
        · exact e

theorem SortedF.strict {l : List (Label × Sig2)} (h : SortedF l) (hnd : (l.map Prod.fst).Nodup) :
    l.Pairwise (fun a b => a.1 < b.1) := by
  rw [List.Nodup, List.pairwise_map] at hnd
  exact (h.and hnd).imp fun ⟨h₁, h₂⟩ => Std.lt_of_le_of_ne h₁ h₂

/-! ## Flattening only sees the flat views of the substituted rows -/

def FlatAgree (σ τ : Subst2) (tys rows : List Nat) : Prop :=
  (∀ i ∈ tys, σ.ty i = τ.ty i) ∧
    ∀ j ∈ rows, (σ.row j).fields = (τ.row j).fields ∧ (σ.row j).tailVar = (τ.row j).tailVar

theorem FlatAgree.lift {σ τ : Subst2} {k : Nat} {tys rows : List Nat}
    (h : FlatAgree σ τ (unbind2 k tys) (unbind2 k rows)) : FlatAgree (σ.lift k) (τ.lift k) tys rows := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · simp only [Subst2.lift, Subst.lift]
    split
    · rfl
    · rw [h.1 _ (mem_unbind2 hi (by omega))]
  · simp only [Subst2.lift]
    split
    · simp
    · obtain ⟨e₁, e₂⟩ := h.2 _ (mem_unbind2 hj (by omega))
      simp only [Tail2.shift, Tail2.rename_fields, Tail2.rename_tailVar, e₁, e₂, and_self]

theorem FlatAgree.mono {σ τ : Subst2} {tys rows tys' rows' : List Nat} (h : FlatAgree σ τ tys rows)
    (h₁ : ∀ i ∈ tys', i ∈ tys) (h₂ : ∀ j ∈ rows', j ∈ rows) : FlatAgree σ τ tys' rows' :=
  ⟨fun i hi => h.1 i (h₁ i hi), fun j hj => h.2 j (h₂ j hj)⟩

mutual
  theorem Sig2.flatten_subst_congr {σ τ : Subst2} : ∀ s : Sig2, FlatAgree σ τ s.tyFv s.rowFv →
      (s.subst σ).flatten = (s.subst τ).flatten
    | .val t, h => by simp only [Sig2.subst, Sig2.flatten, Ty.subst_ext_fvs t h.1]
    | .typ t, h => by simp only [Sig2.subst, Sig2.flatten, Ty.subst_ext_fvs t h.1]
    | .sig x, h => by simp only [Sig2.subst, Sig2.flatten, ASig2.flatten_subst_congr x h]
    | .str r, h => by
        obtain ⟨e₁, e₂⟩ := Row2.flatten_subst_view r h
        simp only [Sig2.subst, Sig2.flatten, e₁, e₂]
    | .rcomp r, h => by
        obtain ⟨e₁, e₂⟩ := Row2.flatten_subst_view r h
        simp only [Sig2.subst, Sig2.flatten, e₁, e₂]
    | .fct ks s x, h => by
        have h' := FlatAgree.lift (k := ks.length) h
        simp only [Sig2.subst, Sig2.flatten,
          Sig2.flatten_subst_congr s (h'.mono (by simp +contextual) (by simp +contextual)),
          ASig2.flatten_subst_congr x (h'.mono (by simp +contextual) (by simp +contextual))]
  theorem ASig2.flatten_subst_congr {σ τ : Subst2} : ∀ x : ASig2, FlatAgree σ τ x.tyFv x.rowFv →
      (x.subst σ).flatten = (x.subst τ).flatten
    | .ex ks s, h => by
        simp only [ASig2.subst, ASig2.flatten, Sig2.flatten_subst_congr s (FlatAgree.lift h)]
  /-- The flat view of a substituted row. -/
  theorem Row2.flatten_subst_view {σ τ : Subst2} : ∀ r : Row2, FlatAgree σ τ r.tyFv r.rowFv →
      (r.subst σ).flatFields = (r.subst τ).flatFields ∧ (r.subst σ).tailVar = (r.subst τ).tailVar
    | r, h => by
        have hf : ∀ p ∈ r.fields, (p.2.subst σ).flatten = (p.2.subst τ).flatten := fun p hp =>
          Row2.flatten_subst_congr_fields r h p hp
        refine ⟨?_, ?_⟩
        · rw [Row2.flatFields_eq, Row2.flatFields_eq, Row2.subst_fields, Row2.subst_fields,
            List.map_append, List.map_append, List.map_map, List.map_map]
          congr 1
          · exact List.map_congr_left fun p hp => by simp [hf p hp]
          · cases e : r.tailVar with
            | none => rfl
            | some j =>
                simp only
                rw [(h.2 j (Row2.tailVar_mem_rowFv e)).1]
        · rw [Row2.subst_tailVar, Row2.subst_tailVar]
          cases e : r.tailVar with
          | none => rfl
          | some j => simp only [Option.bind_some, (h.2 j (Row2.tailVar_mem_rowFv e)).2]
  theorem Row2.flatten_subst_congr_fields {σ τ : Subst2} : ∀ r : Row2,
      FlatAgree σ τ r.tyFv r.rowFv → ∀ p ∈ r.fields, (p.2.subst σ).flatten = (p.2.subst τ).flatten
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, h, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_subst_congr s (h.mono (by simp +contextual [Row2.tyFv])
            (by simp +contextual [Row2.rowFv]))
        · exact Row2.flatten_subst_congr_fields r (h.mono (by simp +contextual [Row2.tyFv])
            (by simp +contextual [Row2.rowFv])) p hp
    | .tail t, h, p, hp => Tail2.flatten_subst_congr_fields t h p hp
  theorem Tail2.flatten_subst_congr_fields {σ τ : Subst2} : ∀ t : Tail2,
      FlatAgree σ τ t.tyFv t.rowFv → ∀ p ∈ t.fields, (p.2.subst σ).flatten = (p.2.subst τ).flatten
    | .var _, _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, h, p, hp => Row2.flatten_subst_congr_fields r h p hp
end

/-! ## What normality says at a binder -/

/-- The output of a functor binder step has no inert rows, and its order is the identity. -/
theorem Sig2.nfFct_out {ks : List Kind2} {D : Sig2} {X : ASig2} {o : List Nat}
    (ho : o = nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
      (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv)) :
    inertFct (nfKinds ks o) (D.subst (canon2 ks.length o)).flatten
      (X.subst (canon2 ks.length o)).flatten = [] ∧
    nfOrder o.length []
      ((D.subst (canon2 ks.length o)).flatten.tyRoots ++ (D.subst (canon2 ks.length o)).flatten.tyFv ++
        (X.subst (canon2 ks.length o)).flatten.tyFv)
      ((D.subst (canon2 ks.length o)).flatten.compRoots ++
        (D.subst (canon2 ks.length o)).flatten.tailRoots ++
        (D.subst (canon2 ks.length o)).flatten.rowFv ++ (X.subst (canon2 ks.length o)).flatten.rowFv) =
      List.range o.length := by
  have hnd : o.Nodup := ho ▸ nfOrder_nodup _ _ _ _
  have hn : ∀ i ∈ o, i < ks.length := fun i hi => (mem_nfOrder.mp (ho ▸ hi)).2.1
  rw [Sig2.subst_ext (canon2_simple _ _) D, ASig2.subst_ext (canon2_simple _ _) X]
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := lists_simple' (canonMap ks.length o) (canonMap ks.length o) D
  obtain ⟨x₁, x₂, x₃⟩ := alists_simple' (canonMap ks.length o) (canonMap ks.length o) X
  refine ⟨?_, ?_⟩
  · rw [inertFct_eq]
    unfold inertCandFct
    rw [List.filter_eq_nil_iff]
    intro k hk
    have hk' : k < o.length := by simpa [nfKinds] using hk
    have hm : o.getD k 0 ∈ o := by simp [List.getElem?_eq_getElem hk']
    have hlt := hn _ hm
    rw [d₂, x₁, d₆, x₃, pullP_canonMap hnd hn hk', ← List.filterMap_append,
      rowCand_nfKinds hk' hlt (D.tyFv ++ X.tyFv) _ (contains_filterMap_canonMap hnd hn hk' _)]
    intro hc
    have hmem : o.getD k 0 ∈ inertFct ks D X := by
      rw [inertFct_eq]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hc⟩
    have hm' : o.getD k 0 ∈ nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
        (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) := by rw [← ho]; exact hm
    exact (mem_nfOrder.mp hm').2.2 hmem
  · have hord := nfOrder_output (n := ks.length) (I := inertFct ks D X)
      (tys := D.tyRoots ++ D.tyFv ++ X.tyFv) (rows := D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv)
    rw [← ho] at hord
    rw [d₁, d₂, x₁, d₃, d₄, d₅, x₂, ← List.filterMap_append, ← List.filterMap_append,
      ← List.filterMap_append, ← List.filterMap_append, ← List.filterMap_append, hord]

theorem ASig2.nfEx_out {ks : List Kind2} {D : Sig2} {o : List Nat}
    (ho : o = nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
      (D.compRoots ++ D.tailRoots ++ D.rowFv)) :
    inertEx (nfKinds ks o) (D.subst (canon2 ks.length o)).flatten = [] ∧
    nfOrder o.length []
      ((D.subst (canon2 ks.length o)).flatten.tyRoots ++ (D.subst (canon2 ks.length o)).flatten.tyFv)
      ((D.subst (canon2 ks.length o)).flatten.compRoots ++
        (D.subst (canon2 ks.length o)).flatten.tailRoots ++
        (D.subst (canon2 ks.length o)).flatten.rowFv) =
      List.range o.length := by
  have hnd : o.Nodup := ho ▸ nfOrder_nodup _ _ _ _
  have hn : ∀ i ∈ o, i < ks.length := fun i hi => (mem_nfOrder.mp (ho ▸ hi)).2.1
  rw [Sig2.subst_ext (canon2_simple _ _) D]
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := lists_simple' (canonMap ks.length o) (canonMap ks.length o) D
  refine ⟨?_, ?_⟩
  · rw [inertEx_eq]
    unfold inertCandEx
    rw [List.filter_eq_nil_iff]
    intro k hk
    have hk' : k < o.length := by simpa [nfKinds] using hk
    have hm : o.getD k 0 ∈ o := by simp [List.getElem?_eq_getElem hk']
    have hlt := hn _ hm
    rw [d₂, d₆, pullP_canonMap hnd hn hk',
      rowCand_nfKinds hk' hlt D.tyFv _ (contains_filterMap_canonMap hnd hn hk' _)]
    intro hc
    have hmem : o.getD k 0 ∈ inertEx ks D := by
      rw [inertEx_eq]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hc⟩
    have hm' : o.getD k 0 ∈ nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
        (D.compRoots ++ D.tailRoots ++ D.rowFv) := by rw [← ho]; exact hm
    exact (mem_nfOrder.mp hm').2.2 hmem
  · have hord := nfOrder_output (n := ks.length) (I := inertEx ks D)
      (tys := D.tyRoots ++ D.tyFv) (rows := D.compRoots ++ D.tailRoots ++ D.rowFv)
    rw [← ho] at hord
    rw [d₁, d₂, d₃, d₄, d₅, ← List.filterMap_append, ← List.filterMap_append,
      ← List.filterMap_append, hord]

theorem nfKinds_norm (ks : List Kind2) (o : List Nat) :
    (nfKinds ks o).map Kind2.norm = nfKinds ks o := by
  simp [nfKinds, Function.comp_def, Kind2.norm_norm]

/-- What a normal functor signature satisfies. -/
structure NormalFct (ks : List Kind2) (D : Sig2) (X : ASig2) : Prop where
  dom : D.nf = D
  cod : X.nf = X
  inert : inertFct ks D X = []
  order : nfOrder ks.length [] (D.tyRoots ++ D.tyFv ++ X.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) = List.range ks.length
  kinds : ks.map Kind2.norm = ks

theorem Sig2.normalFct {ks : List Kind2} {D : Sig2} {X : ASig2}
    (h : (Sig2.fct ks D X).nf = .fct ks D X) : NormalFct ks D X := by
  simp only [Sig2.nf, Sig2.nfFct] at h
  generalize ho : nfOrder ks.length (inertFct ks D.nf X.nf) (D.nf.tyRoots ++ D.nf.tyFv ++ X.nf.tyFv)
    (D.nf.compRoots ++ D.nf.tailRoots ++ D.nf.rowFv ++ X.nf.rowFv) = o at h
  simp only [Sig2.fct.injEq] at h
  obtain ⟨hk, hD, hX⟩ := h
  obtain ⟨hI, hO⟩ := Sig2.nfFct_out ho.symm
  have hl : ks.length = o.length := by rw [← hk]; simp [nfKinds]
  rw [hk, hD, hX] at hI
  rw [hD, hX, ← hl] at hO
  refine ⟨?_, ?_, hI, hO, by rw [← hk]; exact nfKinds_norm ks o⟩
  · rw [← hD]; exact Sig2.nf_canon_body (Sig2.nf_nf D) _ _
  · rw [← hX]; exact ASig2.nf_canon_body (ASig2.nf_nf X) _ _

structure NormalEx (ks : List Kind2) (S : Sig2) : Prop where
  body : S.nf = S
  inert : inertEx ks S = []
  order : nfOrder ks.length [] (S.tyRoots ++ S.tyFv) (S.compRoots ++ S.tailRoots ++ S.rowFv) =
    List.range ks.length
  kinds : ks.map Kind2.norm = ks

theorem ASig2.normalEx {ks : List Kind2} {S : Sig2} (h : (ASig2.ex ks S).nf = .ex ks S) :
    NormalEx ks S := by
  simp only [ASig2.nf, ASig2.nfEx] at h
  generalize ho : nfOrder ks.length (inertEx ks S.nf) (S.nf.tyRoots ++ S.nf.tyFv)
    (S.nf.compRoots ++ S.nf.tailRoots ++ S.nf.rowFv) = o at h
  simp only [ASig2.ex.injEq] at h
  obtain ⟨hk, hS⟩ := h
  obtain ⟨hI, hO⟩ := ASig2.nfEx_out ho.symm
  have hl : ks.length = o.length := by rw [← hk]; simp [nfKinds]
  rw [hk, hS] at hI
  rw [hS, ← hl] at hO
  refine ⟨?_, hI, hO, by rw [← hk]; exact nfKinds_norm ks o⟩
  rw [← hS]; exact Sig2.nf_canon_body (Sig2.nf_nf S) _ _

/-! ## Equivalent signatures: the free type variables of a well-formed one occur in the other -/

/-- Replace type variable `i` by `int`. -/
def Subst2.killTy (i : Nat) : Subst2 := ⟨fun j => if j = i then .int else .var j, Tail2.var⟩

theorem Subst2.killTy_lok (i : Nat) (Δ : Ctx2) : (Subst2.killTy i).LOk Δ Δ :=
  fun _ _ h => Tail2.var_fitsK h

theorem Sig2.tyFv_sub_of_eqv {Δ : Ctx2} {s t : Sig2} (w : s.WF Δ) (h₁ : Sub2 Δ s t)
    (h₂ : Sub2 Δ t s) : ∀ i ∈ s.tyFv, i ∈ t.tyFv := by
  intro i hi
  refine Classical.byContradiction fun hn => ?_
  have ht : t.subst (Subst2.killTy i) = t :=
    (Sig2.subst_ext_fv (σ := Subst2.killTy i) (τ := Subst2.id) t (fun j hj => by
      have : j ≠ i := fun e => hn (e ▸ hj)
      simp [Subst2.killTy, Subst2.id, this])
      (fun _ _ => rfl)).trans (Sig2.subst_id t)
  have h₃ := Sub2.subst (Subst2.killTy_lok i Δ) h₂
  rw [ht] at h₃
  obtain ⟨n, h⟩ := Sub2.trans h₁ h₃
  have := (Sig2.inj n s Δ Δ Subst2.id (Subst2.killTy i) w (Subst2.id_lok Δ)
    (Subst2.killTy_lok i Δ) (by rw [Sig2.subst_id]; exact h)).1 i hi
  simp [Subst2.id, Subst2.killTy] at this

theorem ASig2.tyFv_sub_of_eqv {Δ : Ctx2} {x y : ASig2} (w : x.WF Δ) (h₁ : ASub2 Δ x y)
    (h₂ : ASub2 Δ y x) : ∀ i ∈ x.tyFv, i ∈ y.tyFv := by
  intro i hi
  refine Classical.byContradiction fun hn => ?_
  have hy : y.subst (Subst2.killTy i) = y :=
    (ASig2.subst_ext_fv (σ := Subst2.killTy i) (τ := Subst2.id) y (fun j hj => by
      have : j ≠ i := fun e => hn (e ▸ hj)
      simp [Subst2.killTy, Subst2.id, this])
      (fun _ _ => rfl)).trans (ASig2.subst_id y)
  have h₃ := ASub2.subst (Subst2.killTy_lok i Δ) h₂
  rw [hy] at h₃
  obtain ⟨n, h⟩ := ASub2.trans h₁ h₃
  have := (ASig2.inj n x Δ Δ Subst2.id (Subst2.killTy i) w (Subst2.id_lok Δ)
    (Subst2.killTy_lok i Δ) (by rw [ASig2.subst_id]; exact h)).1 i hi
  simp [Subst2.id, Subst2.killTy] at this

/-! ## Composed witnesses fix the binders of a normal form -/

/-- `u` sends each type binder to itself and each row binder to a fieldless row ending in
itself. -/
def Fixes (u : Subst2) (ks : List Kind2) : Prop :=
  ∀ j (hj : j < ks.length), (ks[j] = .ty → u.ty j = .var j) ∧
    (∀ L, ks[j] = .row L → (u.row j).fields = [] ∧ (u.row j).tailVar = some j)

theorem Tail2.fields_nil_of_labels {t : Tail2} (h : ∀ l ∈ t.labels, l ∈ ([] : List Label)) :
    t.fields = [] := by
  cases e : t.fields with
  | nil => rfl
  | cons p _ => exact absurd (h p.1 (by simp [Tail2.labels, e])) (by simp)

theorem getElem?_ks {ks : List Kind2} {Γ : Ctx2} {j : Nat} (hj : j < ks.length) :
    (ks ++ Γ)[j]? = some ks[j] := by
  rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

/-- A used binder of a normal form occurs free in one of the components. -/
theorem used_of_order {n : Nat} {L₁ L₂ : List Nat} (h : nfOrder n [] L₁ L₂ = List.range n)
    {j : Nat} (hj : j < n) : j ∈ L₁ ++ L₂ := by
  have : j ∈ nfOrder n [] L₁ L₂ := by rw [h]; exact List.mem_range.mpr hj
  exact (mem_nfOrder.mp this).1

theorem Fixes.of_fct {Γ : Ctx2} {ks : List Kind2} {D : Sig2} {X : ASig2} {u : Subst2}
    (hN : NormalFct ks D X) (wk : (Sig2.fct ks D X).WK Γ) (wf : (Sig2.fct ks D X).WF Γ)
    (hu : u.LOk (ks ++ Γ) (ks ++ Γ)) (hD : Sub2 (ks ++ Γ) D (D.subst u))
    (hX : ASub2 (ks ++ Γ) (X.subst u) X) : Fixes u ks := by
  obtain ⟨n₁, h₁⟩ := hD
  obtain ⟨n₂, h₂⟩ := hX
  have I₁ := Sig2.inj n₁ D (ks ++ Γ) (ks ++ Γ) Subst2.id u wf.2.1 (Subst2.id_lok _) hu
    (by rw [Sig2.subst_id]; exact h₁)
  have I₂ := ASig2.inj n₂ X (ks ++ Γ) (ks ++ Γ) u Subst2.id wf.2.2 hu (Subst2.id_lok _)
    (by rw [ASig2.subst_id]; exact h₂)
  have kD := Sig2.WK_fv D wk.1
  have kX := ASig2.WK_fv X wk.2
  intro j hj
  have hused := used_of_order hN.order hj
  simp only [List.mem_append] at hused
  have used : j ∈ D.tyFv ∨ j ∈ X.tyFv ∨ j ∈ D.rowFv ∨ j ∈ X.rowFv := by
    rcases hused with ((h | h) | h) | ((h | h) | h) | h
    · exact .inl (Sig2.tyRoots_sub D j h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (Sig2.compRoots_sub D j h)))
    · exact .inr (.inr (.inl (Sig2.tailRoots_sub D j h)))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hk := getElem?_ks (Γ := Γ) hj
  refine ⟨fun hty => ?_, fun L hrow => ?_⟩
  · rw [hty] at hk
    rcases used with h | h | h | h
    · exact ((I₁.1 j h).symm)
    · exact I₂.1 j h
    · obtain ⟨L, e⟩ := kD.2 j h; rw [hk] at e; cases e
    · obtain ⟨L, e⟩ := kX.2 j h; rw [hk] at e; cases e
  · rw [hrow] at hk
    have hr : D.Rooted j := wf.1 j hj (by rw [hrow]; rfl)
    obtain ⟨hl, ht⟩ := (I₁.2 j).1 (Sig2.pol_of_rooted D hr)
    have hf := Tail2.fields_nil_of_labels (t := u.row j) (by simpa [Subst2.id, Tail2.labels,
      Tail2.fields] using hl)
    refine ⟨hf, ?_⟩
    rcases ht with ht | ht
    · exfalso
      have notTy : ∀ i, (i = j) → i ∉ D.tyFv ++ X.tyFv := by
        rintro i rfl hm
        rcases List.mem_append.mp hm with hm | hm
        · have := kD.1 _ hm; rw [hk] at this; cases this
        · have := kX.1 _ hm; rw [hk] at this; cases this
      have pD : D.pol (· == j) true = true := by
        cases e : D.pol (· == j) true
        · obtain ⟨-, ht'⟩ := (I₁.2 j).2 e
          simp [Subst2.id, Tail2.tailVar, ht] at ht'
        · rfl
      have pX : X.pol (· == j) false = true := by
        cases e : X.pol (· == j) false
        · obtain ⟨-, ht'⟩ := (I₂.2 j).1 e
          simp [Subst2.id, Tail2.tailVar, ht] at ht'
        · rfl
      have hmem : j ∈ inertFct ks D X := by
        rw [inertFct_eq]
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩
        have hc : (D.tyFv ++ X.tyFv).contains j = false := by
          simpa using notTy j rfl
        simp only [rowCand, List.getElem?_eq_getElem hj, hrow, hc, pD, pX, Bool.not_false,
          Bool.and_self]
      rw [hN.inert] at hmem; cases hmem
    · simpa [Subst2.id, Tail2.tailVar] using ht

theorem Fixes.of_ex {Γ : Ctx2} {ks : List Kind2} {S : Sig2} {u : Subst2}
    (hN : NormalEx ks S) (wk : (ASig2.ex ks S).WK Γ) (wf : (ASig2.ex ks S).WF Γ)
    (hu : u.LOk (ks ++ Γ) (ks ++ Γ)) (hS : Sub2 (ks ++ Γ) S (S.subst u)) : Fixes u ks := by
  obtain ⟨n₁, h₁⟩ := hS
  have I₁ := Sig2.inj n₁ S (ks ++ Γ) (ks ++ Γ) Subst2.id u wf.2 (Subst2.id_lok _) hu
    (by rw [Sig2.subst_id]; exact h₁)
  have kS := Sig2.WK_fv S wk
  intro j hj
  have hused := used_of_order hN.order hj
  simp only [List.mem_append] at hused
  have used : j ∈ S.tyFv ∨ j ∈ S.rowFv := by
    rcases hused with (h | h) | (h | h) | h
    · exact .inl (Sig2.tyRoots_sub S j h)
    · exact .inl h
    · exact .inr (Sig2.compRoots_sub S j h)
    · exact .inr (Sig2.tailRoots_sub S j h)
    · exact .inr h
  have hk := getElem?_ks (Γ := Γ) hj
  refine ⟨fun hty => ?_, fun L hrow => ?_⟩
  · rw [hty] at hk
    rcases used with h | h
    · exact (I₁.1 j h).symm
    · obtain ⟨L, e⟩ := kS.2 j h; rw [hk] at e; cases e
  · rw [hrow] at hk
    have hr : S.Rooted j := wf.1 j hj (by rw [hrow]; rfl)
    obtain ⟨hl, ht⟩ := (I₁.2 j).1 (Sig2.pol_of_rooted S hr)
    have hf := Tail2.fields_nil_of_labels (t := u.row j) (by simpa [Subst2.id, Tail2.labels,
      Tail2.fields] using hl)
    refine ⟨hf, ?_⟩
    rcases ht with ht | ht
    · exfalso
      have hc : S.tyFv.contains j = false := by
        cases e : S.tyFv.contains j
        · rfl
        · have := kS.1 _ (by simpa using e); rw [hk] at this; cases this
      have pS : S.pol (· == j) true = true := by
        cases e : S.pol (· == j) true
        · obtain ⟨-, ht'⟩ := (I₁.2 j).2 e
          simp [Subst2.id, Tail2.tailVar, ht] at ht'
        · rfl
      have hmem : j ∈ inertEx ks S := by
        rw [inertEx_eq]
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hj, ?_⟩
        simp only [rowCand, List.getElem?_eq_getElem hj, hrow, hc, pS, Bool.not_false,
          Bool.and_self]
      rw [hN.inert] at hmem; cases hmem
    · simpa [Subst2.id, Tail2.tailVar] using ht

/-! ## Inversion with an arbitrary target -/

theorem SubH.inv_src_val {Γ : Ctx2} {n : Nat} {a : Ty} {b : Sig2} (h : SubH Γ n (.val a) b) :
    b = .val a := by cases h; rfl

theorem SubH.inv_src_typ {Γ : Ctx2} {n : Nat} {a : Ty} {b : Sig2} (h : SubH Γ n (.typ a) b) :
    b = .typ a := by cases h; rfl

theorem SubH.inv_src_str {Γ : Ctx2} {n : Nat} {r : Row2} {b : Sig2} (h : SubH Γ n (.str r) b) :
    b = .str r ∨ ∃ r' m, b = .str r' ∧ n = m + 1 ∧ FSubH Γ m r r'.fields ∧ r.TailLe r' := by
  cases h with
  | refl => exact .inl rfl
  | str g ht => exact .inr ⟨_, _, rfl, rfl, g, ht⟩

theorem SubH.inv_src_rcomp {Γ : Ctx2} {n : Nat} {r : Row2} {b : Sig2} (h : SubH Γ n (.rcomp r) b) :
    b = .rcomp r ∨ ∃ r' m, b = .rcomp r' ∧ n = m + 1 ∧ SubH Γ m (.str r) (.str r') ∧
      SubH Γ m (.str r') (.str r) := by
  cases h with
  | refl => exact .inl rfl
  | rcomp h₁ h₂ => exact .inr ⟨_, _, rfl, rfl, h₁, h₂⟩

theorem SubH.inv_src_sig {Γ : Ctx2} {n : Nat} {x : ASig2} {b : Sig2} (h : SubH Γ n (.sig x) b) :
    b = .sig x ∨ ∃ y m, b = .sig y ∧ n = m + 1 ∧ ASubH Γ m x y ∧ ASubH Γ m y x := by
  cases h with
  | refl => exact .inl rfl
  | sig h₁ h₂ => exact .inr ⟨_, _, rfl, rfl, h₁, h₂⟩

theorem SubH.inv_src_fct {Γ : Ctx2} {n : Nat} {ks : List Kind2} {D : Sig2} {X : ASig2} {b : Sig2}
    (h : SubH Γ n (.fct ks D X) b) :
    b = .fct ks D X ∨ ∃ ks' E Y m ts rs, b = .fct ks' E Y ∧ n = m + 1 ∧
      WitFits (ks' ++ Γ) ks rs ∧
      SubH (ks' ++ Γ) m E (D.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
      ASubH (ks' ++ Γ) m (X.subst (Subst2.inst ks.length ks'.length ts rs)) Y := by
  cases h with
  | refl => exact .inl rfl
  | fct ts rs hw d c => exact .inr ⟨_, _, _, _, ts, rs, rfl, rfl, hw, d, c⟩

theorem SubH.inv_tgt_fct {Γ : Ctx2} {n : Nat} {ks : List Kind2} {D : Sig2} {X : ASig2} {a : Sig2}
    (h : SubH Γ n a (.fct ks D X)) :
    a = .fct ks D X ∨ ∃ ks' E Y m ts rs, a = .fct ks' E Y ∧ n = m + 1 ∧
      WitFits (ks ++ Γ) ks' rs ∧
      SubH (ks ++ Γ) m D (E.subst (Subst2.inst ks'.length ks.length ts rs)) ∧
      ASubH (ks ++ Γ) m (Y.subst (Subst2.inst ks'.length ks.length ts rs)) X := by
  cases h with
  | refl => exact .inl rfl
  | fct ts rs hw d c => exact .inr ⟨_, _, _, _, ts, rs, rfl, rfl, hw, d, c⟩

/-! ## Records -/

/-- A normal record is its own sorted flat view. -/
theorem Row2.normal {r : Row2} (h : (Sig2.str r).nf = .str r) :
    r = Row2.ofFlat r.fields r.tailVar ∧ r.fields = r.nfFields := by
  simp only [Sig2.nf, Sig2.str.injEq] at h
  have hf : r.fields = r.nfFields := by
    conv => lhs; rw [← h]
    exact Row2.ofFlat_fields _ _
  exact ⟨by rw [hf]; exact h.symm, hf⟩

theorem Row2.normal_field {r : Row2} (h : r.fields = r.nfFields) : ∀ p ∈ r.fields, p.2.nf = p.2 := by
  intro p hp
  rw [h] at hp
  obtain ⟨q, -, rfl⟩ := Row2.mem_nfFields' hp
  exact Sig2.nf_nf q.2

/-- Two normal records that are subtypes of each other are equal, given that for their fields. -/
theorem Row2.normal_eq_core {Γ : Ctx2} {r r' : Row2} (n₁ n₂ : Nat)
    (hn : r = Row2.ofFlat r.fields r.tailVar ∧ r.fields = r.nfFields)
    (hn' : r' = Row2.ofFlat r'.fields r'.tailVar ∧ r'.fields = r'.nfFields)
    (hnd : r.labels.Nodup) (hnd' : r'.labels.Nodup)
    (h₁ : SubH Γ n₁ (.str r) (.str r')) (h₂ : SubH Γ n₂ (.str r') (.str r))
    (ih : ∀ p ∈ r.fields, ∀ c', c'.nf = c' → (p.1, c') ∈ r'.fields →
      Sub2 Γ p.2 c' → Sub2 Γ c' p.2 → p.2 = c') :
    r = r' := by
  rcases SubH.inv_str' h₁ with e | ⟨m₁, rfl, g₁, t₁⟩
  · exact e
  rcases SubH.inv_str' h₂ with e | ⟨m₂, rfl, g₂, t₂⟩
  · exact e.symm
  have same : ∀ q, q ∈ r.fields ↔ q ∈ r'.fields := by
    intro ⟨l, c⟩
    constructor
    · intro hq
      obtain ⟨c₁, hc₁, s₁⟩ := FSubH.inv g₂ hq
      obtain ⟨c₂, hc₂, s₂⟩ := FSubH.inv g₁ hc₁
      have e := Row2.mem_unique hnd hc₂ hq
      subst e
      have := ih (l, c₂) hq c₁ (Row2.normal_field hn'.2 _ hc₁) hc₁ ⟨_, s₂⟩ ⟨_, s₁⟩
      simp only at this; subst this; exact hc₁
    · intro hq
      obtain ⟨c₂, hc₂, s₂⟩ := FSubH.inv g₁ hq
      obtain ⟨c₃, hc₃, s₃⟩ := FSubH.inv g₂ hc₂
      have e := Row2.mem_unique hnd' hc₃ hq
      subst e
      have := ih (l, c₂) hc₂ c₃ (Row2.normal_field hn'.2 _ hq) hq ⟨_, s₂⟩ ⟨_, s₃⟩
      simp only at this; subst this; exact hc₂
  have hs : SortedF r.fields := hn.2 ▸ Row2.nfFields_sorted r
  have hs' : SortedF r'.fields := hn'.2 ▸ Row2.nfFields_sorted r'
  have hf : r.fields = r'.fields :=
    List.eq_of_pairwise_lt Prod.fst (hs.strict hnd) (hs'.strict hnd') same
  have ht : r.tailVar = r'.tailVar := by
    rcases t₂ with t₂ | t₂
    · rcases t₁ with t₁ | t₁
      · rw [t₁, t₂]
      · exact t₁.symm
    · exact t₂
  rw [hn.1, hn'.1, hf, ht]

/-! ## From witnesses to a renaming of the binders -/

/-- Where the witnesses send binder `j`: the variable of its type witness, or the tail of its
row witness. -/
def wmap (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) (j : Nat) : Nat :=
  match ks[j]? with
  | some (.row _) => (rs j).tailVar.getD 0
  | _ => match ts j with | .var m => m | _ => 0

/-- Binders by `g`, outer variables moved from depth `k` to depth `k'`. -/
def bmap (k k' : Nat) (g : Nat → Nat) : Nat → Option Nat :=
  fun i => if i < k then some (g i) else some (i - k + k')

theorem wit_fix {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} {ts' : Nat → Ty}
    {rs' : Nat → Tail2}
    (hF : Fixes ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs')) ks) :
    ∀ j (hj : j < ks.length), wmap ks ts rs j < ks'.length ∧
      (ks[j] = .ty → ts j = .var (wmap ks ts rs j) ∧ ts' (wmap ks ts rs j) = .var j) ∧
      (∀ L, ks[j] = .row L → (rs j).fields = [] ∧ (rs j).tailVar = some (wmap ks ts rs j) ∧
        (rs' (wmap ks ts rs j)).tailVar = some j) := by
  intro j hj
  obtain ⟨hty, hrow⟩ := hF j hj
  cases hk : ks[j] with
  | ty =>
      have e := hty hk
      simp only [Subst2.comp, Subst2.inst, hj, ite_true] at e
      have hw : wmap ks ts rs j = match ts j with | .var m => m | _ => 0 := by
        simp [wmap, List.getElem?_eq_getElem hj, hk]
      cases h : ts j with
      | var m =>
          rw [h] at e
          simp only [Ty.subst] at e
          rw [hw, h]
          by_cases hm : m < ks'.length
          · simp only [hm, ite_true] at e
            exact ⟨hm, fun _ => ⟨rfl, e⟩, fun L h' => (by cases h')⟩
          · simp only [hm, ite_false, Ty.var.injEq] at e; omega
      | int => rw [h] at e; simp [Ty.subst] at e
      | base _ => rw [h] at e; simp [Ty.subst] at e
      | arr _ _ => rw [h] at e; simp [Ty.subst] at e
  | row L =>
      obtain ⟨ef, et⟩ := hrow L hk
      simp only [Subst2.comp, Subst2.inst, hj, ite_true] at ef et
      rw [Tail2.subst_fields] at ef
      have hf : (rs j).fields = [] := by
        have := (List.append_eq_nil_iff.mp ef).1
        simpa using this
      rw [Tail2.subst_tailVar] at et
      have hw : wmap ks ts rs j = (rs j).tailVar.getD 0 := by
        simp [wmap, List.getElem?_eq_getElem hj, hk]
      cases h : (rs j).tailVar with
      | none => rw [h] at et; cases et
      | some m =>
          rw [h] at et
          simp only [Option.bind_some] at et
          rw [hw, h]
          by_cases hm : m < ks'.length
          · simp only [hm, ite_true] at et
            exact ⟨hm, (fun h' => by cases h'), fun L' _ => ⟨hf, rfl, et⟩⟩
          · simp only [hm, ite_false, Tail2.tailVar, Option.some.injEq] at et; omega

theorem wit_kinds {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    {ts' : Nat → Ty} {rs' : Nat → Tail2}
    (hF : Fixes ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs')) ks)
    (hF' : Fixes ((Subst2.inst ks'.length ks.length ts' rs').comp
      (Subst2.inst ks.length ks'.length ts rs)) ks')
    (hw : WitFits (ks' ++ Γ) ks rs)
    (hty : ∀ j (hj : j < ks.length), ks[j] = .ty →
      ∃ i, ∃ hi : i < ks'.length, ks'[i] = .ty ∧ ts' i = .var j) :
    ∀ j (hj : j < ks.length), ∃ hm : wmap ks ts rs j < ks'.length,
      wmap ks' ts' rs' (wmap ks ts rs j) = j ∧
      (ks[j] = .ty → ks'[wmap ks ts rs j] = .ty) ∧
      (∀ L, ks[j] = .row L → ∃ L', ks'[wmap ks ts rs j] = .row L' ∧ (∀ l ∈ L.lacks, l ∈ L'.lacks) ∧ L'.lv ≤ L.lv) := by
  intro j hj
  obtain ⟨hm, fty, frow⟩ := wit_fix hF j hj
  refine ⟨hm, ?_⟩
  cases hk : ks[j] with
  | ty =>
      obtain ⟨e₁, e₂⟩ := fty hk
      obtain ⟨i, hi, hki, hti⟩ := hty j hj hk
      obtain ⟨-, fty', -⟩ := wit_fix hF' i hi
      obtain ⟨g₁, g₂⟩ := fty' hki
      rw [hti, Ty.var.injEq] at g₁
      rw [← g₁, e₁, Ty.var.injEq] at g₂
      -- g₂ : wmap ks ts rs j = i
      have hmi : wmap ks ts rs j = i := g₂
      refine ⟨?_, fun _ => by simp only [hmi, hki], fun L h => (by cases h)⟩
      simp only [hmi]; exact g₁.symm
  | row L =>
      obtain ⟨-, et, ers⟩ := frow L hk
      obtain ⟨⟨-, -, -, htl⟩, hlv⟩ := hw j hj L hk
      obtain ⟨⟨L', hL', hsub⟩, -⟩ := htl _ et
      rw [getElem?_ks hm, Option.some.injEq] at hL'
      refine ⟨?_, (fun h => by cases h), fun L₀ h => ?_⟩
      · have e : wmap ks' ts' rs' (wmap ks ts rs j) = (rs' (wmap ks ts rs j)).tailVar.getD 0 := by
          generalize hmm : wmap ks ts rs j = m at hm hL'
          simp [wmap, List.getElem?_eq_getElem hm, hL']
        rw [e, ers]; rfl
      · cases h
        refine ⟨L', hL', hsub, ?_⟩
        obtain ⟨K, hK, hle⟩ := Tail2.LvLe.tailVar _ hlv _ et
        rw [getElem?_ks hm, Option.some.injEq, hL', Kind2.row.injEq] at hK
        exact hK ▸ hle

/-- The renaming built from the witnesses. -/
def Subst2.ofWit (ks ks' : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : Subst2 :=
  Subst2.simple (bmap ks.length ks'.length (wmap ks ts rs))
    (bmap ks.length ks'.length (wmap ks ts rs))

/-- The witnesses and the renaming have the same flat views on kind-correct variables. -/
theorem FlatAgree.ofWit {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    {ts' : Nat → Ty} {rs' : Nat → Tail2}
    (hF : Fixes ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs')) ks) {tys rows : List Nat}
    (htys : ∀ i ∈ tys, (ks ++ Γ)[i]? = some .ty)
    (hrows : ∀ j ∈ rows, ∃ L, (ks ++ Γ)[j]? = some (.row L)) :
    FlatAgree (Subst2.inst ks.length ks'.length ts rs) (Subst2.ofWit ks ks' ts rs) tys rows := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · by_cases h : i < ks.length
    · have hk := htys i hi
      rw [getElem?_ks h, Option.some.injEq] at hk
      obtain ⟨-, fty, -⟩ := wit_fix hF i h
      simp [Subst2.inst, Subst2.ofWit, Subst2.simple, bmap, h, (fty hk).1]
    · simp [Subst2.inst, Subst2.ofWit, Subst2.simple, bmap, h]
  · by_cases h : j < ks.length
    · obtain ⟨L, hk⟩ := hrows j hj
      rw [getElem?_ks h, Option.some.injEq] at hk
      obtain ⟨-, -, frow⟩ := wit_fix hF j h
      obtain ⟨e₁, e₂, -⟩ := frow L hk
      simp [Subst2.inst, Subst2.ofWit, Subst2.simple, bmap, h, e₁, e₂, Tail2.fields, Tail2.tailVar]
    · simp [Subst2.inst, Subst2.ofWit, Subst2.simple, bmap, h]

theorem Subst2.ofWit_ok {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hk : ∀ j (hj : j < ks.length), ∃ hm : wmap ks ts rs j < ks'.length,
      (ks[j] = .ty → ks'[wmap ks ts rs j] = .ty) ∧
      (∀ L, ks[j] = .row L → ∃ L', ks'[wmap ks ts rs j] = .row L' ∧ (∀ l ∈ L.lacks, l ∈ L'.lacks) ∧ L'.lv ≤ L.lv)) :
    (Subst2.ofWit ks ks' ts rs).Ok (ks ++ Γ) (ks' ++ Γ) := by
  constructor
  · intro i hi
    by_cases h : i < ks.length
    · rw [getElem?_ks h, Option.some.injEq] at hi
      obtain ⟨hm, kty, -⟩ := hk i h
      simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_true, Ty.WK]
      rw [getElem?_ks hm, kty hi]
    · simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_false, Ty.WK]
      rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega)]
      simpa using hi
  · intro i L hi
    by_cases h : i < ks.length
    · rw [getElem?_ks h, Option.some.injEq] at hi
      obtain ⟨hm, -, krow⟩ := hk i h
      obtain ⟨L', hL', hsub⟩ := krow L hi
      have hj : (ks' ++ Γ)[wmap ks ts rs i]? = some (.row L') := by rw [getElem?_ks hm, hL']
      simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_true]
      exact ⟨⟨L', hj⟩, trivial, Tail2.var_fits_sub hj hsub.1⟩
    · simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_false]
      have hj : (ks' ++ Γ)[i - ks.length + ks'.length]? = some (.row L) := by
        rw [List.getElem?_append_right (by omega)] at hi
        rw [List.getElem?_append_right (by omega)]
        simpa using hi
      exact ⟨⟨L, hj⟩, trivial, Tail2.var_fits hj⟩

/-! ## Free type variables of a substitution instance -/

theorem Ty.mem_fvs_subst {σ : Subst} {i : Nat} : ∀ t : Ty, i ∈ (t.subst σ).fvs →
    ∃ j ∈ t.fvs, i ∈ (σ j).fvs
  | .var j, h => ⟨j, by simp [Ty.fvs], h⟩
  | .int, h => by simp [Ty.subst, Ty.fvs] at h
  | .base _, h => by simp [Ty.subst, Ty.fvs] at h
  | .arr a b, h => by
      simp only [Ty.subst, Ty.fvs, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j, hj, hi⟩ := Ty.mem_fvs_subst a h; exact ⟨j, by simp [Ty.fvs, hj], hi⟩
      · obtain ⟨j, hj, hi⟩ := Ty.mem_fvs_subst b h; exact ⟨j, by simp [Ty.fvs, hj], hi⟩

theorem Ty.fvs_shift (k : Nat) : ∀ t : Ty, (t.shift k).fvs = t.fvs.map (· + k)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.fvs_shift k a
      have hb := Ty.fvs_shift k b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.fvs, ha, hb]

theorem Tail2.tyFv_shift (k : Nat) (t : Tail2) : (t.shift k).tyFv = t.tyFv.map (· + k) := by
  rw [Tail2.shift, Tail2.rename_eq_subst,
    Tail2.subst_ext (σ := Subst2.ofRen (· + k))
      (τ := Subst2.simple (fun j => some (j + k)) (fun j => some (j + k)))
      ⟨fun _ => rfl, fun _ => rfl⟩, Tail2.tyFv_simple]
  simp [List.filterMap_eq_map]

theorem lift_ty_mem {σ : Subst2} {k j i : Nat} (h : i + k ∈ ((σ.lift k).ty j).fvs) :
    k ≤ j ∧ i ∈ (σ.ty (j - k)).fvs := by
  simp only [Subst2.lift, Subst.lift] at h
  split at h
  · simp [Ty.fvs] at h; omega
  · rw [Ty.fvs_shift] at h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    exact ⟨by omega, by rw [show i = a by omega]; exact ha⟩

theorem lift_row_mem {σ : Subst2} {k j i : Nat} (h : i + k ∈ ((σ.lift k).row j).tyFv) :
    k ≤ j ∧ i ∈ (σ.row (j - k)).tyFv := by
  simp only [Subst2.lift] at h
  split at h
  · simp [Tail2.tyFv] at h
  · rw [Tail2.tyFv_shift] at h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    exact ⟨by omega, by rw [show i = a by omega]; exact ha⟩

/-- Where a free type variable of `Σ[σ]` comes from. -/
def FromSubst (σ : Subst2) (tys rows : List Nat) (i : Nat) : Prop :=
  (∃ j ∈ tys, i ∈ (σ.ty j).fvs) ∨ (∃ j ∈ rows, i ∈ (σ.row j).tyFv)

theorem FromSubst.unlift {σ : Subst2} {k i : Nat} {tys rows : List Nat}
    (h : FromSubst (σ.lift k) tys rows (i + k)) : FromSubst σ (unbind2 k tys) (unbind2 k rows) i := by
  rcases h with ⟨j, hj, hi⟩ | ⟨j, hj, hi⟩
  · obtain ⟨hk, hi⟩ := lift_ty_mem hi
    exact .inl ⟨j - k, mem_unbind2 hj hk, hi⟩
  · obtain ⟨hk, hi⟩ := lift_row_mem hi
    exact .inr ⟨j - k, mem_unbind2 hj hk, hi⟩

theorem FromSubst.mono {σ : Subst2} {i : Nat} {tys rows tys' rows' : List Nat}
    (h : FromSubst σ tys rows i) (h₁ : ∀ j ∈ tys, j ∈ tys') (h₂ : ∀ j ∈ rows, j ∈ rows') :
    FromSubst σ tys' rows' i := by
  rcases h with ⟨j, hj, hi⟩ | ⟨j, hj, hi⟩
  · exact .inl ⟨j, h₁ j hj, hi⟩
  · exact .inr ⟨j, h₂ j hj, hi⟩

mutual
  theorem Sig2.mem_tyFv_subst : ∀ (s : Sig2) (σ : Subst2) (i : Nat), i ∈ (s.subst σ).tyFv →
      FromSubst σ s.tyFv s.rowFv i
    | .val t, σ, i, h => .inl (Ty.mem_fvs_subst t h)
    | .typ t, σ, i, h => .inl (Ty.mem_fvs_subst t h)
    | .sig x, σ, i, h => ASig2.mem_tyFv_subst x σ i h
    | .str r, σ, i, h => Row2.mem_tyFv_subst r σ i h
    | .rcomp r, σ, i, h => Row2.mem_tyFv_subst r σ i h
    | .fct ks s x, σ, i, h => by
        simp only [Sig2.subst, Sig2.tyFv, mem_unbind2_iff, List.mem_append] at h
        have : FromSubst (σ.lift ks.length) (s.tyFv ++ x.tyFv) (s.rowFv ++ x.rowFv) (i + ks.length) := by
          rcases h with h | h
          · exact (Sig2.mem_tyFv_subst s _ _ h).mono (by simp +contextual) (by simp +contextual)
          · exact (ASig2.mem_tyFv_subst x _ _ h).mono (by simp +contextual) (by simp +contextual)
        exact this.unlift
  theorem ASig2.mem_tyFv_subst : ∀ (x : ASig2) (σ : Subst2) (i : Nat), i ∈ (x.subst σ).tyFv →
      FromSubst σ x.tyFv x.rowFv i
    | .ex ks s, σ, i, h => by
        simp only [ASig2.subst, ASig2.tyFv, mem_unbind2_iff] at h
        exact (Sig2.mem_tyFv_subst s _ _ h).unlift
  theorem Row2.mem_tyFv_subst : ∀ (r : Row2) (σ : Subst2) (i : Nat), i ∈ (r.subst σ).tyFv →
      FromSubst σ r.tyFv r.rowFv i
    | .nil, _, _, h => by simp [Row2.subst, Row2.tyFv] at h
    | .cons _ s r, σ, i, h => by
        simp only [Row2.subst, Row2.tyFv, List.mem_append] at h
        rcases h with h | h
        · exact (Sig2.mem_tyFv_subst s σ i h).mono (by simp +contextual [Row2.tyFv])
            (by simp +contextual [Row2.rowFv])
        · exact (Row2.mem_tyFv_subst r σ i h).mono (by simp +contextual [Row2.tyFv])
            (by simp +contextual [Row2.rowFv])
    | .tail t, σ, i, h => Tail2.mem_tyFv_subst t σ i h
  theorem Tail2.mem_tyFv_subst : ∀ (t : Tail2) (σ : Subst2) (i : Nat), i ∈ (t.subst σ).tyFv →
      FromSubst σ t.tyFv t.rowFv i
    | .var j, σ, i, h => .inr ⟨j, by simp [Tail2.rowFv], h⟩
    | .nest r, σ, i, h => Row2.mem_tyFv_subst r σ i h
end

/-! ## Orders under a renaming of the binders -/

theorem filter_filterMap_bmap {k k' : Nat} {g : Nat → Nat} (hg : ∀ m < k', g m < k) :
    ∀ L : List Nat, (L.filterMap (bmap k' k g)).filter
        (fun i => decide (i < k) && !([] : List Nat).contains i) =
      (L.filter fun i => decide (i < k') && !([] : List Nat).contains i).map g
  | [] => rfl
  | a :: L => by
      have ih := filter_filterMap_bmap hg L
      by_cases ha : a < k'
      · simp only [List.filterMap_cons, bmap, ha, ite_true, List.filter_cons]
        simp [hg a ha, ha]; simpa using ih
      · simp only [List.filterMap_cons, bmap, ha, ite_false, List.filter_cons]
        simp [ha, show ¬ (a - k' + k < k) by omega]; simpa using ih

theorem nfOrder_rename {k k' : Nat} {g : Nat → Nat} (hg : ∀ m < k', g m < k)
    (hinj : ∀ a < k', ∀ b < k', g a = g b → a = b) (L₁ L₂ : List Nat) :
    nfOrder k [] (L₁.filterMap (bmap k' k g)) (L₂.filterMap (bmap k' k g)) =
      (nfOrder k' [] L₁ L₂).map g := by
  unfold nfOrder
  rw [← List.filterMap_append, filter_filterMap_bmap hg, dedupNat_map2]
  intro x hx y hy e
  have hx' := (List.mem_filter.mp hx).2
  have hy' := (List.mem_filter.mp hy).2
  simp at hx' hy'
  exact hinj x hx' y hy' e

/-- `range k = (range k').map g` forces `k = k'` and `g = id` below `k'`. -/
theorem range_eq_map {k k' : Nat} {g : Nat → Nat} (h : List.range k = (List.range k').map g) :
    k = k' ∧ ∀ m < k', g m = m := by
  have hl : k = k' := by simpa using congrArg List.length h
  subst hl
  refine ⟨rfl, fun m hm => ?_⟩
  have := congrArg (fun l => l[m]?) h
  simp [List.getElem?_range hm, hm] at this
  exact this.symm

theorem Subst2.ofWit_id {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hl : ks.length = ks'.length) (hg : ∀ j < ks.length, wmap ks ts rs j = j) :
    (Subst2.ofWit ks ks' ts rs).Eqv Subst2.id := by
  constructor <;> intro i <;> by_cases h : i < ks.length
  · simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_true, hg i h, Subst2.id]
  · simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_false, Subst2.id]
    congr 1; omega
  · simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_true, hg i h, Subst2.id]
  · simp only [Subst2.ofWit, Subst2.simple, bmap, h, ite_false, Subst2.id]
    congr 1; omega

/-- Binder lists that correspond kind by kind, with sorted label sets, are equal. -/
theorem kinds_eq {ks ks' : List Kind2} (hl : ks.length = ks'.length)
    (h₁ : ∀ j (hj : j < ks.length) (hj' : j < ks'.length), (ks[j] = .ty → ks'[j] = .ty) ∧
      (∀ L, ks[j] = .row L → ∃ L', ks'[j] = .row L' ∧ (∀ l ∈ L.lacks, l ∈ L'.lacks) ∧ L'.lv ≤ L.lv))
    (h₂ : ∀ j (hj : j < ks.length) (hj' : j < ks'.length), (ks'[j] = .ty → ks[j] = .ty) ∧
      (∀ L, ks'[j] = .row L → ∃ L', ks[j] = .row L' ∧ (∀ l ∈ L.lacks, l ∈ L'.lacks) ∧ L'.lv ≤ L.lv))
    (hn : ks.map Kind2.norm = ks) (hn' : ks'.map Kind2.norm = ks') : ks = ks' := by
  apply List.ext_getElem hl
  intro j hj hj'
  have sorted : ∀ (l : List Kind2), l.map Kind2.norm = l → ∀ (j : Nat) (hj : j < l.length) L,
      l[j] = .row L → L.lacks.Pairwise (· < ·) := by
    intro l hl' j hj L e
    have := congrArg (fun l => l[j]?) hl'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, e,
      Kind2.norm, Option.some.injEq, Kind2.row.injEq] at this
    rw [← this]; exact sortLabels_sorted L.lacks
  cases e : ks[j] with
  | ty => exact ((h₁ j hj hj').1 e).symm
  | row L =>
      obtain ⟨L', e', s₁⟩ := (h₁ j hj hj').2 L e
      obtain ⟨L'', e'', s₂⟩ := (h₂ j hj hj').2 L' e'
      rw [e, Kind2.row.injEq] at e''
      subst e''
      rw [e']
      have hl := List.eq_of_pairwise_lt id (sorted ks hn j hj _ e) (sorted ks' hn' j hj' _ e')
        fun x => ⟨s₁.1 x, s₂.1 x⟩
      have hv : L.lv = L'.lv := Nat.le_antisymm s₂.2 s₁.2
      congr 1
      cases L; cases L'; simp_all

/-! ## Helpers for the binder cases -/

theorem inst_comp_outer (k k' : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (ts' : Nat → Ty)
    (rs' : Nat → Tail2) {i : Nat} (hi : k ≤ i) :
    ((Subst2.inst k k' ts rs).comp (Subst2.inst k' k ts' rs')).ty i = .var i ∧
      ((Subst2.inst k k' ts rs).comp (Subst2.inst k' k ts' rs')).row i = .var i := by
  simp only [Subst2.comp, Subst2.inst, show ¬ i < k by omega, ite_false, Ty.subst, Tail2.subst,
    show ¬ i - k + k' < k' by omega]
  constructor <;> congr 1 <;> omega

theorem FlatAgree.ofFix {Γ : Ctx2} {ks : List Kind2} {u : Subst2} (hF : Fixes u ks)
    (hout : ∀ i, ks.length ≤ i → u.ty i = .var i ∧ u.row i = .var i) {tys rows : List Nat}
    (htys : ∀ i ∈ tys, (ks ++ Γ)[i]? = some .ty)
    (hrows : ∀ j ∈ rows, ∃ L, (ks ++ Γ)[j]? = some (.row L)) :
    FlatAgree u Subst2.id tys rows := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · by_cases h : i < ks.length
    · have hk := htys i hi
      rw [getElem?_ks h, Option.some.injEq] at hk
      exact (hF i h).1 hk
    · exact (hout i (by omega)).1
  · by_cases h : j < ks.length
    · obtain ⟨L, hk⟩ := hrows j hj
      rw [getElem?_ks h, Option.some.injEq] at hk
      obtain ⟨e₁, e₂⟩ := (hF j h).2 L hk
      simp [Subst2.id, e₁, e₂, Tail2.fields, Tail2.tailVar]
    · rw [(hout j (by omega)).2]; exact ⟨rfl, rfl⟩

theorem used_ty_fct {Γ : Ctx2} {ks : List Kind2} {D : Sig2} {X : ASig2} (hN : NormalFct ks D X)
    (wk : (Sig2.fct ks D X).WK Γ) {j : Nat} (hj : j < ks.length) (hty : ks[j] = .ty) :
    j ∈ D.tyFv ∨ j ∈ X.tyFv := by
  have kD := Sig2.WK_fv D wk.1
  have kX := ASig2.WK_fv X wk.2
  have hk := getElem?_ks (Γ := Γ) hj
  rw [hty] at hk
  have hused := used_of_order hN.order hj
  simp only [List.mem_append] at hused
  rcases hused with ((h | h) | h) | ((h | h) | h) | h
  · exact .inl (Sig2.tyRoots_sub D j h)
  · exact .inl h
  · exact .inr h
  · obtain ⟨L, e⟩ := kD.2 j (Sig2.compRoots_sub D j h); rw [hk] at e; cases e
  · obtain ⟨L, e⟩ := kD.2 j (Sig2.tailRoots_sub D j h); rw [hk] at e; cases e
  · obtain ⟨L, e⟩ := kD.2 j h; rw [hk] at e; cases e
  · obtain ⟨L, e⟩ := kX.2 j h; rw [hk] at e; cases e

theorem used_ty_ex {Γ : Ctx2} {ks : List Kind2} {S : Sig2} (hN : NormalEx ks S)
    (wk : (ASig2.ex ks S).WK Γ) {j : Nat} (hj : j < ks.length) (hty : ks[j] = .ty) :
    j ∈ S.tyFv := by
  have kS := Sig2.WK_fv S wk
  have hk := getElem?_ks (Γ := Γ) hj
  rw [hty] at hk
  have hused := used_of_order hN.order hj
  simp only [List.mem_append] at hused
  rcases hused with (h | h) | (h | h) | h
  · exact Sig2.tyRoots_sub S j h
  · exact h
  · obtain ⟨L, e⟩ := kS.2 j (Sig2.compRoots_sub S j h); rw [hk] at e; cases e
  · obtain ⟨L, e⟩ := kS.2 j (Sig2.tailRoots_sub S j h); rw [hk] at e; cases e
  · obtain ⟨L, e⟩ := kS.2 j h; rw [hk] at e; cases e

theorem Tail2.tyFv_of_fields_nil {t : Tail2} (h : t.fields = []) : t.tyFv = [] := by
  rw [Tail2.tyFv_eq, h]; rfl

/-- A free type variable of `Σ'[w']` that is a binder on the other side comes from a type
binder of Σ' whose witness is that variable. -/
theorem hty_of_mem {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    {ts' : Nat → Ty} {rs' : Nat → Tail2}
    (hF' : Fixes ((Subst2.inst ks'.length ks.length ts' rs').comp
      (Subst2.inst ks.length ks'.length ts rs)) ks')
    {tys rows : List Nat} (htys : ∀ i ∈ tys, (ks' ++ Γ)[i]? = some .ty)
    (hrows : ∀ j ∈ rows, ∃ L, (ks' ++ Γ)[j]? = some (.row L)) {j : Nat} (hj : j < ks.length)
    (h : FromSubst (Subst2.inst ks'.length ks.length ts' rs') tys rows j) :
    ∃ i, ∃ hi : i < ks'.length, ks'[i] = .ty ∧ ts' i = .var j := by
  rcases h with ⟨i, hi, hm⟩ | ⟨i, hi, hm⟩
  · by_cases h : i < ks'.length
    · have hk := htys i hi
      rw [getElem?_ks h, Option.some.injEq] at hk
      obtain ⟨-, fty, -⟩ := wit_fix hF' i h
      obtain ⟨e, -⟩ := fty hk
      simp only [Subst2.inst, h, ite_true, e, Ty.fvs, List.mem_singleton] at hm
      exact ⟨i, h, hk, by rw [e, hm]⟩
    · simp only [Subst2.inst, h, ite_false, Ty.fvs, List.mem_singleton] at hm; omega
  · by_cases h : i < ks'.length
    · obtain ⟨L, hk⟩ := hrows i hi
      rw [getElem?_ks h, Option.some.injEq] at hk
      obtain ⟨-, -, frow⟩ := wit_fix hF' i h
      obtain ⟨e, -⟩ := frow L hk
      simp only [Subst2.inst, h, ite_true, Tail2.tyFv_of_fields_nil e] at hm
      cases hm
    · simp [Subst2.inst, h, Tail2.tyFv] at hm

/-! ## The functor case -/

theorem Sub2.of_flatten_eq {Γ : Ctx2} {a b : Sig2} (h : a.flatten = b) : Sub2 Γ a b :=
  h ▸ (Sig2.flatten_eqv a Γ).1

theorem Sub2.of_flatten_eq' {Γ : Ctx2} {a b : Sig2} (h : a.flatten = b) : Sub2 Γ b a :=
  h ▸ (Sig2.flatten_eqv a Γ).2

theorem ASub2.of_flatten_eq {Γ : Ctx2} {a b : ASig2} (h : a.flatten = b) : ASub2 Γ a b :=
  h ▸ (ASig2.flatten_eqv a Γ).1

theorem ASub2.of_flatten_eq' {Γ : Ctx2} {a b : ASig2} (h : a.flatten = b) : ASub2 Γ b a :=
  h ▸ (ASig2.flatten_eqv a Γ).2

theorem Sig2.normal_eq_fct {Γ : Ctx2} {ks ks' : List Kind2} {D E : Sig2} {X Y : ASig2}
    (hn : (Sig2.fct ks D X).nf = .fct ks D X) (hn' : (Sig2.fct ks' E Y).nf = .fct ks' E Y)
    (wk : (Sig2.fct ks D X).WK Γ) (wf : (Sig2.fct ks D X).WF Γ)
    (wk' : (Sig2.fct ks' E Y).WK Γ) (wf' : (Sig2.fct ks' E Y).WF Γ)
    (h₁ : Sub2 Γ (.fct ks D X) (.fct ks' E Y)) (h₂ : Sub2 Γ (.fct ks' E Y) (.fct ks D X))
    (ihD : ∀ t : Sig2, t.nf = t → t.WK (ks ++ Γ) → t.WF (ks ++ Γ) → Sub2 (ks ++ Γ) D t →
      Sub2 (ks ++ Γ) t D → D = t)
    (ihX : ∀ y : ASig2, y.nf = y → y.WK (ks ++ Γ) → y.WF (ks ++ Γ) → ASub2 (ks ++ Γ) X y →
      ASub2 (ks ++ Γ) y X → X = y) :
    Sig2.fct ks D X = .fct ks' E Y := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  rcases SubH.inv_src_fct h₁ with e | ⟨_, _, _, m₁, ts, rs, e, -, hw, hd, hc⟩
  · exact e.symm
  simp only [Sig2.fct.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
  rcases SubH.inv_src_fct h₂ with e | ⟨_, _, _, m₂, ts', rs', e, -, hw', hd', hc'⟩
  · exact e
  simp only [Sig2.fct.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
  have hl := Subst2.inst_lok (ts := ts) hw
  have hl' := Subst2.inst_lok (ts := ts') hw'
  have hN := Sig2.normalFct hn
  have hN' := Sig2.normalFct hn'
  have kD := Sig2.WK_fv D wk.1
  have kX := ASig2.WK_fv X wk.2
  have kE := Sig2.WK_fv E wk'.1
  have kY := ASig2.WK_fv Y wk'.2
  -- round trips
  have hDu : Sub2 (ks ++ Γ) D (D.subst ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs'))) := by
    have := Sub2.subst hl' ⟨_, hd⟩; rw [Sig2.subst_comp] at this; exact Sub2.trans ⟨_, hd'⟩ this
  have hXu : ASub2 (ks ++ Γ) (X.subst ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs'))) X := by
    have := ASub2.subst hl' ⟨_, hc⟩; rw [ASig2.subst_comp] at this; exact ASub2.trans this ⟨_, hc'⟩
  have hEu : Sub2 (ks' ++ Γ) E (E.subst ((Subst2.inst ks'.length ks.length ts' rs').comp
      (Subst2.inst ks.length ks'.length ts rs))) := by
    have := Sub2.subst hl ⟨_, hd'⟩; rw [Sig2.subst_comp] at this; exact Sub2.trans ⟨_, hd⟩ this
  have hYu : ASub2 (ks' ++ Γ) (Y.subst ((Subst2.inst ks'.length ks.length ts' rs').comp
      (Subst2.inst ks.length ks'.length ts rs))) Y := by
    have := ASub2.subst hl ⟨_, hc'⟩; rw [ASig2.subst_comp] at this; exact ASub2.trans this ⟨_, hc⟩
  have hF := Fixes.of_fct hN wk wf (hl.comp hl') hDu hXu
  have hF' := Fixes.of_fct hN' wk' wf' (hl'.comp hl) hEu hYu
  -- each side is equivalent to the other after its witnesses
  have flD : D.flatten = D := by rw [← hN.dom, Sig2.flatten_nf]
  have flX : X.flatten = X := by rw [← hN.cod, ASig2.flatten_nf]
  have flE : E.flatten = E := by rw [← hN'.dom, Sig2.flatten_nf]
  have flY : Y.flatten = Y := by rw [← hN'.cod, ASig2.flatten_nf]
  have fD : (D.subst ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs'))).flatten = D := by
    rw [Sig2.flatten_subst_congr (τ := Subst2.id) D (FlatAgree.ofFix hF
      (fun i hi => inst_comp_outer _ _ _ _ _ _ hi) kD.1 kD.2), Sig2.subst_id, flD]
  have fX : (X.subst ((Subst2.inst ks.length ks'.length ts rs).comp
      (Subst2.inst ks'.length ks.length ts' rs'))).flatten = X := by
    rw [ASig2.flatten_subst_congr (τ := Subst2.id) X (FlatAgree.ofFix hF
      (fun i hi => inst_comp_outer _ _ _ _ _ _ hi) kX.1 kX.2), ASig2.subst_id, flX]
  have fE : (E.subst ((Subst2.inst ks'.length ks.length ts' rs').comp
      (Subst2.inst ks.length ks'.length ts rs))).flatten = E := by
    rw [Sig2.flatten_subst_congr (τ := Subst2.id) E (FlatAgree.ofFix hF'
      (fun i hi => inst_comp_outer _ _ _ _ _ _ hi) kE.1 kE.2), Sig2.subst_id, flE]
  have fY : (Y.subst ((Subst2.inst ks'.length ks.length ts' rs').comp
      (Subst2.inst ks.length ks'.length ts rs))).flatten = Y := by
    rw [ASig2.flatten_subst_congr (τ := Subst2.id) Y (FlatAgree.ofFix hF'
      (fun i hi => inst_comp_outer _ _ _ _ _ _ hi) kY.1 kY.2), ASig2.subst_id, flY]
  -- E[w'] ≤ D, X ≤ Y[w'], and symmetrically
  have eD : Sub2 (ks ++ Γ) (E.subst (Subst2.inst ks'.length ks.length ts' rs')) D := by
    have := Sub2.subst hl' ⟨_, hd⟩; rw [Sig2.subst_comp] at this
    exact Sub2.trans this (Sub2.of_flatten_eq fD)
  have eX : ASub2 (ks ++ Γ) X (Y.subst (Subst2.inst ks'.length ks.length ts' rs')) := by
    have := ASub2.subst hl' ⟨_, hc⟩; rw [ASig2.subst_comp] at this
    exact ASub2.trans (ASub2.of_flatten_eq' fX) this
  have eE : Sub2 (ks' ++ Γ) (D.subst (Subst2.inst ks.length ks'.length ts rs)) E := by
    have := Sub2.subst hl ⟨_, hd'⟩; rw [Sig2.subst_comp] at this
    exact Sub2.trans this (Sub2.of_flatten_eq fE)
  have eY : ASub2 (ks' ++ Γ) Y (X.subst (Subst2.inst ks.length ks'.length ts rs)) := by
    have := ASub2.subst hl ⟨_, hc'⟩; rw [ASig2.subst_comp] at this
    exact ASub2.trans (ASub2.of_flatten_eq' fY) this
  -- type binders go to type binders
  have hty : ∀ j (hj : j < ks.length), ks[j] = .ty →
      ∃ i, ∃ hi : i < ks'.length, ks'[i] = .ty ∧ ts' i = .var j := by
    intro j hj hk
    rcases used_ty_fct hN wk hj hk with h | h
    · have := Sig2.tyFv_sub_of_eqv wf.2.1 ⟨_, hd'⟩ eD j h
      exact hty_of_mem hF' kE.1 kE.2 hj (Sig2.mem_tyFv_subst E _ j this)
    · have := ASig2.tyFv_sub_of_eqv wf.2.2 eX ⟨_, hc'⟩ j h
      exact hty_of_mem hF' kY.1 kY.2 hj (ASig2.mem_tyFv_subst Y _ j this)
  have hty' : ∀ j (hj : j < ks'.length), ks'[j] = .ty →
      ∃ i, ∃ hi : i < ks.length, ks[i] = .ty ∧ ts i = .var j := by
    intro j hj hk
    rcases used_ty_fct hN' wk' hj hk with h | h
    · have := Sig2.tyFv_sub_of_eqv wf'.2.1 ⟨_, hd⟩ eE j h
      exact hty_of_mem hF kD.1 kD.2 hj (Sig2.mem_tyFv_subst D _ j this)
    · have := ASig2.tyFv_sub_of_eqv wf'.2.2 eY ⟨_, hc⟩ j h
      exact hty_of_mem hF kX.1 kX.2 hj (ASig2.mem_tyFv_subst X _ j this)
  have K := wit_kinds hF hF' hw hty
  have K' := wit_kinds hF' hF hw' hty'
  -- rename the other side into this one
  have hρ : (Subst2.ofWit ks' ks ts' rs').Ok (ks' ++ Γ) (ks ++ Γ) :=
    Subst2.ofWit_ok fun j hj => let ⟨hm, _, h₁, h₂⟩ := K' j hj; ⟨hm, h₁, h₂⟩
  have tE : (E.subst (Subst2.inst ks'.length ks.length ts' rs')).flatten =
      (E.subst (Subst2.ofWit ks' ks ts' rs')).flatten :=
    Sig2.flatten_subst_congr E (FlatAgree.ofWit hF' kE.1 kE.2)
  have tY : (Y.subst (Subst2.inst ks'.length ks.length ts' rs')).flatten =
      (Y.subst (Subst2.ofWit ks' ks ts' rs')).flatten :=
    ASig2.flatten_subst_congr Y (FlatAgree.ofWit hF' kY.1 kY.2)
  have hDt : D = (E.subst (Subst2.ofWit ks' ks ts' rs')).flatten := by
    refine ihD _ ?_ (Sig2.flatten_wk _ _ (Sig2.WK_subst hρ E wk'.1))
      (Sig2.flatten_wf _ _ (Sig2.WF_subst hρ E wk'.1 wf'.2.1)) ?_ ?_
    · rw [Sig2.nf_flatten, Subst2.ofWit, Sig2.nf_simple, hN'.dom]
    · rw [← tE]; exact Sub2.trans ⟨_, hd'⟩ (Sig2.flatten_eqv _ _).1
    · rw [← tE]; exact Sub2.trans (Sig2.flatten_eqv _ _).2 eD
  have hXt : X = (Y.subst (Subst2.ofWit ks' ks ts' rs')).flatten := by
    refine ihX _ ?_ (ASig2.flatten_wk _ _ (ASig2.WK_subst hρ Y wk'.2))
      (ASig2.flatten_wf _ _ (ASig2.WF_subst hρ Y wk'.2 wf'.2.2)) ?_ ?_
    · rw [ASig2.nf_flatten, Subst2.ofWit, ASig2.nf_simple, hN'.cod]
    · rw [← tY]; exact ASub2.trans eX (ASig2.flatten_eqv _ _).1
    · rw [← tY]; exact ASub2.trans (ASig2.flatten_eqv _ _).2 ⟨_, hc'⟩
  -- the binder orders force the renaming to be the identity
  have ho := hN.order
  rw [hDt, hXt] at ho
  obtain ⟨e₁, e₂, e₃, e₄, e₅, -⟩ := lists_simple' (bmap ks'.length ks.length (wmap ks' ts' rs'))
    (bmap ks'.length ks.length (wmap ks' ts' rs')) E
  obtain ⟨y₁, y₂, -⟩ := alists_simple' (bmap ks'.length ks.length (wmap ks' ts' rs'))
    (bmap ks'.length ks.length (wmap ks' ts' rs')) Y
  simp only [Subst2.ofWit] at ho
  rw [e₁, e₂, e₃, e₄, e₅, y₁, y₂, ← List.filterMap_append, ← List.filterMap_append,
    ← List.filterMap_append, ← List.filterMap_append, ← List.filterMap_append,
    nfOrder_rename (fun m hm => (K' m hm).1)
      (fun a ha b hb e => by rw [← (K' a ha).2.1, ← (K' b hb).2.1, e]), hN'.order] at ho
  obtain ⟨hkk, hid⟩ := range_eq_map ho.symm
  have hid' : ∀ j (hj : j < ks.length), wmap ks ts rs j = j := by
    intro j hj
    obtain ⟨hm, hback, -⟩ := K j hj
    exact (hid _ hm).symm.trans hback
  have hρid := Subst2.ofWit_id (ks := ks') (ks' := ks) (ts := ts') (rs := rs') hkk.symm hid
  rw [Sig2.subst_ext hρid, Sig2.subst_id, flE] at hDt
  rw [ASig2.subst_ext hρid, ASig2.subst_id, flY] at hXt
  have hks : ks = ks' := by
    refine kinds_eq hkk (fun j hj hj' => ?_) (fun j hj hj' => ?_) hN.kinds hN'.kinds
    · obtain ⟨hm, -, k₁, k₂⟩ := K j hj
      have e := hid' j hj
      refine ⟨fun h => ?_, fun L h => ?_⟩
      · have := k₁ h; simp only [e] at this; exact this
      · obtain ⟨L', h', hs⟩ := k₂ L h; simp only [e] at h'; exact ⟨L', h', hs⟩
    · obtain ⟨hm, -, k₁, k₂⟩ := K' j hj'
      have e := hid j hj'
      refine ⟨fun h => ?_, fun L h => ?_⟩
      · have := k₁ h; simp only [e] at this; exact this
      · obtain ⟨L', h', hs⟩ := k₂ L h; simp only [e] at h'; exact ⟨L', h', hs⟩
  rw [hks, hDt, hXt]

/-! ## The `∃` case -/

theorem ASig2.normal_eq_ex {Γ : Ctx2} {ks ks' : List Kind2} {S S' : Sig2}
    (hn : (ASig2.ex ks S).nf = .ex ks S) (hn' : (ASig2.ex ks' S').nf = .ex ks' S')
    (wk : (ASig2.ex ks S).WK Γ) (wf : (ASig2.ex ks S).WF Γ)
    (wk' : (ASig2.ex ks' S').WK Γ) (wf' : (ASig2.ex ks' S').WF Γ)
    (h₁ : ASub2 Γ (.ex ks S) (.ex ks' S')) (h₂ : ASub2 Γ (.ex ks' S') (.ex ks S))
    (ihS : ∀ t : Sig2, t.nf = t → t.WK (ks ++ Γ) → t.WF (ks ++ Γ) → Sub2 (ks ++ Γ) S t →
      Sub2 (ks ++ Γ) t S → S = t) :
    ASig2.ex ks S = .ex ks' S' := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  obtain ⟨m₁, ts, rs, -, hw, hs⟩ := ASubH.inv_ex' h₁
  obtain ⟨m₂, ts', rs', -, hw', hs'⟩ := ASubH.inv_ex' h₂
  have hl := Subst2.inst_lok (ts := ts') hw'
  have hl' := Subst2.inst_lok (ts := ts) hw
  have hN := ASig2.normalEx hn
  have hN' := ASig2.normalEx hn'
  have kS := Sig2.WK_fv S wk
  have kS' := Sig2.WK_fv S' wk'
  have hSu : Sub2 (ks ++ Γ) S (S.subst ((Subst2.inst ks.length ks'.length ts' rs').comp
      (Subst2.inst ks'.length ks.length ts rs))) := by
    have := Sub2.subst hl' ⟨_, hs'⟩; rw [Sig2.subst_comp] at this; exact Sub2.trans ⟨_, hs⟩ this
  have hSu' : Sub2 (ks' ++ Γ) S' (S'.subst ((Subst2.inst ks'.length ks.length ts rs).comp
      (Subst2.inst ks.length ks'.length ts' rs'))) := by
    have := Sub2.subst hl ⟨_, hs⟩; rw [Sig2.subst_comp] at this; exact Sub2.trans ⟨_, hs'⟩ this
  have hF := Fixes.of_ex hN wk wf (hl.comp hl') hSu
  have hF' := Fixes.of_ex hN' wk' wf' (hl'.comp hl) hSu'
  have flS : S.flatten = S := by rw [← hN.body, Sig2.flatten_nf]
  have flS' : S'.flatten = S' := by rw [← hN'.body, Sig2.flatten_nf]
  have fS : (S.subst ((Subst2.inst ks.length ks'.length ts' rs').comp
      (Subst2.inst ks'.length ks.length ts rs))).flatten = S := by
    rw [Sig2.flatten_subst_congr (τ := Subst2.id) S (FlatAgree.ofFix hF
      (fun i hi => inst_comp_outer _ _ _ _ _ _ hi) kS.1 kS.2), Sig2.subst_id, flS]
  have fS' : (S'.subst ((Subst2.inst ks'.length ks.length ts rs).comp
      (Subst2.inst ks.length ks'.length ts' rs'))).flatten = S' := by
    rw [Sig2.flatten_subst_congr (τ := Subst2.id) S' (FlatAgree.ofFix hF'
      (fun i hi => inst_comp_outer _ _ _ _ _ _ hi) kS'.1 kS'.2), Sig2.subst_id, flS']
  have eS : Sub2 (ks ++ Γ) (S'.subst (Subst2.inst ks'.length ks.length ts rs)) S := by
    have := Sub2.subst hl' ⟨_, hs'⟩; rw [Sig2.subst_comp] at this
    exact Sub2.trans this (Sub2.of_flatten_eq fS)
  have eS' : Sub2 (ks' ++ Γ) (S.subst (Subst2.inst ks.length ks'.length ts' rs')) S' := by
    have := Sub2.subst hl ⟨_, hs⟩; rw [Sig2.subst_comp] at this
    exact Sub2.trans this (Sub2.of_flatten_eq fS')
  have hty : ∀ j (hj : j < ks.length), ks[j] = .ty →
      ∃ i, ∃ hi : i < ks'.length, ks'[i] = .ty ∧ ts i = .var j := by
    intro j hj hk
    have := Sig2.tyFv_sub_of_eqv wf.2 ⟨_, hs⟩ eS j (used_ty_ex hN wk hj hk)
    exact hty_of_mem hF' kS'.1 kS'.2 hj (Sig2.mem_tyFv_subst S' _ j this)
  have hty' : ∀ j (hj : j < ks'.length), ks'[j] = .ty →
      ∃ i, ∃ hi : i < ks.length, ks[i] = .ty ∧ ts' i = .var j := by
    intro j hj hk
    have := Sig2.tyFv_sub_of_eqv wf'.2 ⟨_, hs'⟩ eS' j (used_ty_ex hN' wk' hj hk)
    exact hty_of_mem hF kS.1 kS.2 hj (Sig2.mem_tyFv_subst S _ j this)
  have K := wit_kinds hF hF' hw' hty
  have K' := wit_kinds hF' hF hw hty'
  have hρ : (Subst2.ofWit ks' ks ts rs).Ok (ks' ++ Γ) (ks ++ Γ) :=
    Subst2.ofWit_ok fun j hj => let ⟨hm, _, h₁, h₂⟩ := K' j hj; ⟨hm, h₁, h₂⟩
  have tS : (S'.subst (Subst2.inst ks'.length ks.length ts rs)).flatten =
      (S'.subst (Subst2.ofWit ks' ks ts rs)).flatten :=
    Sig2.flatten_subst_congr S' (FlatAgree.ofWit hF' kS'.1 kS'.2)
  have hSt : S = (S'.subst (Subst2.ofWit ks' ks ts rs)).flatten := by
    refine ihS _ ?_ (Sig2.flatten_wk _ _ (Sig2.WK_subst hρ S' wk'))
      (Sig2.flatten_wf _ _ (Sig2.WF_subst hρ S' wk' wf'.2)) ?_ ?_
    · rw [Sig2.nf_flatten, Subst2.ofWit, Sig2.nf_simple, hN'.body]
    · rw [← tS]; exact Sub2.trans ⟨_, hs⟩ (Sig2.flatten_eqv _ _).1
    · rw [← tS]; exact Sub2.trans (Sig2.flatten_eqv _ _).2 eS
  have ho := hN.order
  rw [hSt] at ho
  obtain ⟨e₁, e₂, e₃, e₄, e₅, -⟩ := lists_simple' (bmap ks'.length ks.length (wmap ks' ts rs))
    (bmap ks'.length ks.length (wmap ks' ts rs)) S'
  simp only [Subst2.ofWit] at ho
  rw [e₁, e₂, e₃, e₄, e₅, ← List.filterMap_append, ← List.filterMap_append,
    ← List.filterMap_append,
    nfOrder_rename (fun m hm => (K' m hm).1)
      (fun a ha b hb e => by rw [← (K' a ha).2.1, ← (K' b hb).2.1, e]), hN'.order] at ho
  obtain ⟨hkk, hid⟩ := range_eq_map ho.symm
  have hid' : ∀ j (hj : j < ks.length), wmap ks ts' rs' j = j := by
    intro j hj
    obtain ⟨hm, hback, -⟩ := K j hj
    exact (hid _ hm).symm.trans hback
  have hρid := Subst2.ofWit_id (ks := ks') (ks' := ks) (ts := ts) (rs := rs) hkk.symm hid
  rw [Sig2.subst_ext hρid, Sig2.subst_id, flS'] at hSt
  have hks : ks = ks' := by
    refine kinds_eq hkk (fun j hj hj' => ?_) (fun j hj hj' => ?_) hN.kinds hN'.kinds
    · obtain ⟨hm, -, k₁, k₂⟩ := K j hj
      have e := hid' j hj
      refine ⟨fun h => ?_, fun L h => ?_⟩
      · have := k₁ h; simp only [e] at this; exact this
      · obtain ⟨L', h', hs⟩ := k₂ L h; simp only [e] at h'; exact ⟨L', h', hs⟩
    · obtain ⟨hm, -, k₁, k₂⟩ := K' j hj'
      have e := hid j hj'
      refine ⟨fun h => ?_, fun L h => ?_⟩
      · have := k₁ h; simp only [e] at this; exact this
      · obtain ⟨L', h', hs⟩ := k₂ L h; simp only [e] at h'; exact ⟨L', h', hs⟩
  rw [hks, hSt]

/-! ## Normal forms are canonical -/

theorem Row2.normal_of_rcomp {r : Row2} (h : (Sig2.rcomp r).nf = .rcomp r) :
    (Sig2.str r).nf = .str r := by
  simp only [Sig2.nf, Sig2.rcomp.injEq] at h
  simp only [Sig2.nf, h]

theorem Row2.mem_WK {Γ : Ctx2} {r : Row2} (h : r.WK Γ) {p : Label × Sig2} (hp : p ∈ r.fields) :
    p.2.WK Γ := ((Row2.WK_iff r Γ).mp h).1 p hp

mutual
  /-- Two normal, well-formed signatures that are subtypes of each other are equal. -/
  theorem Sig2.normal_eq : ∀ (a b : Sig2) (Γ : Ctx2), a.nf = a → b.nf = b → a.WK Γ → a.WF Γ →
      b.WK Γ → b.WF Γ → Sub2 Γ a b → Sub2 Γ b a → a = b
    | .val _, _, _, _, _, _, _, _, _, ⟨_, h⟩, _ => (SubH.inv_src_val h).symm
    | .typ _, _, _, _, _, _, _, _, _, ⟨_, h⟩, _ => (SubH.inv_src_typ h).symm
    | .sig x, b, Γ, hn, hn', wk, wf, wk', wf', ⟨_, h⟩, _ => by
        rcases SubH.inv_src_sig h with e | ⟨y, m, rfl, -, g₁, g₂⟩
        · exact e.symm
        simp only [Sig2.nf, Sig2.sig.injEq] at hn hn'
        rw [ASig2.normal_eq x y Γ hn hn' wk wf wk' wf' ⟨_, g₁⟩ ⟨_, g₂⟩]
    | .str r, b, Γ, hn, hn', wk, wf, wk', wf', ⟨n₁, h⟩, ⟨n₂, h'⟩ => by
        rcases SubH.inv_src_str h with e | ⟨r', m, rfl, -, -, -⟩
        · exact e.symm
        congr 1
        exact Row2.normal_eq_core n₁ n₂ (Row2.normal hn) (Row2.normal hn') wf.1.1 wf'.1.1 h h'
          fun p hp c' hc' hm s₁ s₂ => Row2.normal_eq r Γ p hp c' (Row2.normal_field
            (Row2.normal hn).2 p hp) hc' (Row2.mem_WK wk hp) ((Row2.WF_iff r Γ).mp wf.2.2 p hp)
            (Row2.mem_WK wk' hm) ((Row2.WF_iff r' Γ).mp wf'.2.2 _ hm) s₁ s₂
    | .rcomp r, b, Γ, hn, hn', wk, wf, wk', wf', ⟨_, h⟩, _ => by
        rcases SubH.inv_src_rcomp h with e | ⟨r', m, rfl, -, g₁, g₂⟩
        · exact e.symm
        have hs := Row2.normal_of_rcomp hn
        have hs' := Row2.normal_of_rcomp hn'
        congr 1
        exact Row2.normal_eq_core _ _ (Row2.normal hs) (Row2.normal hs') wf.1.1 wf'.1.1 g₁ g₂
          fun p hp c' hc' hm s₁ s₂ => Row2.normal_eq r Γ p hp c' (Row2.normal_field
            (Row2.normal hs).2 p hp) hc' (Row2.mem_WK wk hp) ((Row2.WF_iff r Γ).mp wf.2.2 p hp)
            (Row2.mem_WK wk' hm) ((Row2.WF_iff r' Γ).mp wf'.2.2 _ hm) s₁ s₂
    | .fct ks D X, b, Γ, hn, hn', wk, wf, wk', wf', ⟨n, h⟩, h₂ => by
        rcases SubH.inv_src_fct h with e | ⟨ks', E, Y, m, ts, rs, rfl, -, -, -, -⟩
        · exact e.symm
        have hN := Sig2.normalFct hn
        exact Sig2.normal_eq_fct hn hn' wk wf wk' wf' ⟨n, h⟩ h₂
          (fun t ht wkt wft s₁ s₂ => Sig2.normal_eq D t (ks ++ Γ) hN.dom ht wk.1 wf.2.1 wkt wft s₁ s₂)
          (fun y hy wky wfy s₁ s₂ => ASig2.normal_eq X y (ks ++ Γ) hN.cod hy wk.2 wf.2.2 wky wfy s₁ s₂)
  theorem ASig2.normal_eq : ∀ (x y : ASig2) (Γ : Ctx2), x.nf = x → y.nf = y → x.WK Γ →
      x.WF Γ → y.WK Γ → y.WF Γ → ASub2 Γ x y → ASub2 Γ y x → x = y
    | .ex ks S, .ex ks' S', Γ, hn, hn', wk, wf, wk', wf', h₁, h₂ => by
        have hN := ASig2.normalEx hn
        exact ASig2.normal_eq_ex hn hn' wk wf wk' wf' h₁ h₂
          (fun t ht wkt wft s₁ s₂ => Sig2.normal_eq S t (ks ++ Γ) hN.body ht wk wf.2 wkt wft s₁ s₂)
  theorem Row2.normal_eq : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, ∀ c' : Sig2,
      p.2.nf = p.2 → c'.nf = c' → p.2.WK Γ → p.2.WF Γ → c'.WK Γ → c'.WF Γ →
      Sub2 Γ p.2 c' → Sub2 Γ c' p.2 → p.2 = c'
    | .nil, _, _, hp, _, _, _, _, _, _, _, _, _ => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp, c', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈ => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.normal_eq s c' Γ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
        · exact Row2.normal_eq r Γ p hp c' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    | .tail t, Γ, p, hp, c', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈ =>
        Tail2.normal_eq t Γ p hp c' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  theorem Tail2.normal_eq : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, ∀ c' : Sig2,
      p.2.nf = p.2 → c'.nf = c' → p.2.WK Γ → p.2.WF Γ → c'.WK Γ → c'.WF Γ →
      Sub2 Γ p.2 c' → Sub2 Γ c' p.2 → p.2 = c'
    | .var _, _, _, hp, _, _, _, _, _, _, _, _, _ => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp, c', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈ =>
        Row2.normal_eq r Γ p hp c' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
end

/-- **N1 extended.** Equivalent well-kinded, well-formed signatures have equal normal forms. -/
theorem Sig2.nf_canonical {Γ : Ctx2} {s t : Sig2} (wks : s.WK Γ) (wfs : s.WF Γ) (wkt : t.WK Γ)
    (wft : t.WF Γ) (h₁ : Sub2 Γ s t) (h₂ : Sub2 Γ t s) : s.nf = t.nf :=
  Sig2.normal_eq s.nf t.nf Γ (Sig2.nf_nf s) (Sig2.nf_nf t) (Sig2.nf_wk s Γ wks)
    (Sig2.nf_wf s Γ wks wfs) (Sig2.nf_wk t Γ wkt) (Sig2.nf_wf t Γ wkt wft)
    (Sub2.trans (Sig2.nf_eqv s Γ).2 (Sub2.trans h₁ (Sig2.nf_eqv t Γ).1))
    (Sub2.trans (Sig2.nf_eqv t Γ).2 (Sub2.trans h₂ (Sig2.nf_eqv s Γ).1))

/-- **N1 extended**, abstract signatures. -/
theorem ASig2.nf_canonical {Γ : Ctx2} {x y : ASig2} (wkx : x.WK Γ) (wfx : x.WF Γ) (wky : y.WK Γ)
    (wfy : y.WF Γ) (h₁ : ASub2 Γ x y) (h₂ : ASub2 Γ y x) : x.nf = y.nf :=
  ASig2.normal_eq x.nf y.nf Γ (ASig2.nf_nf x) (ASig2.nf_nf y) (ASig2.nf_wk x Γ wkx)
    (ASig2.nf_wf x Γ wkx wfx) (ASig2.nf_wk y Γ wky) (ASig2.nf_wf y Γ wky wfy)
    (ASub2.trans (ASig2.nf_eqv x Γ).2 (ASub2.trans h₁ (ASig2.nf_eqv y Γ).1))
    (ASub2.trans (ASig2.nf_eqv y Γ).2 (ASub2.trans h₂ (ASig2.nf_eqv x Γ).1))

/-- The converse: equal normal forms mean equivalence (from N2's equivalence). -/
theorem ASig2.equiv_of_nf {Γ : Ctx2} {x y : ASig2} (e : x.nf = y.nf) :
    ASub2 Γ x y ∧ ASub2 Γ y x :=
  ⟨ASub2.trans (ASig2.nf_eqv x Γ).1 (e ▸ (ASig2.nf_eqv y Γ).2),
    ASub2.trans (ASig2.nf_eqv y Γ).1 (e ▸ (ASig2.nf_eqv x Γ).2)⟩

end RowModules
