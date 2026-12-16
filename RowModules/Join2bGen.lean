import RowModules.Join2bTypes
import RowModules.ElabSound2

/-!
# Generality of the solver's solution (J4 2b, step b2)

Any σ that respects the solver's bindings factors through the solution: substituting the
solution first and σ afterwards gives σ's flat-sorted forms (`RBind.rows_agree`,
`Sig2.flatSort_rowsSubst`). No acyclicity is needed: resolving a tail (`resolve_agree`) and each
round of `RBind.rows` keep "the row, instantiated by σ, has σ's flat view" whether or not a
fixpoint is reached. Acyclicity matters only for the solution itself to unify (definedness).

The tool is a congruence (`Sig2.flatSort_congr`): substitutions that agree on the flat-sorted
form of every row give every signature the same flat-sorted form.
-/

namespace RowModules

/-! ## Flat-sorted tails -/

/-- The flat-sorted form of a tail, as a row. -/
def Tail2.fs (X : Tail2) : Row2 := Row2.ofFlat (sortF X.fsFields) X.tailVar

theorem Sig2.flatSort_tail (X : Tail2) : (Sig2.str (.tail X)).flatSort = .str X.fs := rfl

theorem Sig2.flatSort_str (r : Row2) :
    (Sig2.str r).flatSort = .str (Row2.ofFlat (sortF r.fsFields) r.tailVar) := rfl

/-- Two substitutions agree up to flat-sorting. -/
def SortAgree (τ₁ τ₂ : Subst2) : Prop := (∀ i, τ₁.ty i = τ₂.ty i) ∧ ∀ j, (τ₁.row j).fs = (τ₂.row j).fs

/-! ## Flat-sorting commutes with renaming -/

theorem Row2.flatSort_rename_row (f : Nat → Nat) (r : Row2)
    (ih : ∀ p ∈ r.fields, (p.2.rename f).flatSort = p.2.flatSort.rename f) :
    Row2.ofFlat (sortF (r.rename f).fsFields) (r.rename f).tailVar =
      (Row2.ofFlat (sortF r.fsFields) r.tailVar).rename f := by
  rw [Row2.ofFlat_rename, Row2.rename_tailVar, Row2.fsFields_eq, Row2.fsFields_eq,
    Row2.rename_fields]
  congr 1
  have : viewL (r.fields.map fun p => (p.1, p.2.rename f)) =
      (viewL r.fields).map fun p => (p.1, p.2.rename f) := by
    simp only [viewL, List.map_map]
    exact List.map_congr_left fun p hp => by simp [ih p hp]
  rw [this, sortF_map]

mutual
  theorem Sig2.flatSort_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).flatSort = s.flatSort.rename f
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by
        simp only [Sig2.rename, Sig2.flatSort, ASig2.flatSort_rename f x]
    | .str r => by
        simp only [Sig2.rename, Sig2.flatSort]
        rw [Row2.flatSort_rename_row f r (Row2.fields_flatSort_rename f r)]
    | .rcomp r => by
        simp only [Sig2.rename, Sig2.flatSort]
        rw [Row2.flatSort_rename_row f r (Row2.fields_flatSort_rename f r)]
    | .fct ks s x => by
        simp only [Sig2.rename, Sig2.flatSort, Sig2.flatSort_rename _ s, ASig2.flatSort_rename _ x]
  theorem ASig2.flatSort_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).flatSort = x.flatSort.rename f
    | .ex ks s => by simp only [ASig2.rename, ASig2.flatSort, Sig2.flatSort_rename _ s]
  theorem Row2.fields_flatSort_rename (f : Nat → Nat) : ∀ r : Row2,
      ∀ p ∈ r.fields, (p.2.rename f).flatSort = p.2.flatSort.rename f
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatSort_rename f s
        · exact Row2.fields_flatSort_rename f r p hp
    | .tail (.var _), _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_flatSort_rename f r p hp
end

theorem Tail2.fs_rename (f : Nat → Nat) (X : Tail2) : (X.rename f).fs = X.fs.rename f :=
  Row2.flatSort_rename_row f (.tail X) (Row2.fields_flatSort_rename f (.tail X))

theorem SortAgree.lift {τ₁ τ₂ : Subst2} (h : SortAgree τ₁ τ₂) (n : Nat) :
    SortAgree (τ₁.lift n) (τ₂.lift n) :=
  ⟨fun i => Subst.lift_ext h.1 n i, fun j => by
    simp only [Subst2.lift]
    split
    · rfl
    · simp only [Tail2.shift, Tail2.fs_rename, h.2]⟩

/-! ## The congruence -/

theorem sortF_append_congr {A B₁ B₂ : List (Label × Sig2)} (h : sortF B₁ = sortF B₂)
    (hn : ((A ++ B₁).map Prod.fst).Nodup) : sortF (A ++ B₁) = sortF (A ++ B₂) := by
  have hb : B₁.Perm B₂ := (sortF_perm B₁).symm.trans (by rw [h]; exact sortF_perm B₂)
  exact sortF_eq_of_perm (hb.append_left A) hn

/-- The record case of the congruence. -/
theorem Row2.flatSort_congr_row {τ₁ τ₂ : Subst2} (h : SortAgree τ₁ τ₂) (r : Row2)
    (hn : LNd (Sig2.str (r.subst τ₁)))
    (ih : ∀ p ∈ r.fields, (p.2.subst τ₁).flatSort = (p.2.subst τ₂).flatSort) :
    Row2.ofFlat (sortF (r.subst τ₁).fsFields) (r.subst τ₁).tailVar =
      Row2.ofFlat (sortF (r.subst τ₂).fsFields) (r.subst τ₂).tailVar := by
  have hn0 := hn.str_row
  have eA : viewL (r.fields.map fun p => (p.1, p.2.subst τ₁)) =
      viewL (r.fields.map fun p => (p.1, p.2.subst τ₂)) := by
    simp only [viewL, List.map_map]
    exact List.map_congr_left fun p hp => by simp [ih p hp]
  rw [Row2.fsFields_eq, Row2.fsFields_eq, Row2.subst_tailVar, Row2.subst_tailVar]
  rw [Row2.subst_fields] at hn0 ⊢
  rw [Row2.subst_fields]
  cases ht : r.tailVar with
  | none =>
    simp only [List.append_nil, Option.bind_none]
    simp only [viewL] at eA ⊢
    rw [eA]
  | some j =>
    obtain ⟨a, b⟩ := Row2.ofFlat_inj (h.2 j)
    simp only [Option.bind_some, ht] at hn0 ⊢
    rw [b]
    congr 1
    simp only [viewL, List.map_append] at eA ⊢
    rw [eA]
    rw [Tail2.fsFields_eq, Tail2.fsFields_eq] at a
    refine sortF_append_congr (by simpa [viewL] using a) ?_
    rw [← eA]
    simpa [List.map_append, List.map_map, Function.comp_def] using hn0

mutual
  theorem Sig2.flatSort_congr {τ₁ τ₂ : Subst2} (h : SortAgree τ₁ τ₂) : ∀ s : Sig2,
      LNd (s.subst τ₁) → (s.subst τ₁).flatSort = (s.subst τ₂).flatSort
    | .val t, _ => by
        simp only [Sig2.subst, Sig2.flatSort, Ty.subst_ext (fun i => h.1 i) t]
    | .typ t, _ => by
        simp only [Sig2.subst, Sig2.flatSort, Ty.subst_ext (fun i => h.1 i) t]
    | .sig x, hn => by
        simp only [Sig2.subst, Sig2.flatSort]
        rw [ASig2.flatSort_congr h x (fun r hr => hn r (by simpa [Sig2.subst, Sig2.allRows] using hr))]
    | .str r, hn => by
        simp only [Sig2.subst, Sig2.flatSort]
        rw [Row2.flatSort_congr_row h r hn (Row2.fields_flatSort_congr h r
          (fun p hp => hn.str_field (Row2.subst_mem τ₁ hp)))]
    | .rcomp r, hn => by
        simp only [Sig2.subst, Sig2.flatSort]
        have hn' := LNd.rcomp_str hn
        rw [Row2.flatSort_congr_row h r hn' (Row2.fields_flatSort_congr h r
          (fun p hp => hn'.str_field (Row2.subst_mem τ₁ hp)))]
    | .fct ks s x, hn => by
        simp only [Sig2.subst, Sig2.flatSort]
        rw [Sig2.flatSort_congr (h.lift _) s (fun r hr => hn r (by simp [Sig2.subst, Sig2.allRows, hr])),
          ASig2.flatSort_congr (h.lift _) x (fun r hr => hn r (by simp [Sig2.subst, Sig2.allRows, hr]))]
  theorem ASig2.flatSort_congr {τ₁ τ₂ : Subst2} (h : SortAgree τ₁ τ₂) : ∀ x : ASig2,
      (∀ r ∈ (x.subst τ₁).allRows, (r.fields.map Prod.fst).Nodup) →
      (x.subst τ₁).flatSort = (x.subst τ₂).flatSort
    | .ex ks s, hn => by
        simp only [ASig2.subst, ASig2.flatSort]
        rw [Sig2.flatSort_congr (h.lift _) s (fun r hr => hn r (by simpa [ASig2.subst, ASig2.allRows] using hr))]
  theorem Row2.fields_flatSort_congr {τ₁ τ₂ : Subst2} (h : SortAgree τ₁ τ₂) : ∀ r : Row2,
      (∀ p ∈ r.fields, LNd (p.2.subst τ₁)) →
      ∀ p ∈ r.fields, (p.2.subst τ₁).flatSort = (p.2.subst τ₂).flatSort
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, hn, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatSort_congr h s (hn (l, s) (by simp [Row2.fields]))
        · exact Row2.fields_flatSort_congr h r
            (fun q hq => hn q (by simp [Row2.fields, hq])) p hp
    | .tail (.var _), _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), hn, p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_flatSort_congr h r
          (fun q hq => hn q (by simpa [Row2.fields, Tail2.fields] using hq)) p hp
end

/-! ## "No repeated label" back from the flat-sorted form -/

theorem Row2.allRowsF_eq : ∀ r : Row2, r.allRowsF = r.fields.flatMap fun p => p.2.allRows
  | .nil => rfl
  | .cons l s r => by simp [Row2.allRowsF, Row2.fields, Row2.allRowsF_eq r]
  | .tail (.var _) => rfl
  | .tail (.nest r) => by simp only [Row2.allRowsF, Row2.fields, Tail2.fields]; exact Row2.allRowsF_eq r

/-- The top row and the components of a flat-sorted record. -/
theorem LNd.flatSort_row {r : Row2} (h : LNd (Sig2.str (Row2.ofFlat (sortF r.fsFields) r.tailVar))) :
    (r.fields.map Prod.fst).Nodup ∧ ∀ p ∈ r.fields, LNd p.2.flatSort := by
  refine ⟨?_, fun p hp x hx => h x ?_⟩
  · have := h (Row2.ofFlat (sortF r.fsFields) r.tailVar) (by simp [Sig2.allRows])
    rw [Row2.ofFlat_fields] at this
    have := ((sortF_perm _).map Prod.fst).nodup_iff.mp this
    rwa [Row2.fsFields_eq, labels_viewL] at this
  · simp only [Sig2.allRows, List.mem_cons, Row2.allRowsF_ofFlat, List.mem_flatMap]
    refine .inr ⟨(p.1, p.2.flatSort), ?_, hx⟩
    rw [(sortF_perm _).mem_iff, Row2.fsFields_eq]
    exact mem_viewL.mpr ⟨p.2, hp, rfl⟩

mutual
  theorem Sig2.lnd_of_flatSort : ∀ s : Sig2, LNd s.flatSort → LNd s
    | .val _, _ => fun _ h => by simp [Sig2.allRows] at h
    | .typ _, _ => fun _ h => by simp [Sig2.allRows] at h
    | .sig x, h => by
        have := ASig2.lnd_of_flatSort x (fun r hr => h r (by simpa [Sig2.flatSort, Sig2.allRows] using hr))
        exact fun r hr => this r (by simpa [Sig2.allRows] using hr)
    | .str r, h => by
        obtain ⟨a, b⟩ := LNd.flatSort_row h
        have c := Row2.lnd_of_flatSort_fields r b
        intro x hx
        simp only [Sig2.allRows, List.mem_cons, Row2.allRowsF_eq, List.mem_flatMap] at hx
        rcases hx with rfl | ⟨p, hp, hx⟩
        · exact a
        · exact c p hp x hx
    | .rcomp r, h => by
        obtain ⟨a, b⟩ := LNd.flatSort_row (r := r) (fun x hx => h x (by simpa [Sig2.flatSort, Sig2.allRows] using hx))
        have c := Row2.lnd_of_flatSort_fields r b
        intro x hx
        simp only [Sig2.allRows, List.mem_cons, Row2.allRowsF_eq, List.mem_flatMap] at hx
        rcases hx with rfl | ⟨p, hp, hx⟩
        · exact a
        · exact c p hp x hx
    | .fct ks s x, h => by
        have a := Sig2.lnd_of_flatSort s (fun r hr => h r (by simp [Sig2.flatSort, Sig2.allRows, hr]))
        have b := ASig2.lnd_of_flatSort x (fun r hr => h r (by simp [Sig2.flatSort, Sig2.allRows, hr]))
        intro r hr
        simp only [Sig2.allRows, List.mem_append] at hr
        exact hr.elim (a r) (b r)
  theorem ASig2.lnd_of_flatSort : ∀ x : ASig2, (∀ r ∈ x.flatSort.allRows, (r.fields.map Prod.fst).Nodup) →
      ∀ r ∈ x.allRows, (r.fields.map Prod.fst).Nodup
    | .ex ks s, h => by
        have := Sig2.lnd_of_flatSort s (fun r hr => h r (by simpa [ASig2.flatSort, ASig2.allRows] using hr))
        exact fun r hr => this r (by simpa [ASig2.allRows] using hr)
  theorem Row2.lnd_of_flatSort_fields : ∀ r : Row2, (∀ p ∈ r.fields, LNd p.2.flatSort) →
      ∀ p ∈ r.fields, LNd p.2
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, h, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.lnd_of_flatSort s (h (l, s) (by simp [Row2.fields]))
        · exact Row2.lnd_of_flatSort_fields r (fun q hq => h q (by simp [Row2.fields, hq])) p hp
    | .tail (.var _), _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), h, p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.lnd_of_flatSort_fields r
          (fun q hq => h q (by simpa [Row2.fields, Tail2.fields] using hq)) p hp
end

/-- Equal flat-sorted forms keep "no repeated label". -/
theorem LNd.of_flatSort_eq {s t : Sig2} (h : LNd s) (e : s.flatSort = t.flatSort) : LNd t :=
  Sig2.lnd_of_flatSort t (e ▸ Sig2.lnd_flatSort s h)

/-! ## From equal flat views to equal flat-sorted forms -/

theorem nodup_of_map_nodup {α β : Type} {f : α → β} {l : List α} (h : (l.map f).Nodup) : l.Nodup :=
  List.Pairwise.of_map f (fun _ _ hne e => hne (congrArg f e)) h

theorem Row2.lnd_of_ndI {σ : Subst2} {r : Row2} (h : NdI σ (r.fields, r.tailVar)) :
    LNd (Sig2.str (r.subst σ)) := by
  have e := (Row2.subst_flatI σ r).1
  intro x hx
  simp only [Sig2.allRows, List.mem_cons, Row2.allRowsF_eq, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨p, hp, hx⟩
  · rw [e]; exact h.1
  · rw [e] at hp; exact h.2 p hp x hx

/-- Equal flat views (no repeated labels) give equal flat-sorted forms; the converse of
`Row2.viewEq_of_flatSort`. -/
theorem Row2.flatSort_of_viewEq {σ : Subst2} {r₁ r₂ : Row2}
    (h : ViewEq σ (r₁.fields, r₁.tailVar) (r₂.fields, r₂.tailVar))
    (n₁ : NdI σ (r₁.fields, r₁.tailVar)) (n₂ : NdI σ (r₂.fields, r₂.tailVar)) :
    (Sig2.str (r₁.subst σ)).flatSort = (Sig2.str (r₂.subst σ)).flatSort := by
  obtain ⟨e₁, t₁⟩ := Row2.subst_flatI σ r₁
  obtain ⟨e₂, t₂⟩ := Row2.subst_flatI σ r₂
  have v₁ : (r₁.subst σ).fsFields = viewI σ (r₁.fields, r₁.tailVar) := by
    rw [Row2.fsFields_eq, e₁]; rfl
  have v₂ : (r₂.subst σ).fsFields = viewI σ (r₂.fields, r₂.tailVar) := by
    rw [Row2.fsFields_eq, e₂]; rfl
  have l₁ : ((viewI σ (r₁.fields, r₁.tailVar)).map Prod.fst).Nodup := by
    simp only [viewI]; rw [← viewL.eq_def, labels_viewL]; exact n₁.1
  have l₂ : ((viewI σ (r₂.fields, r₂.tailVar)).map Prod.fst).Nodup := by
    simp only [viewI]; rw [← viewL.eq_def, labels_viewL]; exact n₂.1
  have hp := (List.perm_ext_iff_of_nodup (nodup_of_map_nodup l₁) (nodup_of_map_nodup l₂)).mpr h.2
  simp only [Sig2.flatSort_str, v₁, v₂, t₁, t₂, h.1, sortF_eq_of_perm hp l₁]

/-! ## The solution's rows agree with σ -/

/-- A solution row for `v` that σ instantiates to σ's own row for `v`, up to flat-sorting. -/
def RowAgree (σ : Subst2) (x : Nat × Row2) : Prop :=
  (Sig2.str (x.2.subst σ)).flatSort = .str (σ.row x.1).fs ∧ LNd (Sig2.str (x.2.subst σ))

/-- Substituting rows that agree with σ, then σ, agrees with σ. -/
theorem rowsSubst_sortAgree {flex : Nat → Bool} {σ : Subst2} {θ : Subst} {rs : List (Nat × Row2)}
    (hθ : ∀ i, (θ i).subst σ.ty = σ.ty i) (h : ∀ x ∈ rs, RowAgree σ x) :
    SortAgree σ ((rowsSubst flex θ rs).comp σ) := by
  refine ⟨fun i => (hθ i).symm, fun j => ?_⟩
  simp only [Subst2.comp, rowsSubst]
  split
  · split
    · rename_i r hl
      have := (h _ (mem_of_lookup_eq_some hl)).1
      simp only [Sig2.flatSort_str, Sig2.str.injEq] at this
      exact this.symm
    · rfl
  · rfl

/-- A row agreeing with σ still does after a substitution that σ absorbs. -/
theorem RowAgree.subst {σ ρ : Subst2} {v : Nat} {r : Row2} (hρ : SortAgree σ (ρ.comp σ))
    (h : RowAgree σ (v, r)) : RowAgree σ (v, r.subst ρ) := by
  have e := Sig2.flatSort_congr hρ (.str r) h.2
  simp only [Sig2.subst] at e
  have e' : (Sig2.str ((r.subst ρ).subst σ)).flatSort = (Sig2.str (r.subst σ)).flatSort := by
    rw [Row2.subst_comp]; exact e.symm
  exact ⟨e'.trans h.1, LNd.of_flatSort_eq h.2 e'.symm⟩

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (hf : ∀ b a, P b → P (f b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, h => h
  | a :: l, b, h => foldl_inv P f hf l (f b a) (hf b a h)

/-- **Generality of the row solution.** Every σ that respects the bindings agrees, up to
flat-sorting, with each resolved row instantiated by σ. No acyclicity is needed. -/
theorem RBind.rows_agree {flex : Nat → Bool} {σ : Subst2} {φ : RBind} (hφ : Resp σ φ) :
    ∀ x ∈ φ.rows flex, RowAgree σ x := by
  have base : ∀ x ∈ φ.rows₀, RowAgree σ x := by
    intro x hx
    simp only [RBind.rows₀] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ag, nd⟩ := resolve_agree hφ (a := ([], some y.1)) (hφ y hy).2.2
    generalize φ.resolve [] (some y.1) = R at ag nd
    obtain ⟨fs, t⟩ := R
    have f₁ : (Row2.ofFlat fs t).fields = fs := Row2.ofFlat_fields fs t
    have t₁ : (Row2.ofFlat fs t).tailVar = t := Row2.ofFlat_tailVar fs t
    have ag' : ViewEq σ ((Row2.tail (.var y.1)).fields, (Row2.tail (.var y.1)).tailVar)
        ((Row2.ofFlat fs t).fields, (Row2.ofFlat fs t).tailVar) := by rw [f₁, t₁]; exact ag
    have n₀ : NdI σ ((Row2.tail (.var y.1)).fields, (Row2.tail (.var y.1)).tailVar) := (hφ y hy).2.2
    have n₁ : NdI σ ((Row2.ofFlat fs t).fields, (Row2.ofFlat fs t).tailVar) := by rw [f₁, t₁]; exact nd
    exact ⟨(Row2.flatSort_of_viewEq ag' n₀ n₁).symm, Row2.lnd_of_ndI n₁⟩
  simp only [RBind.rows]
  refine foldl_inv (fun rs => ∀ x ∈ rs, RowAgree σ x) _ (fun rs _ h x hx => ?_) _ _ base
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact RowAgree.subst (rowsSubst_sortAgree (fun _ => rfl) h) (base y hy)

/-- **σ factors through the join's solution** (before the output renaming): substituting the
solution `rowsSubst flex θ …` and then σ gives σ's flat-sorted forms, provided σ absorbs the
type solution θ. -/
theorem Sig2.flatSort_solution {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {θ : Subst}
    (hφ : Resp σ φ) (hθ : ∀ i, (θ i).subst σ.ty = σ.ty i) (s : Sig2) (hs : LNd (s.subst σ)) :
    ((s.subst (rowsSubst flex θ ((φ.rows flex).map fun x => (x.1, x.2.subst (Subst2.ofTy θ))))).subst
      σ).flatSort = (s.subst σ).flatSort := by
  have hT : SortAgree σ ((Subst2.ofTy θ).comp σ) := ⟨fun i => (hθ i).symm, fun _ => rfl⟩
  have hR := rowsSubst_sortAgree (flex := flex) hθ (rs := (φ.rows flex).map fun x => (x.1, x.2.subst (Subst2.ofTy θ)))
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact RowAgree.subst hT (RBind.rows_agree hφ y hy))
  rw [Sig2.subst_comp]
  exact (Sig2.flatSort_congr hR s hs).symm
