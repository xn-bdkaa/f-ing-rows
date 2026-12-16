import RowModules.Join2bSound

/-!
# The join's final substitution (J4 2b, definedness step 4)

The join checks its obligations under `σ_f = (rowsSubst flex θ rows').postRen (joinOut …)`.
This file shows that σ_f is the solver's solution followed by a substitution that renames rows to
row variables (`joinSol_eqv`), so it satisfies the solver's bindings (`joinSol_sat`).
-/

namespace RowModules

/-! ## Substitutions that rename rows -/

/-- τ sends each row variable `j` to the row variable `g j`. -/
def RowRen (τ : Subst2) (g : Nat → Nat) : Prop := ∀ j, τ.row j = .var (g j)

theorem flatI_comp {σ τ : Subst2} {g : Nat → Nat} (hτ : RowRen τ g) (a : FRow) :
    flatI (σ.comp τ) a = (flatI σ a).map (fun p => (p.1, p.2.subst τ)) ∧
      tailI (σ.comp τ) a = (tailI σ a).map g := by
  obtain ⟨fs, t⟩ := a
  refine ⟨?_, ?_⟩
  · rw [flatI_eq, flatI_eq, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun p _ => by simp [Sig2.subst_comp]
    · cases t with
      | none => rfl
      | some j =>
        simp only [tailF, Subst2.comp, Tail2.subst_fields]
        cases ht : (σ.row j).tailVar with
        | none => simp
        | some k => simp [hτ k, Tail2.fields]
  · cases t with
    | none => rfl
    | some j =>
      simp only [tailI, Option.bind_some, Subst2.comp, Tail2.subst_tailVar]
      cases (σ.row j).tailVar with
      | none => rfl
      | some k => simp only [Option.bind_some, Option.map_some, hτ k, Tail2.tailVar]

theorem Sat.comp {σ τ : Subst2} {g : Nat → Nat} {φ : RBind} (h : Sat σ φ) (hτ : RowRen τ g) :
    Sat (σ.comp τ) φ := fun x hx => by
  obtain ⟨a₁, a₂⟩ := flatI_comp (σ := σ) hτ ([], some x.1)
  obtain ⟨b₁, b₂⟩ := flatI_comp (σ := σ) hτ x.2
  exact ⟨by rw [a₁, b₁, (h x hx).1], by rw [a₂, b₂, (h x hx).2]⟩

theorem flatI_eqv {σ σ' : Subst2} (e : σ.Eqv σ') (a : FRow) :
    flatI σ a = flatI σ' a ∧ tailI σ a = tailI σ' a := by
  obtain ⟨fs, t⟩ := a
  refine ⟨?_, ?_⟩
  · rw [flatI_eq, flatI_eq]
    congr 1
    · exact List.map_congr_left fun p _ => by rw [Sig2.subst_ext e]
    · cases t <;> simp [tailF, e.2]
  · cases t <;> simp [tailI, e.2]

theorem Sat.eqv {σ σ' : Subst2} {φ : RBind} (h : Sat σ φ) (e : σ.Eqv σ') : Sat σ' φ := fun x hx => by
  obtain ⟨a₁, a₂⟩ := flatI_eqv e ([], some x.1)
  obtain ⟨b₁, b₂⟩ := flatI_eqv e x.2
  exact ⟨by rw [← a₁, ← b₁, (h x hx).1], by rw [← a₂, ← b₂, (h x hx).2]⟩

/-! ## The final substitution -/

/-- The join's final substitution, as `joinFlex` builds it. -/
def joinSol (flex : Nat → Bool) (θ : Subst) (φ : RBind) (f : Nat → Nat) : Subst2 :=
  (rowsSubst flex θ ((φ.rows flex).map fun x => (x.1, x.2.subst (Subst2.ofTy θ)))).postRen f

/-- The renaming part: θ then `f` on types, `f` on rows. -/
def joinRen (θ : Subst) (f : Nat → Nat) : Subst2 := ⟨fun i => (θ i).rename f, fun j => .var (f j)⟩

theorem joinRen_rowRen (θ : Subst) (f : Nat → Nat) : RowRen (joinRen θ f) f := fun _ => rfl

theorem lookup_map_subst (rs : List (Nat × Row2)) (τ : Subst2) (j : Nat) :
    (rs.map fun x => (x.1, x.2.subst τ)).lookup j = (rs.lookup j).map (·.subst τ) := by
  have := lookup_map_snd (fun (_ : Nat) (r : Row2) => r.subst τ) rs j
  simpa using this

/-- **The final substitution is the solution followed by a renaming of rows.** -/
theorem joinSol_eqv (flex : Nat → Bool) (θ : Subst) (φ : RBind) (f : Nat → Nat) :
    (joinSol flex θ φ f).Eqv ((sol flex φ).comp (joinRen θ f)) := by
  refine ⟨fun i => rfl, fun j => ?_⟩
  simp only [joinSol, Subst2.postRen, Subst2.comp, sol, rowsSubst]
  cases hf : flex j
  · rfl
  · simp only [ite_true, lookup_map_subst]
    cases hl : (φ.rows flex).lookup j with
    | none => rfl
    | some R =>
      simp only [Option.map_some, Tail2.rename, Tail2.subst, Tail2.nest.injEq]
      rw [Row2.rename_eq_subst, Row2.subst_comp]
      refine Row2.subst_ext (σ := (Subst2.ofTy θ).comp (Subst2.ofRen f)) (τ := joinRen θ f)
        ⟨fun i => ?_, fun k => rfl⟩ R
      show (θ i).subst _ = (θ i).rename f
      rw [Ty.rename_eq_subst]; rfl

/-- **The final substitution satisfies the solver's bindings.** -/
theorem joinSol_sat {flex : Nat → Bool} {σ : Subst2} {φ : RBind} (hI : BindInv φ)
    (hk : ∀ x ∈ φ, flex x.1 = true) (hφ : Resp σ φ) (θ : Subst) (f : Nat → Nat) :
    Sat (joinSol flex θ φ f) φ :=
  (Sat.comp (fun _ hx => sol_binding (flex := flex) hI hk hφ hx) (joinRen_rowRen θ f)).eqv
    ⟨fun i => ((joinSol_eqv flex θ φ f).1 i).symm, fun j => ((joinSol_eqv flex θ φ f).2 j).symm⟩

/-! ## No repeated labels under the final substitution -/

/-- No repeated labels under σ give none under the solution (σ factors through it). -/
theorem ndL_sol {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {r : Row2} (hφ : Resp σ φ)
    (h : NdI σ (fr r)) : NdL (sol flex φ) (fr r) := by
  have hl := Row2.lnd_of_ndI h
  have hA : SortAgree σ ((sol flex φ).comp σ) :=
    rowsSubst_sortAgree (fun _ => rfl) (RBind.rows_agree hφ)
  have e := Sig2.flatSort_congr hA (.str r) hl
  have l' := (LNd.of_flatSort_eq hl e).str_row
  change ((r.subst ((sol flex φ).comp σ)).fields.map Prod.fst).Nodup at l'
  rw [← Row2.subst_comp, Row2.subst_fields, List.map_append, List.map_map] at l'
  have := (List.nodup_append.mp l').1
  simp only [NdL, ← (Row2.subst_flatI (sol flex φ) r).1]
  simpa [Function.comp_def] using this

theorem ndL_comp {σ τ : Subst2} {g : Nat → Nat} (hτ : RowRen τ g) {a : FRow} (h : NdL σ a) :
    NdL (σ.comp τ) a := by
  simp only [NdL, (flatI_comp (σ := σ) hτ a).1, List.map_map]
  simpa [NdL, Function.comp_def] using h

/-- **No repeated labels under the final substitution**, from a sharing σ. -/
theorem ndL_joinSol {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {r : Row2} (hφ : Resp σ φ)
    (h : NdI σ (fr r)) (θ : Subst) (f : Nat → Nat) : NdL (joinSol flex θ φ f) (fr r) := by
  have := ndL_comp (joinRen_rowRen θ f) (ndL_sol (flex := flex) hφ h)
  simp only [NdL] at this ⊢
  rw [(flatI_eqv (joinSol_eqv flex θ φ f) (fr r)).1]
  exact this

/-- The rest of a record keeps "no repeated label". -/
theorem LNd.cons_rest {l : Label} {s : Sig2} {r : Row2} (h : LNd (Sig2.str (.cons l s r))) :
    LNd (Sig2.str r) := by
  intro x hx
  simp only [Sig2.allRows, List.mem_cons] at hx
  rcases hx with e | hx
  · subst e
    have := h (.cons l s x) (by simp [Sig2.allRows])
    simp only [Row2.fields, List.map_cons, List.nodup_cons] at this
    exact this.2
  · exact h x (by simp [Sig2.allRows, Row2.allRowsF, hx])

mutual
  /-- Every row reachable through fields has no repeated label under σ. -/
  theorem Sig2.ndI_rowsIn {σ : Subst2} : ∀ s : Sig2, LNd (s.subst σ) → ∀ x ∈ s.rowsIn, NdI σ (fr x)
    | .val _, _, _, hx => by simp [Sig2.rowsIn] at hx
    | .typ _, _, _, hx => by simp [Sig2.rowsIn] at hx
    | .sig _, _, _, hx => by simp [Sig2.rowsIn] at hx
    | .fct _ _ _, _, _, hx => by simp [Sig2.rowsIn] at hx
    | .str r, h, x, hx => by
        simp only [Sig2.rowsIn, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Row2.ndI_of_lnd h
        · exact Row2.ndI_rowsInF r h x hx
    | .rcomp r, h, x, hx => by
        have h' := LNd.rcomp_str h
        simp only [Sig2.rowsIn, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Row2.ndI_of_lnd h'
        · exact Row2.ndI_rowsInF r h' x hx
  theorem Row2.ndI_rowsInF {σ : Subst2} : ∀ r : Row2, LNd (Sig2.str (r.subst σ)) →
      ∀ x ∈ r.rowsInF, NdI σ (fr x)
    | .nil, _, _, hx => by simp [Row2.rowsInF] at hx
    | .cons l s r, h, x, hx => by
        simp only [Row2.rowsInF, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Sig2.ndI_rowsIn s (h.str_field (p := (l, s.subst σ)) (by simp [Row2.subst, Row2.fields])) x hx
        · exact Row2.ndI_rowsInF r (LNd.cons_rest (l := l) (s := s.subst σ) h) x hx
    | .tail (.var _), _, _, hx => by simp [Row2.rowsInF] at hx
    | .tail (.nest r), h, x, hx => by
        simp only [Row2.rowsInF] at hx
        refine Row2.ndI_rowsInF r (fun y hy => ?_) x hx
        simp only [Sig2.allRows, List.mem_cons] at hy
        rcases hy with e | hy
        · subst e
          exact h (.tail (.nest (r.subst σ))) (by simp [Sig2.allRows, Row2.subst, Tail2.subst])
        · exact h y (by simp [Sig2.allRows, Row2.allRowsF, Row2.subst, Tail2.subst, hy])
end

end RowModules
