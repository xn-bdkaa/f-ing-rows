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

/-! ## Tail obligations and requests in the meet -/

/-- An obligation `(R, k)` is covered: `k` is rigid and `R` keeps it, or a request binds `k` to
fields of `R` and `R`'s tail. -/
def OblCovered (flex : Nat → Bool) (o : MeetOut) (x : Row2 × Nat) : Prop :=
  (flex x.2 = false ∧ x.1.tailVar = some x.2) ∨
    ∃ K t, (x.2, K, t) ∈ o.absorb ∧ (∀ p ∈ K, p ∈ x.1.fields) ∧ x.1.tailVar = t

theorem OblCovered.mono {flex : Nat → Bool} {o o' : MeetOut} {x : Row2 × Nat}
    (h : OblCovered flex o x) (ha : ∀ y ∈ o.absorb, y ∈ o'.absorb) : OblCovered flex o' x := by
  rcases h with h | ⟨K, t, hm, hK, ht⟩
  · exact .inl h
  · exact .inr ⟨K, t, ha _ hm, hK, ht⟩

theorem meetTail_cover {Γ : Ctx2} {flex : Nat → Bool} {c c' : Nat} {K₁ K₂ : List Label}
    {k₁ k₂ : List (Label × Sig2)} {t₁ t₂ t : Option Nat}
    {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (h : meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some (t, A, c')) (k : Nat) :
    (t₁ = some k → (flex k = false ∧ t = some k) ∨ (k, k₂, t) ∈ A) ∧
      (t₂ = some k → (flex k = false ∧ t = some k) ∨ (k, k₁, t) ∈ A) := by
  cases t₁ <;> cases t₂ <;> simp only [meetTail] at h <;> revert h <;> repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       simp_all <;> (intro e; subst e; simp_all))

theorem Row2.mem_labels_of_lookup {r : Row2} {l : Label} {v : Sig2} (h : r.lookup l = some v) :
    l ∈ r.labels := List.mem_map.mpr ⟨(l, v), List.mem_of_lookup h, rfl⟩

mutual
  theorem Sig2.meetB_obls {Γ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → ∀ x ∈ o.obls, OblCovered flex o x
    | c, .str r₁, .str r₂, m, o, c', h => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          obtain ⟨ih, ext⟩ := Row2.meetLB_obls c r₁ r₂ fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            intro x hx
            simp only [MeetOut.app, List.mem_append] at hx
            rcases hx with hx | hx
            · exact (ih x hx).mono fun y hy => by simp [MeetOut.app, hy]
            · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
              have cov := meetTail_cover ht k
              have hRf : ∀ p, p ∈ (Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t).fields ↔
                  p ∈ fs ∨ p ∈ r₂.fields.filter (·.1 ∉ r₁.labels) := by
                intro p; rw [Row2.ofFlat_fields, List.mem_append]
              have tR : (Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t).tailVar = t :=
                Row2.ofFlat_tailVar _ _
              simp only [List.mem_append, Option.mem_toList] at hk
              rcases hk with hk | hk
              · rcases cov.1 hk with ⟨hf, ht'⟩ | h'
                · exact .inl ⟨hf, by simp only; rw [tR, ht']⟩
                · exact .inr ⟨_, t, by simp only [MeetOut.app]; exact List.mem_append_right _ h', fun p hp => (hRf p).mpr (.inr hp), tR⟩
              · rcases cov.2 hk with ⟨hf, ht'⟩ | h'
                · exact .inl ⟨hf, by simp only; rw [tR, ht']⟩
                · refine .inr ⟨_, t, by simp only [MeetOut.app]; exact List.mem_append_right _ h', fun p hp => (hRf p).mpr (.inl ?_), tR⟩
                  obtain ⟨hp, hl⟩ := List.mem_filter.mp hp
                  exact ext p hp (by simpa using hl)
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h | c, .typ _, .typ _, m, o, c', h
    | c, .sig _, .sig _, m, o, c', h | c, .rcomp _, .rcomp _, m, o, c', h
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        intro x hx; simp at hx
    | c, .val _, .typ _, _, _, _, h | c, .val _, .str _, _, _, _, h | c, .val _, .sig _, _, _, _, h
    | c, .val _, .rcomp _, _, _, _, h | c, .val _, .fct _ _ _, _, _, _, h
    | c, .typ _, .val _, _, _, _, h | c, .typ _, .str _, _, _, _, h | c, .typ _, .sig _, _, _, _, h
    | c, .typ _, .rcomp _, _, _, _, h | c, .typ _, .fct _ _ _, _, _, _, h
    | c, .str _, .val _, _, _, _, h | c, .str _, .typ _, _, _, _, h | c, .str _, .sig _, _, _, _, h
    | c, .str _, .rcomp _, _, _, _, h | c, .str _, .fct _ _ _, _, _, _, h
    | c, .sig _, .val _, _, _, _, h | c, .sig _, .typ _, _, _, _, h | c, .sig _, .str _, _, _, _, h
    | c, .sig _, .rcomp _, _, _, _, h | c, .sig _, .fct _ _ _, _, _, _, h
    | c, .rcomp _, .val _, _, _, _, h | c, .rcomp _, .typ _, _, _, _, h
    | c, .rcomp _, .str _, _, _, _, h | c, .rcomp _, .sig _, _, _, _, h
    | c, .rcomp _, .fct _ _ _, _, _, _, h
    | c, .fct _ _ _, .val _, _, _, _, h | c, .fct _ _ _, .typ _, _, _, _, h
    | c, .fct _ _ _, .str _, _, _, _, h | c, .fct _ _ _, .sig _, _, _, _, h
    | c, .fct _ _ _, .rcomp _, _, _, _, h => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_obls {Γ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
        (∀ x ∈ o.obls, OblCovered flex o x) ∧ ∀ p ∈ r₁.fields, p.1 ∉ r₂.labels → p ∈ fs
    | c, .nil, r₂, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨fun x hx => by simp at hx, fun p hp => by simp [Row2.fields] at hp⟩
    | c, .cons l s r, r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          obtain ⟨ih, ext⟩ := Row2.meetLB_obls c r r₂ m o₀ c₁ hr
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            refine ⟨ih, fun p hp hn => ?_⟩
            simp only [Row2.fields, List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ext p hp hn)
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              have ih' := Sig2.meetB_obls c₁ s s' ms o' c₂ hms
              refine ⟨fun x hx => ?_, fun p hp hn => ?_⟩
              · simp only [MeetOut.app, List.mem_append] at hx
                rcases hx with hx | hx
                · exact (ih' x hx).mono fun y hy => by simp [MeetOut.app, hy]
                · exact (ih x hx).mono fun y hy => by simp [MeetOut.app, hy]
              · simp only [Row2.fields, List.mem_cons] at hp
                rcases hp with rfl | hp
                · exact absurd (Row2.mem_labels_of_lookup hl) hn
                · exact List.mem_cons_of_mem _ (ext p hp hn)
            · cases h
    | c, .tail (.var _), r₂, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨fun x hx => by simp at hx, fun p hp => by simp [Row2.fields, Tail2.fields] at hp⟩
    | c, .tail (.nest r), r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_obls c r r₂ fs o c' h
end

/-! ## The tail obligations pass -/

theorem oblB_complete {σ : Subst2} {o : Row2 × Nat} (h : OblOk σ o) : oblB σ o = true := by
  simp only [oblB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq]
  exact ⟨fun p hp => by obtain ⟨q, hq, e₁, e₂⟩ := h.1 p hp; exact ⟨q, hq, e₁, e₂⟩, h.2⟩

/-- A covered obligation holds under any τ that keeps rigid rows as row variables and satisfies
the requests up to normal forms. -/
theorem OblCovered.ok {flex : Nat → Bool} {o : MeetOut} {x : Row2 × Nat} {τ : Subst2}
    (h : OblCovered flex o x) (hrig : ∀ k, flex k = false → ∃ j, τ.row k = .var j)
    (hreq : ∀ y ∈ o.absorb, NViewEq τ ([], some y.1) y.2) : OblOk τ x := by
  obtain ⟨R, k⟩ := x
  rcases h with ⟨hf, ht⟩ | ⟨K, t, hm, hK, ht⟩
  · obtain ⟨j, hj⟩ := hrig k hf
    refine ⟨fun p hp => by simp [hj, Tail2.fields] at hp, .inr ?_⟩
    simp only at ht ⊢
    rw [Row2.subst_tailVar, ht]; simp [hj, Tail2.tailVar]
  · have e := hreq _ hm
    simp only at e ht hK ⊢
    have hR : (R.subst τ).fields = R.fields.map (fun p => (p.1, p.2.subst τ)) ++ tailF τ t := by
      rw [Row2.subst_fields, ht]; cases t <;> rfl
    refine ⟨fun p hp => ?_, .inr ?_⟩
    · have hp' : (p.1, p.2.nf) ∈ nviewI τ ([], some k) :=
        mem_nviewI.mpr ⟨p.2, by rw [flatI_var]; exact hp, rfl⟩
      obtain ⟨y, hy, ey⟩ := mem_nviewI.mp ((e.2 _).mp hp')
      refine ⟨(p.1, y), ?_, rfl, ey⟩
      rw [hR]
      rw [flatI_eq, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := mem_substF.mp hy
        exact List.mem_append_left _ (mem_substF.mpr ⟨z, hK _ hz, rfl⟩)
      · exact List.mem_append_right _ hy
    · have := e.1
      simp only [tailI, Option.bind_some] at this
      rw [this, Row2.subst_tailVar, ht]

end RowModules
