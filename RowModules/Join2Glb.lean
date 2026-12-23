import RowModules.Join2

/-!
# J2 for the stage 2a join: the join is the greatest lower bound

**`ASig2.join_glb`.** If `Ξ ≤ S₁` and `Ξ ≤ S₂` (all well-kinded and well-formed in Γ) and the
join is defined, then `Ξ ≤ join(S₁, S₂)`.

Proof, as in Layer 1: combine the two witnesses into one substitution `W` of the joined prefix;
`Ξ`'s body is below the meet under `W`, and `W` solves the meet's equations, so it factors
through the most general solution `θ`. The new case is a shared `[= Ξ]` (or `[= r]`): the lower
bound has one component equivalent to both instances, so the instances have equal normal forms
(N1 extended), and since `nf` commutes with `W` (`Sig2.nf_tr`) the structural equations hold under
`W` (`Sig2.structEqs_complete`). N1 needs the instances well-kinded; the witnesses of a
declarative subtyping need not be, so they are cleaned first: a type variable that does not occur
gets `int` (`Subst2.clean`), and one that occurs has a well-kinded witness because the instance
is equivalent to a well-kinded component (`Sig2.tyFv_sub_of_eqv`).
-/

namespace RowModules

/-! ## Well-formedness does not look at types -/

mutual
  theorem Sig2.Rooted_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {j : Nat} :
      ∀ s : Sig2, (s.subst σ).Rooted j → (s.subst σ').Rooted j
    | .str r, hr => by
        simp only [Sig2.subst, Sig2.Rooted] at hr ⊢
        rcases hr with hr | hr
        · left; rw [Row2.subst_tailVar] at hr ⊢; rw [← h]; exact hr
        · right; exact Row2.RootedIn_tyIrrel h r hr
    | .rcomp r, hr => by
        simp only [Sig2.subst, Sig2.Rooted] at hr ⊢
        rw [Row2.subst_tailVar] at hr ⊢; rw [← h]; exact hr
    | .val _, hr | .typ _, hr | .sig _, hr | .fct _ _ _, hr => by
        simp [Sig2.subst, Sig2.Rooted] at hr
  theorem Row2.RootedIn_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {j : Nat} :
      ∀ r : Row2, (r.subst σ).RootedIn j → (r.subst σ').RootedIn j
    | .nil, hr => hr
    | .cons _ s r, hr => hr.imp (Sig2.Rooted_tyIrrel h s) (Row2.RootedIn_tyIrrel h r)
    | .tail t, hr => Tail2.RootedIn_tyIrrel h t hr
  theorem Tail2.RootedIn_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {j : Nat} :
      ∀ t : Tail2, (t.subst σ).RootedIn j → (t.subst σ').RootedIn j
    | .var k, hr => by simpa [Tail2.subst, h] using hr
    | .nest r, hr => Row2.RootedIn_tyIrrel h r hr
end

mutual
  theorem Sig2.WF_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {Γ : Ctx2} :
      ∀ s : Sig2, (s.subst σ).WF Γ → (s.subst σ').WF Γ
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .sig x, w => ASig2.WF_tyIrrel h x w
    | .str r, ⟨hlab, hlk, hw⟩ => by
        have hl : (r.subst σ').labels = (r.subst σ).labels := by
          rw [Row2.subst_labels, Row2.subst_labels, h]
        have ht : (r.subst σ').tailVar = (r.subst σ).tailVar := by
          rw [Row2.subst_tailVar, Row2.subst_tailVar, h]
        exact ⟨by unfold Row2.LabelsOk; rw [hl]; exact hlab,
          fun j hj => by rw [hl]; exact hlk j (ht ▸ hj), Row2.WF_tyIrrel h r hw⟩
    | .rcomp r, ⟨hlab, hlk, hw⟩ => by
        have hl : (r.subst σ').labels = (r.subst σ).labels := by
          rw [Row2.subst_labels, Row2.subst_labels, h]
        have ht : (r.subst σ').tailVar = (r.subst σ).tailVar := by
          rw [Row2.subst_tailVar, Row2.subst_tailVar, h]
        exact ⟨by unfold Row2.LabelsOk; rw [hl]; exact hlab,
          fun j hj => by rw [hl]; exact hlk j (ht ▸ hj), Row2.WF_tyIrrel h r hw⟩
    | .fct ks s x, ⟨hr, hs, hx⟩ => by
        have h' : (σ.lift ks.length).row = (σ'.lift ks.length).row := by
          funext i; simp [Subst2.lift, h]
        exact ⟨fun i hi hk => Sig2.Rooted_tyIrrel h' s (hr i hi hk), Sig2.WF_tyIrrel h' s hs,
          ASig2.WF_tyIrrel h' x hx⟩
  theorem ASig2.WF_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {Γ : Ctx2} :
      ∀ x : ASig2, (x.subst σ).WF Γ → (x.subst σ').WF Γ
    | .ex ks s, ⟨hr, hs⟩ => by
        have h' : (σ.lift ks.length).row = (σ'.lift ks.length).row := by
          funext i; simp [Subst2.lift, h]
        exact ⟨fun i hi hk => Sig2.Rooted_tyIrrel h' s (hr i hi hk), Sig2.WF_tyIrrel h' s hs⟩
  theorem Row2.WF_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {Γ : Ctx2} :
      ∀ r : Row2, (r.subst σ).WF Γ → (r.subst σ').WF Γ
    | .nil, _ => trivial
    | .cons _ s r, ⟨w₁, w₂⟩ => ⟨Sig2.WF_tyIrrel h s w₁, Row2.WF_tyIrrel h r w₂⟩
    | .tail t, w => Tail2.WF_tyIrrel h t w
  theorem Tail2.WF_tyIrrel {σ σ' : Subst2} (h : σ.row = σ'.row) {Γ : Ctx2} :
      ∀ t : Tail2, (t.subst σ).WF Γ → (t.subst σ').WF Γ
    | .var j, w => by simpa [Tail2.subst, h] using w
    | .nest r, w => Row2.WF_tyIrrel h r w
end

/-! ## Lifting twice -/

theorem Tail2.shift_shift (a b : Nat) (t : Tail2) : (t.shift a).shift b = t.shift (a + b) := by
  rw [Tail2.shift, Tail2.shift, Tail2.shift, Tail2.rename_rename]
  exact Tail2.rename_ext (fun i => by show i + a + b = i + (a + b); omega) t

theorem Subst2.lift_lift (σ : Subst2) (d k : Nat) : ((σ.lift d).lift k).Eqv (σ.lift (d + k)) := by
  refine ⟨fun i => Subst.lift_lift σ.ty d k i, fun i => ?_⟩
  simp only [Subst2.lift]
  by_cases h₁ : i < k
  · simp [h₁, show i < d + k by omega]
  · by_cases h₂ : i - k < d
    · simp [h₁, h₂, show i < d + k by omega, Tail2.shift, Tail2.rename]; omega
    · simp only [h₁, h₂, ite_false, show ¬ (i < d + k) by omega, Tail2.shift_shift]
      rw [show i - k - d = i - (d + k) by omega, Nat.add_comm d k]

/-! ## Row images that are variables, injectively -/

/-- Rows sent to variables are sent injectively. -/
def Subst2.RowInj (σ : Subst2) : Prop := ∀ j j' m, σ.row j = .var m → σ.row j' = .var m → j = j'

theorem Tail2.shift_eq_var {t : Tail2} {k m : Nat} (h : t.shift k = .var m) :
    k ≤ m ∧ t = .var (m - k) := by
  cases t with
  | var j => simp [Tail2.shift, Tail2.rename] at h; subst h; exact ⟨by omega, by simp⟩
  | nest r => simp [Tail2.shift, Tail2.rename] at h

theorem Subst2.RowInj.lift {σ : Subst2} (h : σ.RowInj) (k : Nat) : (σ.lift k).RowInj := by
  intro j j' m e e'
  simp only [Subst2.lift] at e e'
  by_cases hj : j < k <;> by_cases hj' : j' < k <;> simp only [hj, hj', ite_true, ite_false] at e e'
  · cases e; cases e'; rfl
  · cases e; obtain ⟨hm, -⟩ := Tail2.shift_eq_var e'; omega
  · cases e'; obtain ⟨hm, -⟩ := Tail2.shift_eq_var e; omega
  · obtain ⟨-, e₁⟩ := Tail2.shift_eq_var e
    obtain ⟨-, e₂⟩ := Tail2.shift_eq_var e'
    have := h _ _ _ e₁ e₂; omega

/-! ## Completeness of the structural equations -/

theorem Sig2.vars_lift {σ : Subst2} {d k : Nat} {l : List Nat}
    (h : ∀ j ∈ unbind2 k l, ∃ m, (σ.lift d).row j = .var m) :
    ∀ j ∈ l, ∃ m, (σ.lift (d + k)).row j = .var m := by
  intro j hj
  rw [← (Subst2.lift_lift σ d k).2 j]
  simp only [Subst2.lift]
  by_cases hk : j < k
  · simp [hk]
  · obtain ⟨m, e⟩ := h (j - k) (mem_unbind2 hj (by omega))
    simp only [Subst2.lift] at e
    simp only [hk, ite_false, e]
    exact ⟨_, rfl⟩

mutual
  theorem Sig2.structEqs_complete (σ : Subst2) (hσ : σ.RowInj) : ∀ (d : Nat) (s t : Sig2),
      (∀ j ∈ s.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      (∀ j ∈ t.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      s.subst (σ.lift d) = t.subst (σ.lift d) → ∃ E, Sig2.structEqs d s t = some E ∧ DHolds σ.ty E
    | d, .val a, t, _, _, h => by
        cases t with
        | val b =>
            simp only [Sig2.subst, Sig2.val.injEq] at h
            exact ⟨_, by simp [Sig2.structEqs], DHolds.single.mpr h⟩
        | _ => simp [Sig2.subst] at h
    | d, .typ a, t, _, _, h => by
        cases t with
        | typ b =>
            simp only [Sig2.subst, Sig2.typ.injEq] at h
            exact ⟨_, by simp [Sig2.structEqs], DHolds.single.mpr h⟩
        | _ => simp [Sig2.subst] at h
    | d, .sig x, t, hv, hv', h => by
        cases t with
        | sig y =>
            simp only [Sig2.subst, Sig2.sig.injEq] at h
            obtain ⟨E, hE, k⟩ := ASig2.structEqs_complete σ hσ d x y hv hv' h
            exact ⟨E, by simp [Sig2.structEqs, hE], k⟩
        | _ => simp [Sig2.subst] at h
    | d, .str r, t, hv, hv', h => by
        cases t with
        | str r' =>
            simp only [Sig2.subst, Sig2.str.injEq] at h
            obtain ⟨E, hE, k⟩ := Row2.structEqs_complete σ hσ d r r' hv hv' h
            exact ⟨E, by simp [Sig2.structEqs, hE], k⟩
        | _ => simp [Sig2.subst] at h
    | d, .rcomp r, t, hv, hv', h => by
        cases t with
        | rcomp r' =>
            simp only [Sig2.subst, Sig2.rcomp.injEq] at h
            obtain ⟨E, hE, k⟩ := Row2.structEqs_complete σ hσ d r r' hv hv' h
            exact ⟨E, by simp [Sig2.structEqs, hE], k⟩
        | _ => simp [Sig2.subst] at h
    | d, .fct ks s x, t, hv, hv', h => by
        cases t with
        | fct ks' s' x' =>
            simp only [Sig2.subst, Sig2.fct.injEq] at h
            obtain ⟨rfl, h₁, h₂⟩ := h
            rw [Sig2.subst_ext (Subst2.lift_lift σ d _), Sig2.subst_ext (Subst2.lift_lift σ d _)] at h₁
            rw [ASig2.subst_ext (Subst2.lift_lift σ d _),
              ASig2.subst_ext (Subst2.lift_lift σ d _)] at h₂
            have g := Sig2.vars_lift (σ := σ) (d := d) (k := ks.length) hv
            have g' := Sig2.vars_lift (σ := σ) (d := d) (k := ks.length) hv'
            obtain ⟨E₁, e₁, k₁⟩ := Sig2.structEqs_complete σ hσ _ s s'
              (fun j hj => g j (by simp [hj])) (fun j hj => g' j (by simp [hj])) h₁
            obtain ⟨E₂, e₂, k₂⟩ := ASig2.structEqs_complete σ hσ _ x x'
              (fun j hj => g j (by simp [hj])) (fun j hj => g' j (by simp [hj])) h₂
            exact ⟨E₁ ++ E₂, by simp [Sig2.structEqs, e₁, e₂], DHolds.append.mpr ⟨k₁, k₂⟩⟩
        | _ => simp [Sig2.subst] at h
  theorem ASig2.structEqs_complete (σ : Subst2) (hσ : σ.RowInj) : ∀ (d : Nat) (x y : ASig2),
      (∀ j ∈ x.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      (∀ j ∈ y.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      x.subst (σ.lift d) = y.subst (σ.lift d) → ∃ E, ASig2.structEqs d x y = some E ∧ DHolds σ.ty E
    | d, .ex ks s, .ex ks' s', hv, hv', h => by
        simp only [ASig2.subst, ASig2.ex.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [Sig2.subst_ext (Subst2.lift_lift σ d _), Sig2.subst_ext (Subst2.lift_lift σ d _)] at h
        obtain ⟨E, e, k⟩ := Sig2.structEqs_complete σ hσ _ s s'
          (Sig2.vars_lift (σ := σ) (d := d) hv) (Sig2.vars_lift (σ := σ) (d := d) hv') h
        exact ⟨E, by simp [ASig2.structEqs, e], k⟩
  theorem Row2.structEqs_complete (σ : Subst2) (hσ : σ.RowInj) : ∀ (d : Nat) (r r' : Row2),
      (∀ j ∈ r.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      (∀ j ∈ r'.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      r.subst (σ.lift d) = r'.subst (σ.lift d) → ∃ E, Row2.structEqs d r r' = some E ∧ DHolds σ.ty E
    | _, .nil, .nil, _, _, _ => ⟨[], by simp [Row2.structEqs], DHolds.nil _⟩
    | d, .cons l s r, .cons l' s' r', hv, hv', h => by
        simp only [Row2.subst, Row2.cons.injEq] at h
        obtain ⟨rfl, h₁, h₂⟩ := h
        obtain ⟨E₁, e₁, k₁⟩ := Sig2.structEqs_complete σ hσ d s s'
          (fun j hj => hv j (by simp [Row2.rowFv, hj])) (fun j hj => hv' j (by simp [Row2.rowFv, hj])) h₁
        obtain ⟨E₂, e₂, k₂⟩ := Row2.structEqs_complete σ hσ d r r'
          (fun j hj => hv j (by simp [Row2.rowFv, hj])) (fun j hj => hv' j (by simp [Row2.rowFv, hj])) h₂
        exact ⟨E₁ ++ E₂, by simp [Row2.structEqs, e₁, e₂], DHolds.append.mpr ⟨k₁, k₂⟩⟩
    | d, .tail t, .tail t', hv, hv', h => by
        simp only [Row2.subst, Row2.tail.injEq] at h
        obtain ⟨E, e, k⟩ := Tail2.structEqs_complete σ hσ d t t' hv hv' h
        exact ⟨E, by simp [Row2.structEqs, e], k⟩
    | _, .nil, .cons _ _ _, _, _, h | _, .cons _ _ _, .nil, _, _, h
    | _, .cons _ _ _, .tail _, _, _, h | _, .tail _, .cons _ _ _, _, _, h => by
        simp [Row2.subst] at h
    | d, .nil, .tail t, _, hv', h => by
        cases t with
        | var j =>
            obtain ⟨m, hm⟩ := hv' j (by simp [Row2.rowFv, Tail2.rowFv])
            simp [Row2.subst, Tail2.subst, hm] at h
        | nest _ => simp [Row2.subst, Tail2.subst] at h
    | d, .tail t, .nil, hv, _, h => by
        cases t with
        | var j =>
            obtain ⟨m, hm⟩ := hv j (by simp [Row2.rowFv, Tail2.rowFv])
            simp [Row2.subst, Tail2.subst, hm] at h
        | nest _ => simp [Row2.subst, Tail2.subst] at h
  theorem Tail2.structEqs_complete (σ : Subst2) (hσ : σ.RowInj) : ∀ (d : Nat) (t t' : Tail2),
      (∀ j ∈ t.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      (∀ j ∈ t'.rowFv, ∃ m, (σ.lift d).row j = .var m) →
      t.subst (σ.lift d) = t'.subst (σ.lift d) → ∃ E, Tail2.structEqs d t t' = some E ∧ DHolds σ.ty E
    | d, .var j, t', hv, hv', h => by
        obtain ⟨m, hm⟩ := hv j (by simp [Tail2.rowFv])
        cases t' with
        | var j' =>
            simp only [Tail2.subst] at h
            rw [hm] at h
            have := (hσ.lift d) j j' m hm h.symm
            subst this
            exact ⟨[], by simp [Tail2.structEqs], DHolds.nil _⟩
        | nest r => simp only [Tail2.subst, hm] at h; cases h
    | d, .nest r, t', hv, hv', h => by
        cases t' with
        | nest r' =>
            simp only [Tail2.subst, Tail2.nest.injEq] at h
            obtain ⟨E, e, k⟩ := Row2.structEqs_complete σ hσ d r r' hv hv' h
            exact ⟨E, by simp [Tail2.structEqs, e], k⟩
        | var j' =>
            obtain ⟨m, hm⟩ := hv' j' (by simp [Tail2.rowFv])
            simp only [Tail2.subst, hm] at h; cases h
end

/-! ## `nf` adds no free variables -/

theorem mem_filterMap_canonMap_outer {n : Nat} {o : List Nat} {l : List Nat} {j : Nat}
    (h : j + o.length ∈ l.filterMap (canonMap n o)) : j + n ∈ l := by
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp h
  by_cases hin : i < n
  · simp only [canonMap, hin, ite_true] at e
    have := (idxOf?_spec e).1; omega
  · simp only [canonMap, hin, ite_false, Option.some.injEq] at e
    rw [show j + n = i by omega]; exact hi

theorem Sig2.fv_nfFct {ks : List Kind2} {D : Sig2} {X : ASig2} :
    (∀ j ∈ (Sig2.nfFct ks D X).tyFv, j ∈ (Sig2.fct ks D X).tyFv) ∧
      (∀ j ∈ (Sig2.nfFct ks D X).rowFv, j ∈ (Sig2.fct ks D X).rowFv) := by
  simp only [Sig2.nfFct]
  generalize nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) = o
  rw [Sig2.subst_ext (canon2_simple _ _) D, ASig2.subst_ext (canon2_simple _ _) X]
  obtain ⟨-, d₂, -, -, d₅, -⟩ := lists_simple' (canonMap ks.length o) (canonMap ks.length o) D
  obtain ⟨x₁, x₂, -⟩ := alists_simple' (canonMap ks.length o) (canonMap ks.length o) X
  have hl : (nfKinds ks o).length = o.length := nfKinds_length ks o
  constructor
  · intro j hj
    simp only [Sig2.tyFv, mem_unbind2_iff, hl, d₂, x₁, ← List.filterMap_append] at hj ⊢
    exact mem_filterMap_canonMap_outer hj
  · intro j hj
    simp only [Sig2.rowFv, mem_unbind2_iff, hl, d₅, x₂, ← List.filterMap_append] at hj ⊢
    exact mem_filterMap_canonMap_outer hj

theorem ASig2.fv_nfEx {ks : List Kind2} {D : Sig2} :
    (∀ j ∈ (ASig2.nfEx ks D).tyFv, j ∈ (ASig2.ex ks D).tyFv) ∧
      (∀ j ∈ (ASig2.nfEx ks D).rowFv, j ∈ (ASig2.ex ks D).rowFv) := by
  simp only [ASig2.nfEx]
  generalize nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv) = o
  rw [Sig2.subst_ext (canon2_simple _ _) D]
  obtain ⟨-, d₂, -, -, d₅, -⟩ := lists_simple' (canonMap ks.length o) (canonMap ks.length o) D
  have hl : (nfKinds ks o).length = o.length := nfKinds_length ks o
  constructor
  · intro j hj
    simp only [ASig2.tyFv, mem_unbind2_iff, hl, d₂] at hj ⊢
    exact mem_filterMap_canonMap_outer hj
  · intro j hj
    simp only [ASig2.rowFv, mem_unbind2_iff, hl, d₅] at hj ⊢
    exact mem_filterMap_canonMap_outer hj

theorem Row2.fv_ofFlat (fs : List (Label × Sig2)) (t : Option Nat) :
    (Row2.ofFlat fs t).tyFv = fs.flatMap (·.2.tyFv) ∧
      (Row2.ofFlat fs t).rowFv = fs.flatMap (·.2.rowFv) ++ t.toList := by
  rw [Row2.tyFv_eq, Row2.rowFv_eq, Row2.ofFlat_fields, Row2.ofFlat_tailVar]; exact ⟨rfl, rfl⟩

theorem Row2.fv_nf_rebuild (r : Row2)
    (h : ∀ p ∈ r.fields, (∀ j ∈ p.2.nf.tyFv, j ∈ p.2.tyFv) ∧ (∀ j ∈ p.2.nf.rowFv, j ∈ p.2.rowFv)) :
    (∀ j ∈ (Row2.ofFlat r.nfFields r.tailVar).tyFv, j ∈ r.tyFv) ∧
      (∀ j ∈ (Row2.ofFlat r.nfFields r.tailVar).rowFv, j ∈ r.rowFv) := by
  obtain ⟨e₁, e₂⟩ := Row2.fv_ofFlat r.nfFields r.tailVar
  rw [e₁, e₂, Row2.tyFv_eq, Row2.rowFv_eq]
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨p, hp, rfl⟩ := Row2.mem_nfFields' hq
    exact List.mem_flatMap.mpr ⟨p, hp, (h p hp).1 j hj⟩
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp hj
      obtain ⟨p, hp, rfl⟩ := Row2.mem_nfFields' hq
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, (h p hp).2 j hj⟩)
    · exact List.mem_append_right _ hj

mutual
  theorem Sig2.fv_nf : ∀ s : Sig2,
      (∀ j ∈ s.nf.tyFv, j ∈ s.tyFv) ∧ (∀ j ∈ s.nf.rowFv, j ∈ s.rowFv)
    | .val _ => ⟨fun _ h => h, fun _ h => h⟩
    | .typ _ => ⟨fun _ h => h, fun _ h => h⟩
    | .sig x => ASig2.fv_nf x
    | .str r => Row2.fv_nf_rebuild r (Row2.fv_nf r)
    | .rcomp r => Row2.fv_nf_rebuild r (Row2.fv_nf r)
    | .fct ks s x => by
        have hs := Sig2.fv_nf s
        have hx := ASig2.fv_nf x
        obtain ⟨a, b⟩ := Sig2.fv_nfFct (ks := ks) (D := s.nf) (X := x.nf)
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have := a j hj
          simp only [Sig2.tyFv, mem_unbind2_iff, List.mem_append] at this ⊢
          exact this.imp (hs.1 _) (hx.1 _)
        · have := b j hj
          simp only [Sig2.rowFv, mem_unbind2_iff, List.mem_append] at this ⊢
          exact this.imp (hs.2 _) (hx.2 _)
  theorem ASig2.fv_nf : ∀ x : ASig2,
      (∀ j ∈ x.nf.tyFv, j ∈ x.tyFv) ∧ (∀ j ∈ x.nf.rowFv, j ∈ x.rowFv)
    | .ex ks s => by
        have hs := Sig2.fv_nf s
        obtain ⟨a, b⟩ := ASig2.fv_nfEx (ks := ks) (D := s.nf)
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · have := a j hj
          simp only [ASig2.tyFv, mem_unbind2_iff] at this ⊢
          exact hs.1 _ this
        · have := b j hj
          simp only [ASig2.rowFv, mem_unbind2_iff] at this ⊢
          exact hs.2 _ this
  theorem Row2.fv_nf : ∀ r : Row2, ∀ p ∈ r.fields,
      (∀ j ∈ p.2.nf.tyFv, j ∈ p.2.tyFv) ∧ (∀ j ∈ p.2.nf.rowFv, j ∈ p.2.rowFv)
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.fv_nf s
        · exact Row2.fv_nf r p hp
    | .tail t, p, hp => Tail2.fv_nf t p hp
  theorem Tail2.fv_nf : ∀ t : Tail2, ∀ p ∈ t.fields,
      (∀ j ∈ p.2.nf.tyFv, j ∈ p.2.tyFv) ∧ (∀ j ∈ p.2.nf.rowFv, j ∈ p.2.rowFv)
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.fv_nf r p hp
end

/-! ## Flattening commutes with substitutions that rename rows -/

/-- Every row goes to a row variable. -/
def Subst2.RowVar (σ : Subst2) : Prop := ∀ j, ∃ m, σ.row j = .var m

theorem Subst2.RowVar.lift {σ : Subst2} (h : σ.RowVar) (k : Nat) : (σ.lift k).RowVar := by
  intro j
  simp only [Subst2.lift]
  split
  · exact ⟨j, rfl⟩
  · obtain ⟨m, e⟩ := h (j - k); rw [e]; exact ⟨m + k, rfl⟩

theorem Row2.ofFlat_subst_rowVar {σ : Subst2} (hσ : σ.RowVar) :
    ∀ (fs : List (Label × Sig2)) (t : Option Nat),
      (Row2.ofFlat fs t).subst σ =
        Row2.ofFlat (fs.map fun p => (p.1, p.2.subst σ)) (t.bind fun j => (σ.row j).tailVar)
  | [], none => rfl
  | [], some j => by
      obtain ⟨m, e⟩ := hσ j
      simp [Row2.ofFlat, Row2.subst, Tail2.subst, e, Tail2.tailVar]
  | (l, s) :: fs, t => by
      simp [Row2.ofFlat, Row2.subst, Row2.ofFlat_subst_rowVar hσ fs t]

theorem Row2.subst_rowVar_fields {σ : Subst2} (hσ : σ.RowVar) (r : Row2) :
    (r.subst σ).fields = r.fields.map fun p => (p.1, p.2.subst σ) := by
  rw [Row2.subst_fields]
  cases r.tailVar with
  | none => simp
  | some j => obtain ⟨m, e⟩ := hσ j; simp [e, Tail2.fields]

mutual
  theorem Sig2.flatten_rowVar {σ : Subst2} (hσ : σ.RowVar) : ∀ s : Sig2,
      (s.subst σ).flatten = s.flatten.subst σ
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp only [Sig2.subst, Sig2.flatten, ASig2.flatten_rowVar hσ x]
    | .str r => by
        simp only [Sig2.subst, Sig2.flatten, Row2.ofFlat_subst_rowVar hσ, Row2.flatFields_eq,
          Row2.subst_rowVar_fields hσ, Row2.subst_tailVar, List.map_map]
        congr 2
        exact List.map_congr_left fun p hp => by simp [Row2.flatten_rowVar hσ r p hp]
    | .rcomp r => by
        simp only [Sig2.subst, Sig2.flatten, Row2.ofFlat_subst_rowVar hσ, Row2.flatFields_eq,
          Row2.subst_rowVar_fields hσ, Row2.subst_tailVar, List.map_map]
        congr 2
        exact List.map_congr_left fun p hp => by simp [Row2.flatten_rowVar hσ r p hp]
    | .fct ks s x => by
        simp only [Sig2.subst, Sig2.flatten, Sig2.flatten_rowVar (hσ.lift _) s,
          ASig2.flatten_rowVar (hσ.lift _) x]
  theorem ASig2.flatten_rowVar {σ : Subst2} (hσ : σ.RowVar) : ∀ x : ASig2,
      (x.subst σ).flatten = x.flatten.subst σ
    | .ex ks s => by simp only [ASig2.subst, ASig2.flatten, Sig2.flatten_rowVar (hσ.lift _) s]
  theorem Row2.flatten_rowVar {σ : Subst2} (hσ : σ.RowVar) : ∀ r : Row2, ∀ p ∈ r.fields,
      (p.2.subst σ).flatten = p.2.flatten.subst σ
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_rowVar hσ s
        · exact Row2.flatten_rowVar hσ r p hp
    | .tail t, p, hp => Tail2.flatten_rowVar hσ t p hp
  theorem Tail2.flatten_rowVar {σ : Subst2} (hσ : σ.RowVar) : ∀ t : Tail2, ∀ p ∈ t.fields,
      (p.2.subst σ).flatten = p.2.flatten.subst σ
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.flatten_rowVar hσ r p hp
end

/-! ## Shared components: equivalent instances satisfy the structural equations -/

theorem Ty.WK_of_fvs {Γ : Ctx2} : ∀ t : Ty, (∀ i ∈ t.fvs, Γ[i]? = some .ty) → t.WK Γ
  | .var i, h => h i (by simp [Ty.fvs])
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, h => ⟨Ty.WK_of_fvs a fun i hi => h i (by simp [Ty.fvs, hi]),
      Ty.WK_of_fvs b fun i hi => h i (by simp [Ty.fvs, hi])⟩

theorem Tail2.shift_zero (t : Tail2) : t.shift 0 = t := by
  rw [Tail2.shift, Tail2.rename_eq_subst,
    Tail2.subst_ext (σ := Subst2.ofRen (· + 0)) (τ := Subst2.id) ⟨fun _ => rfl, fun _ => rfl⟩,
    Tail2.subst_id]

theorem Subst2.lift_zero (σ : Subst2) : (σ.lift 0).Eqv σ :=
  ⟨fun i => Subst.lift_zero σ.ty i, fun i => by simp [Subst2.lift, Tail2.shift_zero]⟩

/-- The row part of `Subst2.Ok`. -/
def Subst2.RowOk (W : Subst2) (Δ Θ : Ctx2) : Prop :=
  ∀ j L, Δ[j]? = some (.row L) →
    (∃ m, W.row j = .var m) ∧ (W.row j).WK Θ ∧ (W.row j).WF Θ ∧ (W.row j).FitsK Θ L

/-- Types that do not occur in `tys` go to `int`. -/
def Subst2.clean (W : Subst2) (tys : List Nat) : Subst2 :=
  ⟨fun i => if i ∈ tys then W.ty i else .int, W.row⟩

/-- An instance equivalent to a well-kinded signature is well-kinded and well-formed. -/
theorem Sig2.inst_wk {Δ Θ : Ctx2} {W : Subst2} {fr : Nat → Option Nat}
    (hW : W.Eqv (Subst2.tr W.ty fr)) (hrow : W.RowOk Δ Θ) {a z : Sig2}
    (wa : a.WK Δ) (fa : a.WF Δ) (wz : z.WK Θ) (h₁ : Sub2 Θ z (a.subst W))
    (h₂ : Sub2 Θ (a.subst W) z) : (a.subst W).WK Θ ∧ (a.subst W).WF Θ := by
  -- well-formed: types play no part
  have okInt : (⟨fun _ => .int, W.row⟩ : Subst2).Ok Δ Θ :=
    ⟨fun _ _ => trivial, fun j L h => ⟨(hrow j L h).2.1, (hrow j L h).2.2.1, (hrow j L h).2.2.2.1⟩⟩
  have fW : (a.subst W).WF Θ :=
    Sig2.WF_tyIrrel (σ := ⟨fun _ => .int, W.row⟩) (σ' := W) rfl a (Sig2.WF_subst okInt a wa fa)
  -- the witnesses of occurring type variables are well-kinded
  have hty : ∀ i ∈ a.tyFv, (W.ty i).WK Θ := by
    intro i hi
    refine Ty.WK_of_fvs _ fun j hj => ?_
    have hm : j ∈ (a.subst W).tyFv := by
      rw [Sig2.subst_ext hW, Sig2.tyFv_tr]; exact List.mem_flatMap.mpr ⟨i, hi, hj⟩
    exact (Sig2.WK_fv z wz).1 j (Sig2.tyFv_sub_of_eqv fW h₂ h₁ j hm)
  have hc : a.subst W = a.subst (W.clean a.tyFv) :=
    Sig2.subst_ext_fv a (fun i hi => by simp [Subst2.clean, hi]) (fun _ _ => rfl)
  have okc : (W.clean a.tyFv).Ok Δ Θ := by
    refine ⟨fun i _ => ?_, fun j L h => ⟨(hrow j L h).2.1, (hrow j L h).2.2.1, (hrow j L h).2.2.2.1⟩⟩
    simp only [Subst2.clean]
    split
    · exact hty i ‹_›
    · trivial
  exact ⟨hc ▸ Sig2.WK_subst okc a wa, fW⟩

theorem shared_eqs {Δ Θ : Ctx2} {W : Subst2} {fr : Nat → Option Nat}
    (hW : W.Eqv (Subst2.tr W.ty fr)) (hinj : W.RowInj) (hrow : W.RowOk Δ Θ) {a b z : Sig2}
    (wa : a.WK Δ) (fa : a.WF Δ) (wb : b.WK Δ) (fb : b.WF Δ) (wz : z.WK Θ)
    (h₁ : Sub2 Θ z (a.subst W)) (h₂ : Sub2 Θ (a.subst W) z)
    (h₃ : Sub2 Θ z (b.subst W)) (h₄ : Sub2 Θ (b.subst W) z) :
    ∃ E, Sig2.structEqs 0 a.nf b.nf = some E ∧ DHolds W.ty E := by
  obtain ⟨ka, ga⟩ := Sig2.inst_wk hW hrow wa fa wz h₁ h₂
  obtain ⟨kb, gb⟩ := Sig2.inst_wk hW hrow wb fb wz h₃ h₄
  have hn := Sig2.nf_canonical ka ga kb gb (Sub2.trans h₂ h₃) (Sub2.trans h₄ h₁)
  -- `nf` commutes with W, and the result is flat because W renames the rows that occur
  let W'' : Subst2 := ⟨W.ty, fun j => match W.row j with | .var m => .var m | _ => .var 0⟩
  have hv'' : W''.RowVar := by
    intro j; simp only [W'']; split <;> exact ⟨_, rfl⟩
  have rv : ∀ {s : Sig2}, s.WK Δ → ∀ j ∈ s.rowFv, ∃ m, W.row j = .var m := by
    intro s ws j hj
    obtain ⟨L, hL⟩ := (Sig2.WK_fv s ws).2 j hj
    exact (hrow j L hL).1
  have comm : ∀ {s : Sig2}, s.WK Δ → (s.subst W).nf = s.nf.subst W := by
    intro s ws
    have e₁ : s.nf.subst (Subst2.tr W.ty fr) = s.nf.subst W'' := by
      refine Sig2.subst_ext_fv _ (fun _ _ => rfl) fun j hj => ?_
      obtain ⟨m, e⟩ := rv ws j ((Sig2.fv_nf s).2 j hj)
      have := hW.2 j
      simp only [Subst2.tr] at this ⊢
      simp only [W'', e]
      rw [e] at this
      split at this <;> simp_all
    have e₂ : s.nf.subst W'' = s.nf.subst W := by
      refine Sig2.subst_ext_fv _ (fun _ _ => rfl) fun j hj => ?_
      obtain ⟨m, e⟩ := rv ws j ((Sig2.fv_nf s).2 j hj)
      simp [W'', e]
    rw [Sig2.subst_ext hW, Sig2.nf_tr, e₁, Sig2.flatten_rowVar hv'', Sig2.flatten_nf, e₂]
  rw [comm wa, comm wb] at hn
  have hn' : a.nf.subst (W.lift 0) = b.nf.subst (W.lift 0) := by
    rw [Sig2.subst_ext (Subst2.lift_zero W), Sig2.subst_ext (Subst2.lift_zero W)]; exact hn
  exact Sig2.structEqs_complete W hinj 0 _ _
    (fun j hj => by rw [(Subst2.lift_zero W).2 j]; exact rv wa j ((Sig2.fv_nf a).2 j hj))
    (fun j hj => by rw [(Subst2.lift_zero W).2 j]; exact rv wb j ((Sig2.fv_nf b).2 j hj)) hn'

/-! ## Inversion at the target -/

theorem Sub2.inv_tgt_val {Θ : Ctx2} {Z : Sig2} {t : Ty} (h : Sub2 Θ Z (.val t)) : Z = .val t := by
  obtain ⟨_, h⟩ := h; cases h; rfl

theorem Sub2.inv_tgt_typ {Θ : Ctx2} {Z : Sig2} {t : Ty} (h : Sub2 Θ Z (.typ t)) : Z = .typ t := by
  obtain ⟨_, h⟩ := h; cases h; rfl

theorem Sub2.inv_tgt_str {Θ : Ctx2} {Z : Sig2} {R : Row2} (h : Sub2 Θ Z (.str R)) :
    ∃ ra, Z = .str ra ∧ (∀ q ∈ R.fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) ∧
      ra.TailLe R := by
  obtain ⟨_, h⟩ := h
  cases h with
  | refl => exact ⟨R, rfl, fun q hq => ⟨q.2, hq, Sub2.refl _ _⟩, Row2.TailLe.refl R⟩
  | str g ht =>
      refine ⟨_, rfl, fun ⟨l, c⟩ hq => ?_, ht⟩
      obtain ⟨c₁, h₁, h₂⟩ := FSubH.inv g hq
      exact ⟨c₁, h₁, _, h₂⟩

theorem Sub2.back_sig {Θ : Ctx2} {Z : Sig2} {x : ASig2} (h : Sub2 Θ Z (.sig x)) :
    Sub2 Θ (.sig x) Z := by
  obtain ⟨_, h⟩ := h
  cases h with
  | refl => exact Sub2.refl _ _
  | sig h₁ h₂ => exact Sub2.sig_of ⟨_, h₂⟩ ⟨_, h₁⟩

theorem Sub2.back_rcomp {Θ : Ctx2} {Z : Sig2} {r : Row2} (h : Sub2 Θ Z (.rcomp r)) :
    Sub2 Θ (.rcomp r) Z := by
  obtain ⟨_, h⟩ := h
  cases h with
  | refl => exact Sub2.refl _ _
  | rcomp h₁ h₂ => exact Sub2.rcomp_of ⟨_, h₂⟩ ⟨_, h₁⟩

/-! ## A common lower bound is below the meet -/

section Glb

variable {Γc Δ Θ : Ctx2} {W : Subst2} {fr : Nat → Option Nat}

theorem Tail2.fields_of_tr (hW : W.Eqv (Subst2.tr W.ty fr)) (j : Nat) : (W.row j).fields = [] := by
  rw [hW.2 j]; simp only [Subst2.tr]; split <;> rfl

mutual
  theorem Sig2.meet_glb (hW : W.Eqv (Subst2.tr W.ty fr)) (hinj : W.RowInj) (hrow : W.RowOk Δ Θ) :
      ∀ (s₁ s₂ m : Sig2) (E : List DEqn) (C : List (Sig2 × Sig2)),
        Sig2.meet Γc s₁ s₂ = some (m, E, C) → s₁.WK Δ → s₁.WF Δ → s₂.WK Δ → s₂.WF Δ →
        ∀ Z : Sig2, Z.WK Θ → Z.WF Θ → Sub2 Θ Z (s₁.subst W) → Sub2 Θ Z (s₂.subst W) →
        DHolds W.ty E ∧ Sub2 Θ Z (m.subst W)
    | .val a, .val b, m, E, C, h, _, _, _, _, Z, _, _, z₁, z₂ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Sig2.subst] at z₁ z₂
        have e := (Sub2.inv_tgt_val z₁).symm.trans (Sub2.inv_tgt_val z₂)
        simp only [Sig2.val.injEq] at e
        exact ⟨DHolds.single0.mpr e, z₁⟩
    | .typ a, .typ b, m, E, C, h, _, _, _, _, Z, _, _, z₁, z₂ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Sig2.subst] at z₁ z₂
        have e := (Sub2.inv_tgt_typ z₁).symm.trans (Sub2.inv_tgt_typ z₂)
        simp only [Sig2.typ.injEq] at e
        exact ⟨DHolds.single0.mpr e, z₁⟩
    | .sig x, .sig y, m, E, C, h, w₁, f₁, w₂, f₂, Z, wz, fz, z₁, z₂ => by
        simp only [Sig2.meet] at h
        obtain ⟨E₀, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨E₁, e₁, k⟩ := shared_eqs hW hinj hrow w₁ f₁ w₂ f₂ wz z₁ (Sub2.back_sig z₁) z₂
          (Sub2.back_sig z₂)
        rw [e₁, Option.some.injEq] at hE
        subst hE
        exact ⟨k, z₁⟩
    | .rcomp r, .rcomp r', m, E, C, h, w₁, f₁, w₂, f₂, Z, wz, fz, z₁, z₂ => by
        simp only [Sig2.meet] at h
        obtain ⟨E₀, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨E₁, e₁, k⟩ := shared_eqs hW hinj hrow w₁ f₁ w₂ f₂ wz z₁ (Sub2.back_rcomp z₁) z₂
          (Sub2.back_rcomp z₂)
        rw [e₁, Option.some.injEq] at hE
        subst hE
        exact ⟨k, z₁⟩
    | .fct ks s x, .fct ks' s' x', m, E, C, h, _, _, _, _, Z, _, _, z₁, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨DHolds.nil _, z₁⟩
    | .str r₁, .str r₂, m, E, C, h, w₁, f₁, w₂, f₂, Z, wz, fz, z₁, z₂ => by
        simp only [Sig2.meet] at h
        split at h
        · rename_i fs E₀ C₀ hm
          obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have htl : t = none ∨ t = r₁.tailVar ∨ t = r₂.tailVar := by
            split at ht
            · simp at ht; exact .inl ht.symm
            · split at ht
              · rename_i k k' e₁ e₂ hk
                simp at ht; subst ht; exact .inr (.inl e₁.symm)
              · simp at ht
            · split at ht
              · rename_i k e₁ e₂ _
                simp at ht; subst ht; exact .inr (.inl e₁.symm)
              · simp at ht
            · split at ht
              · rename_i k e₁ e₂ _
                simp at ht; subst ht; exact .inr (.inr e₂.symm)
              · simp at ht
          simp only [Sig2.subst] at z₁ z₂
          obtain ⟨ra, rfl, g₁, t₁⟩ := Sub2.inv_tgt_str z₁
          obtain ⟨ra', e, g₂, t₂⟩ := Sub2.inv_tgt_str z₂
          simp only [Sig2.str.injEq] at e; subst e
          have kr := (Row2.WK_iff r₁ Δ).mp w₁
          have kr₂ := (Row2.WK_iff r₂ Δ).mp w₂
          have kz := (Row2.WK_iff ra Θ).mp wz
          obtain ⟨hk, hc⟩ := Row2.meetL_glb hW hinj hrow r₁ r₂ fs _ C₀ hm
            (fun p hp => ⟨kr.1 p hp, (Row2.WF_iff r₁ Δ).mp f₁.2.2 p hp⟩)
            (fun p hp => ⟨kr₂.1 p hp, (Row2.WF_iff r₂ Δ).mp f₂.2.2 p hp⟩) f₂.1.1 ra fz.1.1
            (fun p hp => ⟨kz.1 p hp, (Row2.WF_iff ra Θ).mp fz.2.2 p hp⟩) g₁ g₂
          refine ⟨hk, ?_⟩
          simp only [Sig2.subst]
          refine Sub2.str_of (fun q hq => ?_) ?_
          · rw [Row2.subst_fields, Row2.ofFlat_fields, Row2.ofFlat_tailVar] at hq
            have hq' : q ∈ (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)).map
                (fun p => (p.1, p.2.subst W)) := by
              rcases List.mem_append.mp hq with hq | hq
              · exact hq
              · cases t with
                | none => simp at hq
                | some j => simp [Tail2.fields_of_tr hW j] at hq
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq'
            rcases List.mem_append.mp hp with hp | hp
            · exact hc p hp
            · exact g₂ _ (Row2.mem_subst_fields (List.mem_filter.mp hp).1)
          · unfold Row2.TailLe
            rw [Row2.subst_tailVar, Row2.ofFlat_tailVar]
            rcases htl with rfl | rfl | rfl
            · exact .inl rfl
            · rw [← Row2.subst_tailVar]; exact t₁
            · rw [← Row2.subst_tailVar]; exact t₂
        · cases h
    | .val _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .val _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .val _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .val _, .rcomp _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .val _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .typ _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .typ _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .typ _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .typ _, .rcomp _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .typ _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .str _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .str _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .str _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .str _, .rcomp _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .str _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .sig _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .sig _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .sig _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .sig _, .rcomp _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .sig _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .rcomp _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .rcomp _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .rcomp _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .rcomp _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .rcomp _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .fct _ _ _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .fct _ _ _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .fct _ _ _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .fct _ _ _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | .fct _ _ _, .rcomp _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by
        simp [Sig2.meet] at h
  theorem Row2.meetL_glb (hW : W.Eqv (Subst2.tr W.ty fr)) (hinj : W.RowInj) (hrow : W.RowOk Δ Θ) :
      ∀ (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (E : List DEqn) (C : List (Sig2 × Sig2)),
        Row2.meetL Γc r₁ r₂ = some (fs, E, C) →
        (∀ p ∈ r₁.fields, p.2.WK Δ ∧ p.2.WF Δ) → (∀ p ∈ r₂.fields, p.2.WK Δ ∧ p.2.WF Δ) →
        r₂.labels.Nodup → ∀ ra : Row2, ra.labels.Nodup → (∀ p ∈ ra.fields, p.2.WK Θ ∧ p.2.WF Θ) →
        (∀ q ∈ (r₁.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        (∀ q ∈ (r₂.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        DHolds W.ty E ∧ ∀ q ∈ fs, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c (q.2.subst W)
    | .nil, _, fs, E, C, h, _, _, _, _, _, _, _, _ => by
        simp only [Row2.meetL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨DHolds.nil _, fun q hq => by simp at hq⟩
    | .cons l s r, r₂, fs, E, C, h, k₁, k₂, nd₂, ra, ndz, kz, g₁, g₂ => by
        simp only [Row2.meetL] at h
        split at h
        · cases h
        · rename_i m E₀ C₀ hr
          have ih := Row2.meetL_glb hW hinj hrow r r₂ m E₀ C₀ hr
            (fun p hp => k₁ p (by simp [Row2.fields, hp])) k₂ nd₂ ra ndz kz
            (fun q hq => g₁ q (by simp [Row2.subst, Row2.fields, hq])) g₂
          obtain ⟨c₁, hc₁, s₁⟩ := g₁ (l, s.subst W) (by simp [Row2.subst, Row2.fields])
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            refine ⟨ih.1, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨c₁, hc₁, s₁⟩
            · exact ih.2 q hq
          · rename_i s' hl
            split at h
            · rename_i ms E' C' hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hs' : (l, s') ∈ r₂.fields := List.mem_of_lookup hl
              obtain ⟨c₂, hc₂, s₂⟩ := g₂ (l, s'.subst W) (Row2.mem_subst_fields hs')
              have e := Row2.mem_unique ndz hc₁ hc₂
              subst e
              obtain ⟨kc, fc⟩ := kz _ hc₁
              obtain ⟨d, z⟩ := Sig2.meet_glb hW hinj hrow s s' ms E' C' hms
                (k₁ (l, s) (by simp [Row2.fields])).1 (k₁ (l, s) (by simp [Row2.fields])).2
                (k₂ _ hs').1 (k₂ _ hs').2 c₁ kc fc s₁ s₂
              refine ⟨DHolds.append.mpr ⟨d, ih.1⟩, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨c₁, hc₁, z⟩
              · exact ih.2 q hq
            · cases h
    | .tail (.var _), _, fs, E, C, h, _, _, _, _, _, _, _, _ => by
        simp only [Row2.meetL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨DHolds.nil _, fun q hq => by simp at hq⟩
    | .tail (.nest r), r₂, fs, E, C, h, k₁, k₂, nd₂, ra, ndz, kz, g₁, g₂ => by
        simp only [Row2.meetL] at h
        exact Row2.meetL_glb hW hinj hrow r r₂ fs E C h k₁ k₂ nd₂ ra ndz kz g₁ g₂
end

end Glb

/-! ## J2 -/

theorem Kind2.allTy_append {ks ks' : List Kind2} (h : Kind2.allTy ks = true)
    (h' : Kind2.allTy ks' = true) : Kind2.allTy (ks ++ ks') = true := by
  simp only [Kind2.allTy, List.all_append, Bool.and_eq_true] at h h' ⊢; exact ⟨h, h'⟩

/-- With a prefix of type variables only, the row variables of a well-kinded body are outer. -/
theorem rowFv_outer {Γ : Ctx2} {ks : List Kind2} (hty : Kind2.allTy ks = true) {s : Sig2}
    (w : s.WK (ks ++ Γ)) : ∀ j ∈ s.rowFv, ks.length ≤ j := by
  intro j hj
  obtain ⟨L, hL⟩ := (Sig2.WK_fv s w).2 j hj
  refine Nat.not_lt.mp fun hlt => ?_
  rw [getElem?_ks hlt, Kind2.allTy_spec hty j hlt] at hL; cases hL

/-- **J2 (stage 2a).** Anything below both operands is below their join. -/
theorem ASig2.join_glb {Γ : Ctx2} {x y z Ξ : ASig2} (wx : x.WK Γ) (fx : x.WF Γ) (wy : y.WK Γ)
    (fy : y.WF Γ) (wΞ : Ξ.WK Γ) (fΞ : Ξ.WF Γ) (h₁ : ASub2 Γ Ξ x) (h₂ : ASub2 Γ Ξ y)
    (h : ASig2.join Γ x y = some z) : ASub2 Γ Ξ z := by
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
        · simp only [Option.some.injEq] at h
          subst h
          obtain ⟨kZ, Z⟩ := Ξ
          obtain ⟨n₁, h₁⟩ := h₁
          obtain ⟨n₂, h₂⟩ := h₂
          obtain ⟨_, ts₁, rs₁, -, -, g₁⟩ := ASubH.inv_ex' h₁
          obtain ⟨_, ts₂, rs₂, -, -, g₂⟩ := ASubH.inv_ex' h₂
          have hN : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
          -- the combined witness
          let ρ : Nat → Ty := fun i => if i < ks₂.length then ts₂ i else ts₁ (i - ks₂.length)
          let W := Subst2.inst (ks₂ ++ ks₁).length kZ.length ρ (fun _ => .nest .nil)
          let fr : Nat → Option Nat := fun i =>
            if i < (ks₂ ++ ks₁).length then none else some (i - (ks₂ ++ ks₁).length + kZ.length)
          have hW : W.Eqv (Subst2.tr W.ty fr) := by
            refine ⟨fun _ => rfl, fun i => ?_⟩
            simp only [W, fr, Subst2.inst, Subst2.tr]
            split <;> rfl
          have hinj : W.RowInj := by
            intro j j' m e e'
            simp only [W, Subst2.inst] at e e'
            split at e
            · cases e
            · split at e'
              · cases e'
              · simp only [Tail2.var.injEq] at e e'; omega
          have hrow : W.RowOk (ks₂ ++ ks₁ ++ Γ) (kZ ++ Γ) := by
            intro j L hj
            have hjN : (ks₂ ++ ks₁).length ≤ j := by
              refine Nat.not_lt.mp fun hlt => ?_
              rw [getElem?_ks hlt, Kind2.allTy_spec (Kind2.allTy_append hty.2 hty.1) j hlt] at hj
              cases hj
            have hk : (kZ ++ Γ)[j - (ks₂ ++ ks₁).length + kZ.length]? = some (.row L) := by
              rw [List.getElem?_append_right (by omega)]
              rw [List.getElem?_append_right hjN] at hj
              simpa using hj
            simp only [W, Subst2.inst, show ¬ j < (ks₂ ++ ks₁).length by omega, ite_false]
            exact ⟨⟨_, rfl⟩, ⟨L, hk⟩, trivial, Tail2.var_fitsK hk⟩
          -- the operands under the combined witness
          have e₁ : (Sig2.str r₁).subst (Subst2.inst ks₁.length kZ.length ts₁ rs₁) =
              (Sig2.str (ASig2.left ks₂.length r₁)).subst W := by
            show _ = ((Sig2.str r₁).rename (· + ks₂.length)).subst W
            rw [Sig2.subst_rename]
            refine Sig2.subst_ext_fv _ (fun i _ => ?_) (fun j hj => ?_)
            · simp only [Subst2.inst, Subst2.precomp, W, ρ, hN]
              by_cases hi : i < ks₁.length
              · simp [hi, show i + ks₂.length < ks₂.length + ks₁.length by omega,
                  show ¬ i + ks₂.length < ks₂.length by omega]
              · simp [hi, show ¬ i + ks₂.length < ks₂.length + ks₁.length by omega]; omega
            · have := rowFv_outer hty.1 wx j hj
              simp only [Subst2.inst, Subst2.precomp, W, hN, show ¬ j < ks₁.length by omega,
                show ¬ j + ks₂.length < ks₂.length + ks₁.length by omega, ite_false]
              congr 1; omega
          have e₂ : (Sig2.str r₂).subst (Subst2.inst ks₂.length kZ.length ts₂ rs₂) =
              (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).subst W := by
            show _ = ((Sig2.str r₂).rename (Ren.lift (· + ks₁.length) ks₂.length)).subst W
            rw [Sig2.subst_rename]
            refine Sig2.subst_ext_fv _ (fun i _ => ?_) (fun j hj => ?_)
            · simp only [Subst2.inst, Subst2.precomp, W, ρ, hN, Ren.lift]
              by_cases hi : i < ks₂.length
              · simp [hi, show i < ks₂.length + ks₁.length by omega]
              · simp [hi, show ¬ i - ks₂.length + ks₁.length + ks₂.length < ks₂.length + ks₁.length
                  by omega]; omega
            · have := rowFv_outer hty.2 wy j hj
              simp only [Subst2.inst, Subst2.precomp, W, hN, Ren.lift,
                show ¬ j < ks₂.length by omega, ite_false,
                show ¬ j - ks₂.length + ks₁.length + ks₂.length < ks₂.length + ks₁.length by omega]
              congr 1; omega
          have wl : (Sig2.str (ASig2.left ks₂.length r₁)).WK (ks₂ ++ ks₁ ++ Γ) := by
            have := Sig2.WK_rename (Ctx2.RenOk.shift (ks₁ ++ Γ) ks₂) (.str r₁) wx
            rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.left] using this
          have wr : (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).WK (ks₂ ++ ks₁ ++ Γ) := by
            have := Sig2.WK_rename ((Ctx2.RenOk.shift Γ ks₁).lift ks₂) (.str r₂) wy
            rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.right] using this
          obtain ⟨d, zz⟩ := Sig2.meet_glb hW hinj hrow _ _ m E C hm wl (ASig2.left_wf fx.2) wr
            (ASig2.right_wf fy.2) Z wΞ fΞ.2 ⟨_, e₁ ▸ g₁⟩ ⟨_, e₂ ▸ g₂⟩
          have spec := unifyD_spec hθ
          have hm' : m.subst W = (m.subst (Subst2.ofTy θ)).subst W := by
            rw [Sig2.subst_comp]
            exact Sig2.subst_ext (σ := W) (τ := (Subst2.ofTy θ).comp W)
              ⟨fun i => (spec.mgu _ d i).symm, fun _ => rfl⟩ m
          refine ASub2.trans ?_ (ASig2.nf_eqv _ Γ).1
          refine ASub2.ex_of ρ (fun _ => .nest .nil)
            (WitFits.of_allTy (Kind2.allTy_append hty.2 hty.1)) ?_
          rw [← hm']; exact zz
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## J3: a common lower bound makes the meet and the unification succeed -/

/-- The head constructor. -/
def Sig2.tag : Sig2 → Nat
  | .val _ => 0
  | .typ _ => 1
  | .sig _ => 2
  | .str _ => 3
  | .rcomp _ => 4
  | .fct _ _ _ => 5

theorem Sub2.tag_eq {Θ : Ctx2} {a b : Sig2} (h : Sub2 Θ a b) : a.tag = b.tag := by
  obtain ⟨_, h⟩ := h
  cases h <;> rfl

theorem Sig2.tag_subst (σ : Subst2) : ∀ s : Sig2, (s.subst σ).tag = s.tag
  | .val _ => rfl
  | .typ _ => rfl
  | .sig _ => rfl
  | .str _ => rfl
  | .rcomp _ => rfl
  | .fct _ _ _ => rfl

theorem Row2.labels_sub_of_cover {Θ : Ctx2} {W : Subst2} {r ra : Row2}
    (g : ∀ q ∈ (r.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) :
    ∀ l ∈ r.labels, l ∈ ra.labels := by
  intro l hl
  obtain ⟨⟨l', c⟩, hc, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c', hc', -⟩ := g _ (Row2.mem_subst_fields hc)
  exact List.mem_map.mpr ⟨_, hc', rfl⟩

section Defined

variable {Δ Θ : Ctx2} {W : Subst2} {fr : Nat → Option Nat}

/-- The tail of a record under `W`, when the lower bound's tail must match it. -/
theorem tail_image (hrow : W.RowOk Δ Θ) {r ra : Row2} (w : (Sig2.str r).WK Δ)
    (t : ra.TailLe (r.subst W)) {k : Nat} (hk : r.tailVar = some k) :
    ∃ k', W.row k = .var k' ∧ ra.tailVar = some k' := by
  obtain ⟨L, hL⟩ := ((Row2.WK_iff r Δ).mp w).2 k hk
  obtain ⟨⟨k', e⟩, -⟩ := hrow k L hL
  refine ⟨k', e, ?_⟩
  have : (r.subst W).tailVar = some k' := by
    rw [Row2.subst_tailVar, hk]; simp [e, Tail2.tailVar]
  rcases t with t | t
  · rw [this] at t; cases t
  · rw [this] at t; exact t.symm

mutual
  theorem Sig2.meet_defined (hW : W.Eqv (Subst2.tr W.ty fr)) (hinj : W.RowInj)
      (hrow : W.RowOk Δ Θ) (hctx : ∀ k k', W.row k = .var k' → Θ[k']? = Δ[k]?) :
      ∀ (s₁ s₂ : Sig2), s₁.WK Δ → s₁.WF Δ → s₂.WK Δ → s₂.WF Δ →
        ∀ Z : Sig2, Z.WK Θ → Z.WF Θ → Sub2 Θ Z (s₁.subst W) → Sub2 Θ Z (s₂.subst W) →
        ∃ m E C, Sig2.meet Δ s₁ s₂ = some (m, E, C)
    | s₁, s₂, w₁, f₁, w₂, f₂, Z, wz, fz, z₁, z₂ => by
        have t₁ := (Sub2.tag_eq z₁).trans (Sig2.tag_subst W s₁)
        have t₂ := (Sub2.tag_eq z₂).trans (Sig2.tag_subst W s₂)
        cases s₁ <;> cases s₂ <;> simp only [Sig2.tag] at t₁ t₂ <;> (try omega)
        · exact ⟨_, _, _, rfl⟩
        · exact ⟨_, _, _, rfl⟩
        · rename_i x y
          obtain ⟨E, e, -⟩ := shared_eqs hW hinj hrow w₁ f₁ w₂ f₂ wz z₁ (Sub2.back_sig z₁) z₂
            (Sub2.back_sig z₂)
          exact ⟨_, _, _, by simp only [Sig2.meet, e, Option.map_some]; rfl⟩
        · rename_i r₁ r₂
          simp only [Sig2.subst] at z₁ z₂
          obtain ⟨ra, rfl, g₁, tl₁⟩ := Sub2.inv_tgt_str z₁
          obtain ⟨ra', e, g₂, tl₂⟩ := Sub2.inv_tgt_str z₂
          simp only [Sig2.str.injEq] at e; subst e
          have kr := (Row2.WK_iff r₁ Δ).mp w₁
          have kr₂ := (Row2.WK_iff r₂ Δ).mp w₂
          have kz := (Row2.WK_iff ra Θ).mp wz
          obtain ⟨fs, E, C, hm⟩ := Row2.meetL_defined hW hinj hrow hctx r₁ r₂
            (fun p hp => ⟨kr.1 p hp, (Row2.WF_iff r₁ Δ).mp f₁.2.2 p hp⟩)
            (fun p hp => ⟨kr₂.1 p hp, (Row2.WF_iff r₂ Δ).mp f₂.2.2 p hp⟩) f₂.1.1 ra fz.1.1
            (fun p hp => ⟨kz.1 p hp, (Row2.WF_iff ra Θ).mp fz.2.2 p hp⟩) g₁ g₂
          have s₁ := Row2.labels_sub_of_cover g₁
          have s₂ := Row2.labels_sub_of_cover g₂
          -- the lacks checks hold in Δ because they hold for the lower bound in Θ
          have lk : ∀ k L, (∃ k', W.row k = .var k' ∧ ra.tailVar = some k') →
              (∀ l ∈ L, l ∈ ra.labels) → Δ.lacksB k L = true := by
            rintro k L ⟨k', e, hk'⟩ hL
            obtain ⟨L', h', hsub⟩ := fz.2.1 k' hk'
            exact Ctx2.lacksB_complete ⟨L', by rw [← hctx k k' e]; exact h',
              fun l hl => hsub l (hL l hl)⟩
          simp only [Sig2.meet, hm]
          cases e₁ : r₁.tailVar <;> cases e₂ : r₂.tailVar
          · exact ⟨_, _, _, rfl⟩
          · rename_i k
            have := lk k (r₁.labels.filter (· ∉ r₂.labels)) (tail_image hrow w₂ tl₂ e₂)
              (fun l hl => s₁ l (List.mem_filter.mp hl).1)
            dsimp only
            rw [if_pos (by simpa using this)]
            exact ⟨_, _, _, rfl⟩
          · rename_i k
            have := lk k (r₂.labels.filter (· ∉ r₁.labels)) (tail_image hrow w₁ tl₁ e₁)
              (fun l hl => s₂ l (List.mem_filter.mp hl).1)
            dsimp only
            rw [if_pos (by simpa using this)]
            exact ⟨_, _, _, rfl⟩
          · rename_i k k'
            obtain ⟨j, ej, hj⟩ := tail_image hrow w₁ tl₁ e₁
            obtain ⟨j', ej', hj'⟩ := tail_image hrow w₂ tl₂ e₂
            rw [hj] at hj'; cases hj'
            have hkk := hinj k k' j ej ej'
            subst hkk
            have := lk k (r₁.labels.filter (· ∉ r₂.labels) ++ r₂.labels.filter (· ∉ r₁.labels))
              ⟨j, ej, hj⟩ (fun l hl => by
              rcases List.mem_append.mp hl with hl | hl
              · exact s₁ l (List.mem_filter.mp hl).1
              · exact s₂ l (List.mem_filter.mp hl).1)
            dsimp only
            rw [if_pos (by simpa using this)]
            exact ⟨_, _, _, rfl⟩
        · rename_i r r'
          obtain ⟨E, e, -⟩ := shared_eqs hW hinj hrow w₁ f₁ w₂ f₂ wz z₁ (Sub2.back_rcomp z₁) z₂
            (Sub2.back_rcomp z₂)
          exact ⟨_, _, _, by simp only [Sig2.meet, e, Option.map_some]; rfl⟩
        · exact ⟨_, _, _, rfl⟩
  theorem Row2.meetL_defined (hW : W.Eqv (Subst2.tr W.ty fr)) (hinj : W.RowInj)
      (hrow : W.RowOk Δ Θ) (hctx : ∀ k k', W.row k = .var k' → Θ[k']? = Δ[k]?) :
      ∀ (r₁ r₂ : Row2),
        (∀ p ∈ r₁.fields, p.2.WK Δ ∧ p.2.WF Δ) → (∀ p ∈ r₂.fields, p.2.WK Δ ∧ p.2.WF Δ) →
        r₂.labels.Nodup → ∀ ra : Row2, ra.labels.Nodup → (∀ p ∈ ra.fields, p.2.WK Θ ∧ p.2.WF Θ) →
        (∀ q ∈ (r₁.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        (∀ q ∈ (r₂.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        ∃ fs E C, Row2.meetL Δ r₁ r₂ = some (fs, E, C)
    | .nil, _, _, _, _, _, _, _, _, _ => ⟨_, _, _, rfl⟩
    | .cons l s r, r₂, k₁, k₂, nd₂, ra, ndz, kz, g₁, g₂ => by
        obtain ⟨m, E₀, C₀, hr⟩ := Row2.meetL_defined hW hinj hrow hctx r r₂
          (fun p hp => k₁ p (by simp [Row2.fields, hp])) k₂ nd₂ ra ndz kz
          (fun q hq => g₁ q (by simp [Row2.subst, Row2.fields, hq])) g₂
        simp only [Row2.meetL, hr]
        cases hl : r₂.lookup l with
        | none => exact ⟨_, _, _, rfl⟩
        | some s' =>
            obtain ⟨c₁, hc₁, s₁⟩ := g₁ (l, s.subst W) (by simp [Row2.subst, Row2.fields])
            have hs' : (l, s') ∈ r₂.fields := List.mem_of_lookup hl
            obtain ⟨c₂, hc₂, s₂⟩ := g₂ (l, s'.subst W) (Row2.mem_subst_fields hs')
            have e := Row2.mem_unique ndz hc₁ hc₂
            subst e
            obtain ⟨kc, fc⟩ := kz _ hc₁
            obtain ⟨ms, E', C', hms⟩ := Sig2.meet_defined hW hinj hrow hctx s s'
              (k₁ (l, s) (by simp [Row2.fields])).1 (k₁ (l, s) (by simp [Row2.fields])).2
              (k₂ _ hs').1 (k₂ _ hs').2 c₁ kc fc s₁ s₂
            simp only [hms]
            exact ⟨_, _, _, rfl⟩
    | .tail (.var _), _, _, _, _, _, _, _, _, _ => ⟨_, _, _, rfl⟩
    | .tail (.nest r), r₂, k₁, k₂, nd₂, ra, ndz, kz, g₁, g₂ => by
        simp only [Row2.meetL]
        exact Row2.meetL_defined hW hinj hrow hctx r r₂ k₁ k₂ nd₂ ra ndz kz g₁ g₂
end

end Defined

/-- The combined witness of two lower-bound derivations, with what J2 and J3 need of it. -/
theorem join_witness {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    (hty : Kind2.allTy ks₁ = true ∧ Kind2.allTy ks₂ = true)
    (wx : (ASig2.ex ks₁ (.str r₁)).WK Γ) (wy : (ASig2.ex ks₂ (.str r₂)).WK Γ)
    (h₁ : ASub2 Γ (.ex kZ Z) (.ex ks₁ (.str r₁))) (h₂ : ASub2 Γ (.ex kZ Z) (.ex ks₂ (.str r₂))) :
    ∃ (ρ : Nat → Ty) (fr : Nat → Option Nat),
      let W := Subst2.inst (ks₂ ++ ks₁).length kZ.length ρ (fun _ => .nest .nil)
      W.Eqv (Subst2.tr W.ty fr) ∧ W.RowInj ∧ W.RowOk (ks₂ ++ ks₁ ++ Γ) (kZ ++ Γ) ∧
      (∀ k k', W.row k = .var k' → (kZ ++ Γ)[k']? = (ks₂ ++ ks₁ ++ Γ)[k]?) ∧
      Sub2 (kZ ++ Γ) Z ((Sig2.str (ASig2.left ks₂.length r₁)).subst W) ∧
      Sub2 (kZ ++ Γ) Z ((Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).subst W) := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  obtain ⟨_, ts₁, rs₁, -, -, g₁⟩ := ASubH.inv_ex' h₁
  obtain ⟨_, ts₂, rs₂, -, -, g₂⟩ := ASubH.inv_ex' h₂
  have hN : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
  refine ⟨fun i => if i < ks₂.length then ts₂ i else ts₁ (i - ks₂.length),
    fun i => if i < (ks₂ ++ ks₁).length then none else some (i - (ks₂ ++ ks₁).length + kZ.length),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun i => ?_⟩
    simp only [Subst2.inst, Subst2.tr]
    split <;> rfl
  · intro j j' m e e'
    simp only [Subst2.inst] at e e'
    split at e
    · cases e
    · split at e'
      · cases e'
      · simp only [Tail2.var.injEq] at e e'; omega
  · intro j L hj
    have hjN : (ks₂ ++ ks₁).length ≤ j := by
      refine Nat.not_lt.mp fun hlt => ?_
      rw [getElem?_ks hlt, Kind2.allTy_spec (Kind2.allTy_append hty.2 hty.1) j hlt] at hj
      cases hj
    have hk : (kZ ++ Γ)[j - (ks₂ ++ ks₁).length + kZ.length]? = some (.row L) := by
      rw [List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_right hjN] at hj
      simpa using hj
    simp only [Subst2.inst, show ¬ j < (ks₂ ++ ks₁).length by omega, ite_false]
    exact ⟨⟨_, rfl⟩, ⟨L, hk⟩, trivial, Tail2.var_fitsK hk⟩
  · intro k k' e
    simp only [Subst2.inst] at e
    split at e
    · cases e
    · rename_i hk
      simp only [Tail2.var.injEq] at e
      subst e
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      congr 1; omega
  · have e₁ : (Sig2.str r₁).subst (Subst2.inst ks₁.length kZ.length ts₁ rs₁) =
        (Sig2.str (ASig2.left ks₂.length r₁)).subst
          (Subst2.inst (ks₂ ++ ks₁).length kZ.length
            (fun i => if i < ks₂.length then ts₂ i else ts₁ (i - ks₂.length)) (fun _ => .nest .nil)) := by
      show _ = ((Sig2.str r₁).rename (· + ks₂.length)).subst _
      rw [Sig2.subst_rename]
      refine Sig2.subst_ext_fv _ (fun i _ => ?_) (fun j hj => ?_)
      · simp only [Subst2.inst, Subst2.precomp, hN]
        by_cases hi : i < ks₁.length
        · simp [hi, show i + ks₂.length < ks₂.length + ks₁.length by omega,
            show ¬ i + ks₂.length < ks₂.length by omega]
        · simp [hi, show ¬ i + ks₂.length < ks₂.length + ks₁.length by omega]; omega
      · have := rowFv_outer hty.1 wx j hj
        simp only [Subst2.inst, Subst2.precomp, hN, show ¬ j < ks₁.length by omega,
          show ¬ j + ks₂.length < ks₂.length + ks₁.length by omega, ite_false]
        congr 1; omega
    exact ⟨_, e₁ ▸ g₁⟩
  · have e₂ : (Sig2.str r₂).subst (Subst2.inst ks₂.length kZ.length ts₂ rs₂) =
        (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).subst
          (Subst2.inst (ks₂ ++ ks₁).length kZ.length
            (fun i => if i < ks₂.length then ts₂ i else ts₁ (i - ks₂.length)) (fun _ => .nest .nil)) := by
      show _ = ((Sig2.str r₂).rename (Ren.lift (· + ks₁.length) ks₂.length)).subst _
      rw [Sig2.subst_rename]
      refine Sig2.subst_ext_fv _ (fun i _ => ?_) (fun j hj => ?_)
      · simp only [Subst2.inst, Subst2.precomp, hN, Ren.lift]
        by_cases hi : i < ks₂.length
        · simp [hi, show i < ks₂.length + ks₁.length by omega]
        · simp [hi, show ¬ i - ks₂.length + ks₁.length + ks₂.length < ks₂.length + ks₁.length
            by omega]; omega
      · have := rowFv_outer hty.2 wy j hj
        simp only [Subst2.inst, Subst2.precomp, hN, Ren.lift,
          show ¬ j < ks₂.length by omega, ite_false,
          show ¬ j - ks₂.length + ks₁.length + ks₂.length < ks₂.length + ks₁.length by omega]
        congr 1; omega
    exact ⟨_, e₂ ▸ g₂⟩

/-- **J3 (stage 2a).** If some `Ξ` is below both operands, the meet and the unification succeed,
and the join is then defined exactly when the shared functor components have equal normal forms
under the computed solution θ. In particular, without shared functor components the join is
defined whenever a common lower bound exists. -/
theorem ASig2.join_defined {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {Ξ : ASig2}
    (hty : Kind2.allTy ks₁ = true ∧ Kind2.allTy ks₂ = true)
    (wx : (ASig2.ex ks₁ (.str r₁)).WK Γ) (fx : (ASig2.ex ks₁ (.str r₁)).WF Γ)
    (wy : (ASig2.ex ks₂ (.str r₂)).WK Γ) (fy : (ASig2.ex ks₂ (.str r₂)).WF Γ)
    (wΞ : Ξ.WK Γ) (fΞ : Ξ.WF Γ)
    (h₁ : ASub2 Γ Ξ (.ex ks₁ (.str r₁))) (h₂ : ASub2 Γ Ξ (.ex ks₂ (.str r₂))) :
    ∃ m E C θ, Sig2.meet (ks₂ ++ ks₁ ++ Γ) (.str (ASig2.left ks₂.length r₁))
        (.str (ASig2.right ks₁.length ks₂.length r₂)) = some (m, E, C) ∧
      unifyD (ks₂ ++ ks₁).length E = some θ ∧
      (ASig2.join Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) =
          some (ASig2.ex (ks₂ ++ ks₁) (m.subst (Subst2.ofTy θ))).nf ↔
        ∀ p ∈ C, (p.1.subst (Subst2.ofTy θ)).nf = (p.2.subst (Subst2.ofTy θ)).nf) := by
  obtain ⟨kZ, Z⟩ := Ξ
  obtain ⟨ρ, fr, hW, hinj, hrow, hctx, z₁, z₂⟩ := join_witness hty wx wy h₁ h₂
  have wl : (Sig2.str (ASig2.left ks₂.length r₁)).WK (ks₂ ++ ks₁ ++ Γ) := by
    have := Sig2.WK_rename (Ctx2.RenOk.shift (ks₁ ++ Γ) ks₂) (.str r₁) wx
    rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.left] using this
  have wr : (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).WK (ks₂ ++ ks₁ ++ Γ) := by
    have := Sig2.WK_rename ((Ctx2.RenOk.shift Γ ks₁).lift ks₂) (.str r₂) wy
    rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.right] using this
  obtain ⟨m, E, C, hm⟩ := Sig2.meet_defined hW hinj hrow hctx _ _ wl (ASig2.left_wf fx.2) wr
    (ASig2.right_wf fy.2) Z wΞ fΞ.2 z₁ z₂
  obtain ⟨d, -⟩ := Sig2.meet_glb hW hinj hrow _ _ m E C hm wl (ASig2.left_wf fx.2) wr
    (ASig2.right_wf fy.2) Z wΞ fΞ.2 z₁ z₂
  obtain ⟨θ, hθ⟩ := unifyD_complete (N := (ks₂ ++ ks₁).length) (c := kZ.length) d (fun j hj => by
    simp only [Subst2.inst, show ¬ j < (ks₂ ++ ks₁).length by omega, ite_false])
  refine ⟨m, E, C, θ, hm, hθ, ?_⟩
  simp only [ASig2.join, hty, Bool.and_self, ite_true, hm, hθ]
  constructor
  · intro h p hp
    split at h
    · rename_i hc
      have := List.all_eq_true.mp hc p hp
      simpa using this
    · cases h
  · intro h
    rw [if_pos]
    exact List.all_eq_true.mpr fun p hp => by simpa using h p hp

end RowModules
