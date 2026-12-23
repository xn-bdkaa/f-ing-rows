import RowModules.NormalForm2Wf
import RowModules.Match2Complete
import RowModules.Unify

/-!
# Injectivity of subtyping in the substitution (Layer 2's `Sub.inj`)

Layer 1's `Sub.inj`: `Σ[α] ≤ Σ[β]` forces `α = β` on the free variables of a well-formed Σ.
With rows this holds for type variables only. A row variable occurring as a tail can be
instantiated differently on the two sides, but only in the direction of the occurrence:
`{..ρ}[ρ := {a}] ≤ {..ρ}[ρ := ∅]`. `Sig2.inj` states exactly that, writing `t₁ ⊒ t₂`
(`Tail2.Le t₁ t₂`) for "every label of `t₂` is a label of `t₁`, and `t₂` ends in `∅` or in
`t₁`'s tail":

* every free type variable i of Σ has `α i = β i`;
* if ρ_j occurs at a positive position, `α j ⊒ β j`; at a negative one, `β j ⊒ α j`
  (an occurrence inside `[= Ξ]` or `[= r]` counts as both).

Hypotheses: Σ is well-formed (so a record's own labels are distinct and disjoint from its
tail's) and α, β respect lacks constraints. The proof is by induction on the height of the
derivation. Under a functor or `∃`, the binder's witnesses are composed into one side's
substitution, as in Layer 1's `ASub.inj`; outer variables are unaffected by them.

This is what N1 extended uses: composing the witnesses of `S ≤ S'` and `S' ≤ S` gives `u` with
`Σ ≤ Σ[u]`, so `u` fixes the type variables and, at a root, sends each row variable to a row
with no fields ending in `∅` or in itself.
-/

namespace RowModules

/-! ## Inversion -/

theorem SubH.inv_val' {Γ : Ctx2} {n : Nat} {a b : Ty} (h : SubH Γ n (.val a) (.val b)) : a = b := by
  cases h; rfl

theorem SubH.inv_typ' {Γ : Ctx2} {n : Nat} {a b : Ty} (h : SubH Γ n (.typ a) (.typ b)) : a = b := by
  cases h; rfl

theorem SubH.inv_str' {Γ : Ctx2} {n : Nat} {r₁ r₂ : Row2} (h : SubH Γ n (.str r₁) (.str r₂)) :
    r₁ = r₂ ∨ ∃ m, n = m + 1 ∧ FSubH Γ m r₁ r₂.fields ∧ r₁.TailLe r₂ := by
  cases h with
  | refl => exact .inl rfl
  | str g ht => exact .inr ⟨_, rfl, g, ht⟩

theorem SubH.inv_sig' {Γ : Ctx2} {n : Nat} {x y : ASig2} (h : SubH Γ n (.sig x) (.sig y)) :
    x = y ∨ ∃ m, n = m + 1 ∧ ASubH Γ m x y ∧ ASubH Γ m y x := by
  cases h with
  | refl => exact .inl rfl
  | sig h₁ h₂ => exact .inr ⟨_, rfl, h₁, h₂⟩

theorem SubH.inv_rcomp' {Γ : Ctx2} {n : Nat} {r₁ r₂ : Row2}
    (h : SubH Γ n (.rcomp r₁) (.rcomp r₂)) :
    r₁ = r₂ ∨ ∃ m, n = m + 1 ∧ SubH Γ m (.str r₁) (.str r₂) ∧ SubH Γ m (.str r₂) (.str r₁) := by
  cases h with
  | refl => exact .inl rfl
  | rcomp h₁ h₂ => exact .inr ⟨_, rfl, h₁, h₂⟩

theorem SubH.inv_fct' {Γ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : SubH Γ n (.fct ks s x) (.fct ks' s' x')) :
    Sig2.fct ks s x = .fct ks' s' x' ∨ ∃ m ts rs, n = m + 1 ∧ WitFits (ks' ++ Γ) ks rs ∧
      SubH (ks' ++ Γ) m s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
      ASubH (ks' ++ Γ) m (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' := by
  cases h with
  | refl => exact .inl rfl
  | fct ts rs hw d c => exact .inr ⟨_, ts, rs, rfl, hw, d, c⟩

theorem ASubH.inv_ex' {Γ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2}
    (h : ASubH Γ n (.ex ks s) (.ex ks' s')) :
    ∃ m ts rs, n = m + 1 ∧ WitFits (ks ++ Γ) ks' rs ∧
      SubH (ks ++ Γ) m s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) := by
  cases h with
  | ex ts rs hw h => exact ⟨_, ts, rs, rfl, hw, h⟩

/-! ## Equal substitution instances agree on the free variables -/

theorem Ty.subst_eq_agree {σ τ : Subst} : ∀ t : Ty, t.subst σ = t.subst τ → ∀ i ∈ t.fvs, σ i = τ i
  | .var _, h, i, hi => by simp only [Ty.fvs, List.mem_singleton] at hi; subst hi; exact h
  | .int, _, _, hi => by simp [Ty.fvs] at hi
  | .base _, _, _, hi => by simp [Ty.fvs] at hi
  | .arr a b, h, i, hi => by
      simp only [Ty.subst, Ty.arr.injEq] at h
      simp only [Ty.fvs, List.mem_append] at hi
      rcases hi with hi | hi
      · exact Ty.subst_eq_agree a h.1 i hi
      · exact Ty.subst_eq_agree b h.2 i hi

theorem Tail2.shift_inj {k : Nat} {t t' : Tail2} (h : t.shift k = t'.shift k) : t = t' := by
  have back : ∀ u : Tail2, (u.shift k).rename (· - k) = u := by
    intro u
    rw [Tail2.shift, Tail2.rename_rename, Tail2.rename_eq_subst]
    rw [Tail2.subst_ext (τ := Subst2.id) ⟨fun i => by simp [Subst2.ofRen, Subst2.id],
      fun i => by simp [Subst2.ofRen, Subst2.id]⟩, Tail2.subst_id]
  rw [← back t, ← back t', h]

theorem mem_unbind2_iff {n i : Nat} {l : List Nat} : i ∈ unbind2 n l ↔ i + n ∈ l := by
  simp only [unbind2, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, e⟩
    split at e
    · cases e
    · simp only [Option.some.injEq] at e; subst e
      rwa [Nat.sub_add_cancel (by omega)]
  · intro h; exact ⟨i + n, h, by simp⟩

theorem lift_ty_outer (σ : Subst2) (k i : Nat) : (σ.lift k).ty (i + k) = (σ.ty i).shift k := by
  simp [Subst2.lift, Subst.lift, show ¬ (i + k < k) by omega]

theorem lift_row_outer (σ : Subst2) (k i : Nat) : (σ.lift k).row (i + k) = (σ.row i).shift k := by
  simp [Subst2.lift, show ¬ (i + k < k) by omega]

mutual
  theorem Sig2.subst_eq_agree {α β : Subst2} : ∀ a : Sig2, a.subst α = a.subst β →
      (∀ i ∈ a.tyFv, α.ty i = β.ty i) ∧ (∀ j ∈ a.rowFv, α.row j = β.row j)
    | .val t, h => by
        simp only [Sig2.subst, Sig2.val.injEq] at h
        exact ⟨Ty.subst_eq_agree t h, fun _ hj => by simp [Sig2.rowFv] at hj⟩
    | .typ t, h => by
        simp only [Sig2.subst, Sig2.typ.injEq] at h
        exact ⟨Ty.subst_eq_agree t h, fun _ hj => by simp [Sig2.rowFv] at hj⟩
    | .sig x, h => by
        simp only [Sig2.subst, Sig2.sig.injEq] at h
        exact ASig2.subst_eq_agree x h
    | .str r, h => by
        simp only [Sig2.subst, Sig2.str.injEq] at h
        exact Row2.subst_eq_agree r h
    | .rcomp r, h => by
        simp only [Sig2.subst, Sig2.rcomp.injEq] at h
        exact Row2.subst_eq_agree r h
    | .fct ks s x, h => by
        simp only [Sig2.subst, Sig2.fct.injEq, true_and] at h
        have a₁ := Sig2.subst_eq_agree s h.1
        have a₂ := ASig2.subst_eq_agree x h.2
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · simp only [Sig2.tyFv, mem_unbind2_iff, List.mem_append] at hi
          have e : (α.lift ks.length).ty (i + ks.length) = (β.lift ks.length).ty (i + ks.length) :=
            hi.elim (a₁.1 _) (a₂.1 _)
          rw [lift_ty_outer, lift_ty_outer] at e
          exact Ty.shift_inj e
        · simp only [Sig2.rowFv, mem_unbind2_iff, List.mem_append] at hj
          have e : (α.lift ks.length).row (j + ks.length) =
              (β.lift ks.length).row (j + ks.length) := hj.elim (a₁.2 _) (a₂.2 _)
          rw [lift_row_outer, lift_row_outer] at e
          exact Tail2.shift_inj e
  theorem ASig2.subst_eq_agree {α β : Subst2} : ∀ x : ASig2, x.subst α = x.subst β →
      (∀ i ∈ x.tyFv, α.ty i = β.ty i) ∧ (∀ j ∈ x.rowFv, α.row j = β.row j)
    | .ex ks s, h => by
        simp only [ASig2.subst, ASig2.ex.injEq, true_and] at h
        have a := Sig2.subst_eq_agree s h
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · simp only [ASig2.tyFv, mem_unbind2_iff] at hi
          have e := a.1 _ hi
          rw [lift_ty_outer, lift_ty_outer] at e
          exact Ty.shift_inj e
        · simp only [ASig2.rowFv, mem_unbind2_iff] at hj
          have e := a.2 _ hj
          rw [lift_row_outer, lift_row_outer] at e
          exact Tail2.shift_inj e
  theorem Row2.subst_eq_agree {α β : Subst2} : ∀ r : Row2, r.subst α = r.subst β →
      (∀ i ∈ r.tyFv, α.ty i = β.ty i) ∧ (∀ j ∈ r.rowFv, α.row j = β.row j)
    | .nil, _ => ⟨fun _ h => by simp [Row2.tyFv] at h, fun _ h => by simp [Row2.rowFv] at h⟩
    | .cons _ s r, h => by
        simp only [Row2.subst, Row2.cons.injEq, true_and] at h
        have a₁ := Sig2.subst_eq_agree s h.1
        have a₂ := Row2.subst_eq_agree r h.2
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · simp only [Row2.tyFv, List.mem_append] at hi
          exact hi.elim (a₁.1 _) (a₂.1 _)
        · simp only [Row2.rowFv, List.mem_append] at hj
          exact hj.elim (a₁.2 _) (a₂.2 _)
    | .tail t, h => by
        simp only [Row2.subst, Row2.tail.injEq] at h
        exact Tail2.subst_eq_agree t h
  theorem Tail2.subst_eq_agree {α β : Subst2} : ∀ t : Tail2, t.subst α = t.subst β →
      (∀ i ∈ t.tyFv, α.ty i = β.ty i) ∧ (∀ j ∈ t.rowFv, α.row j = β.row j)
    | .var k, h => ⟨fun _ hi => by simp [Tail2.tyFv] at hi, fun j hj => by
        simp only [Tail2.rowFv, List.mem_singleton] at hj; subst hj; exact h⟩
    | .nest r, h => by
        simp only [Tail2.subst, Tail2.nest.injEq] at h
        exact Row2.subst_eq_agree r h
end

/-! ## Polarity helpers -/

theorem liftP_beq (k j : Nat) : liftP k (· == j) = (· == j + k) := by
  funext i
  by_cases h : i < k
  · simp only [liftP, h, ite_true]
    symm; simp only [beq_eq_false_iff_ne]; omega
  · simp only [liftP, h, ite_false]
    simp only [Bool.beq_eq_decide_eq, decide_eq_decide]; omega

mutual
  /-- No occurrence of `P` among the tails: polarity holds trivially. -/
  theorem Sig2.pol_of_none {P : Nat → Bool} {d : Bool} :
      ∀ s : Sig2, (∀ i ∈ s.rowFv, P i = false) → s.pol P d = true
    | .val _, _ => rfl
    | .typ _, _ => rfl
    | .sig x, h => by
        simp [Sig2.pol, ASig2.pol_of_none (d := true) x h, ASig2.pol_of_none (d := false) x h]
    | .str r, h => Row2.pol_of_none r h
    | .rcomp r, h => by
        simp [Sig2.pol, Row2.pol_of_none (d := true) r h, Row2.pol_of_none (d := false) r h]
    | .fct ks s x, h => by
        have h' : ∀ i ∈ s.rowFv ++ x.rowFv, liftP ks.length P i = false := by
          intro i hi
          simp only [liftP]
          split
          · rfl
          · exact h _ (mem_unbind2_iff.mpr (by rwa [Nat.sub_add_cancel (by omega)]))
        simp [Sig2.pol, Sig2.pol_of_none s (fun i hi => h' i (by simp [hi])),
          ASig2.pol_of_none x (fun i hi => h' i (by simp [hi]))]
  theorem ASig2.pol_of_none {P : Nat → Bool} {d : Bool} :
      ∀ x : ASig2, (∀ i ∈ x.rowFv, P i = false) → x.pol P d = true
    | .ex ks s, h => by
        refine Sig2.pol_of_none s (fun i hi => ?_)
        simp only [liftP]
        split
        · rfl
        · exact h _ (mem_unbind2_iff.mpr (by rwa [Nat.sub_add_cancel (by omega)]))
  theorem Row2.pol_of_none {P : Nat → Bool} {d : Bool} :
      ∀ r : Row2, (∀ i ∈ r.rowFv, P i = false) → r.pol P d = true
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp [Row2.pol, Sig2.pol_of_none s (fun i hi => h i (by simp [Row2.rowFv, hi])),
          Row2.pol_of_none r (fun i hi => h i (by simp [Row2.rowFv, hi]))]
    | .tail t, h => Tail2.pol_of_none t h
  theorem Tail2.pol_of_none {P : Nat → Bool} {d : Bool} :
      ∀ t : Tail2, (∀ i ∈ t.rowFv, P i = false) → t.pol P d = true
    | .var j, h => by simp [Tail2.pol, h j (by simp [Tail2.rowFv])]
    | .nest r, h => Row2.pol_of_none r h
end

theorem mem_rowFv_of_pol {j : Nat} {d : Bool} {s : Sig2} (h : s.pol (· == j) d = false) :
    j ∈ s.rowFv := by
  refine Classical.byContradiction fun hn => ?_
  have := Sig2.pol_of_none (d := d) (P := (· == j)) s (fun i hi => by
    simp only [beq_eq_false_iff_ne]; rintro rfl; exact hn hi)
  rw [this] at h; cases h

theorem mem_rowFv_of_polA {j : Nat} {d : Bool} {x : ASig2} (h : x.pol (· == j) d = false) :
    j ∈ x.rowFv := by
  refine Classical.byContradiction fun hn => ?_
  have := ASig2.pol_of_none (d := d) (P := (· == j)) x (fun i hi => by
    simp only [beq_eq_false_iff_ne]; rintro rfl; exact hn hi)
  rw [this] at h; cases h

mutual
  theorem Row2.pol_false_cases {P : Nat → Bool} {d : Bool} : ∀ r : Row2, r.pol P d = false →
      (∃ p ∈ r.fields, p.2.pol P d = false) ∨ (∃ j, r.tailVar = some j ∧ P j = true ∧ d = false)
    | .nil, h => by simp [Row2.pol] at h
    | .cons l s r, h => by
        simp only [Row2.pol, Bool.and_eq_false_iff] at h
        rcases h with h | h
        · exact .inl ⟨(l, s), by simp [Row2.fields], h⟩
        · rcases Row2.pol_false_cases r h with ⟨p, hp, h⟩ | h
          · exact .inl ⟨p, by simp [Row2.fields, hp], h⟩
          · exact .inr (by simpa [Row2.tailVar] using h)
    | .tail t, h => Tail2.pol_false_cases t h
  theorem Tail2.pol_false_cases {P : Nat → Bool} {d : Bool} : ∀ t : Tail2, t.pol P d = false →
      (∃ p ∈ t.fields, p.2.pol P d = false) ∨ (∃ j, t.tailVar = some j ∧ P j = true ∧ d = false)
    | .var j, h => by
        simp only [Tail2.pol, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
        exact .inr ⟨j, rfl, h.2, h.1⟩
    | .nest r, h => Row2.pol_false_cases r h
end

mutual
  theorem Row2.mem_tyFv {i : Nat} : ∀ r : Row2, i ∈ r.tyFv → ∃ p ∈ r.fields, i ∈ p.2.tyFv
    | .nil, h => by simp [Row2.tyFv] at h
    | .cons l s r, h => by
        simp only [Row2.tyFv, List.mem_append] at h
        rcases h with h | h
        · exact ⟨(l, s), by simp [Row2.fields], h⟩
        · obtain ⟨p, hp, h⟩ := Row2.mem_tyFv r h
          exact ⟨p, by simp [Row2.fields, hp], h⟩
    | .tail t, h => Tail2.mem_tyFv t h
  theorem Tail2.mem_tyFv {i : Nat} : ∀ t : Tail2, i ∈ t.tyFv → ∃ p ∈ t.fields, i ∈ p.2.tyFv
    | .var _, h => by simp [Tail2.tyFv] at h
    | .nest r, h => Row2.mem_tyFv r h
end

/-! ## Ordering tails by their flat views -/

/-- `t₁ ⊒ t₂`: the labels of `t₂` are among `t₁`'s, and `t₂` ends in `∅` or in `t₁`'s tail. -/
def Tail2.Le (t₁ t₂ : Tail2) : Prop :=
  (∀ l ∈ t₂.labels, l ∈ t₁.labels) ∧ (t₂.tailVar = none ∨ t₂.tailVar = t₁.tailVar)

theorem Tail2.Le.refl (t : Tail2) : t.Le t := ⟨fun _ h => h, .inr rfl⟩

theorem Tail2.Le.of_shift {k : Nat} {t₁ t₂ : Tail2} (h : (t₁.shift k).Le (t₂.shift k)) :
    t₁.Le t₂ := by
  obtain ⟨hl, ht⟩ := h
  simp only [Tail2.shift, Tail2.rename_labels, Tail2.rename_tailVar] at hl ht
  refine ⟨hl, ?_⟩
  rcases ht with ht | ht
  · left; cases e : t₂.tailVar <;> simp_all
  · right
    cases e₁ : t₁.tailVar <;> cases e₂ : t₂.tailVar <;> simp_all

theorem Subst2.LOk.comp {σ τ : Subst2} {Δ Γ Θ : Ctx2} (h₁ : σ.LOk Δ Γ) (h₂ : τ.LOk Γ Θ) :
    (σ.comp τ).LOk Δ Θ :=
  fun i L hi => Tail2.FitsK_subst h₂ (h₁ i L hi)

/-- A substituted record keeps distinct labels. -/
theorem Row2.labels_nodup_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LOk Δ Γ) {r : Row2}
    (hlab : r.LabelsOk) (hlk : ∀ j, r.tailVar = some j → Δ.Lacks j r.labels) :
    (r.subst σ).labels.Nodup := by
  rw [Row2.subst_labels]
  cases htv : r.tailVar with
  | none => simpa using hlab.1
  | some j =>
      obtain ⟨L', hj, hsub⟩ := hlk j htv
      obtain ⟨hnd, -, hdis, -⟩ := (h j L' hj).1
      rw [List.nodup_append]
      refine ⟨hlab.1, hnd, fun a ha b hb e => ?_⟩
      subst e
      exact hdis a hb (hsub a ha)

theorem Row2.mem_unique {r : Row2} (hnd : r.labels.Nodup) {l : Label} {x y : Sig2}
    (hx : (l, x) ∈ r.fields) (hy : (l, y) ∈ r.fields) : x = y := by
  have := Row2.lookup_of_mem hnd hx
  rw [Row2.lookup_of_mem hnd hy] at this
  exact (Option.some.inj this).symm

/-! ## The theorem -/

/-- What `Σ[α] ≤ Σ[β]` forces on α and β. -/
def InjConcl (tyFv : List Nat) (pol : (Nat → Bool) → Bool → Bool) (α β : Subst2) : Prop :=
  (∀ i ∈ tyFv, α.ty i = β.ty i) ∧
    ∀ j, (pol (· == j) false = false → (α.row j).Le (β.row j)) ∧
      (pol (· == j) true = false → (β.row j).Le (α.row j))

theorem InjConcl.of_eq {tyFv rowFv : List Nat} {pol : (Nat → Bool) → Bool → Bool}
    {α β : Subst2} (hmem : ∀ j d, pol (· == j) d = false → j ∈ rowFv)
    (h : (∀ i ∈ tyFv, α.ty i = β.ty i) ∧ (∀ j ∈ rowFv, α.row j = β.row j)) :
    InjConcl tyFv pol α β := by
  refine ⟨h.1, fun j => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rw [h.2 j (hmem j _ hp)]; exact Tail2.Le.refl _
  · rw [h.2 j (hmem j _ hp)]; exact Tail2.Le.refl _

/-- Combining the two directions of an invariant occurrence. -/
theorem InjConcl.both {tyFv : List Nat} {pol pol' : (Nat → Bool) → Bool → Bool} {α β : Subst2}
    (hpol : ∀ P d, pol P d = (pol' P true && pol' P false))
    (h₁ : InjConcl tyFv pol' α β) (h₂ : InjConcl tyFv pol' β α) : InjConcl tyFv pol α β := by
  refine ⟨h₁.1, fun j => ?_⟩
  have key : ∀ d, pol (· == j) d = false →
      (α.row j).Le (β.row j) ∧ (β.row j).Le (α.row j) := by
    intro d hp
    rw [hpol, Bool.and_eq_false_iff] at hp
    rcases hp with hp | hp
    · exact ⟨(h₂.2 j).2 hp, (h₁.2 j).2 hp⟩
    · exact ⟨(h₁.2 j).1 hp, (h₂.2 j).1 hp⟩
  exact ⟨fun hp => (key _ hp).1, fun hp => (key _ hp).2⟩

/-- Outer values through a binder whose witnesses are composed on one side. -/
theorem lift_comp_inst_ty (σ : Subst2) (k : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (i : Nat) :
    ((σ.lift k).comp (Subst2.inst k k ts rs)).ty (i + k) = (σ.ty i).shift k := by
  simp only [Subst2.comp, lift_ty_outer]
  exact Ty.shift_subst_inst2 k k ts _

theorem lift_comp_inst_row (σ : Subst2) (k : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (i : Nat) :
    ((σ.lift k).comp (Subst2.inst k k ts rs)).row (i + k) = (σ.row i).shift k := by
  simp only [Subst2.comp, lift_row_outer]
  exact Tail2.shift_subst_inst k k ts rs _

mutual
  /-- **Injectivity with tails.** -/
  theorem Sig2.inj : ∀ (n : Nat) (a : Sig2) (Δ Γ : Ctx2) (α β : Subst2), a.WF Δ →
      α.LOk Δ Γ → β.LOk Δ Γ → SubH Γ n (a.subst α) (a.subst β) →
      InjConcl a.tyFv (fun P d => a.pol P d) α β
    | n, .val t, _, _, α, β, _, _, _, h => by
        simp only [Sig2.subst] at h
        have e := SubH.inv_val' h
        exact InjConcl.of_eq (rowFv := []) (fun _ _ hp => by simp [Sig2.pol] at hp)
          ⟨Ty.subst_eq_agree t e, fun _ h => by simp at h⟩
    | n, .typ t, _, _, α, β, _, _, _, h => by
        simp only [Sig2.subst] at h
        have e := SubH.inv_typ' h
        exact InjConcl.of_eq (rowFv := []) (fun _ _ hp => by simp [Sig2.pol] at hp)
          ⟨Ty.subst_eq_agree t e, fun _ h => by simp at h⟩
    | n, .sig x, Δ, Γ, α, β, w, hα, hβ, h => by
        simp only [Sig2.subst] at h
        rcases SubH.inv_sig' h with e | ⟨m, rfl, h₁, h₂⟩
        · exact InjConcl.of_eq (fun _ _ hp => mem_rowFv_of_pol hp)
            (Sig2.subst_eq_agree (.sig x) (by simp [Sig2.subst, e]))
        · exact InjConcl.both (pol' := fun P d => x.pol P d) (fun _ _ => rfl)
            (ASig2.inj m x Δ Γ α β w hα hβ h₁) (ASig2.inj m x Δ Γ β α w hβ hα h₂)
    | n, .rcomp r, Δ, Γ, α, β, w, hα, hβ, h => by
        simp only [Sig2.subst] at h
        rcases SubH.inv_rcomp' h with e | ⟨m, rfl, h₁, h₂⟩
        · exact InjConcl.of_eq (fun _ _ hp => mem_rowFv_of_pol hp)
            (Sig2.subst_eq_agree (.rcomp r) (by simp [Sig2.subst, e]))
        · exact InjConcl.both (pol' := fun P d => (Sig2.str r).pol P d) (fun _ _ => rfl)
            (Sig2.inj m (.str r) Δ Γ α β w hα hβ h₁) (Sig2.inj m (.str r) Δ Γ β α w hβ hα h₂)
    | n, .str r, Δ, Γ, α, β, w, hα, hβ, h => by
        obtain ⟨hlab, hlk, hw⟩ := w
        simp only [Sig2.subst] at h
        rcases SubH.inv_str' h with e | ⟨m, rfl, g, ht⟩
        · exact InjConcl.of_eq (fun _ _ hp => mem_rowFv_of_pol hp)
            (Sig2.subst_eq_agree (.str r) (by simp [Sig2.subst, e]))
        · have hnd := Row2.labels_nodup_subst hα hlab hlk
          -- every field of r is related by a derivation of height m
          have field : ∀ p ∈ r.fields, InjConcl p.2.tyFv (fun P d => p.2.pol P d) α β := by
            intro p hp
            obtain ⟨c₁, hc₁, hsub⟩ := FSubH.inv g (Row2.mem_subst_fields (σ := β) hp)
            have e := Row2.mem_unique hnd hc₁ (Row2.mem_subst_fields (σ := α) hp)
            subst e
            exact Sig2.inj m p.2 Δ Γ α β ((Row2.WF_iff r Δ).mp hw p hp) hα hβ hsub
          refine ⟨fun i hi => ?_, fun j => ⟨fun hp => ?_, fun hp => ?_⟩⟩
          · obtain ⟨p, hp, hi⟩ := Row2.mem_tyFv r hi
            exact (field p hp).1 i hi
          · rcases Row2.pol_false_cases r hp with ⟨p, hpm, hp⟩ | ⟨j', htv, hj, -⟩
            · exact ((field p hpm).2 j).1 hp
            · simp only [beq_iff_eq] at hj; subst hj
              obtain ⟨L', hj, hsub⟩ := hlk j' htv
              obtain ⟨-, -, hdis, -⟩ := (hβ j' L' hj).1
              refine ⟨fun l hl => ?_, ?_⟩
              · obtain ⟨⟨l', c⟩, hc, rfl⟩ := List.mem_map.mp hl
                have hm : (l', c) ∈ (r.subst β).fields := by
                  rw [Row2.subst_fields, htv]; exact List.mem_append_right _ hc
                obtain ⟨c₁, hc₁, -⟩ := FSubH.inv g hm
                have hl₁ : l' ∈ (r.subst α).labels := List.mem_map.mpr ⟨_, hc₁, rfl⟩
                rw [Row2.subst_labels, htv, List.mem_append] at hl₁
                rcases hl₁ with hl₁ | hl₁
                · exact absurd (hsub _ hl₁) (hdis _ hl)
                · exact hl₁
              · have e₁ := Row2.subst_tailVar α r
                have e₂ := Row2.subst_tailVar β r
                rw [htv, Option.bind_some] at e₁ e₂
                rcases ht with ht | ht
                · exact .inl (e₂ ▸ ht)
                · exact .inr (by rw [← e₁, ← e₂, ht])
          · rcases Row2.pol_false_cases r hp with ⟨p, hpm, hp⟩ | ⟨-, -, -, hd⟩
            · exact ((field p hpm).2 j).2 hp
            · cases hd
    | n, .fct ks s x, Δ, Γ, α, β, w, hα, hβ, h => by
        obtain ⟨-, ws, wx⟩ := w
        simp only [Sig2.subst] at h
        rcases SubH.inv_fct' h with e | ⟨m, ts, rs, rfl, hw, hd, hc⟩
        · exact InjConcl.of_eq (fun _ _ hp => mem_rowFv_of_pol hp)
            (Sig2.subst_eq_agree (.fct ks s x) (by simpa [Sig2.subst] using e))
        · rw [Sig2.subst_comp] at hd
          rw [ASig2.subst_comp] at hc
          have hl := Subst2.inst_lok (ts := ts) hw
          have hα' := (hα.lift ks).comp hl
          have IA := Sig2.inj m s (ks ++ Δ) (ks ++ Γ) _ _ ws (hβ.lift ks) hα' hd
          have IB := ASig2.inj m x (ks ++ Δ) (ks ++ Γ) _ _ wx hα' (hβ.lift ks) hc
          refine ⟨fun i hi => ?_, fun j => ⟨fun hp => ?_, fun hp => ?_⟩⟩
          · simp only [Sig2.tyFv, mem_unbind2_iff, List.mem_append] at hi
            rcases hi with hi | hi
            · have := IA.1 _ hi
              rw [lift_ty_outer, lift_comp_inst_ty] at this
              exact (Ty.shift_inj this).symm
            · have := IB.1 _ hi
              rw [lift_ty_outer, lift_comp_inst_ty] at this
              exact Ty.shift_inj this
          · simp only [Sig2.pol, liftP_beq, Bool.not_false, Bool.and_eq_false_iff] at hp
            rcases hp with hp | hp
            · have := (IA.2 (j + ks.length)).2 hp
              rw [lift_row_outer, lift_comp_inst_row] at this
              exact Tail2.Le.of_shift this
            · have := (IB.2 (j + ks.length)).1 hp
              rw [lift_row_outer, lift_comp_inst_row] at this
              exact Tail2.Le.of_shift this
          · simp only [Sig2.pol, liftP_beq, Bool.not_true, Bool.and_eq_false_iff] at hp
            rcases hp with hp | hp
            · have := (IA.2 (j + ks.length)).1 hp
              rw [lift_row_outer, lift_comp_inst_row] at this
              exact Tail2.Le.of_shift this
            · have := (IB.2 (j + ks.length)).2 hp
              rw [lift_row_outer, lift_comp_inst_row] at this
              exact Tail2.Le.of_shift this
  termination_by n => n
  theorem ASig2.inj : ∀ (n : Nat) (a : ASig2) (Δ Γ : Ctx2) (α β : Subst2), a.WF Δ →
      α.LOk Δ Γ → β.LOk Δ Γ → ASubH Γ n (a.subst α) (a.subst β) →
      InjConcl a.tyFv (fun P d => a.pol P d) α β
    | n, .ex ks s, Δ, Γ, α, β, w, hα, hβ, h => by
        simp only [ASig2.subst] at h
        obtain ⟨m, ts, rs, rfl, hw, h⟩ := ASubH.inv_ex' h
        rw [Sig2.subst_comp] at h
        have hl := Subst2.inst_lok (ts := ts) hw
        have I := Sig2.inj m s (ks ++ Δ) (ks ++ Γ) _ _ w.2 (hα.lift ks) ((hβ.lift ks).comp hl) h
        refine ⟨fun i hi => ?_, fun j => ⟨fun hp => ?_, fun hp => ?_⟩⟩
        · simp only [ASig2.tyFv, mem_unbind2_iff] at hi
          have := I.1 _ hi
          rw [lift_ty_outer, lift_comp_inst_ty] at this
          exact Ty.shift_inj this
        · simp only [ASig2.pol, liftP_beq] at hp
          have := (I.2 (j + ks.length)).1 hp
          rw [lift_row_outer, lift_comp_inst_row] at this
          exact Tail2.Le.of_shift this
        · simp only [ASig2.pol, liftP_beq] at hp
          have := (I.2 (j + ks.length)).2 hp
          rw [lift_row_outer, lift_comp_inst_row] at this
          exact Tail2.Le.of_shift this
  termination_by n => n
end

end RowModules
