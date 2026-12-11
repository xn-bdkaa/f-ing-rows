import RowModules.NormalForm2Canon

/-!
# The normal form under type substitutions

`Subst2.tr σ fr` substitutes arbitrary core types for type variables (σ) and sends each row
variable to a variable or to `∅` (fr). It generalizes `Subst2.simple` in the types; type
substitutions (`Subst2.ofTy`) are the case `fr = some`.

* `Sig2.nf_tr`: `nf (Σ[τ]) = (nf Σ)[τ]↓`.
* `Sig2.nf_ofTy`: for a type substitution, `nf (Σ[θ]) = (nf Σ)[θ]`, with no flattening.

The binder step works as for simple substitutions: inside a binder, the substitution fixes the
bound variables and sends the outer ones to types over outer variables only, so the lists `nf`
reads keep their bound part (`filter_flatMap_bound`).
-/

namespace RowModules

/-- Types by σ; rows to variables or `∅` by fr. -/
def Subst2.tr (σ : Subst) (fr : Nat → Option Nat) : Subst2 where
  ty := σ
  row i := match fr i with | some j => .var j | none => .nest .nil

theorem Subst2.tr_lift (σ : Subst) (fr : Nat → Option Nat) (k : Nat) :
    ((Subst2.tr σ fr).lift k).Eqv (Subst2.tr (Subst.lift σ k) (liftMap k fr)) := by
  refine ⟨fun _ => rfl, fun i => ?_⟩
  by_cases h : i < k
  · simp [Subst2.lift, Subst2.tr, liftMap, h]
  · simp only [Subst2.lift, Subst2.tr, liftMap, h, ite_false]
    cases fr (i - k) <;> simp [Tail2.shift, Tail2.rename, Row2.rename]

/-- The root a type contributes as `[= τ]`. -/
def rootTy : Ty → List Nat
  | .var j => [j]
  | _ => []

/-! ## Transport of the lists -/

theorem Ty.fvs_subst (σ : Subst) : ∀ t : Ty, (t.subst σ).fvs = t.fvs.flatMap fun i => (σ i).fvs
  | .var _ => by simp [Ty.subst, Ty.fvs]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.subst, Ty.fvs, Ty.fvs_subst σ a, Ty.fvs_subst σ b, List.flatMap_append]

theorem unbind2_map_add (k : Nat) (l : List Nat) : unbind2 k (l.map (· + k)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, unbind2, List.filterMap_cons, show ¬ (a + k < k) by omega,
        ite_false, Nat.add_sub_cancel] at ih ⊢
      rw [ih]

theorem unbind2_append (k : Nat) (a b : List Nat) : unbind2 k (a ++ b) = unbind2 k a ++ unbind2 k b := by
  simp [unbind2, List.filterMap_append]

theorem unbind2_flatMap_lift (σ : Subst) (k : Nat) (F : Ty → List Nat)
    (hv : ∀ j, F (.var j) = [j]) (hs : ∀ t : Ty, F (t.shift k) = (F t).map (· + k)) :
    ∀ l : List Nat, unbind2 k (l.flatMap fun i => F (Subst.lift σ k i)) =
      (unbind2 k l).flatMap fun i => F (σ i)
  | [] => rfl
  | a :: l => by
      simp only [List.flatMap_cons, unbind2_append, unbind2_flatMap_lift σ k F hv hs l]
      congr 1
      by_cases h : a < k
      · simp [Subst.lift, h, hv, unbind2]
      · simp only [Subst.lift, h, ite_false, hs, unbind2_map_add]
        simp [unbind2, h]

theorem rootTy_shift (k : Nat) : ∀ t : Ty, rootTy (t.shift k) = (rootTy t).map (· + k)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr _ _ => rfl

mutual
  theorem Sig2.tyFv_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat),
      (s.subst (Subst2.tr σ fr)).tyFv = s.tyFv.flatMap fun i => (σ i).fvs
    | .val t, σ, _ => Ty.fvs_subst σ t
    | .typ t, σ, _ => Ty.fvs_subst σ t
    | .sig x, σ, fr => ASig2.tyFv_tr x σ fr
    | .str r, σ, fr => Row2.tyFv_tr r σ fr
    | .rcomp r, σ, fr => Row2.tyFv_tr r σ fr
    | .fct ks s x, σ, fr => by
        simp only [Sig2.subst, Sig2.tyFv]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), ASig2.subst_ext (Subst2.tr_lift σ fr _),
          Sig2.tyFv_tr s, ASig2.tyFv_tr x, ← List.flatMap_append,
          unbind2_flatMap_lift σ _ Ty.fvs (fun _ => rfl) (fun t => Ty.fvs_shift _ t)]
  theorem ASig2.tyFv_tr : ∀ (x : ASig2) (σ : Subst) (fr : Nat → Option Nat),
      (x.subst (Subst2.tr σ fr)).tyFv = x.tyFv.flatMap fun i => (σ i).fvs
    | .ex ks s, σ, fr => by
        simp only [ASig2.subst, ASig2.tyFv]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), Sig2.tyFv_tr s,
          unbind2_flatMap_lift σ _ Ty.fvs (fun _ => rfl) (fun t => Ty.fvs_shift _ t)]
  theorem Row2.tyFv_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat),
      (r.subst (Subst2.tr σ fr)).tyFv = r.tyFv.flatMap fun i => (σ i).fvs
    | .nil, _, _ => rfl
    | .cons _ s r, σ, fr => by
        simp [Row2.subst, Row2.tyFv, Sig2.tyFv_tr s, Row2.tyFv_tr r, List.flatMap_append]
    | .tail t, σ, fr => Tail2.tyFv_tr t σ fr
  theorem Tail2.tyFv_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat),
      (t.subst (Subst2.tr σ fr)).tyFv = t.tyFv.flatMap fun i => (σ i).fvs
    | .var j, σ, fr => by
        simp only [Tail2.subst, Subst2.tr, Tail2.tyFv]
        cases fr j <;> simp [Tail2.tyFv, Row2.tyFv]
    | .nest r, σ, fr => Row2.tyFv_tr r σ fr
end

mutual
  theorem Sig2.rowFv_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat),
      (s.subst (Subst2.tr σ fr)).rowFv = s.rowFv.filterMap fr
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig x, σ, fr => ASig2.rowFv_tr x σ fr
    | .str r, σ, fr => Row2.rowFv_tr r σ fr
    | .rcomp r, σ, fr => Row2.rowFv_tr r σ fr
    | .fct ks s x, σ, fr => by
        simp only [Sig2.subst, Sig2.rowFv]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), ASig2.subst_ext (Subst2.tr_lift σ fr _),
          Sig2.rowFv_tr s, ASig2.rowFv_tr x, ← List.filterMap_append,
          unbind2_filterMap_liftMap]
  theorem ASig2.rowFv_tr : ∀ (x : ASig2) (σ : Subst) (fr : Nat → Option Nat),
      (x.subst (Subst2.tr σ fr)).rowFv = x.rowFv.filterMap fr
    | .ex ks s, σ, fr => by
        simp only [ASig2.subst, ASig2.rowFv]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), Sig2.rowFv_tr s, unbind2_filterMap_liftMap]
  theorem Row2.rowFv_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat),
      (r.subst (Subst2.tr σ fr)).rowFv = r.rowFv.filterMap fr
    | .nil, _, _ => rfl
    | .cons _ s r, σ, fr => by
        simp [Row2.subst, Row2.rowFv, Sig2.rowFv_tr s, Row2.rowFv_tr r, List.filterMap_append]
    | .tail t, σ, fr => Tail2.rowFv_tr t σ fr
  theorem Tail2.rowFv_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat),
      (t.subst (Subst2.tr σ fr)).rowFv = t.rowFv.filterMap fr
    | .var j, σ, fr => by
        simp only [Tail2.subst, Subst2.tr, Tail2.rowFv]
        cases e : fr j <;> simp [Tail2.rowFv, Row2.rowFv, e]
    | .nest r, σ, fr => Row2.rowFv_tr r σ fr
end

mutual
  theorem Sig2.pol_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat) (P : Nat → Bool) (d : Bool),
      (s.subst (Subst2.tr σ fr)).pol P d = s.pol (pullP fr P) d
    | .val _, _, _, _, _ => rfl
    | .typ _, _, _, _, _ => rfl
    | .sig x, σ, fr, P, d => by simp only [Sig2.subst, Sig2.pol, ASig2.pol_tr x σ fr]
    | .str r, σ, fr, P, d => Row2.pol_tr r σ fr P d
    | .rcomp r, σ, fr, P, d => by simp only [Sig2.subst, Sig2.pol, Row2.pol_tr r σ fr]
    | .fct ks s x, σ, fr, P, d => by
        simp only [Sig2.subst, Sig2.pol]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), ASig2.subst_ext (Subst2.tr_lift σ fr _),
          Sig2.pol_tr s, ASig2.pol_tr x, pullP_lift]
  theorem ASig2.pol_tr : ∀ (x : ASig2) (σ : Subst) (fr : Nat → Option Nat) (P : Nat → Bool)
      (d : Bool), (x.subst (Subst2.tr σ fr)).pol P d = x.pol (pullP fr P) d
    | .ex ks s, σ, fr, P, d => by
        simp only [ASig2.subst, ASig2.pol]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), Sig2.pol_tr s, pullP_lift]
  theorem Row2.pol_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat) (P : Nat → Bool)
      (d : Bool), (r.subst (Subst2.tr σ fr)).pol P d = r.pol (pullP fr P) d
    | .nil, _, _, _, _ => rfl
    | .cons _ s r, σ, fr, P, d => by simp only [Row2.subst, Row2.pol, Sig2.pol_tr s, Row2.pol_tr r]
    | .tail t, σ, fr, P, d => Tail2.pol_tr t σ fr P d
  theorem Tail2.pol_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat) (P : Nat → Bool)
      (d : Bool), (t.subst (Subst2.tr σ fr)).pol P d = t.pol (pullP fr P) d
    | .var j, σ, fr, P, d => by
        simp only [Tail2.subst, Subst2.tr, Tail2.pol, pullP]
        cases fr j <;> simp [Tail2.pol, Row2.pol]
    | .nest r, σ, fr, P, d => Row2.pol_tr r σ fr P d
end

theorem tyRoots_typ_tr (σ : Subst) (fr : Nat → Option Nat) (t : Ty) :
    (Sig2.typ (t.subst (Subst2.tr σ fr).ty)).tyRoots = (Sig2.typ t).tyRoots.flatMap fun i => rootTy (σ i) := by
  cases t with
  | var i =>
      simp only [Ty.subst, Subst2.tr, Sig2.tyRoots, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      cases h : σ i <;> simp [Sig2.tyRoots, rootTy, h]
  | _ => simp [Ty.subst, Sig2.tyRoots]

mutual
  theorem Sig2.tyRoots_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat),
      (s.subst (Subst2.tr σ fr)).tyRoots = s.tyRoots.flatMap fun i => rootTy (σ i)
    | .typ t, σ, fr => tyRoots_typ_tr σ fr t
    | .str r, σ, fr => Row2.tyRoots_tr r σ fr
    | .val _, _, _ => rfl
    | .sig _, _, _ => rfl
    | .rcomp _, _, _ => rfl
    | .fct _ _ _, _, _ => rfl
  theorem Row2.tyRoots_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat),
      (r.subst (Subst2.tr σ fr)).tyRoots = r.tyRoots.flatMap fun i => rootTy (σ i)
    | .nil, _, _ => rfl
    | .cons _ s r, σ, fr => by
        simp [Row2.subst, Row2.tyRoots, Sig2.tyRoots_tr s, Row2.tyRoots_tr r, List.flatMap_append]
    | .tail t, σ, fr => Tail2.tyRoots_tr t σ fr
  theorem Tail2.tyRoots_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat),
      (t.subst (Subst2.tr σ fr)).tyRoots = t.tyRoots.flatMap fun i => rootTy (σ i)
    | .var j, σ, fr => by
        simp only [Tail2.subst, Subst2.tr, Tail2.tyRoots]
        cases fr j <;> simp [Tail2.tyRoots, Row2.tyRoots]
    | .nest r, σ, fr => Row2.tyRoots_tr r σ fr
end

theorem Row2.tailVar_tr (σ : Subst) (fr : Nat → Option Nat) (r : Row2) :
    (r.subst (Subst2.tr σ fr)).tailVar = r.tailVar.bind fr := by
  rw [Row2.subst_tailVar]
  cases r.tailVar with
  | none => rfl
  | some j =>
      simp only [Option.bind_some, Subst2.tr]
      cases fr j <;> simp [Tail2.tailVar, Row2.tailVar]

mutual
  theorem Sig2.compRoots_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat),
      (s.subst (Subst2.tr σ fr)).compRoots = s.compRoots.filterMap fr
    | .rcomp r, σ, fr => by
        simp only [Sig2.subst, Sig2.compRoots, Row2.tailVar_tr, Option.toList_bind']
    | .str r, σ, fr => Row2.compRoots_tr r σ fr
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig _, _, _ => rfl
    | .fct _ _ _, _, _ => rfl
  theorem Row2.compRoots_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat),
      (r.subst (Subst2.tr σ fr)).compRoots = r.compRoots.filterMap fr
    | .nil, _, _ => rfl
    | .cons _ s r, σ, fr => by
        simp [Row2.subst, Row2.compRoots, Sig2.compRoots_tr s, Row2.compRoots_tr r,
          List.filterMap_append]
    | .tail t, σ, fr => Tail2.compRoots_tr t σ fr
  theorem Tail2.compRoots_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat),
      (t.subst (Subst2.tr σ fr)).compRoots = t.compRoots.filterMap fr
    | .var j, σ, fr => by
        simp only [Tail2.subst, Subst2.tr, Tail2.compRoots]
        cases fr j <;> simp [Tail2.compRoots, Row2.compRoots]
    | .nest r, σ, fr => Row2.compRoots_tr r σ fr
end

mutual
  theorem Sig2.tailRoots_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat),
      (s.subst (Subst2.tr σ fr)).tailRoots = s.tailRoots.filterMap fr
    | .str r, σ, fr => by
        simp only [Sig2.subst, Sig2.tailRoots, Row2.tailVar_tr, Option.toList_bind',
          Row2.tailRoots_tr r σ fr, List.filterMap_append]
    | .rcomp _, _, _ => rfl
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig _, _, _ => rfl
    | .fct _ _ _, _, _ => rfl
  theorem Row2.tailRoots_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat),
      (r.subst (Subst2.tr σ fr)).tailRoots = r.tailRoots.filterMap fr
    | .nil, _, _ => rfl
    | .cons _ s r, σ, fr => by
        simp [Row2.subst, Row2.tailRoots, Sig2.tailRoots_tr s, Row2.tailRoots_tr r,
          List.filterMap_append]
    | .tail t, σ, fr => Tail2.tailRoots_tr t σ fr
  theorem Tail2.tailRoots_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat),
      (t.subst (Subst2.tr σ fr)).tailRoots = t.tailRoots.filterMap fr
    | .var j, σ, fr => by
        simp only [Tail2.subst, Subst2.tr, Tail2.tailRoots]
        cases fr j <;> simp [Tail2.tailRoots, Row2.tailRoots]
    | .nest r, σ, fr => Row2.tailRoots_tr r σ fr
end

/-! ## Inside a binder the bound part of each list is unchanged -/

/-- `F` keeps each variable below `k` and sends the others above `k`. -/
def Bnd (k : Nat) (F : Nat → List Nat) : Prop :=
  (∀ i, i < k → F i = [i]) ∧ ∀ i, k ≤ i → ∀ j ∈ F i, k ≤ j

theorem Bnd.fvs (σ : Subst) (k : Nat) : Bnd k fun i => (Subst.lift σ k i).fvs := by
  refine ⟨fun i hi => by simp [Subst.lift, hi, Ty.fvs], fun i hi j hj => ?_⟩
  simp only [Subst.lift, show ¬ i < k by omega, ite_false, Ty.fvs_shift, List.mem_map] at hj
  obtain ⟨a, -, rfl⟩ := hj; omega

theorem Bnd.root (σ : Subst) (k : Nat) : Bnd k fun i => rootTy (Subst.lift σ k i) := by
  refine ⟨fun i hi => by simp [Subst.lift, hi, rootTy], fun i hi j hj => ?_⟩
  simp only [Subst.lift, show ¬ i < k by omega, ite_false, rootTy_shift, List.mem_map] at hj
  obtain ⟨a, -, rfl⟩ := hj; omega

theorem filter_flatMap_bnd {k : Nat} {F : Nat → List Nat} (hF : Bnd k F) (q : Nat → Bool) :
    ∀ l : List Nat, (l.flatMap F).filter (fun i => decide (i < k) && q i) =
      l.filter (fun i => decide (i < k) && q i)
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, List.filter_append, filter_flatMap_bnd hF q l]
      by_cases ha : a < k
      · simp only [hF.1 a ha, List.filter_cons, ha, decide_true, Bool.true_and]
        split <;> simp
      · have : (F a).filter (fun i => decide (i < k) && q i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j hj; have := hF.2 a (by omega) j hj; simp; omega
        simp [this, List.filter_cons, ha]

theorem contains_flatMap_bnd {k i : Nat} {F : Nat → List Nat} (hF : Bnd k F) (hi : i < k)
    (l : List Nat) : (l.flatMap F).contains i = l.contains i := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hm⟩
    by_cases h : a < k
    · rw [hF.1 a h, List.mem_singleton] at hm; subst hm; exact ha
    · have := hF.2 a (by omega) i hm; omega
  · intro h; exact ⟨i, h, by rw [hF.1 i hi]; simp⟩

theorem lists_tr (k : Nat) (σ : Subst) (fr : Nat → Option Nat) (s : Sig2) :
    ((s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).tyRoots =
      s.tyRoots.flatMap (fun i => rootTy (Subst.lift σ k i)) ∧
    ((s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).tyFv =
      s.tyFv.flatMap (fun i => (Subst.lift σ k i).fvs) ∧
    ((s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).compRoots =
      s.compRoots.filterMap (liftMap k fr) ∧
    ((s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).tailRoots =
      s.tailRoots.filterMap (liftMap k fr) ∧
    ((s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).rowFv =
      s.rowFv.filterMap (liftMap k fr) ∧
    ∀ P d, ((s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).pol P d =
      s.pol (pullP (liftMap k fr) P) d := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := Sig2.flatInv (s.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr)))
  exact ⟨a₃ ▸ Sig2.tyRoots_tr s _ _, a₁ ▸ Sig2.tyFv_tr s _ _, a₄ ▸ Sig2.compRoots_tr s _ _,
    a₅ ▸ Sig2.tailRoots_tr s _ _, a₂ ▸ Sig2.rowFv_tr s _ _,
    fun P d => (a₆ P d).trans (Sig2.pol_tr s _ _ P d)⟩

theorem alists_tr (k : Nat) (σ : Subst) (fr : Nat → Option Nat) (x : ASig2) :
    ((x.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).tyFv =
      x.tyFv.flatMap (fun i => (Subst.lift σ k i).fvs) ∧
    ((x.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).rowFv =
      x.rowFv.filterMap (liftMap k fr) ∧
    ∀ P d, ((x.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr))).flatten).pol P d =
      x.pol (pullP (liftMap k fr) P) d := by
  obtain ⟨a₁, a₂, a₃⟩ := ASig2.flatInv (x.subst (Subst2.tr (Subst.lift σ k) (liftMap k fr)))
  exact ⟨a₁ ▸ ASig2.tyFv_tr x _ _, a₂ ▸ ASig2.rowFv_tr x _ _,
    fun P d => (a₃ P d).trans (ASig2.pol_tr x _ _ P d)⟩

theorem Ty.shift_subst_canon2 (k : Nat) (o : List Nat) : ∀ t : Ty,
    (t.shift k).subst (canon2 k o).ty = t.shift o.length
  | .var j => by simp [Ty.shift, Ty.rename, Ty.subst, canon2, show ¬ (j + k < k) by omega]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.shift_subst_canon2 k o a
      have hb := Ty.shift_subst_canon2 k o b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.subst, ha, hb]

theorem canon2_comm_tr (k : Nat) (o : List Nat) (σ : Subst) (fr : Nat → Option Nat) :
    ((Subst2.tr (Subst.lift σ k) (liftMap k fr)).comp (canon2 k o)).Eqv
      ((canon2 k o).comp ((Subst2.tr σ fr).lift o.length)) := by
  constructor <;> intro i <;> by_cases h : i < k
  · simp only [Subst2.comp, Subst2.tr, Subst.lift, h, ite_true, Ty.subst, canon2]
    cases e : o.idxOf? i with
    | none => rfl
    | some j =>
        have := (idxOf?_spec e).1
        simp [Ty.subst, Subst2.lift, Subst2.tr, Subst.lift, this]
  · simp only [Subst2.comp, Subst2.tr, Subst.lift, h, ite_false, Ty.shift_subst_canon2]
    simp only [canon2, h, ite_false, Ty.subst, Subst2.lift, Subst2.tr, Subst.lift,
      show ¬ (i - k + o.length < o.length) by omega, ite_false,
      show i - k + o.length - o.length = i - k by omega]
  · simp only [Subst2.comp, Subst2.tr, liftMap, h, ite_true, Tail2.subst, canon2]
    cases e : o.idxOf? i with
    | none => simp [Tail2.subst, Row2.subst]
    | some j =>
        have := (idxOf?_spec e).1
        simp [Tail2.subst, Subst2.lift, this]
  · simp only [Subst2.comp, Subst2.tr, liftMap, h, ite_false, canon2]
    simp only [Tail2.subst, Subst2.lift, show ¬ (i - k + o.length < o.length) by omega,
      ite_false, show i - k + o.length - o.length = i - k by omega]
    cases fr (i - k) with
    | none => simp [Tail2.subst, Tail2.shift, Tail2.rename, Row2.rename, Row2.subst, Subst2.tr]
    | some j =>
        simp [Tail2.subst, Tail2.shift, Tail2.rename, Subst2.tr, show ¬ (j + k < k) by omega]

theorem inertCandFct_tr (ks : List Kind2) (s : Sig2) (x : ASig2) (σ : Subst)
    (fr : Nat → Option Nat) :
    inertCandFct ks ((s.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten)
      ((x.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten) =
      inertCandFct ks s x := by
  unfold inertCandFct
  apply List.filter_congr
  intro i hi
  have hik : i < ks.length := List.mem_range.mp hi
  obtain ⟨-, a₂, -, -, -, a₆⟩ := lists_tr ks.length σ fr s
  obtain ⟨b₁, -, b₃⟩ := alists_tr ks.length σ fr x
  simp only [rowCand, a₂, b₁, a₆, b₃, pullP_liftMap_beq _ hik, ← List.flatMap_append,
    contains_flatMap_bnd (Bnd.fvs σ ks.length) hik]

theorem inertCandEx_tr (ks : List Kind2) (s : Sig2) (σ : Subst) (fr : Nat → Option Nat) :
    inertCandEx ks ((s.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten) =
      inertCandEx ks s := by
  unfold inertCandEx
  apply List.filter_congr
  intro i hi
  have hik : i < ks.length := List.mem_range.mp hi
  obtain ⟨-, a₂, -, -, -, a₆⟩ := lists_tr ks.length σ fr s
  simp only [rowCand, a₂, a₆, pullP_liftMap_beq _ hik,
    contains_flatMap_bnd (Bnd.fvs σ ks.length) hik]

theorem Sig2.nfFct_tr (ks : List Kind2) (D : Sig2) (X : ASig2) (σ : Subst) (fr : Nat → Option Nat) :
    Sig2.nfFct ks ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten)
      ((X.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten) =
      ((Sig2.nfFct ks D X).subst (Subst2.tr σ fr)).flatten := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, -⟩ := lists_tr ks.length σ fr D
  obtain ⟨x₁, x₂, -⟩ := alists_tr ks.length σ fr X
  have hord : nfOrder ks.length (inertFct ks
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten)
        ((X.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten))
      (((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tyRoots ++
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tyFv ++
        ((X.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tyFv)
      (((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).compRoots ++
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tailRoots ++
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).rowFv ++
        ((X.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).rowFv) =
      nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
        (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) := by
    rw [inertFct_eq, inertFct_eq, inertCandFct_tr, d₁, d₂, d₃, d₄, d₅, x₁, x₂]
    generalize inertCandFct ks D X = I
    simp only [nfOrder, List.filter_append,
      filter_flatMap_bnd (Bnd.root σ ks.length) (fun i => !I.contains i),
      filter_flatMap_bnd (Bnd.fvs σ ks.length) (fun i => !I.contains i),
      filter_filterMap_liftMap ks.length fr (fun i => !I.contains i)]
  simp only [Sig2.nfFct]
  rw [hord]
  generalize nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) = o
  simp only [Sig2.subst, Sig2.flatten, nfKinds_length, Sig2.flatten_subst_flatten,
    ASig2.flatten_subst_flatten, Sig2.subst_comp, ASig2.subst_comp,
    Sig2.subst_ext (canon2_comm_tr ks.length o σ fr), ASig2.subst_ext (canon2_comm_tr ks.length o σ fr)]

theorem ASig2.nfEx_tr (ks : List Kind2) (D : Sig2) (σ : Subst) (fr : Nat → Option Nat) :
    ASig2.nfEx ks ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten) =
      ((ASig2.nfEx ks D).subst (Subst2.tr σ fr)).flatten := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅, -⟩ := lists_tr ks.length σ fr D
  have hord : nfOrder ks.length (inertEx ks
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten))
      (((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tyRoots ++
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tyFv)
      (((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).compRoots ++
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).tailRoots ++
        ((D.subst (Subst2.tr (Subst.lift σ ks.length) (liftMap ks.length fr))).flatten).rowFv) =
      nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
        (D.compRoots ++ D.tailRoots ++ D.rowFv) := by
    rw [inertEx_eq, inertEx_eq, inertCandEx_tr, d₁, d₂, d₃, d₄, d₅]
    generalize inertCandEx ks D = I
    simp only [nfOrder, List.filter_append,
      filter_flatMap_bnd (Bnd.root σ ks.length) (fun i => !I.contains i),
      filter_flatMap_bnd (Bnd.fvs σ ks.length) (fun i => !I.contains i),
      filter_filterMap_liftMap ks.length fr (fun i => !I.contains i)]
  simp only [ASig2.nfEx]
  rw [hord]
  generalize nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv) = o
  simp only [ASig2.subst, ASig2.flatten, nfKinds_length, Sig2.flatten_subst_flatten,
    Sig2.subst_comp, Sig2.subst_ext (canon2_comm_tr ks.length o σ fr)]

theorem Row2.subst_tr_fields (σ : Subst) (fr : Nat → Option Nat) (r : Row2) :
    (r.subst (Subst2.tr σ fr)).fields = r.fields.map fun p => (p.1, p.2.subst (Subst2.tr σ fr)) := by
  rw [Row2.subst_fields]
  cases r.tailVar with
  | none => simp
  | some j =>
      simp only [Subst2.tr]
      cases fr j <;> simp [Tail2.fields, Row2.fields]

theorem Row2.rebuild_tr (σ : Subst) (fr : Nat → Option Nat) (fs : List (Label × Sig2))
    (t : Option Nat) :
    ((Row2.ofFlat fs t).subst (Subst2.tr σ fr)).flatFields =
      fs.map (fun p => (p.1, (p.2.subst (Subst2.tr σ fr)).flatten)) ∧
    ((Row2.ofFlat fs t).subst (Subst2.tr σ fr)).tailVar = t.bind fr := by
  refine ⟨?_, by rw [Row2.tailVar_tr, Row2.ofFlat_tailVar]⟩
  rw [Row2.flatFields_eq, Row2.subst_tr_fields, Row2.ofFlat_fields, List.map_map]
  rfl

mutual
  /-- **`nf` commutes with type substitutions** (and row renamings/collapses), up to flattening. -/
  theorem Sig2.nf_tr : ∀ (s : Sig2) (σ : Subst) (fr : Nat → Option Nat),
      (s.subst (Subst2.tr σ fr)).nf = (s.nf.subst (Subst2.tr σ fr)).flatten
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig x, σ, fr => by simp only [Sig2.subst, Sig2.nf, Sig2.flatten, ASig2.nf_tr x σ fr]
    | .str r, σ, fr => by
        obtain ⟨h₁, h₂⟩ := Row2.rebuild_tr σ fr r.nfFields r.tailVar
        simp only [Sig2.subst, Sig2.nf, Sig2.flatten, h₁, h₂, Row2.nfFields_tr r σ fr,
          Row2.tailVar_tr]
    | .rcomp r, σ, fr => by
        obtain ⟨h₁, h₂⟩ := Row2.rebuild_tr σ fr r.nfFields r.tailVar
        simp only [Sig2.subst, Sig2.nf, Sig2.flatten, h₁, h₂, Row2.nfFields_tr r σ fr,
          Row2.tailVar_tr]
    | .fct ks s x, σ, fr => by
        simp only [Sig2.subst, Sig2.nf]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), ASig2.subst_ext (Subst2.tr_lift σ fr _),
          Sig2.nf_tr s, ASig2.nf_tr x, Sig2.nfFct_tr]
  theorem ASig2.nf_tr : ∀ (x : ASig2) (σ : Subst) (fr : Nat → Option Nat),
      (x.subst (Subst2.tr σ fr)).nf = (x.nf.subst (Subst2.tr σ fr)).flatten
    | .ex ks s, σ, fr => by
        simp only [ASig2.subst, ASig2.nf]
        rw [Sig2.subst_ext (Subst2.tr_lift σ fr _), Sig2.nf_tr s, ASig2.nfEx_tr]
  theorem Row2.nfFields_tr : ∀ (r : Row2) (σ : Subst) (fr : Nat → Option Nat),
      (r.subst (Subst2.tr σ fr)).nfFields =
        r.nfFields.map fun p => (p.1, (p.2.subst (Subst2.tr σ fr)).flatten)
    | .nil, _, _ => rfl
    | .cons l s r, σ, fr => by
        simp only [Row2.subst, Row2.nfFields, Sig2.nf_tr s, Row2.nfFields_tr r σ fr]
        exact insertField_map (fun c => (c.subst (Subst2.tr σ fr)).flatten) l s.nf r.nfFields
    | .tail t, σ, fr => Tail2.nfFields_tr t σ fr
  theorem Tail2.nfFields_tr : ∀ (t : Tail2) (σ : Subst) (fr : Nat → Option Nat),
      (t.subst (Subst2.tr σ fr)).nfFields =
        t.nfFields.map fun p => (p.1, (p.2.subst (Subst2.tr σ fr)).flatten)
    | .var j, σ, fr => by
        simp only [Tail2.subst, Subst2.tr, Tail2.nfFields]
        cases fr j <;> rfl
    | .nest r, σ, fr => Row2.nfFields_tr r σ fr
end

/-! ## Type substitutions -/

theorem Subst2.ofTy_tr (θ : Subst) : (Subst2.ofTy θ).Eqv (Subst2.tr θ some) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem Row2.ofFlat_subst_ofTy (θ : Subst) :
    ∀ (fs : List (Label × Sig2)) (t : Option Nat),
      (Row2.ofFlat fs t).subst (Subst2.ofTy θ) =
        Row2.ofFlat (fs.map fun p => (p.1, p.2.subst (Subst2.ofTy θ))) t
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by
      simp [Row2.ofFlat, Row2.subst, Row2.ofFlat_subst_ofTy θ fs t]

mutual
  /-- A type substitution commutes with flattening. -/
  theorem Sig2.flatten_ofTy (θ : Subst) : ∀ s : Sig2,
      (s.subst (Subst2.ofTy θ)).flatten = s.flatten.subst (Subst2.ofTy θ)
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp only [Sig2.subst, Sig2.flatten, ASig2.flatten_ofTy θ x]
    | .str r => by
        simp only [Sig2.subst, Sig2.flatten, Row2.ofFlat_subst_ofTy, Row2.flatFields_eq,
          Row2.subst_fields, Row2.subst_tailVar, List.map_map]
        cases e : r.tailVar with
        | none =>
            simp only [List.append_nil, Option.bind_none, List.map_map]
            congr 2
            exact List.map_congr_left fun p hp => by simp [Row2.flatten_ofTy θ r p hp]
        | some j =>
            simp only [show (Subst2.ofTy θ).row j = Tail2.var j from rfl, Tail2.fields,
              List.append_nil, Option.bind_some, Tail2.tailVar, List.map_map]
            congr 2
            exact List.map_congr_left fun p hp => by simp [Row2.flatten_ofTy θ r p hp]
    | .rcomp r => by
        simp only [Sig2.subst, Sig2.flatten, Row2.ofFlat_subst_ofTy, Row2.flatFields_eq,
          Row2.subst_fields, Row2.subst_tailVar, List.map_map]
        cases e : r.tailVar with
        | none =>
            simp only [List.append_nil, Option.bind_none, List.map_map]
            congr 2
            exact List.map_congr_left fun p hp => by simp [Row2.flatten_ofTy θ r p hp]
        | some j =>
            simp only [show (Subst2.ofTy θ).row j = Tail2.var j from rfl, Tail2.fields,
              List.append_nil, Option.bind_some, Tail2.tailVar, List.map_map]
            congr 2
            exact List.map_congr_left fun p hp => by simp [Row2.flatten_ofTy θ r p hp]
    | .fct ks s x => by
        simp only [Sig2.subst, Sig2.flatten, Sig2.subst_ext (Subst2.lift_ofTy θ _),
          ASig2.subst_ext (Subst2.lift_ofTy θ _), Sig2.flatten_ofTy _ s, ASig2.flatten_ofTy _ x]
  theorem ASig2.flatten_ofTy (θ : Subst) : ∀ x : ASig2,
      (x.subst (Subst2.ofTy θ)).flatten = x.flatten.subst (Subst2.ofTy θ)
    | .ex ks s => by
        simp only [ASig2.subst, ASig2.flatten, Sig2.subst_ext (Subst2.lift_ofTy θ _),
          Sig2.flatten_ofTy _ s]
  theorem Row2.flatten_ofTy (θ : Subst) : ∀ r : Row2, ∀ p ∈ r.fields,
      (p.2.subst (Subst2.ofTy θ)).flatten = p.2.flatten.subst (Subst2.ofTy θ)
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_ofTy θ s
        · exact Row2.flatten_ofTy θ r p hp
    | .tail t, p, hp => Tail2.flatten_ofTy θ t p hp
  theorem Tail2.flatten_ofTy (θ : Subst) : ∀ t : Tail2, ∀ p ∈ t.fields,
      (p.2.subst (Subst2.ofTy θ)).flatten = p.2.flatten.subst (Subst2.ofTy θ)
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.flatten_ofTy θ r p hp
end

/-- **`nf` commutes with type substitutions.** -/
theorem Sig2.nf_ofTy (θ : Subst) (s : Sig2) :
    (s.subst (Subst2.ofTy θ)).nf = s.nf.subst (Subst2.ofTy θ) := by
  rw [Sig2.subst_ext (Subst2.ofTy_tr θ), Sig2.nf_tr, ← Sig2.subst_ext (Subst2.ofTy_tr θ),
    Sig2.flatten_ofTy, Sig2.flatten_nf]

theorem ASig2.nf_ofTy (θ : Subst) (x : ASig2) :
    (x.subst (Subst2.ofTy θ)).nf = x.nf.subst (Subst2.ofTy θ) := by
  rw [ASig2.subst_ext (Subst2.ofTy_tr θ), ASig2.nf_tr, ← ASig2.subst_ext (Subst2.ofTy_tr θ),
    ASig2.flatten_ofTy, ASig2.flatten_nf]

end RowModules
