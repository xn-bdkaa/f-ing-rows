import RowModules.Sub2Inj

/-!
# The normal form under simple substitutions; idempotence

A **simple** substitution (`Subst2.simple ft fr`) sends each type variable to a variable or to
`int`, and each row variable to a variable or to `∅` (`..(∅)`). `canon2` is one, and so is every
renaming. This file shows:

* the lists `nf` computes (free variables, roots) and polarity are transported by a simple
  substitution (`filterMap` of the maps) and unchanged by flattening;
* the joint inertness check in `inertEx`/`inertFct` always passes (`pol` is closed under unions),
  so the inert set is exactly the set of candidates;
* `nf (Σ[σ]) = (nf Σ)[σ]` up to flattening (`Sig2.nf_subst_simple`);
* `nf` is idempotent (`Sig2.nf_nf`).
-/

namespace RowModules

/-! ## Polarity is closed under unions -/

theorem liftP_or (k : Nat) (P Q : Nat → Bool) :
    liftP k (fun i => P i || Q i) = fun i => liftP k P i || liftP k Q i := by
  funext i; simp only [liftP]; split <;> simp

mutual
  theorem Sig2.pol_or {P Q : Nat → Bool} {d : Bool} : ∀ s : Sig2, s.pol P d = true →
      s.pol Q d = true → s.pol (fun i => P i || Q i) d = true
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig x, h₁, h₂ => by
        simp only [Sig2.pol, Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨ASig2.pol_or x h₁.1 h₂.1, ASig2.pol_or x h₁.2 h₂.2⟩
    | .str r, h₁, h₂ => Row2.pol_or r h₁ h₂
    | .rcomp r, h₁, h₂ => by
        simp only [Sig2.pol, Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨Row2.pol_or r h₁.1 h₂.1, Row2.pol_or r h₁.2 h₂.2⟩
    | .fct ks s x, h₁, h₂ => by
        simp only [Sig2.pol, Bool.and_eq_true] at h₁ h₂ ⊢
        rw [liftP_or]
        exact ⟨Sig2.pol_or s h₁.1 h₂.1, ASig2.pol_or x h₁.2 h₂.2⟩
  theorem ASig2.pol_or {P Q : Nat → Bool} {d : Bool} : ∀ x : ASig2, x.pol P d = true →
      x.pol Q d = true → x.pol (fun i => P i || Q i) d = true
    | .ex ks s, h₁, h₂ => by
        simp only [ASig2.pol] at h₁ h₂ ⊢
        rw [liftP_or]
        exact Sig2.pol_or s h₁ h₂
  theorem Row2.pol_or {P Q : Nat → Bool} {d : Bool} : ∀ r : Row2, r.pol P d = true →
      r.pol Q d = true → r.pol (fun i => P i || Q i) d = true
    | .nil, _, _ => rfl
    | .cons _ s r, h₁, h₂ => by
        simp only [Row2.pol, Bool.and_eq_true] at h₁ h₂ ⊢
        exact ⟨Sig2.pol_or s h₁.1 h₂.1, Row2.pol_or r h₁.2 h₂.2⟩
    | .tail t, h₁, h₂ => Tail2.pol_or t h₁ h₂
  theorem Tail2.pol_or {P Q : Nat → Bool} {d : Bool} : ∀ t : Tail2, t.pol P d = true →
      t.pol Q d = true → t.pol (fun i => P i || Q i) d = true
    | .var j, h₁, h₂ => by
        simp only [Tail2.pol, Bool.or_eq_true, Bool.not_eq_true'] at h₁ h₂ ⊢
        cases d <;> simp_all
    | .nest r, h₁, h₂ => Row2.pol_or r h₁ h₂
end

theorem Sig2.pol_contains {d : Bool} {s : Sig2} :
    ∀ c : List Nat, (∀ j ∈ c, s.pol (· == j) d = true) → s.pol (fun i => c.contains i) d = true
  | [], _ => by simpa using Sig2.pol_none (P := fun _ => false) (fun _ => rfl) s d
  | j :: c, h => by
      have e : (fun i => (j :: c).contains i) = fun i => (i == j) || c.contains i := by
        funext i; rw [List.contains_cons]
      rw [e]
      exact Sig2.pol_or s (h j (by simp)) (Sig2.pol_contains c fun k hk => h k (by simp [hk]))

theorem ASig2.pol_contains {d : Bool} {x : ASig2} :
    ∀ c : List Nat, (∀ j ∈ c, x.pol (· == j) d = true) → x.pol (fun i => c.contains i) d = true
  | [], _ => by simpa using ASig2.pol_none (P := fun _ => false) (fun _ => rfl) x d
  | j :: c, h => by
      have e : (fun i => (j :: c).contains i) = fun i => (i == j) || c.contains i := by
        funext i; rw [List.contains_cons]
      rw [e]
      exact ASig2.pol_or x (h j (by simp)) (ASig2.pol_contains c fun k hk => h k (by simp [hk]))

/-- The joint check always passes: the inert set is the set of candidates. -/
theorem inertEx_eq (ks : List Kind2) (s : Sig2) : inertEx ks s = inertCandEx ks s := by
  unfold inertEx
  split
  · rfl
  · rename_i h
    exact absurd (Sig2.pol_contains _ fun j hj => by
      simp only [inertCandEx, List.mem_filter, Bool.and_eq_true] at hj; exact hj.2.2) h

theorem inertFct_eq (ks : List Kind2) (s : Sig2) (x : ASig2) :
    inertFct ks s x = inertCandFct ks s x := by
  unfold inertFct
  split
  · rfl
  · rename_i h
    refine absurd ?_ h
    simp only [Bool.and_eq_true]
    refine ⟨Sig2.pol_contains _ fun j hj => ?_, ASig2.pol_contains _ fun j hj => ?_⟩ <;>
    · simp only [inertCandFct, List.mem_filter, Bool.and_eq_true] at hj
      first | exact hj.2.1.2 | exact hj.2.2

/-! ## Simple substitutions -/

/-- The map under `k` more binders. -/
def liftMap (k : Nat) (f : Nat → Option Nat) : Nat → Option Nat :=
  fun i => if i < k then some i else (f (i - k)).map (· + k)

/-- Each variable goes to a variable (`some j`) or disappears (`none`: `int` for a type, `∅` for
a row). -/
def Subst2.simple (ft fr : Nat → Option Nat) : Subst2 where
  ty i := match ft i with | some j => .var j | none => .int
  row i := match fr i with | some j => .var j | none => .nest .nil

theorem Subst2.simple_lift (ft fr : Nat → Option Nat) (k : Nat) :
    ((Subst2.simple ft fr).lift k).Eqv (Subst2.simple (liftMap k ft) (liftMap k fr)) := by
  constructor <;> intro i <;> by_cases h : i < k
  · simp [Subst2.lift, Subst.lift, Subst2.simple, liftMap, h]
  · simp only [Subst2.lift, Subst.lift, Subst2.simple, liftMap, h, ite_false]
    cases ft (i - k) <;> simp [Ty.shift, Ty.rename]
  · simp [Subst2.lift, Subst2.simple, liftMap, h]
  · simp only [Subst2.lift, Subst2.simple, liftMap, h, ite_false]
    cases fr (i - k) <;> simp [Tail2.shift, Tail2.rename, Row2.rename]

/-- A predicate pulled back along a map. -/
def pullP (fr : Nat → Option Nat) (P : Nat → Bool) : Nat → Bool :=
  fun i => match fr i with | some j => P j | none => false

theorem pullP_lift (k : Nat) (fr : Nat → Option Nat) (P : Nat → Bool) :
    pullP (liftMap k fr) (liftP k P) = liftP k (pullP fr P) := by
  funext i
  by_cases h : i < k
  · simp [pullP, liftMap, liftP, h]
  · simp only [pullP, liftMap, liftP, h, ite_false]
    cases fr (i - k) <;> simp

theorem unbind2_filterMap_liftMap (k : Nat) (f : Nat → Option Nat) (l : List Nat) :
    unbind2 k (l.filterMap (liftMap k f)) = (unbind2 k l).filterMap f := by
  simp only [unbind2, List.filterMap_filterMap]
  congr 1
  funext i
  by_cases h : i < k
  · simp [liftMap, h]
  · simp only [liftMap, h, ite_false, Option.bind_some]
    cases f (i - k) <;> simp

theorem Ty.fvs_simple (ft fr : Nat → Option Nat) :
    ∀ t : Ty, (t.subst (Subst2.simple ft fr).ty).fvs = t.fvs.filterMap ft
  | .var i => by
      simp only [Ty.subst, Subst2.simple, Ty.fvs]
      cases e : ft i <;> simp [Ty.fvs, e]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      simp [Ty.subst, Ty.fvs, Ty.fvs_simple ft fr a, Ty.fvs_simple ft fr b, List.filterMap_append]

mutual
  theorem Sig2.tyFv_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat),
      (s.subst (Subst2.simple ft fr)).tyFv = s.tyFv.filterMap ft
    | .val t, ft, fr => Ty.fvs_simple ft fr t
    | .typ t, ft, fr => Ty.fvs_simple ft fr t
    | .sig x, ft, fr => ASig2.tyFv_simple x ft fr
    | .str r, ft, fr => Row2.tyFv_simple r ft fr
    | .rcomp r, ft, fr => Row2.tyFv_simple r ft fr
    | .fct ks s x, ft, fr => by
        simp only [Sig2.subst, Sig2.tyFv]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), ASig2.subst_ext (Subst2.simple_lift ft fr _),
          Sig2.tyFv_simple s, ASig2.tyFv_simple x, ← List.filterMap_append,
          unbind2_filterMap_liftMap]
  theorem ASig2.tyFv_simple : ∀ (x : ASig2) (ft fr : Nat → Option Nat),
      (x.subst (Subst2.simple ft fr)).tyFv = x.tyFv.filterMap ft
    | .ex ks s, ft, fr => by
        simp only [ASig2.subst, ASig2.tyFv]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), Sig2.tyFv_simple s,
          unbind2_filterMap_liftMap]
  theorem Row2.tyFv_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat),
      (r.subst (Subst2.simple ft fr)).tyFv = r.tyFv.filterMap ft
    | .nil, _, _ => rfl
    | .cons _ s r, ft, fr => by
        simp [Row2.subst, Row2.tyFv, Sig2.tyFv_simple s, Row2.tyFv_simple r, List.filterMap_append]
    | .tail t, ft, fr => Tail2.tyFv_simple t ft fr
  theorem Tail2.tyFv_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat),
      (t.subst (Subst2.simple ft fr)).tyFv = t.tyFv.filterMap ft
    | .var j, ft, fr => by
        simp only [Tail2.subst, Subst2.simple, Tail2.tyFv]
        cases fr j <;> simp [Tail2.tyFv, Row2.tyFv]
    | .nest r, ft, fr => Row2.tyFv_simple r ft fr
end

mutual
  theorem Sig2.rowFv_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat),
      (s.subst (Subst2.simple ft fr)).rowFv = s.rowFv.filterMap fr
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig x, ft, fr => ASig2.rowFv_simple x ft fr
    | .str r, ft, fr => Row2.rowFv_simple r ft fr
    | .rcomp r, ft, fr => Row2.rowFv_simple r ft fr
    | .fct ks s x, ft, fr => by
        simp only [Sig2.subst, Sig2.rowFv]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), ASig2.subst_ext (Subst2.simple_lift ft fr _),
          Sig2.rowFv_simple s, ASig2.rowFv_simple x, ← List.filterMap_append,
          unbind2_filterMap_liftMap]
  theorem ASig2.rowFv_simple : ∀ (x : ASig2) (ft fr : Nat → Option Nat),
      (x.subst (Subst2.simple ft fr)).rowFv = x.rowFv.filterMap fr
    | .ex ks s, ft, fr => by
        simp only [ASig2.subst, ASig2.rowFv]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), Sig2.rowFv_simple s,
          unbind2_filterMap_liftMap]
  theorem Row2.rowFv_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat),
      (r.subst (Subst2.simple ft fr)).rowFv = r.rowFv.filterMap fr
    | .nil, _, _ => rfl
    | .cons _ s r, ft, fr => by
        simp [Row2.subst, Row2.rowFv, Sig2.rowFv_simple s, Row2.rowFv_simple r, List.filterMap_append]
    | .tail t, ft, fr => Tail2.rowFv_simple t ft fr
  theorem Tail2.rowFv_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat),
      (t.subst (Subst2.simple ft fr)).rowFv = t.rowFv.filterMap fr
    | .var j, ft, fr => by
        simp only [Tail2.subst, Subst2.simple, Tail2.rowFv]
        cases e : fr j <;> simp [Tail2.rowFv, Row2.rowFv, e]
    | .nest r, ft, fr => Row2.rowFv_simple r ft fr
end

mutual
  theorem Sig2.pol_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat) (P : Nat → Bool) (d : Bool),
      (s.subst (Subst2.simple ft fr)).pol P d = s.pol (pullP fr P) d
    | .val _, _, _, _, _ => rfl
    | .typ _, _, _, _, _ => rfl
    | .sig x, ft, fr, P, d => by
        simp only [Sig2.subst, Sig2.pol, ASig2.pol_simple x ft fr]
    | .str r, ft, fr, P, d => Row2.pol_simple r ft fr P d
    | .rcomp r, ft, fr, P, d => by
        simp only [Sig2.subst, Sig2.pol, Row2.pol_simple r ft fr]
    | .fct ks s x, ft, fr, P, d => by
        simp only [Sig2.subst, Sig2.pol]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), ASig2.subst_ext (Subst2.simple_lift ft fr _),
          Sig2.pol_simple s, ASig2.pol_simple x, pullP_lift]
  theorem ASig2.pol_simple : ∀ (x : ASig2) (ft fr : Nat → Option Nat) (P : Nat → Bool) (d : Bool),
      (x.subst (Subst2.simple ft fr)).pol P d = x.pol (pullP fr P) d
    | .ex ks s, ft, fr, P, d => by
        simp only [ASig2.subst, ASig2.pol]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), Sig2.pol_simple s, pullP_lift]
  theorem Row2.pol_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat) (P : Nat → Bool) (d : Bool),
      (r.subst (Subst2.simple ft fr)).pol P d = r.pol (pullP fr P) d
    | .nil, _, _, _, _ => rfl
    | .cons _ s r, ft, fr, P, d => by
        simp only [Row2.subst, Row2.pol, Sig2.pol_simple s, Row2.pol_simple r]
    | .tail t, ft, fr, P, d => Tail2.pol_simple t ft fr P d
  theorem Tail2.pol_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat) (P : Nat → Bool) (d : Bool),
      (t.subst (Subst2.simple ft fr)).pol P d = t.pol (pullP fr P) d
    | .var j, ft, fr, P, d => by
        simp only [Tail2.subst, Subst2.simple, Tail2.pol, pullP]
        cases fr j <;> simp [Tail2.pol, Row2.pol]
    | .nest r, ft, fr, P, d => Row2.pol_simple r ft fr P d
end

theorem tyRoots_typ_simple (ft fr : Nat → Option Nat) (t : Ty) :
    (Sig2.typ (t.subst (Subst2.simple ft fr).ty)).tyRoots = (Sig2.typ t).tyRoots.filterMap ft := by
  cases t with
  | var i =>
      simp only [Ty.subst, Subst2.simple]
      cases e : ft i <;> simp [Sig2.tyRoots, e]
  | _ => simp [Ty.subst, Sig2.tyRoots]

mutual
  theorem Sig2.tyRoots_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat),
      (s.subst (Subst2.simple ft fr)).tyRoots = s.tyRoots.filterMap ft
    | .typ t, ft, fr => tyRoots_typ_simple ft fr t
    | .str r, ft, fr => Row2.tyRoots_simple r ft fr
    | .val _, _, _ => rfl
    | .sig _, _, _ => rfl
    | .rcomp _, _, _ => rfl
    | .fct _ _ _, _, _ => rfl
  theorem Row2.tyRoots_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat),
      (r.subst (Subst2.simple ft fr)).tyRoots = r.tyRoots.filterMap ft
    | .nil, _, _ => rfl
    | .cons _ s r, ft, fr => by
        simp [Row2.subst, Row2.tyRoots, Sig2.tyRoots_simple s, Row2.tyRoots_simple r,
          List.filterMap_append]
    | .tail t, ft, fr => Tail2.tyRoots_simple t ft fr
  theorem Tail2.tyRoots_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat),
      (t.subst (Subst2.simple ft fr)).tyRoots = t.tyRoots.filterMap ft
    | .var j, ft, fr => by
        simp only [Tail2.subst, Subst2.simple, Tail2.tyRoots]
        cases fr j <;> simp [Tail2.tyRoots, Row2.tyRoots]
    | .nest r, ft, fr => Row2.tyRoots_simple r ft fr
end

theorem Row2.tailVar_simple (ft fr : Nat → Option Nat) (r : Row2) :
    (r.subst (Subst2.simple ft fr)).tailVar = r.tailVar.bind fr := by
  rw [Row2.subst_tailVar]
  cases r.tailVar with
  | none => rfl
  | some j =>
      simp only [Option.bind_some, Subst2.simple]
      cases fr j <;> simp [Tail2.tailVar, Row2.tailVar]

theorem Option.toList_bind' (o : Option Nat) (f : Nat → Option Nat) :
    (o.bind f).toList = o.toList.filterMap f := by
  cases o with
  | none => rfl
  | some a => simp only [Option.bind_some, Option.toList_some, List.filterMap_cons,
      List.filterMap_nil]; cases f a <;> rfl

mutual
  theorem Sig2.compRoots_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat),
      (s.subst (Subst2.simple ft fr)).compRoots = s.compRoots.filterMap fr
    | .rcomp r, ft, fr => by
        simp only [Sig2.subst, Sig2.compRoots, Row2.tailVar_simple, Option.toList_bind']
    | .str r, ft, fr => Row2.compRoots_simple r ft fr
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig _, _, _ => rfl
    | .fct _ _ _, _, _ => rfl
  theorem Row2.compRoots_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat),
      (r.subst (Subst2.simple ft fr)).compRoots = r.compRoots.filterMap fr
    | .nil, _, _ => rfl
    | .cons _ s r, ft, fr => by
        simp [Row2.subst, Row2.compRoots, Sig2.compRoots_simple s, Row2.compRoots_simple r,
          List.filterMap_append]
    | .tail t, ft, fr => Tail2.compRoots_simple t ft fr
  theorem Tail2.compRoots_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat),
      (t.subst (Subst2.simple ft fr)).compRoots = t.compRoots.filterMap fr
    | .var j, ft, fr => by
        simp only [Tail2.subst, Subst2.simple, Tail2.compRoots]
        cases fr j <;> simp [Tail2.compRoots, Row2.compRoots]
    | .nest r, ft, fr => Row2.compRoots_simple r ft fr
end

mutual
  theorem Sig2.tailRoots_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat),
      (s.subst (Subst2.simple ft fr)).tailRoots = s.tailRoots.filterMap fr
    | .str r, ft, fr => by
        simp only [Sig2.subst, Sig2.tailRoots, Row2.tailVar_simple, Option.toList_bind',
          Row2.tailRoots_simple r ft fr, List.filterMap_append]
    | .rcomp _, _, _ => rfl
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig _, _, _ => rfl
    | .fct _ _ _, _, _ => rfl
  theorem Row2.tailRoots_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat),
      (r.subst (Subst2.simple ft fr)).tailRoots = r.tailRoots.filterMap fr
    | .nil, _, _ => rfl
    | .cons _ s r, ft, fr => by
        simp [Row2.subst, Row2.tailRoots, Sig2.tailRoots_simple s, Row2.tailRoots_simple r,
          List.filterMap_append]
    | .tail t, ft, fr => Tail2.tailRoots_simple t ft fr
  theorem Tail2.tailRoots_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat),
      (t.subst (Subst2.simple ft fr)).tailRoots = t.tailRoots.filterMap fr
    | .var j, ft, fr => by
        simp only [Tail2.subst, Subst2.simple, Tail2.tailRoots]
        cases fr j <;> simp [Tail2.tailRoots, Row2.tailRoots]
    | .nest r, ft, fr => Row2.tailRoots_simple r ft fr
end

/-! ## The lists through the flat view; flattening changes none of them -/

mutual
  theorem Row2.tyFv_eq : ∀ r : Row2, r.tyFv = r.fields.flatMap (·.2.tyFv)
    | .nil => rfl
    | .cons _ s r => by simp [Row2.tyFv, Row2.fields, Row2.tyFv_eq r]
    | .tail t => Tail2.tyFv_eq t
  theorem Tail2.tyFv_eq : ∀ t : Tail2, t.tyFv = t.fields.flatMap (·.2.tyFv)
    | .var _ => rfl
    | .nest r => Row2.tyFv_eq r
end

mutual
  theorem Row2.rowFv_eq : ∀ r : Row2, r.rowFv = r.fields.flatMap (·.2.rowFv) ++ r.tailVar.toList
    | .nil => rfl
    | .cons _ s r => by simp [Row2.rowFv, Row2.fields, Row2.tailVar, Row2.rowFv_eq r]
    | .tail t => Tail2.rowFv_eq t
  theorem Tail2.rowFv_eq : ∀ t : Tail2, t.rowFv = t.fields.flatMap (·.2.rowFv) ++ t.tailVar.toList
    | .var _ => rfl
    | .nest r => Row2.rowFv_eq r
end

mutual
  theorem Row2.tyRoots_eq : ∀ r : Row2, r.tyRoots = r.fields.flatMap (·.2.tyRoots)
    | .nil => rfl
    | .cons _ s r => by simp [Row2.tyRoots, Row2.fields, Row2.tyRoots_eq r]
    | .tail t => Tail2.tyRoots_eq t
  theorem Tail2.tyRoots_eq : ∀ t : Tail2, t.tyRoots = t.fields.flatMap (·.2.tyRoots)
    | .var _ => rfl
    | .nest r => Row2.tyRoots_eq r
end

mutual
  theorem Row2.compRoots_eq : ∀ r : Row2, r.compRoots = r.fields.flatMap (·.2.compRoots)
    | .nil => rfl
    | .cons _ s r => by simp [Row2.compRoots, Row2.fields, Row2.compRoots_eq r]
    | .tail t => Tail2.compRoots_eq t
  theorem Tail2.compRoots_eq : ∀ t : Tail2, t.compRoots = t.fields.flatMap (·.2.compRoots)
    | .var _ => rfl
    | .nest r => Row2.compRoots_eq r
end

mutual
  theorem Row2.tailRoots_eq : ∀ r : Row2, r.tailRoots = r.fields.flatMap (·.2.tailRoots)
    | .nil => rfl
    | .cons _ s r => by simp [Row2.tailRoots, Row2.fields, Row2.tailRoots_eq r]
    | .tail t => Tail2.tailRoots_eq t
  theorem Tail2.tailRoots_eq : ∀ t : Tail2, t.tailRoots = t.fields.flatMap (·.2.tailRoots)
    | .var _ => rfl
    | .nest r => Row2.tailRoots_eq r
end

mutual
  theorem Row2.pol_eq (P : Nat → Bool) (d : Bool) : ∀ r : Row2,
      r.pol P d = (r.fields.all (fun p => p.2.pol P d) && r.tailVar.all fun j => d || !P j)
    | .nil => rfl
    | .cons _ s r => by
        simp only [Row2.pol, Row2.fields, Row2.tailVar, List.all_cons, Row2.pol_eq P d r,
          Bool.and_assoc]
    | .tail t => Tail2.pol_eq P d t
  theorem Tail2.pol_eq (P : Nat → Bool) (d : Bool) : ∀ t : Tail2,
      t.pol P d = (t.fields.all (fun p => p.2.pol P d) && t.tailVar.all fun j => d || !P j)
    | .var _ => by simp [Tail2.pol, Tail2.fields, Tail2.tailVar]
    | .nest r => Row2.pol_eq P d r
end

theorem List.flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

theorem List.all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.all_cons]
      rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- Flattening keeps the lists and polarities of `nf`. -/
def FlatInv (s : Sig2) : Prop :=
  s.flatten.tyFv = s.tyFv ∧ s.flatten.rowFv = s.rowFv ∧ s.flatten.tyRoots = s.tyRoots ∧
    s.flatten.compRoots = s.compRoots ∧ s.flatten.tailRoots = s.tailRoots ∧
    ∀ P d, s.flatten.pol P d = s.pol P d

def AFlatInv (x : ASig2) : Prop :=
  x.flatten.tyFv = x.tyFv ∧ x.flatten.rowFv = x.rowFv ∧ ∀ P d, x.flatten.pol P d = x.pol P d

/-- A row rebuilt from its flattened fields has the same lists. -/
theorem Row2.flatInv_rebuild (r : Row2) (h : ∀ p ∈ r.fields, FlatInv p.2) :
    (Row2.ofFlat r.flatFields r.tailVar).tyFv = r.tyFv ∧
    (Row2.ofFlat r.flatFields r.tailVar).rowFv = r.rowFv ∧
    (Row2.ofFlat r.flatFields r.tailVar).tyRoots = r.tyRoots ∧
    (Row2.ofFlat r.flatFields r.tailVar).compRoots = r.compRoots ∧
    (Row2.ofFlat r.flatFields r.tailVar).tailRoots = r.tailRoots ∧
    (Row2.ofFlat r.flatFields r.tailVar).tailVar = r.tailVar ∧
    ∀ P d, (Row2.ofFlat r.flatFields r.tailVar).pol P d = r.pol P d := by
  have hf := Row2.ofFlat_fields r.flatFields r.tailVar
  have ht := Row2.ofFlat_tailVar r.flatFields r.tailVar
  rw [Row2.flatFields_eq] at hf ht
  rw [Row2.flatFields_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ht, fun P d => ?_⟩
  · rw [Row2.tyFv_eq, hf, Row2.tyFv_eq, List.flatMap_map]
    exact List.flatMap_congr' fun p hp => (h p hp).1
  · rw [Row2.rowFv_eq, hf, ht, Row2.rowFv_eq, List.flatMap_map]
    rw [List.flatMap_congr' fun p hp => (h p hp).2.1]
  · rw [Row2.tyRoots_eq, hf, Row2.tyRoots_eq, List.flatMap_map]
    exact List.flatMap_congr' fun p hp => (h p hp).2.2.1
  · rw [Row2.compRoots_eq, hf, Row2.compRoots_eq, List.flatMap_map]
    exact List.flatMap_congr' fun p hp => (h p hp).2.2.2.1
  · rw [Row2.tailRoots_eq, hf, Row2.tailRoots_eq, List.flatMap_map]
    exact List.flatMap_congr' fun p hp => (h p hp).2.2.2.2.1
  · rw [Row2.pol_eq, hf, ht, Row2.pol_eq, List.all_map]
    congr 1
    exact List.all_congr' fun p hp => (h p hp).2.2.2.2.2 P d

mutual
  theorem Sig2.flatInv : ∀ s : Sig2, FlatInv s
    | .val _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | .typ _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | .sig x => by
        obtain ⟨h₁, h₂, h₃⟩ := ASig2.flatInv x
        exact ⟨h₁, h₂, rfl, rfl, rfl, fun P d => by simp only [Sig2.flatten, Sig2.pol, h₃]⟩
    | .str r => by
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := Row2.flatInv_rebuild r (Row2.flatInv r)
        refine ⟨h₁, h₂, h₃, h₄, ?_, h₇⟩
        simp only [Sig2.flatten, Sig2.tailRoots, h₆, h₅]
    | .rcomp r => by
        obtain ⟨h₁, h₂, -, -, -, h₆, h₇⟩ := Row2.flatInv_rebuild r (Row2.flatInv r)
        refine ⟨h₁, h₂, rfl, ?_, rfl, fun P d => by simp only [Sig2.flatten, Sig2.pol, h₇]⟩
        simp only [Sig2.flatten, Sig2.compRoots, h₆]
    | .fct ks s x => by
        obtain ⟨a₁, a₂, -, -, -, a₆⟩ := Sig2.flatInv s
        obtain ⟨b₁, b₂, b₃⟩ := ASig2.flatInv x
        refine ⟨?_, ?_, rfl, rfl, rfl, fun P d => ?_⟩
        · simp only [Sig2.flatten, Sig2.tyFv, a₁, b₁]
        · simp only [Sig2.flatten, Sig2.rowFv, a₂, b₂]
        · simp only [Sig2.flatten, Sig2.pol, a₆, b₃]
  theorem ASig2.flatInv : ∀ x : ASig2, AFlatInv x
    | .ex ks s => by
        obtain ⟨a₁, a₂, -, -, -, a₆⟩ := Sig2.flatInv s
        exact ⟨by simp only [ASig2.flatten, ASig2.tyFv, a₁],
          by simp only [ASig2.flatten, ASig2.rowFv, a₂],
          fun P d => by simp only [ASig2.flatten, ASig2.pol, a₆]⟩
  theorem Row2.flatInv : ∀ r : Row2, ∀ p ∈ r.fields, FlatInv p.2
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatInv s
        · exact Row2.flatInv r p hp
    | .tail t, p, hp => Tail2.flatInv t p hp
  theorem Tail2.flatInv : ∀ t : Tail2, ∀ p ∈ t.fields, FlatInv p.2
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.flatInv r p hp
end

/-! ## Flattening after a substitution absorbs earlier flattening -/

theorem Row2.subst_flatFields_view (τ : Subst2) {r r' : Row2} (ht : r'.tailVar = r.tailVar)
    (hf : (r'.fields.map fun p => (p.1, (p.2.subst τ).flatten)) =
      (r.fields.map fun p => (p.1, (p.2.subst τ).flatten))) :
    (r'.subst τ).flatFields = (r.subst τ).flatFields ∧ (r'.subst τ).tailVar = (r.subst τ).tailVar := by
  refine ⟨?_, by rw [Row2.subst_tailVar, Row2.subst_tailVar, ht]⟩
  rw [Row2.flatFields_eq, Row2.flatFields_eq, Row2.subst_fields, Row2.subst_fields, ht,
    List.map_append, List.map_append, List.map_map, List.map_map]
  congr 1

mutual
  /-- `(Σ↓[τ])↓ = (Σ[τ])↓`, writing `↓` for flattening. -/
  theorem Sig2.flatten_subst_flatten (τ : Subst2) : ∀ s : Sig2,
      (s.flatten.subst τ).flatten = (s.subst τ).flatten
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp only [Sig2.flatten, Sig2.subst, ASig2.flatten_subst_flatten τ x]
    | .str r => by
        obtain ⟨h₁, h₂⟩ := Row2.subst_flatFields_view τ (r := r)
          (r' := Row2.ofFlat r.flatFields r.tailVar) (Row2.ofFlat_tailVar _ _) (by
            rw [Row2.ofFlat_fields, Row2.flatFields_eq, List.map_map]
            exact List.map_congr_left fun p hp => by
              simp [Row2.flatten_subst_flatten τ r p hp])
        simp only [Sig2.flatten, Sig2.subst, h₁, h₂]
    | .rcomp r => by
        obtain ⟨h₁, h₂⟩ := Row2.subst_flatFields_view τ (r := r)
          (r' := Row2.ofFlat r.flatFields r.tailVar) (Row2.ofFlat_tailVar _ _) (by
            rw [Row2.ofFlat_fields, Row2.flatFields_eq, List.map_map]
            exact List.map_congr_left fun p hp => by
              simp [Row2.flatten_subst_flatten τ r p hp])
        simp only [Sig2.flatten, Sig2.subst, h₁, h₂]
    | .fct ks s x => by
        simp only [Sig2.flatten, Sig2.subst, Sig2.flatten_subst_flatten _ s,
          ASig2.flatten_subst_flatten _ x]
  theorem ASig2.flatten_subst_flatten (τ : Subst2) : ∀ x : ASig2,
      (x.flatten.subst τ).flatten = (x.subst τ).flatten
    | .ex ks s => by simp only [ASig2.flatten, ASig2.subst, Sig2.flatten_subst_flatten _ s]
  theorem Row2.flatten_subst_flatten (τ : Subst2) : ∀ r : Row2, ∀ p ∈ r.fields,
      (p.2.flatten.subst τ).flatten = (p.2.subst τ).flatten
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_subst_flatten τ s
        · exact Row2.flatten_subst_flatten τ r p hp
    | .tail t, p, hp => Tail2.flatten_subst_flatten τ t p hp
  theorem Tail2.flatten_subst_flatten (τ : Subst2) : ∀ t : Tail2, ∀ p ∈ t.fields,
      (p.2.flatten.subst τ).flatten = (p.2.subst τ).flatten
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.flatten_subst_flatten τ r p hp
end

theorem Sig2.flatten_flatten (s : Sig2) : s.flatten.flatten = s.flatten := by
  have := Sig2.flatten_subst_flatten Subst2.id s
  rwa [Sig2.subst_id, Sig2.subst_id] at this

theorem ASig2.flatten_flatten (x : ASig2) : x.flatten.flatten = x.flatten := by
  have := ASig2.flatten_subst_flatten Subst2.id x
  rwa [ASig2.subst_id, ASig2.subst_id] at this

/-! ## `nf` commutes with simple substitutions -/

theorem insertField_map (g : Sig2 → Sig2) (l : Label) (s : Sig2) :
    ∀ fs : List (Label × Sig2), insertField l (g s) (fs.map fun p => (p.1, g p.2)) =
      (insertField l s fs).map fun p => (p.1, g p.2)
  | [] => rfl
  | (k, t) :: fs => by
      simp only [List.map_cons, insertField]
      split
      · rfl
      · simp only [List.map_cons, insertField_map g l s fs]

theorem Row2.subst_simple_fields (ft fr : Nat → Option Nat) (r : Row2) :
    (r.subst (Subst2.simple ft fr)).fields =
      r.fields.map fun p => (p.1, p.2.subst (Subst2.simple ft fr)) := by
  rw [Row2.subst_fields]
  cases r.tailVar with
  | none => simp
  | some j =>
      simp only [Subst2.simple]
      cases fr j <;> simp [Tail2.fields, Row2.fields]

/-- `canon2` as a simple substitution. -/
def canonMap (n : Nat) (order : List Nat) : Nat → Option Nat :=
  fun i => if i < n then order.idxOf? i else some (i - n + order.length)

theorem canon2_simple (n : Nat) (order : List Nat) :
    (canon2 n order).Eqv (Subst2.simple (canonMap n order) (canonMap n order)) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp only [canon2, Subst2.simple, canonMap, h, ite_true]; cases List.idxOf? i order <;> rfl
  · simp [canon2, Subst2.simple, canonMap, h]
  · simp only [canon2, Subst2.simple, canonMap, h, ite_true]; cases List.idxOf? i order <;> rfl
  · simp [canon2, Subst2.simple, canonMap, h]

/-- Below `k`, a lifted map is the identity, and above it stays above. -/
theorem filter_filterMap_liftMap (k : Nat) (f : Nat → Option Nat) (q : Nat → Bool) (l : List Nat) :
    (l.filterMap (liftMap k f)).filter (fun i => decide (i < k) && q i) =
      l.filter (fun i => decide (i < k) && q i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : a < k
      · simp [liftMap, h, List.filter_cons, ih]
      · simp only [List.filterMap_cons, liftMap, h, ite_false]
        cases e : f (a - k) with
        | none => simp [h, ih]
        | some j => simp [List.filter_cons, h, show ¬ (j + k < k) by omega, ih]

theorem mem_filterMap_liftMap {k i : Nat} {f : Nat → Option Nat} {l : List Nat} (hi : i < k) :
    i ∈ l.filterMap (liftMap k f) ↔ i ∈ l := by
  simp only [List.mem_filterMap, liftMap]
  constructor
  · rintro ⟨a, ha, e⟩
    split at e
    · cases e; exact ha
    · cases e' : f (a - k) <;> simp [e'] at e; omega
  · intro h; exact ⟨i, h, by simp [hi]⟩

theorem pullP_liftMap_beq {k i : Nat} (f : Nat → Option Nat) (hi : i < k) :
    pullP (liftMap k f) (· == i) = (· == i) := by
  funext j
  by_cases h : j < k
  · simp [pullP, liftMap, h]
  · simp only [pullP, liftMap, h, ite_false]
    have hji : j ≠ i := by omega
    cases f (j - k) with
    | none => simp [hji]
    | some a =>
      simp only [Option.map_some]
      rw [beq_eq_false_iff_ne.mpr hji, beq_eq_false_iff_ne.mpr (by omega)]

theorem contains_filterMap_liftMap {k i : Nat} {f : Nat → Option Nat} {l : List Nat}
    (hi : i < k) : (l.filterMap (liftMap k f)).contains i = l.contains i := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_filterMap_liftMap hi]

/-- A simple substitution of the outer variables leaves a binder's candidates alone. -/
theorem inertCandFct_simple (ks : List Kind2) (s : Sig2) (x : ASig2) (ft fr : Nat → Option Nat) :
    inertCandFct ks ((s.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten)
      ((x.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten) =
      inertCandFct ks s x := by
  unfold inertCandFct
  apply List.filter_congr
  intro i hi
  have hik : i < ks.length := List.mem_range.mp hi
  obtain ⟨a₁, -, -, -, -, a₆⟩ := Sig2.flatInv (s.subst (Subst2.simple (liftMap ks.length ft)
    (liftMap ks.length fr)))
  obtain ⟨b₁, -, b₃⟩ := ASig2.flatInv (x.subst (Subst2.simple (liftMap ks.length ft)
    (liftMap ks.length fr)))
  simp only [rowCand, a₁, b₁, a₆, b₃, Sig2.tyFv_simple, ASig2.tyFv_simple, Sig2.pol_simple,
    ASig2.pol_simple, pullP_liftMap_beq _ hik, ← List.filterMap_append,
    contains_filterMap_liftMap hik]

theorem inertCandEx_simple (ks : List Kind2) (s : Sig2) (ft fr : Nat → Option Nat) :
    inertCandEx ks ((s.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten) =
      inertCandEx ks s := by
  unfold inertCandEx
  apply List.filter_congr
  intro i hi
  have hik : i < ks.length := List.mem_range.mp hi
  obtain ⟨a₁, -, -, -, -, a₆⟩ := Sig2.flatInv (s.subst (Subst2.simple (liftMap ks.length ft)
    (liftMap ks.length fr)))
  simp only [rowCand, a₁, a₆, Sig2.tyFv_simple, Sig2.pol_simple, pullP_liftMap_beq _ hik,
    contains_filterMap_liftMap hik]

theorem nfOrder_liftMap (k : Nat) (I : List Nat) (f g : Nat → Option Nat) (tys rows : List Nat) :
    nfOrder k I (tys.filterMap (liftMap k f)) (rows.filterMap (liftMap k g)) = nfOrder k I tys rows := by
  simp only [nfOrder, List.filter_append, filter_filterMap_liftMap k f (fun i => !I.contains i),
    filter_filterMap_liftMap k g (fun i => !I.contains i)]

theorem canon2_comm (k : Nat) (order : List Nat) (ft fr : Nat → Option Nat) :
    ((Subst2.simple (liftMap k ft) (liftMap k fr)).comp (canon2 k order)).Eqv
      ((canon2 k order).comp ((Subst2.simple ft fr).lift order.length)) := by
  constructor <;> intro i <;> by_cases h : i < k
  · simp only [Subst2.comp, Subst2.simple, liftMap, h, ite_true, Ty.subst, canon2]
    cases e : order.idxOf? i with
    | none => rfl
    | some j =>
        have := (idxOf?_spec e).1
        simp [Ty.subst, Subst2.lift, Subst.lift, this]
  · simp only [Subst2.comp, Subst2.simple, liftMap, h, ite_false, canon2]
    simp only [Ty.subst, Subst2.lift, Subst.lift, show ¬ (i - k + order.length < order.length) by omega,
      ite_false, show i - k + order.length - order.length = i - k by omega]
    cases ft (i - k) with
    | none => simp [Ty.subst, Ty.shift, Ty.rename]
    | some j =>
        simp [Ty.subst, Ty.shift, Ty.rename, show ¬ (j + k < k) by omega]
  · simp only [Subst2.comp, Subst2.simple, liftMap, h, ite_true, Tail2.subst, canon2]
    cases e : order.idxOf? i with
    | none => simp [Tail2.subst, Row2.subst]
    | some j =>
        have := (idxOf?_spec e).1
        simp [Tail2.subst, Subst2.lift, this]
  · simp only [Subst2.comp, Subst2.simple, liftMap, h, ite_false, canon2]
    simp only [Tail2.subst, Subst2.lift, show ¬ (i - k + order.length < order.length) by omega,
      ite_false, show i - k + order.length - order.length = i - k by omega]
    cases fr (i - k) with
    | none => simp [Tail2.subst, Tail2.shift, Tail2.rename, Row2.rename, Row2.subst]
    | some j =>
        simp [Tail2.subst, Tail2.shift, Tail2.rename, show ¬ (j + k < k) by omega]

/-- The lists `nf` reads, after a simple substitution of the outer variables and flattening. -/
theorem lists_simple (k : Nat) (ft fr : Nat → Option Nat) (s : Sig2) :
    ((s.subst (Subst2.simple (liftMap k ft) (liftMap k fr))).flatten).tyRoots = s.tyRoots.filterMap (liftMap k ft) ∧
    ((s.subst (Subst2.simple (liftMap k ft) (liftMap k fr))).flatten).tyFv = s.tyFv.filterMap (liftMap k ft) ∧
    ((s.subst (Subst2.simple (liftMap k ft) (liftMap k fr))).flatten).compRoots = s.compRoots.filterMap (liftMap k fr) ∧
    ((s.subst (Subst2.simple (liftMap k ft) (liftMap k fr))).flatten).tailRoots = s.tailRoots.filterMap (liftMap k fr) ∧
    ((s.subst (Subst2.simple (liftMap k ft) (liftMap k fr))).flatten).rowFv = s.rowFv.filterMap (liftMap k fr) := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, -⟩ := Sig2.flatInv (s.subst (Subst2.simple (liftMap k ft) (liftMap k fr)))
  exact ⟨a₃ ▸ Sig2.tyRoots_simple s _ _, a₁ ▸ Sig2.tyFv_simple s _ _, a₄ ▸ Sig2.compRoots_simple s _ _,
    a₅ ▸ Sig2.tailRoots_simple s _ _, a₂ ▸ Sig2.rowFv_simple s _ _⟩

theorem Sig2.nfFct_simple (ks : List Kind2) (D : Sig2) (X : ASig2) (ft fr : Nat → Option Nat) :
    Sig2.nfFct ks ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten)
      ((X.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten) =
      ((Sig2.nfFct ks D X).subst (Subst2.simple ft fr)).flatten := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := lists_simple ks.length ft fr D
  obtain ⟨x₁, x₂, -⟩ := ASig2.flatInv (X.subst (Subst2.simple (liftMap ks.length ft)
    (liftMap ks.length fr)))
  have hord : nfOrder ks.length (inertFct ks
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten)
        ((X.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten))
      (((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tyRoots ++
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tyFv ++
        ((X.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tyFv)
      (((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).compRoots ++
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tailRoots ++
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).rowFv ++
        ((X.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).rowFv) =
      nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
        (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) := by
    rw [inertFct_eq, inertFct_eq, inertCandFct_simple, d₁, d₂, d₃, d₄, d₅, x₁, x₂,
      ASig2.tyFv_simple, ASig2.rowFv_simple, ← List.filterMap_append, ← List.filterMap_append,
      ← List.filterMap_append, ← List.filterMap_append, ← List.filterMap_append, nfOrder_liftMap]
  simp only [Sig2.nfFct]
  rw [hord]
  generalize nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv) = o
  simp only [Sig2.subst, Sig2.flatten, nfKinds_length, Sig2.flatten_subst_flatten,
    ASig2.flatten_subst_flatten, Sig2.subst_comp, ASig2.subst_comp,
    Sig2.subst_ext (canon2_comm ks.length o ft fr), ASig2.subst_ext (canon2_comm ks.length o ft fr)]

theorem ASig2.nfEx_simple (ks : List Kind2) (D : Sig2) (ft fr : Nat → Option Nat) :
    ASig2.nfEx ks ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten) =
      ((ASig2.nfEx ks D).subst (Subst2.simple ft fr)).flatten := by
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := lists_simple ks.length ft fr D
  have hord : nfOrder ks.length (inertEx ks
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten))
      (((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tyRoots ++
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tyFv)
      (((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).compRoots ++
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).tailRoots ++
        ((D.subst (Subst2.simple (liftMap ks.length ft) (liftMap ks.length fr))).flatten).rowFv) =
      nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
        (D.compRoots ++ D.tailRoots ++ D.rowFv) := by
    rw [inertEx_eq, inertEx_eq, inertCandEx_simple, d₁, d₂, d₃, d₄, d₅,
      ← List.filterMap_append, ← List.filterMap_append, ← List.filterMap_append, nfOrder_liftMap]
  simp only [ASig2.nfEx]
  rw [hord]
  generalize nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
    (D.compRoots ++ D.tailRoots ++ D.rowFv) = o
  simp only [ASig2.subst, ASig2.flatten, nfKinds_length, Sig2.flatten_subst_flatten,
    Sig2.subst_comp, Sig2.subst_ext (canon2_comm ks.length o ft fr)]

theorem Row2.rebuild_simple (ft fr : Nat → Option Nat) (fs : List (Label × Sig2)) (t : Option Nat) :
    ((Row2.ofFlat fs t).subst (Subst2.simple ft fr)).flatFields =
      fs.map (fun p => (p.1, (p.2.subst (Subst2.simple ft fr)).flatten)) ∧
    ((Row2.ofFlat fs t).subst (Subst2.simple ft fr)).tailVar = t.bind fr := by
  refine ⟨?_, by rw [Row2.tailVar_simple, Row2.ofFlat_tailVar]⟩
  rw [Row2.flatFields_eq, Row2.subst_simple_fields, Row2.ofFlat_fields, List.map_map]
  rfl

mutual
  /-- **`nf` commutes with simple substitutions**, up to flattening. -/
  theorem Sig2.nf_simple : ∀ (s : Sig2) (ft fr : Nat → Option Nat),
      (s.subst (Subst2.simple ft fr)).nf = (s.nf.subst (Subst2.simple ft fr)).flatten
    | .val _, _, _ => rfl
    | .typ _, _, _ => rfl
    | .sig x, ft, fr => by
        simp only [Sig2.subst, Sig2.nf, Sig2.flatten, ASig2.nf_simple x ft fr]
    | .str r, ft, fr => by
        obtain ⟨h₁, h₂⟩ := Row2.rebuild_simple ft fr r.nfFields r.tailVar
        simp only [Sig2.subst, Sig2.nf, Sig2.flatten, h₁, h₂, Row2.nfFields_simple r ft fr,
          Row2.tailVar_simple]
    | .rcomp r, ft, fr => by
        obtain ⟨h₁, h₂⟩ := Row2.rebuild_simple ft fr r.nfFields r.tailVar
        simp only [Sig2.subst, Sig2.nf, Sig2.flatten, h₁, h₂, Row2.nfFields_simple r ft fr,
          Row2.tailVar_simple]
    | .fct ks s x, ft, fr => by
        simp only [Sig2.subst, Sig2.nf]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), ASig2.subst_ext (Subst2.simple_lift ft fr _),
          Sig2.nf_simple s, ASig2.nf_simple x, Sig2.nfFct_simple]
  theorem ASig2.nf_simple : ∀ (x : ASig2) (ft fr : Nat → Option Nat),
      (x.subst (Subst2.simple ft fr)).nf = (x.nf.subst (Subst2.simple ft fr)).flatten
    | .ex ks s, ft, fr => by
        simp only [ASig2.subst, ASig2.nf]
        rw [Sig2.subst_ext (Subst2.simple_lift ft fr _), Sig2.nf_simple s, ASig2.nfEx_simple]
  theorem Row2.nfFields_simple : ∀ (r : Row2) (ft fr : Nat → Option Nat),
      (r.subst (Subst2.simple ft fr)).nfFields =
        r.nfFields.map fun p => (p.1, (p.2.subst (Subst2.simple ft fr)).flatten)
    | .nil, _, _ => rfl
    | .cons l s r, ft, fr => by
        simp only [Row2.subst, Row2.nfFields, Sig2.nf_simple s, Row2.nfFields_simple r ft fr]
        exact insertField_map (fun c => (c.subst (Subst2.simple ft fr)).flatten) l s.nf r.nfFields
    | .tail t, ft, fr => Tail2.nfFields_simple t ft fr
  theorem Tail2.nfFields_simple : ∀ (t : Tail2) (ft fr : Nat → Option Nat),
      (t.subst (Subst2.simple ft fr)).nfFields =
        t.nfFields.map fun p => (p.1, (p.2.subst (Subst2.simple ft fr)).flatten)
    | .var j, ft, fr => by
        simp only [Tail2.subst, Subst2.simple, Tail2.nfFields]
        cases fr j <;> rfl
    | .nest r, ft, fr => Row2.nfFields_simple r ft fr
end

/-! ## Sorting is idempotent -/

/-- Insertion sort by label. -/
def sortF (fs : List (Label × Sig2)) : List (Label × Sig2) :=
  fs.foldr (fun p acc => insertField p.1 p.2 acc) []

def SortedF (fs : List (Label × Sig2)) : Prop := fs.Pairwise (fun p q => p.1 ≤ q.1)

theorem insertField_sorted (l : Label) (s : Sig2) :
    ∀ fs : List (Label × Sig2), SortedF fs → SortedF (insertField l s fs)
  | [], _ => by simp [SortedF, insertField]
  | (k, t) :: fs, h => by
      simp only [SortedF, List.pairwise_cons] at h
      simp only [insertField]
      split
      · rename_i hle
        simp only [SortedF, List.pairwise_cons, List.mem_cons]
        refine ⟨?_, h.1, h.2⟩
        rintro q (rfl | hq)
        · exact hle
        · exact Std.IsPreorder.le_trans _ _ _ hle (h.1 q hq)
      · rename_i hle
        have hkl : k ≤ l := Std.le_of_lt (Std.not_le.mp hle)
        simp only [SortedF, List.pairwise_cons]
        refine ⟨fun q hq => ?_, insertField_sorted l s fs h.2⟩
        rcases mem_insertField.mp hq with rfl | hq
        · exact hkl
        · exact h.1 q hq

theorem sortF_sorted : ∀ fs : List (Label × Sig2), SortedF (sortF fs)
  | [] => List.Pairwise.nil
  | p :: fs => insertField_sorted p.1 p.2 _ (sortF_sorted fs)

theorem insertField_of_le {l : Label} {s : Sig2} :
    ∀ {fs : List (Label × Sig2)}, (∀ q ∈ fs, l ≤ q.1) → insertField l s fs = (l, s) :: fs
  | [], _ => rfl
  | (k, t) :: fs, h => by
      simp only [insertField]
      split
      · rfl
      · rename_i hn; exact absurd (h (k, t) (by simp)) hn

theorem sortF_of_sorted : ∀ {fs : List (Label × Sig2)}, SortedF fs → sortF fs = fs
  | [], _ => rfl
  | p :: fs, h => by
      simp only [SortedF, List.pairwise_cons] at h
      simp only [sortF, List.foldr_cons]
      have ih := sortF_of_sorted (fs := fs) h.2
      simp only [sortF] at ih
      rw [ih, insertField_of_le h.1]

theorem sortF_map (g : Sig2 → Sig2) : ∀ fs : List (Label × Sig2),
    sortF (fs.map fun p => (p.1, g p.2)) = (sortF fs).map fun p => (p.1, g p.2)
  | [] => rfl
  | p :: fs => by
      simp only [List.map_cons, sortF, List.foldr_cons]
      have ih := sortF_map g fs
      simp only [sortF] at ih
      rw [ih, insertField_map]

mutual
  theorem Row2.nfFields_eq : ∀ r : Row2, r.nfFields = sortF (r.fields.map fun p => (p.1, p.2.nf))
    | .nil => rfl
    | .cons l s r => by
        simp only [Row2.nfFields, Row2.fields, List.map_cons, sortF, List.foldr_cons]
        rw [Row2.nfFields_eq r]; rfl
    | .tail t => Tail2.nfFields_eq t
  theorem Tail2.nfFields_eq : ∀ t : Tail2, t.nfFields = sortF (t.fields.map fun p => (p.1, p.2.nf))
    | .var _ => rfl
    | .nest r => Row2.nfFields_eq r
end

theorem Row2.nfFields_sorted (r : Row2) : SortedF r.nfFields := by
  rw [Row2.nfFields_eq]; exact sortF_sorted _

/-! ## Label sets: `Kind2.norm` is idempotent -/

theorem insertLabel_sorted (l : Label) :
    ∀ ls : List Label, ls.Pairwise (· < ·) → (insertLabel l ls).Pairwise (· < ·)
  | [], _ => by simp [insertLabel]
  | k :: ls, h => by
      rw [List.pairwise_cons] at h
      simp only [insertLabel]
      split
      · exact List.pairwise_cons.mpr h
      · split
        · rename_i hne hlt
          refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr h⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hlt
          · exact Std.lt_trans hlt (h.1 x hx)
        · rename_i hne hlt
          have hkl : k < l := Std.lt_of_le_of_ne (Std.not_lt.mp hlt) (Ne.symm hne)
          refine List.pairwise_cons.mpr ⟨fun x hx => ?_, insertLabel_sorted l ls h.2⟩
          rcases mem_insertLabel.mp hx with rfl | hx
          · exact hkl
          · exact h.1 x hx

theorem sortLabels_sorted : ∀ L : List Label, (sortLabels L).Pairwise (· < ·)
  | [] => List.Pairwise.nil
  | k :: L => by
      simp only [sortLabels, List.foldr_cons]
      exact insertLabel_sorted k _ (sortLabels_sorted L)

theorem insertLabel_of_lt {l : Label} :
    ∀ {ls : List Label}, (∀ x ∈ ls, l < x) → insertLabel l ls = l :: ls
  | [], _ => rfl
  | k :: ls, h => by
      have hlt := h k (by simp)
      have hne : l ≠ k := fun e => by subst e; exact Std.lt_irrefl hlt
      simp [insertLabel, hne, hlt]

theorem sortLabels_of_sorted : ∀ {L : List Label}, L.Pairwise (· < ·) → sortLabels L = L
  | [], _ => rfl
  | a :: L, h => by
      rw [List.pairwise_cons] at h
      simp only [sortLabels, List.foldr_cons]
      have ih := sortLabels_of_sorted (L := L) h.2
      simp only [sortLabels] at ih
      rw [ih, insertLabel_of_lt h.1]

theorem Kind2.norm_norm : ∀ k : Kind2, k.norm.norm = k.norm
  | .ty => rfl
  | .row L => by simp [Kind2.norm, sortLabels_of_sorted (sortLabels_sorted L.lacks)]

/-! ## The output of a binder step is a fixed point -/

theorem dedupNat_map2 {g : Nat → Nat} : ∀ {l : List Nat}, (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) →
    dedupNat (l.map g) = (dedupNat l).map g
  | [], _ => rfl
  | x :: l, hinj => by
      simp only [List.map_cons, dedupNat]
      rw [dedupNat_map2 fun a ha b hb e => hinj a (by simp [ha]) b (by simp [hb]) e, List.filter_map]
      congr 1; congr 1
      apply List.filter_congr
      intro y hy
      have hy' : y ∈ l := mem_dedupNat2.mp hy
      simp only [Function.comp, decide_eq_decide]
      constructor
      · intro h e; exact h (by rw [e])
      · intro h e; exact h (hinj y (by simp [hy']) x (by simp) e)

theorem map_idxOf_range : ∀ {o : List Nat}, o.Nodup →
    o.map (fun i => (o.idxOf? i).getD 0) = List.range o.length
  | [], _ => rfl
  | x :: o, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons]
      simp only [List.idxOf?_cons, beq_self_eq_true, ite_true, Option.getD_some]
      congr 1
      rw [← map_idxOf_range hnd.2, List.map_map]
      apply List.map_congr_left
      intro i hi
      have hne : (x == i) = false := by simp; rintro rfl; exact hnd.1 hi
      obtain ⟨k, hk⟩ := idxOf?_of_mem2 hi
      simp [hne, hk]

theorem canonMap_eq_some {n : Nat} {o : List Nat} (hnd : o.Nodup) (hn : ∀ i ∈ o, i < n)
    {k j : Nat} (hk : k < o.length) : canonMap n o j = some k ↔ j = o.getD k 0 := by
  have hmem : o.getD k 0 ∈ o := by simp [List.getElem?_eq_getElem hk]
  by_cases hj : j < n
  · simp only [canonMap, hj, ite_true]
    constructor
    · intro e; exact ((idxOf?_spec e).2).symm
    · rintro rfl; exact idxOf?_getD_nodup hnd hk
  · simp only [canonMap, hj, ite_false, Option.some.injEq]
    constructor
    · intro e; omega
    · rintro rfl; exact absurd (hn _ hmem) hj

theorem pullP_canonMap {n : Nat} {o : List Nat} (hnd : o.Nodup) (hn : ∀ i ∈ o, i < n)
    {k : Nat} (hk : k < o.length) : pullP (canonMap n o) (· == k) = (· == o.getD k 0) := by
  funext j
  simp only [pullP]
  cases e : canonMap n o j with
  | none =>
      symm; simp only [beq_eq_false_iff_ne]; rintro rfl
      rw [(canonMap_eq_some hnd hn hk).mpr rfl] at e; cases e
  | some k' =>
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · rintro rfl; exact (canonMap_eq_some hnd hn hk).mp e
      · intro h; rw [(canonMap_eq_some hnd hn hk).mpr h] at e; exact (Option.some.inj e).symm

theorem contains_filterMap_canonMap {n : Nat} {o : List Nat} (hnd : o.Nodup)
    (hn : ∀ i ∈ o, i < n) {k : Nat} (hk : k < o.length) (l : List Nat) :
    (l.filterMap (canonMap n o)).contains k = l.contains (o.getD k 0) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, e⟩; rw [(canonMap_eq_some hnd hn hk).mp e] at hj; exact hj
  · intro h; exact ⟨_, h, (canonMap_eq_some hnd hn hk).mpr rfl⟩

theorem filter_filterMap_canonMap {n : Nat} {o : List Nat} (hn : ∀ i ∈ o, i < n) :
    ∀ L : List Nat, (L.filterMap (canonMap n o)).filter
        (fun i => decide (i < o.length) && !([] : List Nat).contains i) =
      (L.filter fun i => o.contains i).map fun i => (o.idxOf? i).getD 0
  | [] => rfl
  | a :: L => by
      have ih := filter_filterMap_canonMap hn L
      by_cases ha : a < n
      · cases e : o.idxOf? a with
        | none =>
            have hna : a ∉ o := List.idxOf?_eq_none_iff.mp e
            simp [List.filterMap_cons, canonMap, ha, e, hna]; simpa using ih
        | some k =>
            have hk := idxOf?_spec e
            have hma : a ∈ o := by rw [← hk.2]; simp [List.getElem?_eq_getElem hk.1]
            simp [List.filterMap_cons, canonMap, ha, e, hma, hk.1, List.filter_cons]; simpa using ih
      · have hna : a ∉ o := fun h => ha (hn a h)
        simp [List.filterMap_cons, canonMap, ha, hna, List.filter_cons]; simpa using ih

/-- The order of the output of a binder step is the identity. -/
theorem nfOrder_output {n : Nat} {I tys rows : List Nat} :
    nfOrder (nfOrder n I tys rows).length []
      (tys.filterMap (canonMap n (nfOrder n I tys rows)))
      (rows.filterMap (canonMap n (nfOrder n I tys rows))) =
      List.range (nfOrder n I tys rows).length := by
  generalize ho : nfOrder n I tys rows = o
  have hnd : o.Nodup := ho ▸ nfOrder_nodup _ _ _ _
  have hn : ∀ i ∈ o, i < n := fun i hi => (mem_nfOrder.mp (ho ▸ hi)).2.1
  unfold nfOrder
  rw [← List.filterMap_append, filter_filterMap_canonMap hn, dedupNat_map2]
  · have e : dedupNat ((tys ++ rows).filter fun i => o.contains i) = o := by
      rw [← ho]; unfold nfOrder; congr 1
      apply List.filter_congr
      intro i hi
      rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_dedupNat2, List.mem_filter]
      simp [hi]
    rw [e, map_idxOf_range hnd]
  · intro x hx y hy e
    have hx' : x ∈ o := by simpa using (List.mem_filter.mp hx).2
    have hy' : y ∈ o := by simpa using (List.mem_filter.mp hy).2
    obtain ⟨kx, ex⟩ := idxOf?_of_mem2 hx'
    obtain ⟨ky, ey⟩ := idxOf?_of_mem2 hy'
    simp only [ex, ey, Option.getD_some] at e
    subst e
    rw [← (idxOf?_spec ex).2, ← (idxOf?_spec ey).2]

theorem getD_eq_get' {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem canon2_range (m : Nat) : (canon2 m (List.range m)).Eqv Subst2.id := by
  have key : ∀ i, i < m → (List.range m).idxOf? i = some i := fun i hi => by
    have := idxOf?_getD_nodup (List.nodup_range (n := m)) (k := i) (by simpa using hi)
    simpa [List.getElem?_range hi] using this
  constructor <;> intro i <;> by_cases h : i < m
  · simp [canon2, h, key i h, Subst2.id]
  · simp [canon2, h, Subst2.id]; omega
  · simp [canon2, h, key i h, Subst2.id]
  · simp [canon2, h, Subst2.id]; omega

theorem nfKinds_self (ks : List Kind2) (o : List Nat) :
    nfKinds (nfKinds ks o) (List.range o.length) = nfKinds ks o := by
  apply List.ext_getElem
  · simp [nfKinds]
  · intro i h₁ h₂
    have hi : i < o.length := by simpa [nfKinds] using h₁
    simp only [nfKinds, List.getElem_map, List.getElem_range]
    rw [getD_eq_get' _ (by simpa [nfKinds] using hi), List.getElem_map, Kind2.norm_norm]

theorem lists_simple' (f g : Nat → Option Nat) (s : Sig2) :
    ((s.subst (Subst2.simple f g)).flatten).tyRoots = s.tyRoots.filterMap f ∧
    ((s.subst (Subst2.simple f g)).flatten).tyFv = s.tyFv.filterMap f ∧
    ((s.subst (Subst2.simple f g)).flatten).compRoots = s.compRoots.filterMap g ∧
    ((s.subst (Subst2.simple f g)).flatten).tailRoots = s.tailRoots.filterMap g ∧
    ((s.subst (Subst2.simple f g)).flatten).rowFv = s.rowFv.filterMap g ∧
    ∀ P d, ((s.subst (Subst2.simple f g)).flatten).pol P d = s.pol (pullP g P) d := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := Sig2.flatInv (s.subst (Subst2.simple f g))
  exact ⟨a₃ ▸ Sig2.tyRoots_simple s _ _, a₁ ▸ Sig2.tyFv_simple s _ _,
    a₄ ▸ Sig2.compRoots_simple s _ _, a₅ ▸ Sig2.tailRoots_simple s _ _,
    a₂ ▸ Sig2.rowFv_simple s _ _, fun P d => (a₆ P d).trans (Sig2.pol_simple s _ _ P d)⟩

theorem alists_simple' (f g : Nat → Option Nat) (x : ASig2) :
    ((x.subst (Subst2.simple f g)).flatten).tyFv = x.tyFv.filterMap f ∧
    ((x.subst (Subst2.simple f g)).flatten).rowFv = x.rowFv.filterMap g ∧
    ∀ P d, ((x.subst (Subst2.simple f g)).flatten).pol P d = x.pol (pullP g P) d := by
  obtain ⟨a₁, a₂, a₃⟩ := ASig2.flatInv (x.subst (Subst2.simple f g))
  exact ⟨a₁ ▸ ASig2.tyFv_simple x _ _, a₂ ▸ ASig2.rowFv_simple x _ _,
    fun P d => (a₃ P d).trans (ASig2.pol_simple x _ _ P d)⟩

/-- The kind of a kept binder is the kind of its old variable. -/
theorem rowCand_nfKinds {ks : List Kind2} {o : List Nat} {k : Nat} (hk : k < o.length)
    (hlt : o.getD k 0 < ks.length) (T T' : List Nat) (hT : T'.contains k = T.contains (o.getD k 0)) :
    rowCand (nfKinds ks o) T' k = rowCand ks T (o.getD k 0) := by
  simp only [rowCand, nfKinds_getElem? hk, hT, List.getElem?_eq_getElem hlt,
    getD_eq_get' _ hlt]
  cases ks[o.getD k 0] <;> rfl

theorem Sig2.nfFct_fix {ks : List Kind2} {D : Sig2} {X : ASig2} {o : List Nat}
    (ho : o = nfOrder ks.length (inertFct ks D X) (D.tyRoots ++ D.tyFv ++ X.tyFv)
      (D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv)) :
    Sig2.nfFct (nfKinds ks o) (D.subst (canon2 ks.length o)).flatten
      (X.subst (canon2 ks.length o)).flatten =
      .fct (nfKinds ks o) (D.subst (canon2 ks.length o)).flatten (X.subst (canon2 ks.length o)).flatten := by
  have hnd : o.Nodup := ho ▸ nfOrder_nodup _ _ _ _
  have hn : ∀ i ∈ o, i < ks.length := fun i hi => (mem_nfOrder.mp (ho ▸ hi)).2.1
  rw [Sig2.subst_ext (canon2_simple _ _) D, ASig2.subst_ext (canon2_simple _ _) X]
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := lists_simple' (canonMap ks.length o) (canonMap ks.length o) D
  obtain ⟨x₁, x₂, x₃⟩ := alists_simple' (canonMap ks.length o) (canonMap ks.length o) X
  have hI : inertFct (nfKinds ks o) ((D.subst (Subst2.simple (canonMap ks.length o)
      (canonMap ks.length o))).flatten) ((X.subst (Subst2.simple (canonMap ks.length o)
      (canonMap ks.length o))).flatten) = [] := by
    rw [inertFct_eq]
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
  have hord := nfOrder_output (n := ks.length) (I := inertFct ks D X)
    (tys := D.tyRoots ++ D.tyFv ++ X.tyFv) (rows := D.compRoots ++ D.tailRoots ++ D.rowFv ++ X.rowFv)
  rw [← ho] at hord
  simp only [Sig2.nfFct]
  rw [hI, d₁, d₂, x₁, d₃, d₄, d₅, x₂, ← List.filterMap_append, ← List.filterMap_append,
    ← List.filterMap_append, ← List.filterMap_append, ← List.filterMap_append,
    show (nfKinds ks o).length = o.length by simp [nfKinds], hord, nfKinds_self,
    Sig2.subst_ext (canon2_range _), ASig2.subst_ext (canon2_range _), Sig2.subst_id,
    ASig2.subst_id, Sig2.flatten_flatten, ASig2.flatten_flatten]

theorem ASig2.nfEx_fix {ks : List Kind2} {D : Sig2} {o : List Nat}
    (ho : o = nfOrder ks.length (inertEx ks D) (D.tyRoots ++ D.tyFv)
      (D.compRoots ++ D.tailRoots ++ D.rowFv)) :
    ASig2.nfEx (nfKinds ks o) (D.subst (canon2 ks.length o)).flatten =
      .ex (nfKinds ks o) (D.subst (canon2 ks.length o)).flatten := by
  have hnd : o.Nodup := ho ▸ nfOrder_nodup _ _ _ _
  have hn : ∀ i ∈ o, i < ks.length := fun i hi => (mem_nfOrder.mp (ho ▸ hi)).2.1
  rw [Sig2.subst_ext (canon2_simple _ _) D]
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ := lists_simple' (canonMap ks.length o) (canonMap ks.length o) D
  have hI : inertEx (nfKinds ks o) ((D.subst (Subst2.simple (canonMap ks.length o)
      (canonMap ks.length o))).flatten) = [] := by
    rw [inertEx_eq]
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
  have hord := nfOrder_output (n := ks.length) (I := inertEx ks D)
    (tys := D.tyRoots ++ D.tyFv) (rows := D.compRoots ++ D.tailRoots ++ D.rowFv)
  rw [← ho] at hord
  simp only [ASig2.nfEx]
  rw [hI, d₁, d₂, d₃, d₄, d₅, ← List.filterMap_append, ← List.filterMap_append,
    ← List.filterMap_append, show (nfKinds ks o).length = o.length by simp [nfKinds], hord,
    nfKinds_self, Sig2.subst_ext (canon2_range _), Sig2.subst_id, Sig2.flatten_flatten]

/-! ## Idempotence -/

theorem Row2.ofFlat_nfFields (fs : List (Label × Sig2)) (t : Option Nat) :
    (Row2.ofFlat fs t).nfFields = sortF (fs.map fun p => (p.1, p.2.nf)) := by
  rw [Row2.nfFields_eq, Row2.ofFlat_fields]

mutual
  theorem Sig2.nf_flatten : ∀ s : Sig2, s.flatten.nf = s.nf
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp only [Sig2.flatten, Sig2.nf, ASig2.nf_flatten x]
    | .str r => by
        simp only [Sig2.flatten, Sig2.nf, Row2.ofFlat_nfFields, Row2.ofFlat_tailVar,
          Row2.flatFields_eq, List.map_map, Row2.nfFields_eq r]
        congr 3
        exact List.map_congr_left fun p hp => by simp [Row2.nf_flatten r p hp]
    | .rcomp r => by
        simp only [Sig2.flatten, Sig2.nf, Row2.ofFlat_nfFields, Row2.ofFlat_tailVar,
          Row2.flatFields_eq, List.map_map, Row2.nfFields_eq r]
        congr 3
        exact List.map_congr_left fun p hp => by simp [Row2.nf_flatten r p hp]
    | .fct ks s x => by simp only [Sig2.flatten, Sig2.nf, Sig2.nf_flatten s, ASig2.nf_flatten x]
  theorem ASig2.nf_flatten : ∀ x : ASig2, x.flatten.nf = x.nf
    | .ex ks s => by simp only [ASig2.flatten, ASig2.nf, Sig2.nf_flatten s]
  theorem Row2.nf_flatten : ∀ r : Row2, ∀ p ∈ r.fields, p.2.flatten.nf = p.2.nf
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.nf_flatten s
        · exact Row2.nf_flatten r p hp
    | .tail t, p, hp => Tail2.nf_flatten t p hp
  theorem Tail2.nf_flatten : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.flatten.nf = p.2.nf
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.nf_flatten r p hp
end

theorem Sig2.nf_canon_body {D : Sig2} (h : D.nf = D) (n : Nat) (o : List Nat) :
    ((D.subst (canon2 n o)).flatten).nf = (D.subst (canon2 n o)).flatten := by
  rw [Sig2.nf_flatten, Sig2.subst_ext (canon2_simple n o), Sig2.nf_simple, h]

theorem ASig2.nf_canon_body {X : ASig2} (h : X.nf = X) (n : Nat) (o : List Nat) :
    ((X.subst (canon2 n o)).flatten).nf = (X.subst (canon2 n o)).flatten := by
  rw [ASig2.nf_flatten, ASig2.subst_ext (canon2_simple n o), ASig2.nf_simple, h]

mutual
  /-- **`nf` is idempotent.** -/
  theorem Sig2.nf_nf : ∀ s : Sig2, s.nf.nf = s.nf
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp only [Sig2.nf, ASig2.nf_nf x]
    | .str r => by
        simp only [Sig2.nf, Row2.ofFlat_nfFields, Row2.ofFlat_tailVar]
        rw [List.map_congr_left (g := id) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := Row2.mem_nfFields' hp
          simp [Row2.nf_nf r q hq]), List.map_id, sortF_of_sorted (Row2.nfFields_sorted r)]
    | .rcomp r => by
        simp only [Sig2.nf, Row2.ofFlat_nfFields, Row2.ofFlat_tailVar]
        rw [List.map_congr_left (g := id) (fun p hp => by
          obtain ⟨q, hq, rfl⟩ := Row2.mem_nfFields' hp
          simp [Row2.nf_nf r q hq]), List.map_id, sortF_of_sorted (Row2.nfFields_sorted r)]
    | .fct ks s x => by
        have hs := Sig2.nf_nf s
        have hx := ASig2.nf_nf x
        simp only [Sig2.nf]
        conv => lhs; unfold Sig2.nfFct
        simp only [Sig2.nf, Sig2.nf_canon_body hs, ASig2.nf_canon_body hx]
        exact Sig2.nfFct_fix rfl
  theorem ASig2.nf_nf : ∀ x : ASig2, x.nf.nf = x.nf
    | .ex ks s => by
        have hs := Sig2.nf_nf s
        simp only [ASig2.nf]
        conv => lhs; unfold ASig2.nfEx
        simp only [ASig2.nf, Sig2.nf_canon_body hs]
        exact ASig2.nfEx_fix rfl
  theorem Row2.nf_nf : ∀ r : Row2, ∀ p ∈ r.fields, p.2.nf.nf = p.2.nf
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.nf_nf s
        · exact Row2.nf_nf r p hp
    | .tail t, p, hp => Tail2.nf_nf t p hp
  theorem Tail2.nf_nf : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.nf.nf = p.2.nf
    | .var _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, p, hp => Row2.nf_nf r p hp
end

end RowModules
