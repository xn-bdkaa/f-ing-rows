import RowModules.NormalForm2

/-!
# N2, part 1: the normal form is equivalent to its input

`Sig2.nf_eqv`: `Γ ⊢ Σ ≤ nf Σ` and `Γ ⊢ nf Σ ≤ Σ`, in any context, with no well-formedness
hypotheses (Layer 2 subtyping needs none, S1). Likewise for abstract signatures
(`ASig2.nf_eqv`).

The proof follows the steps of `nf`:
* **Flattening and sorting** keep the flat view's fields (as a set of label–signature pairs, up
  to equivalence) and its tail. Record subtyping looks fields up by membership, so this is
  equivalence (`Eqv2.str_of_mem`).
* **Collapse** (`Sig2.pol_collapse`): if every tail occurrence of a variable of `P` is at a
  position of direction `d`, then substituting `∅` for them is a subtyping in direction `d`.
  At a tail, `{fs, ..ρ} ≤ {fs}` (forget the tail); functor domains flip the direction; inside
  `[= Ξ]` and `[= r]` there are no occurrences.
* **Reordering** (`ASig2.nfEx_eqv`, `Sig2.nfFct_eqv`): `canon2 n order` instantiates the old
  binders under the new ones (a dropped row goes to `∅`, which fits every lacks constraint), and
  `canonInv` the new binders under the old ones. Their composite is the collapse on the
  variables that occur (`Sig2.subst_ext_fv`), so the two directions are the collapse lemma and
  flattening.
-/

namespace RowModules

/-! ## Lists -/

theorem mem_insertField {l : Label} {s : Sig2} {p : Label × Sig2} :
    ∀ {fs : List (Label × Sig2)}, p ∈ insertField l s fs ↔ p = (l, s) ∨ p ∈ fs
  | [] => by simp [insertField]
  | (k, t) :: fs => by
      simp only [insertField]
      split
      · simp
      · simp only [List.mem_cons, mem_insertField (fs := fs)]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem mem_insertLabel {l k : Label} : ∀ {ls : List Label}, l ∈ insertLabel k ls ↔ l = k ∨ l ∈ ls
  | [] => by simp [insertLabel]
  | k' :: ls => by
      simp only [insertLabel]
      split
      · rename_i e; subst e; simp
      · split
        · simp
        · simp only [List.mem_cons, mem_insertLabel (ls := ls)]
          constructor
          · rintro (h | h | h) <;> simp [h]
          · rintro (h | h | h) <;> simp [h]

theorem mem_sortLabels {l : Label} : ∀ {L : List Label}, l ∈ sortLabels L ↔ l ∈ L
  | [] => by simp [sortLabels]
  | k :: L => by
      simp only [sortLabels, List.foldr_cons] at *
      rw [mem_insertLabel, List.mem_cons]
      exact or_congr Iff.rfl (mem_sortLabels (L := L))

theorem mem_dedupNat2 {x : Nat} : ∀ {l : List Nat}, x ∈ dedupNat l ↔ x ∈ l
  | [] => by simp [dedupNat]
  | y :: l => by
      simp only [dedupNat, List.mem_cons, List.mem_filter, mem_dedupNat2, decide_eq_true_eq]
      by_cases h : x = y <;> simp [h]

theorem idxOf?_spec {i : Nat} : ∀ {l : List Nat} {k : Nat}, l.idxOf? i = some k →
    k < l.length ∧ l.getD k 0 = i
  | [], k, h => by simp at h
  | x :: l, k, h => by
      rw [List.idxOf?_cons] at h
      by_cases e : x = i
      · simp only [e, beq_self_eq_true, ite_true, Option.some.injEq] at h
        subst h; simp [e]
      · simp only [beq_iff_eq, e, ite_false] at h
        cases hk : l.idxOf? i with
        | none => simp [hk] at h
        | some k' =>
            simp only [hk, Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨h₁, h₂⟩ := idxOf?_spec hk
            exact ⟨by simp; omega, by simpa using h₂⟩

theorem idxOf?_of_mem2 {i : Nat} {l : List Nat} (h : i ∈ l) : ∃ k, l.idxOf? i = some k := by
  cases e : l.idxOf? i with
  | some k => exact ⟨k, rfl⟩
  | none => exact absurd h (List.idxOf?_eq_none_iff.mp e)

theorem mem_nfOrder {n i : Nat} {I tys rows : List Nat} :
    i ∈ nfOrder n I tys rows ↔ i ∈ tys ++ rows ∧ i < n ∧ i ∉ I := by
  simp [nfOrder, mem_dedupNat2, List.mem_filter, or_and_right]

theorem nfKinds_length (ks : List Kind2) (order : List Nat) :
    (nfKinds ks order).length = order.length := by simp [nfKinds]

/-! ## Substitution only looks at free variables -/

theorem Ty.subst_ext_fvs {σ τ : Subst} : ∀ (t : Ty), (∀ i ∈ t.fvs, σ i = τ i) →
    t.subst σ = t.subst τ
  | .var i, h => h i (by simp [Ty.fvs])
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.subst]
      rw [Ty.subst_ext_fvs a (fun i hi => h i (by simp [Ty.fvs, hi])),
        Ty.subst_ext_fvs b (fun i hi => h i (by simp [Ty.fvs, hi]))]

theorem mem_unbind2 {n i : Nat} {l : List Nat} (hi : i ∈ l) (hn : n ≤ i) : i - n ∈ unbind2 n l :=
  List.mem_filterMap.mpr ⟨i, hi, by simp [Nat.not_lt.mpr hn]⟩

theorem Subst2.lift_agree_ty {σ τ : Subst2} {n : Nat} {l : List Nat}
    (h : ∀ i ∈ unbind2 n l, σ.ty i = τ.ty i) : ∀ i ∈ l, (σ.lift n).ty i = (τ.lift n).ty i := by
  intro i hi
  simp only [Subst2.lift, Subst.lift]
  split
  · rfl
  · rw [h _ (mem_unbind2 hi (by omega))]

theorem Subst2.lift_agree_row {σ τ : Subst2} {n : Nat} {l : List Nat}
    (h : ∀ i ∈ unbind2 n l, σ.row i = τ.row i) : ∀ i ∈ l, (σ.lift n).row i = (τ.lift n).row i := by
  intro i hi
  simp only [Subst2.lift]
  split
  · rfl
  · rw [h _ (mem_unbind2 hi (by omega))]

mutual
  theorem Sig2.subst_ext_fv {σ τ : Subst2} : ∀ s : Sig2, (∀ i ∈ s.tyFv, σ.ty i = τ.ty i) →
      (∀ i ∈ s.rowFv, σ.row i = τ.row i) → s.subst σ = s.subst τ
    | .val t, h, _ => by simp only [Sig2.subst]; rw [Ty.subst_ext_fvs t h]
    | .typ t, h, _ => by simp only [Sig2.subst]; rw [Ty.subst_ext_fvs t h]
    | .sig x, h₁, h₂ => by simp only [Sig2.subst]; rw [ASig2.subst_ext_fv x h₁ h₂]
    | .str r, h₁, h₂ => by simp only [Sig2.subst]; rw [Row2.subst_ext_fv r h₁ h₂]
    | .rcomp r, h₁, h₂ => by simp only [Sig2.subst]; rw [Row2.subst_ext_fv r h₁ h₂]
    | .fct ks s x, h₁, h₂ => by
        have a₁ := Subst2.lift_agree_ty (l := s.tyFv ++ x.tyFv) h₁
        have a₂ := Subst2.lift_agree_row (l := s.rowFv ++ x.rowFv) h₂
        simp only [Sig2.subst]
        rw [Sig2.subst_ext_fv s (fun i hi => a₁ i (by simp [hi])) (fun i hi => a₂ i (by simp [hi])),
          ASig2.subst_ext_fv x (fun i hi => a₁ i (by simp [hi])) (fun i hi => a₂ i (by simp [hi]))]
  theorem ASig2.subst_ext_fv {σ τ : Subst2} : ∀ x : ASig2, (∀ i ∈ x.tyFv, σ.ty i = τ.ty i) →
      (∀ i ∈ x.rowFv, σ.row i = τ.row i) → x.subst σ = x.subst τ
    | .ex ks s, h₁, h₂ => by
        simp only [ASig2.subst]
        rw [Sig2.subst_ext_fv s (Subst2.lift_agree_ty h₁) (Subst2.lift_agree_row h₂)]
  theorem Row2.subst_ext_fv {σ τ : Subst2} : ∀ r : Row2, (∀ i ∈ r.tyFv, σ.ty i = τ.ty i) →
      (∀ i ∈ r.rowFv, σ.row i = τ.row i) → r.subst σ = r.subst τ
    | .nil, _, _ => rfl
    | .cons l s r, h₁, h₂ => by
        simp only [Row2.subst]
        rw [Sig2.subst_ext_fv s (fun i hi => h₁ i (by simp [Row2.tyFv, hi]))
            (fun i hi => h₂ i (by simp [Row2.rowFv, hi])),
          Row2.subst_ext_fv r (fun i hi => h₁ i (by simp [Row2.tyFv, hi]))
            (fun i hi => h₂ i (by simp [Row2.rowFv, hi]))]
    | .tail t, h₁, h₂ => by simp only [Row2.subst]; rw [Tail2.subst_ext_fv t h₁ h₂]
  theorem Tail2.subst_ext_fv {σ τ : Subst2} : ∀ t : Tail2, (∀ i ∈ t.tyFv, σ.ty i = τ.ty i) →
      (∀ i ∈ t.rowFv, σ.row i = τ.row i) → t.subst σ = t.subst τ
    | .var j, _, h₂ => h₂ j (by simp [Tail2.rowFv])
    | .nest r, h₁, h₂ => by simp only [Tail2.subst]; rw [Row2.subst_ext_fv r h₁ h₂]
end

/-! ## Building subtypings from `Sub2` (heights combined) -/

theorem FSubH.of_sub2 {Γ : Ctx2} {r : Row2} : ∀ {gs : List (Label × Sig2)},
    (∀ q ∈ gs, ∃ c, (q.1, c) ∈ r.fields ∧ Sub2 Γ c q.2) → ∃ n, FSubH Γ n r gs
  | [], _ => ⟨0, .nil⟩
  | (l, c) :: gs, h => by
      obtain ⟨c₁, hm, n₁, h₁⟩ := h (l, c) (by simp)
      obtain ⟨n₂, h₂⟩ := FSubH.of_sub2 (gs := gs) (fun q hq => h q (by simp [hq]))
      exact ⟨max n₁ n₂, .cons hm (SubH.mono h₁ (by omega)) (FSubH.mono h₂ (by omega))⟩

theorem Sub2.str_of {Γ : Ctx2} {r₁ r₂ : Row2}
    (h : ∀ q ∈ r₂.fields, ∃ c, (q.1, c) ∈ r₁.fields ∧ Sub2 Γ c q.2) (ht : r₁.TailLe r₂) :
    Sub2 Γ (.str r₁) (.str r₂) :=
  let ⟨n, g⟩ := FSubH.of_sub2 h; ⟨n + 1, .str g ht⟩

theorem Sub2.sig_of {Γ : Ctx2} {x y : ASig2} (h₁ : ASub2 Γ x y) (h₂ : ASub2 Γ y x) :
    Sub2 Γ (.sig x) (.sig y) := by
  obtain ⟨n₁, h₁⟩ := h₁; obtain ⟨n₂, h₂⟩ := h₂
  exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono h₁ (by omega)) (ASubH.mono h₂ (by omega))⟩

theorem Sub2.rcomp_of {Γ : Ctx2} {r₁ r₂ : Row2} (h₁ : Sub2 Γ (.str r₁) (.str r₂))
    (h₂ : Sub2 Γ (.str r₂) (.str r₁)) : Sub2 Γ (.rcomp r₁) (.rcomp r₂) := by
  obtain ⟨n₁, h₁⟩ := h₁; obtain ⟨n₂, h₂⟩ := h₂
  exact ⟨max n₁ n₂ + 1, .rcomp (SubH.mono h₁ (by omega)) (SubH.mono h₂ (by omega))⟩

theorem Sub2.fct_of {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (ts : Nat → Ty) (rs : Nat → Tail2) (hw : WitFits (ks' ++ Γ) ks rs)
    (hd : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)))
    (hc : ASub2 (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x') :
    Sub2 Γ (.fct ks s x) (.fct ks' s' x') := by
  obtain ⟨n₁, hd⟩ := hd; obtain ⟨n₂, hc⟩ := hc
  exact ⟨max n₁ n₂ + 1, .fct ts rs hw (SubH.mono hd (by omega)) (ASubH.mono hc (by omega))⟩

theorem ASub2.ex_of {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    (ts : Nat → Ty) (rs : Nat → Tail2) (hw : WitFits (ks ++ Γ) ks' rs)
    (h : Sub2 (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))) :
    ASub2 Γ (.ex ks s) (.ex ks' s') :=
  let ⟨n, h⟩ := h; ⟨n + 1, .ex ts rs hw h⟩

theorem WitFits.self (Γ : Ctx2) (ks : List Kind2) : WitFits (ks ++ Γ) ks Tail2.var :=
  fun i hi _ hk => Tail2.var_fitsK (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])

theorem Sub2.fct_id {Γ : Ctx2} {ks : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (hd : Sub2 (ks ++ Γ) s' s) (hc : ASub2 (ks ++ Γ) x x') :
    Sub2 Γ (.fct ks s x) (.fct ks s' x') :=
  Sub2.fct_of Ty.var Tail2.var (WitFits.self Γ ks)
    (by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact hd)
    (by rw [ASig2.subst_ext (Subst2.inst_self _), ASig2.subst_id]; exact hc)

theorem ASub2.ex_id {Γ : Ctx2} {ks : List Kind2} {s s' : Sig2} (h : Sub2 (ks ++ Γ) s s') :
    ASub2 Γ (.ex ks s) (.ex ks s') :=
  ASub2.ex_of Ty.var Tail2.var (WitFits.self Γ ks)
    (by rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact h)

/-! ## Equivalence -/

/-- Subtypes of each other. -/
def Eqv2 (Γ : Ctx2) (a b : Sig2) : Prop := Sub2 Γ a b ∧ Sub2 Γ b a

def AEqv2 (Γ : Ctx2) (x y : ASig2) : Prop := ASub2 Γ x y ∧ ASub2 Γ y x

theorem Eqv2.refl (Γ : Ctx2) (s : Sig2) : Eqv2 Γ s s := ⟨Sub2.refl _ _, Sub2.refl _ _⟩

theorem Eqv2.trans {Γ : Ctx2} {a b c : Sig2} (h₁ : Eqv2 Γ a b) (h₂ : Eqv2 Γ b c) : Eqv2 Γ a c :=
  ⟨Sub2.trans h₁.1 h₂.1, Sub2.trans h₂.2 h₁.2⟩

theorem AEqv2.trans {Γ : Ctx2} {x y z : ASig2} (h₁ : AEqv2 Γ x y) (h₂ : AEqv2 Γ y z) :
    AEqv2 Γ x z :=
  ⟨ASub2.trans h₁.1 h₂.1, ASub2.trans h₂.2 h₁.2⟩

/-- A record rebuilt from a list whose members are the row's fields with `f` applied, keeping
the tail, is equivalent when each field is equivalent to its image. -/
theorem Eqv2.str_of_mem {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)} (f : Sig2 → Sig2)
    (hfs : ∀ q, q ∈ fs ↔ ∃ s, (q.1, s) ∈ r.fields ∧ q.2 = f s)
    (h : ∀ p ∈ r.fields, Eqv2 Γ p.2 (f p.2)) :
    Eqv2 Γ (.str r) (.str (Row2.ofFlat fs r.tailVar)) := by
  refine ⟨Sub2.str_of (fun q hq => ?_) (Or.inr (Row2.ofFlat_tailVar _ _)),
    Sub2.str_of (fun q hq => ?_) (Or.inr (Row2.ofFlat_tailVar _ _).symm)⟩
  · rw [Row2.ofFlat_fields] at hq
    obtain ⟨s, hs, e⟩ := (hfs q).mp hq
    exact ⟨s, hs, e ▸ (h _ hs).1⟩
  · refine ⟨f q.2, ?_, (h q hq).2⟩
    rw [Row2.ofFlat_fields]
    exact (hfs (q.1, f q.2)).mpr ⟨q.2, hq, rfl⟩

theorem Eqv2.rcomp_of_str {Γ : Ctx2} {r₁ r₂ : Row2} (h : Eqv2 Γ (.str r₁) (.str r₂)) :
    Eqv2 Γ (.rcomp r₁) (.rcomp r₂) :=
  ⟨Sub2.rcomp_of h.1 h.2, Sub2.rcomp_of h.2 h.1⟩

/-! ## Flattening -/

mutual
  theorem Row2.flatFields_eq : ∀ r : Row2,
      r.flatFields = r.fields.map (fun p => (p.1, p.2.flatten))
    | .nil => rfl
    | .cons l s r => by simp [Row2.flatFields, Row2.fields, Row2.flatFields_eq r]
    | .tail t => by simp [Row2.flatFields, Row2.fields, Tail2.flatFields_eq t]
  theorem Tail2.flatFields_eq : ∀ t : Tail2,
      t.flatFields = t.fields.map (fun p => (p.1, p.2.flatten))
    | .var _ => rfl
    | .nest r => by simp [Tail2.flatFields, Tail2.fields, Row2.flatFields_eq r]
end

theorem mem_map_snd {fs : List (Label × Sig2)} {f : Sig2 → Sig2} (q : Label × Sig2) :
    q ∈ fs.map (fun p => (p.1, f p.2)) ↔ ∃ s, (q.1, s) ∈ fs ∧ q.2 = f s := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact ⟨p.2, hp, rfl⟩
  · rintro ⟨s, hs, e⟩
    exact List.mem_map.mpr ⟨(q.1, s), hs, by rw [← e]⟩

mutual
  theorem Sig2.flatten_eqv : ∀ (s : Sig2) (Γ : Ctx2), Eqv2 Γ s s.flatten
    | .val _, Γ => Eqv2.refl Γ _
    | .typ _, Γ => Eqv2.refl Γ _
    | .sig x, Γ =>
        let h := ASig2.flatten_eqv x Γ
        ⟨Sub2.sig_of h.1 h.2, Sub2.sig_of h.2 h.1⟩
    | .str r, Γ => by
        simp only [Sig2.flatten]
        exact Eqv2.str_of_mem Sig2.flatten (by rw [Row2.flatFields_eq]; exact mem_map_snd)
          (Row2.flatten_eqv r Γ)
    | .rcomp r, Γ => by
        simp only [Sig2.flatten]
        exact Eqv2.rcomp_of_str (Eqv2.str_of_mem Sig2.flatten
          (by rw [Row2.flatFields_eq]; exact mem_map_snd) (Row2.flatten_eqv r Γ))
    | .fct ks s x, Γ =>
        let hs := Sig2.flatten_eqv s (ks ++ Γ)
        let hx := ASig2.flatten_eqv x (ks ++ Γ)
        ⟨Sub2.fct_id hs.2 hx.1, Sub2.fct_id hs.1 hx.2⟩
  theorem ASig2.flatten_eqv : ∀ (x : ASig2) (Γ : Ctx2), AEqv2 Γ x x.flatten
    | .ex ks s, Γ =>
        let h := Sig2.flatten_eqv s (ks ++ Γ)
        ⟨ASub2.ex_id h.1, ASub2.ex_id h.2⟩
  theorem Row2.flatten_eqv : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, Eqv2 Γ p.2 p.2.flatten
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_eqv s Γ
        · exact Row2.flatten_eqv r Γ p hp
    | .tail t, Γ, p, hp => Tail2.flatten_eqv t Γ p hp
  theorem Tail2.flatten_eqv : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, Eqv2 Γ p.2 p.2.flatten
    | .var _, _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp => Row2.flatten_eqv r Γ p hp
end

/-! ## Collapse under polarity -/

/-- `ζ` replaces the row variables of `P` by `∅` and fixes everything else. -/
def Collapses (P : Nat → Bool) (ζ : Subst2) : Prop :=
  ∀ i, ζ.ty i = .var i ∧ ζ.row i = (if P i then .nest .nil else .var i)

theorem Collapses.lift {P : Nat → Bool} {ζ : Subst2} (h : Collapses P ζ) (k : Nat) :
    Collapses (liftP k P) (ζ.lift k) := by
  intro i
  simp only [Subst2.lift, Subst.lift, liftP]
  by_cases hi : i < k
  · simp [hi]
  · simp only [hi, ite_false, (h (i - k)).1, (h (i - k)).2]
    refine ⟨by simp [Ty.shift, Ty.rename]; omega, ?_⟩
    split <;> simp [Tail2.shift, Tail2.rename, Row2.rename] <;> omega

/-- The collapse of `P`. -/
def Subst2.collapse (P : Nat → Bool) : Subst2 :=
  ⟨Ty.var, fun i => if P i then .nest .nil else .var i⟩

theorem Subst2.collapse_ok (P : Nat → Bool) : Collapses P (Subst2.collapse P) :=
  fun _ => ⟨rfl, rfl⟩

/-- Subtyping in direction `d`. -/
def SubD (Γ : Ctx2) : Bool → Sig2 → Sig2 → Prop
  | true, a, b => Sub2 Γ a b
  | false, a, b => Sub2 Γ b a

def ASubD (Γ : Ctx2) : Bool → ASig2 → ASig2 → Prop
  | true, a, b => ASub2 Γ a b
  | false, a, b => ASub2 Γ b a

theorem Row2.subst_collapse_fields {P : Nat → Bool} {ζ : Subst2} (h : Collapses P ζ) (r : Row2) :
    (r.subst ζ).fields = r.fields.map (fun p => (p.1, p.2.subst ζ)) := by
  rw [Row2.subst_fields]
  cases r.tailVar with
  | none => simp
  | some j => simp only [(h j).2]; split <;> simp [Tail2.fields, Row2.fields]

theorem Row2.subst_collapse_tailVar {P : Nat → Bool} {ζ : Subst2} (h : Collapses P ζ)
    (r : Row2) : (r.subst ζ).tailVar = r.tailVar.bind (fun j => if P j then none else some j) := by
  rw [Row2.subst_tailVar]
  cases r.tailVar with
  | none => rfl
  | some j => simp only [Option.bind_some, (h j).2]; split <;> simp [Tail2.tailVar, Row2.tailVar]

mutual
  theorem Row2.pol_tail {P : Nat → Bool} {d : Bool} : ∀ r : Row2, r.pol P d = true →
      ∀ j, r.tailVar = some j → P j = true → d = true
    | .nil, _, _, h, _ => by simp [Row2.tailVar] at h
    | .cons _ _ r, hp, j, hj, hP => by
        simp only [Row2.pol, Bool.and_eq_true] at hp
        exact Row2.pol_tail r hp.2 j hj hP
    | .tail t, hp, j, hj, hP => Tail2.pol_tail t hp j hj hP
  theorem Tail2.pol_tail {P : Nat → Bool} {d : Bool} : ∀ t : Tail2, t.pol P d = true →
      ∀ j, t.tailVar = some j → P j = true → d = true
    | .var k, hp, j, hj, hP => by
        simp only [Tail2.tailVar, Option.some.injEq] at hj
        subst hj
        simpa [Tail2.pol, hP] using hp
    | .nest r, hp, j, hj, hP => Row2.pol_tail r hp j hj hP
end

theorem SubD.str_collapse {Γ : Ctx2} {P : Nat → Bool} {ζ : Subst2} {d : Bool}
    (hζ : Collapses P ζ) {r : Row2} (hp : r.pol P d = true)
    (hf : ∀ p ∈ r.fields, SubD Γ d p.2 (p.2.subst ζ)) :
    SubD Γ d (.str r) (.str (r.subst ζ)) := by
  have hfs := Row2.subst_collapse_fields hζ r
  have htv := Row2.subst_collapse_tailVar hζ r
  cases d with
  | true =>
      refine Sub2.str_of (fun q hq => ?_) ?_
      · rw [hfs, List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        exact ⟨p.2, hp, hf p hp⟩
      · unfold Row2.TailLe
        rw [htv]
        cases r.tailVar with
        | none => simp
        | some j => by_cases e : P j <;> simp [e]
  | false =>
      refine Sub2.str_of (fun q hq => ⟨q.2.subst ζ, ?_, hf q hq⟩) ?_
      · rw [hfs]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
      · unfold Row2.TailLe
        rw [htv]
        cases hv : r.tailVar with
        | none => simp
        | some j =>
            cases e : P j
            · simp [e]
            · exact absurd (Row2.pol_tail r hp j hv e) (by simp)

theorem Ty.subst_collapse {P : Nat → Bool} {ζ : Subst2} (h : Collapses P ζ) (t : Ty) :
    t.subst ζ.ty = t := by
  rw [Ty.subst_ext (fun i => (h i).1), Ty.subst_var]

mutual
  theorem Sig2.pol_collapse : ∀ (s : Sig2) (Γ : Ctx2) (P : Nat → Bool) (d : Bool) (ζ : Subst2),
      Collapses P ζ → s.pol P d = true → SubD Γ d s (s.subst ζ)
    | .val t, Γ, _, d, _, hζ, _ => by
        simp only [Sig2.subst, Ty.subst_collapse hζ]; cases d <;> exact Sub2.refl _ _
    | .typ t, Γ, _, d, _, hζ, _ => by
        simp only [Sig2.subst, Ty.subst_collapse hζ]; cases d <;> exact Sub2.refl _ _
    | .sig x, Γ, P, d, ζ, hζ, hp => by
        simp only [Sig2.pol, Bool.and_eq_true] at hp
        have h₁ := ASig2.pol_collapse x Γ P true ζ hζ hp.1
        have h₂ := ASig2.pol_collapse x Γ P false ζ hζ hp.2
        simp only [ASubD] at h₁ h₂
        simp only [Sig2.subst]
        cases d
        · exact Sub2.sig_of h₂ h₁
        · exact Sub2.sig_of h₁ h₂
    | .str r, Γ, P, d, ζ, hζ, hp => by
        simp only [Sig2.subst]
        exact SubD.str_collapse hζ hp (Row2.pol_collapse r Γ P d ζ hζ hp)
    | .rcomp r, Γ, P, d, ζ, hζ, hp => by
        simp only [Sig2.pol, Bool.and_eq_true] at hp
        have h₁ := SubD.str_collapse (d := true) hζ hp.1 (Row2.pol_collapse r Γ P true ζ hζ hp.1)
        have h₂ := SubD.str_collapse (d := false) hζ hp.2 (Row2.pol_collapse r Γ P false ζ hζ hp.2)
        simp only [SubD] at h₁ h₂
        simp only [Sig2.subst]
        cases d
        · exact Sub2.rcomp_of h₂ h₁
        · exact Sub2.rcomp_of h₁ h₂
    | .fct ks s x, Γ, P, d, ζ, hζ, hp => by
        simp only [Sig2.pol, Bool.and_eq_true] at hp
        have hs := Sig2.pol_collapse s (ks ++ Γ) _ (!d) _ (hζ.lift ks.length) hp.1
        have hx := ASig2.pol_collapse x (ks ++ Γ) _ d _ (hζ.lift ks.length) hp.2
        simp only [Sig2.subst]
        cases d
        · simp only [SubD, ASubD, Bool.not_false] at hs hx ⊢
          exact Sub2.fct_id hs hx
        · simp only [SubD, ASubD, Bool.not_true] at hs hx ⊢
          exact Sub2.fct_id hs hx
  theorem ASig2.pol_collapse : ∀ (x : ASig2) (Γ : Ctx2) (P : Nat → Bool) (d : Bool) (ζ : Subst2),
      Collapses P ζ → x.pol P d = true → ASubD Γ d x (x.subst ζ)
    | .ex ks s, Γ, P, d, ζ, hζ, hp => by
        have hs := Sig2.pol_collapse s (ks ++ Γ) _ d _ (hζ.lift ks.length) hp
        simp only [ASig2.subst]
        cases d
        · simp only [SubD, ASubD] at hs ⊢; exact ASub2.ex_id hs
        · simp only [SubD, ASubD] at hs ⊢; exact ASub2.ex_id hs
  theorem Row2.pol_collapse : ∀ (r : Row2) (Γ : Ctx2) (P : Nat → Bool) (d : Bool) (ζ : Subst2),
      Collapses P ζ → r.pol P d = true → ∀ p ∈ r.fields, SubD Γ d p.2 (p.2.subst ζ)
    | .nil, _, _, _, _, _, _, _, hq => by simp [Row2.fields] at hq
    | .cons l s r, Γ, P, d, ζ, hζ, hp, p, hq => by
        simp only [Row2.pol, Bool.and_eq_true] at hp
        simp only [Row2.fields, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Sig2.pol_collapse s Γ P d ζ hζ hp.1
        · exact Row2.pol_collapse r Γ P d ζ hζ hp.2 p hq
    | .tail t, Γ, P, d, ζ, hζ, hp, p, hq => Tail2.pol_collapse t Γ P d ζ hζ hp p hq
  theorem Tail2.pol_collapse : ∀ (t : Tail2) (Γ : Ctx2) (P : Nat → Bool) (d : Bool) (ζ : Subst2),
      Collapses P ζ → t.pol P d = true → ∀ p ∈ t.fields, SubD Γ d p.2 (p.2.subst ζ)
    | .var _, _, _, _, _, _, _, _, hq => by simp [Tail2.fields] at hq
    | .nest r, Γ, P, d, ζ, hζ, hp, p, hq => Row2.pol_collapse r Γ P d ζ hζ hp p hq
end

-- A predicate that holds nowhere is satisfied trivially.
mutual
  theorem Sig2.pol_none {P : Nat → Bool} (hP : ∀ i, P i = false) :
      ∀ (s : Sig2) (d : Bool), s.pol P d = true
    | .val _, _ => rfl
    | .typ _, _ => rfl
    | .sig x, _ => by simp [Sig2.pol, ASig2.pol_none hP x]
    | .str r, d => Row2.pol_none hP r d
    | .rcomp r, _ => by simp [Sig2.pol, Row2.pol_none hP r]
    | .fct ks s x, d => by
        have hP' : ∀ i, liftP ks.length P i = false := fun i => by
          simp only [liftP]; split <;> simp [hP]
        simp [Sig2.pol, Sig2.pol_none hP' s, ASig2.pol_none hP' x]
  theorem ASig2.pol_none {P : Nat → Bool} (hP : ∀ i, P i = false) :
      ∀ (x : ASig2) (d : Bool), x.pol P d = true
    | .ex ks s, d => by
        have hP' : ∀ i, liftP ks.length P i = false := fun i => by
          simp only [liftP]; split <;> simp [hP]
        exact Sig2.pol_none hP' s d
  theorem Row2.pol_none {P : Nat → Bool} (hP : ∀ i, P i = false) :
      ∀ (r : Row2) (d : Bool), r.pol P d = true
    | .nil, _ => rfl
    | .cons _ s r, d => by simp [Row2.pol, Sig2.pol_none hP s, Row2.pol_none hP r]
    | .tail t, d => Tail2.pol_none hP t d
  theorem Tail2.pol_none {P : Nat → Bool} (hP : ∀ i, P i = false) :
      ∀ (t : Tail2) (d : Bool), t.pol P d = true
    | .var j, d => by simp [Tail2.pol, hP]
    | .nest r, d => Row2.pol_none hP r d
end

/-! ## The inert sets -/

theorem inertEx_spec (ks : List Kind2) (s : Sig2) :
    s.pol (fun i => (inertEx ks s).contains i) true = true ∧
      ∀ i ∈ inertEx ks s, i < ks.length ∧ i ∉ s.tyFv := by
  unfold inertEx
  split
  · rename_i h
    refine ⟨h, fun i hi => ?_⟩
    simp only [inertCandEx, List.mem_filter, List.mem_range, rowCand, Bool.and_eq_true,
      Bool.not_eq_true'] at hi
    exact ⟨hi.1, fun hm => by simp [hm] at hi⟩
  · exact ⟨Sig2.pol_none (fun _ => by simp) s true, fun i hi => by simp at hi⟩

theorem inertFct_spec (ks : List Kind2) (s : Sig2) (x : ASig2) :
    s.pol (fun i => (inertFct ks s x).contains i) true = true ∧
      x.pol (fun i => (inertFct ks s x).contains i) false = true ∧
      ∀ i ∈ inertFct ks s x, i < ks.length ∧ i ∉ s.tyFv ∧ i ∉ x.tyFv := by
  unfold inertFct
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1, h.2, fun i hi => ?_⟩
    simp only [inertCandFct, List.mem_filter, List.mem_range, rowCand, Bool.and_eq_true,
      Bool.not_eq_true'] at hi
    exact ⟨hi.1, fun hm => by simp [hm] at hi, fun hm => by simp [hm] at hi⟩
  · exact ⟨Sig2.pol_none (fun _ => by simp) s true, ASig2.pol_none (fun _ => by simp) x false,
      fun i hi => by simp at hi⟩

/-! ## The canonical renaming and its inverse -/

/-- The inverse of `canon2 n order`: new binder `k` back to the old `order[k]`. -/
def canonInv (n : Nat) (order : List Nat) : Subst2 :=
  Subst2.inst order.length n (fun k => .var (order.getD k 0)) (fun k => .var (order.getD k 0))

theorem canon2_inst (n : Nat) (order : List Nat) :
    (Subst2.inst n order.length (canon2 n order).ty (canon2 n order).row).Eqv (canon2 n order) := by
  constructor <;> intro i <;> simp only [Subst2.inst, canon2] <;> split <;> simp_all

theorem canon2_comp_ty {n : Nat} {order : List Nat} {i : Nat} (h : i < n → i ∈ order) :
    ((canon2 n order).ty i).subst (canonInv n order).ty = .var i := by
  by_cases hi : i < n
  · obtain ⟨k, hk⟩ := idxOf?_of_mem2 (h hi)
    obtain ⟨hlt, hg⟩ := idxOf?_spec hk
    simp only [canon2, hi, ite_true, hk, Ty.subst, canonInv, Subst2.inst, hlt, hg]
  · simp only [canon2, hi, ite_false, Ty.subst, canonInv, Subst2.inst,
      show ¬ (i - n + order.length < order.length) by omega]
    congr 1; omega

theorem canon2_comp_row {n : Nat} {order : List Nat} {i : Nat} (h : i < n → i ∈ order) :
    ((canon2 n order).row i).subst (canonInv n order) = .var i := by
  by_cases hi : i < n
  · obtain ⟨k, hk⟩ := idxOf?_of_mem2 (h hi)
    obtain ⟨hlt, hg⟩ := idxOf?_spec hk
    simp only [canon2, hi, ite_true, hk, Tail2.subst, canonInv, Subst2.inst, hlt, hg]
  · simp only [canon2, hi, ite_false, Tail2.subst, canonInv, Subst2.inst,
      show ¬ (i - n + order.length < order.length) by omega]
    congr 1; omega

theorem canon2_comp_row_drop {n : Nat} {order : List Nat} {i : Nat} (hi : i < n)
    (h : i ∉ order) : ((canon2 n order).row i).subst (canonInv n order) = .nest .nil := by
  have e : order.idxOf? i = none := List.idxOf?_eq_none_iff.mpr h
  simp [canon2, hi, e, Tail2.subst, Row2.subst]

theorem Tail2.var_fits_sub {Γ : Ctx2} {j : Nat} {L : List Label} {L' : RowK}
    (hj : Γ[j]? = some (.row L')) (hL : ∀ l ∈ L, l ∈ L'.lacks) : (Tail2.var j).Fits Γ L := by
  refine ⟨by simp [Tail2.labels, Tail2.fields], by simp [Tail2.labels, Tail2.fields],
    by simp [Tail2.labels, Tail2.fields], ?_⟩
  intro k hk
  simp only [Tail2.tailVar, Option.some.injEq] at hk
  subst hk
  exact ⟨⟨L', hj, hL⟩, ⟨L', hj, by simp [Tail2.labels, Tail2.fields]⟩⟩

/-- Kinds compare: a variable of a kind that lacks more and has a lower level fits. -/
theorem Tail2.var_fitsK_sub {Γ : Ctx2} {j : Nat} {K K' : RowK} (hj : Γ[j]? = some (.row K'))
    (hL : ∀ l ∈ K.lacks, l ∈ K'.lacks) (hv : K'.lv ≤ K.lv) : (Tail2.var j).FitsK Γ K :=
  ⟨Tail2.var_fits_sub hj hL, K', hj, hv⟩

theorem Tail2.nil_fits (Γ : Ctx2) (L : List Label) : (Tail2.nest .nil).Fits Γ L :=
  ⟨by simp [Tail2.labels, Tail2.fields, Row2.fields],
    by simp [Tail2.labels, Tail2.fields, Row2.fields],
    by simp [Tail2.labels, Tail2.fields, Row2.fields],
    fun k hk => by simp [Tail2.tailVar, Row2.tailVar] at hk⟩

theorem Tail2.nil_fitsK (Γ : Ctx2) (K : RowK) : (Tail2.nest .nil).FitsK Γ K :=
  ⟨Tail2.nil_fits Γ _, trivial⟩

theorem nfKinds_getElem? {ks : List Kind2} {order : List Nat} {k : Nat} (hk : k < order.length) :
    (nfKinds ks order)[k]? = some (ks.getD (order.getD k 0) .ty).norm := by
  simp [nfKinds, hk]

/-- `canon2` instantiates the old binders under the new ones. -/
theorem canon2_witFits {Γ : Ctx2} {ks : List Kind2} {order : List Nat} :
    WitFits (nfKinds ks order ++ Γ) ks (canon2 ks.length order).row := by
  intro i hi L hk
  simp only [canon2, hi, ite_true]
  split
  · rename_i k e
    obtain ⟨hlt, hg⟩ := idxOf?_spec e
    refine Tail2.var_fitsK_sub (K' := ⟨sortLabels L.lacks, L.lv⟩) ?_ (fun l hl => mem_sortLabels.mpr hl) (Nat.le_refl _)
    rw [List.getElem?_append_left (by rw [nfKinds_length]; exact hlt), nfKinds_getElem? hlt, hg]
    simp [List.getElem?_eq_getElem hi, hk, Kind2.norm]
  · exact Tail2.nil_fitsK _ _

/-- `canonInv` instantiates the new binders under the old ones. -/
theorem canonInv_witFits {Γ : Ctx2} {ks : List Kind2} {order : List Nat}
    (hn : ∀ i ∈ order, i < ks.length) :
    WitFits (ks ++ Γ) (nfKinds ks order) (fun k => .var (order.getD k 0)) := by
  intro k hk L' hk'
  rw [nfKinds_length] at hk
  have hm : order.getD k 0 ∈ order := by
    simp [List.getElem?_eq_getElem hk]
  have hlt := hn _ hm
  have e : (nfKinds ks order)[k]? = some (.row L') := by
    rw [List.getElem?_eq_getElem (by rw [nfKinds_length]; exact hk), hk']
  rw [nfKinds_getElem? hk] at e
  show Tail2.FitsK (ks ++ Γ) (Tail2.var (order.getD k 0)) L'
  generalize order.getD k 0 = i at hlt e ⊢
  cases hki : ks.getD i .ty with
  | ty => rw [hki] at e; simp [Kind2.norm] at e
  | row L =>
      rw [hki] at e
      simp only [Kind2.norm, Option.some.injEq, Kind2.row.injEq] at e
      subst e
      refine Tail2.var_fitsK_sub (K' := L) ?_ (fun l hl => mem_sortLabels.mp hl) (Nat.le_refl _)
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hki
      rw [hki]

/-! ## Reordering, collapse and garbage collection at one binder -/

theorem ASig2.nfEx_eqv (Γ : Ctx2) (ks : List Kind2) (s : Sig2) :
    AEqv2 Γ (.ex ks s) (ASig2.nfEx ks s) := by
  obtain ⟨hpol, hI⟩ := inertEx_spec ks s
  simp only [ASig2.nfEx]
  generalize inertEx ks s = I at hpol hI ⊢
  generalize hord : nfOrder ks.length I (s.tyRoots ++ s.tyFv)
    (s.compRoots ++ s.tailRoots ++ s.rowFv) = order
  have hn : ∀ i ∈ order, i < ks.length := fun i h => (mem_nfOrder.mp (hord ▸ h)).2.1
  have hty : ∀ i ∈ s.tyFv, i < ks.length → i ∈ order := fun i h hl => by
    rw [← hord, mem_nfOrder]; exact ⟨by simp [h], hl, fun hI' => (hI i hI').2 h⟩
  have hrow : ∀ i ∈ s.rowFv, i < ks.length → i ∉ I → i ∈ order := fun i h hl hI' => by
    rw [← hord, mem_nfOrder]; exact ⟨by simp [h], hl, hI'⟩
  have hIo : ∀ i ∈ I, i ∉ order := fun i h ho => (mem_nfOrder.mp (hord ▸ ho)).2.2 h
  have hb := Sig2.flatten_eqv (s.subst (canon2 ks.length order)) (nfKinds ks order ++ Γ)
  have hιl : (canonInv ks.length order).LOk (nfKinds ks order ++ Γ) (ks ++ Γ) := by
    have := Subst2.inst_lok (ts := fun k => .var (order.getD k 0)) (canonInv_witFits (Γ := Γ) hn)
    rw [nfKinds_length] at this
    exact this
  have hcomp : (s.subst (canon2 ks.length order)).subst (canonInv ks.length order) =
      s.subst (Subst2.collapse (fun i => I.contains i)) := by
    rw [Sig2.subst_comp]
    apply Sig2.subst_ext_fv
    · intro i hi
      exact canon2_comp_ty (fun hl => hty i hi hl)
    · intro i hi
      simp only [Subst2.comp, Subst2.collapse]
      by_cases hc : i ∈ I
      · rw [canon2_comp_row_drop (hI i hc).1 (hIo i hc)]; simp [hc]
      · rw [canon2_comp_row (fun hl => hrow i hi hl hc)]; simp [hc]
  refine ⟨ASub2.ex_of (fun k => .var (order.getD k 0)) (fun k => .var (order.getD k 0))
      (canonInv_witFits hn) ?_,
    ASub2.ex_of (canon2 ks.length order).ty (canon2 ks.length order).row canon2_witFits ?_⟩
  · rw [nfKinds_length]
    have h₁ := Sig2.pol_collapse s (ks ++ Γ) _ true _ (Subst2.collapse_ok _) hpol
    simp only [SubD] at h₁
    rw [← hcomp] at h₁
    exact Sub2.trans h₁ (Sub2.subst hιl hb.1)
  · rw [nfKinds_length, Sig2.subst_ext (canon2_inst _ _)]
    exact hb.2

theorem Sig2.nfFct_eqv (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2) :
    Eqv2 Γ (.fct ks s x) (Sig2.nfFct ks s x) := by
  obtain ⟨hpol₁, hpol₂, hI⟩ := inertFct_spec ks s x
  simp only [Sig2.nfFct]
  generalize inertFct ks s x = I at hpol₁ hpol₂ hI ⊢
  generalize hord : nfOrder ks.length I (s.tyRoots ++ s.tyFv ++ x.tyFv)
    (s.compRoots ++ s.tailRoots ++ s.rowFv ++ x.rowFv) = order
  have hn : ∀ i ∈ order, i < ks.length := fun i h => (mem_nfOrder.mp (hord ▸ h)).2.1
  have hty : ∀ i, (i ∈ s.tyFv ∨ i ∈ x.tyFv) → i < ks.length → i ∈ order := fun i h hl => by
    rw [← hord, mem_nfOrder]
    refine ⟨by rcases h with h | h <;> simp [h], hl, fun hI' => ?_⟩
    rcases h with h | h
    · exact (hI i hI').2.1 h
    · exact (hI i hI').2.2 h
  have hrow : ∀ i, (i ∈ s.rowFv ∨ i ∈ x.rowFv) → i < ks.length → i ∉ I → i ∈ order :=
    fun i h hl hI' => by
      rw [← hord, mem_nfOrder]
      exact ⟨by rcases h with h | h <;> simp [h], hl, hI'⟩
  have hIo : ∀ i ∈ I, i ∉ order := fun i h ho => (mem_nfOrder.mp (hord ▸ ho)).2.2 h
  have hty' : ∀ i, (i ∈ s.tyFv ∨ i ∈ x.tyFv) →
      ((canon2 ks.length order).comp (canonInv ks.length order)).ty i =
        (Subst2.collapse (fun i => I.contains i)).ty i :=
    fun i hi => canon2_comp_ty (fun hl => hty i hi hl)
  have hrow' : ∀ i, (i ∈ s.rowFv ∨ i ∈ x.rowFv) →
      ((canon2 ks.length order).comp (canonInv ks.length order)).row i =
        (Subst2.collapse (fun i => I.contains i)).row i := by
    intro i hi
    simp only [Subst2.comp, Subst2.collapse]
    by_cases hc : i ∈ I
    · rw [canon2_comp_row_drop (hI i hc).1 (hIo i hc)]; simp [hc]
    · rw [canon2_comp_row (fun hl => hrow i hi hl hc)]; simp [hc]
  have hcs : (s.subst (canon2 ks.length order)).subst (canonInv ks.length order) =
      s.subst (Subst2.collapse (fun i => I.contains i)) := by
    rw [Sig2.subst_comp]
    exact Sig2.subst_ext_fv s (fun i hi => hty' i (.inl hi)) (fun i hi => hrow' i (.inl hi))
  have hcx : (x.subst (canon2 ks.length order)).subst (canonInv ks.length order) =
      x.subst (Subst2.collapse (fun i => I.contains i)) := by
    rw [ASig2.subst_comp]
    exact ASig2.subst_ext_fv x (fun i hi => hty' i (.inr hi)) (fun i hi => hrow' i (.inr hi))
  have hbs := Sig2.flatten_eqv (s.subst (canon2 ks.length order)) (nfKinds ks order ++ Γ)
  have hbx := ASig2.flatten_eqv (x.subst (canon2 ks.length order)) (nfKinds ks order ++ Γ)
  have hιl : (canonInv ks.length order).LOk (nfKinds ks order ++ Γ) (ks ++ Γ) := by
    have := Subst2.inst_lok (ts := fun k => .var (order.getD k 0)) (canonInv_witFits (Γ := Γ) hn)
    rw [nfKinds_length] at this
    exact this
  refine ⟨Sub2.fct_of (canon2 ks.length order).ty (canon2 ks.length order).row canon2_witFits
      ?_ ?_,
    Sub2.fct_of (fun k => .var (order.getD k 0)) (fun k => .var (order.getD k 0))
      (canonInv_witFits hn) ?_ ?_⟩
  · rw [nfKinds_length, Sig2.subst_ext (canon2_inst _ _)]; exact hbs.2
  · rw [nfKinds_length, ASig2.subst_ext (canon2_inst _ _)]; exact hbx.1
  · rw [nfKinds_length]
    have h₁ := Sig2.pol_collapse s (ks ++ Γ) _ true _ (Subst2.collapse_ok _) hpol₁
    simp only [SubD] at h₁
    rw [← hcs] at h₁
    exact Sub2.trans h₁ (Sub2.subst hιl hbs.1)
  · rw [nfKinds_length]
    have h₂ := ASig2.pol_collapse x (ks ++ Γ) _ false _ (Subst2.collapse_ok _) hpol₂
    simp only [ASubD] at h₂
    rw [← hcx] at h₂
    exact ASub2.trans (ASub2.subst hιl hbx.2) h₂

/-! ## N2: `nf` is equivalent to its input -/

mutual
  theorem Row2.mem_nfFields : ∀ (r : Row2) (q : Label × Sig2),
      q ∈ r.nfFields ↔ ∃ s, (q.1, s) ∈ r.fields ∧ q.2 = s.nf
    | .nil, q => by simp [Row2.nfFields, Row2.fields]
    | .cons l s r, q => by
        simp only [Row2.nfFields, Row2.fields, mem_insertField, Row2.mem_nfFields r q,
          List.mem_cons]
        obtain ⟨a, b⟩ := q
        simp only [Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨s', hs', rfl⟩)
          · exact ⟨s, Or.inl ⟨rfl, rfl⟩, rfl⟩
          · exact ⟨s', Or.inr hs', rfl⟩
        · rintro ⟨s', (⟨rfl, rfl⟩ | hs'), rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨s', hs', rfl⟩
    | .tail t, q => Tail2.mem_nfFields t q
  theorem Tail2.mem_nfFields : ∀ (t : Tail2) (q : Label × Sig2),
      q ∈ t.nfFields ↔ ∃ s, (q.1, s) ∈ t.fields ∧ q.2 = s.nf
    | .var _, q => by simp [Tail2.nfFields, Tail2.fields]
    | .nest r, q => Row2.mem_nfFields r q
end

mutual
  /-- **N2** (equivalence). -/
  theorem Sig2.nf_eqv : ∀ (s : Sig2) (Γ : Ctx2), Eqv2 Γ s s.nf
    | .val _, Γ => Eqv2.refl Γ _
    | .typ _, Γ => Eqv2.refl Γ _
    | .sig x, Γ =>
        let h := ASig2.nf_eqv x Γ
        ⟨Sub2.sig_of h.1 h.2, Sub2.sig_of h.2 h.1⟩
    | .str r, Γ => by
        simp only [Sig2.nf]
        exact Eqv2.str_of_mem Sig2.nf (Row2.mem_nfFields r) (Row2.nf_eqv r Γ)
    | .rcomp r, Γ => by
        simp only [Sig2.nf]
        exact Eqv2.rcomp_of_str (Eqv2.str_of_mem Sig2.nf (Row2.mem_nfFields r) (Row2.nf_eqv r Γ))
    | .fct ks s x, Γ => by
        have hs := Sig2.nf_eqv s (ks ++ Γ)
        have hx := ASig2.nf_eqv x (ks ++ Γ)
        simp only [Sig2.nf]
        exact Eqv2.trans ⟨Sub2.fct_id hs.2 hx.1, Sub2.fct_id hs.1 hx.2⟩
          (Sig2.nfFct_eqv Γ ks s.nf x.nf)
  /-- **N2** (equivalence), abstract signatures. -/
  theorem ASig2.nf_eqv : ∀ (x : ASig2) (Γ : Ctx2), AEqv2 Γ x x.nf
    | .ex ks s, Γ => by
        have hs := Sig2.nf_eqv s (ks ++ Γ)
        simp only [ASig2.nf]
        exact AEqv2.trans ⟨ASub2.ex_id hs.1, ASub2.ex_id hs.2⟩ (ASig2.nfEx_eqv Γ ks s.nf)
  theorem Row2.nf_eqv : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, Eqv2 Γ p.2 p.2.nf
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.nf_eqv s Γ
        · exact Row2.nf_eqv r Γ p hp
    | .tail t, Γ, p, hp => Tail2.nf_eqv t Γ p hp
  theorem Tail2.nf_eqv : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, Eqv2 Γ p.2 p.2.nf
    | .var _, _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp => Row2.nf_eqv r Γ p hp
end

end RowModules
