import RowModules.Wf2
import RowModules.Subst2Comp

/-!
# Subtyping with tails (spec §3) and S1

**The specification's subtyping is `SubW` (`SubW.lean`, 2026-12-23)**: these rules with well-formed witnesses. `Sub2`
asks only that rows fit, so it is wider. It is kept because completeness for it is the stronger statement.

Declarative subtyping, generalizing Layer 1's `Sub` (F-ing, JFP 2014, Fig. 13):

    {r₁} ≤ {r₂}       every field of ⌊r₂⌋ is in ⌊r₁⌋ with a subtype, and
                      tail(r₂) = ∅ or tail(r₂) = tail(r₁)                          (rec)
    [= r₁] ≤ [= r₂]   {r₁} ≤ {r₂} and {r₂} ≤ {r₁}                                  (row-comp)
    ∀ks. Σ → Ξ ≤ ∀ks'. Σ' → Ξ'
                      for some witnesses τ̄, r̄ under ks': each rᵢ has its kind
                      (lacks constraint and level), Σ' ≤ Σ[τ̄, r̄] and Ξ[τ̄, r̄] ≤ Ξ'                    (fct)
    ∃ks. Σ ≤ ∃ks'. Σ' for some witnesses under ks: they fit, and Σ ≤ Σ'[τ̄, r̄]      (ex)

As in Layer 1, the witnesses are explicit constructor arguments: the declarative rule holds if
*some* witnesses work (D8). Which witnesses the algorithm picks (exact remainder first, else from
the bounds) is matching's concern (M2/M4), not this relation's.

**Representation.** Derivations carry a height `n`, and reflexivity is a rule. Row substitution
changes the size of signatures, so Layer 1's induction on size fails here; instead,
substitution preserves the height (`SubH.subst`), and transitivity is by induction on the sum of
the heights (`SubH.trans`). Reflexivity as a rule keeps substitution height-preserving: the fields
a substitution adds to both sides of a record are related by `refl`.

Record subtyping looks fields up by membership in the flat view. On well-formed rows (distinct
labels) this is Layer 1's lookup.

**S1.** Subtyping is reflexive, stable under substitutions that respect lacks constraints
(`Sub2.subst`), and transitive (`Sub2.trans`). No well-formedness hypotheses are needed.
-/

namespace RowModules

/-- `tail(r₂) = ∅` or `tail(r₂) = tail(r₁)`. -/
def Row2.TailLe (r₁ r₂ : Row2) : Prop := r₂.tailVar = none ∨ r₂.tailVar = r₁.tailVar

/-- Row witnesses have the kinds of the binders `ks` under Γ: lacks constraints and levels. -/
def WitFits (Γ : Ctx2) (ks : List Kind2) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).FitsK Γ L

mutual
  /-- `Γ ⊢ Σ ≤ Σ'` with a derivation of height at most `n`. -/
  inductive SubH : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | refl {Γ n s} : SubH Γ n s s
    | sig {Γ n x y} : ASubH Γ n x y → ASubH Γ n y x → SubH Γ (n + 1) (.sig x) (.sig y)
    | str {Γ n r₁ r₂} : FSubH Γ n r₁ r₂.fields → r₁.TailLe r₂ →
        SubH Γ (n + 1) (.str r₁) (.str r₂)
    | rcomp {Γ n r₁ r₂} : SubH Γ n (.str r₁) (.str r₂) → SubH Γ n (.str r₂) (.str r₁) →
        SubH Γ (n + 1) (.rcomp r₁) (.rcomp r₂)
    | fct {Γ n ks ks' s x s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        WitFits (ks' ++ Γ) ks rs →
        SubH (ks' ++ Γ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubH (ks' ++ Γ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubH Γ (n + 1) (.fct ks s x) (.fct ks' s' x')
  /-- `Γ ⊢ Ξ ≤ Ξ'` with a derivation of height at most `n`. -/
  inductive ASubH : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Γ n ks ks' s s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        WitFits (ks ++ Γ) ks' rs →
        SubH (ks ++ Γ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubH Γ (n + 1) (.ex ks s) (.ex ks' s')
  /-- Every field in the list is in the flat view of the row, with a subtype. -/
  inductive FSubH : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Γ n r} : FSubH Γ n r []
    | cons {Γ n r l s₁ s₂ fs} : (l, s₁) ∈ r.fields → SubH Γ n s₁ s₂ → FSubH Γ n r fs →
        FSubH Γ n r ((l, s₂) :: fs)
end

/-- `Γ ⊢ Σ ≤ Σ'`. -/
def Sub2 (Γ : Ctx2) (a b : Sig2) : Prop := ∃ n, SubH Γ n a b

/-- `Γ ⊢ Ξ ≤ Ξ'`. -/
def ASub2 (Γ : Ctx2) (x y : ASig2) : Prop := ∃ n, ASubH Γ n x y

/-- Matching `Γ ⊢ Σ ≤ Ξ`. -/
def Match2 (Γ : Ctx2) (s : Sig2) (x : ASig2) : Prop := ASub2 Γ (.ex [] s) x

/-! ## Heights are upper bounds -/

mutual
  theorem SubH.mono {Γ : Ctx2} {a b : Sig2} : ∀ {n m : Nat}, SubH Γ n a b → n ≤ m → SubH Γ m a b
    | _, _, .refl, _ => .refl
    | _, m + 1, .sig h₁ h₂, hle => .sig (ASubH.mono h₁ (by omega)) (ASubH.mono h₂ (by omega))
    | _, m + 1, .str g ht, hle => .str (FSubH.mono g (by omega)) ht
    | _, m + 1, .rcomp h₁ h₂, hle => .rcomp (SubH.mono h₁ (by omega)) (SubH.mono h₂ (by omega))
    | _, m + 1, .fct ts rs hw d c, hle => .fct ts rs hw (SubH.mono d (by omega)) (ASubH.mono c (by omega))
    | _, 0, .sig _ _, hle | _, 0, .str _ _, hle | _, 0, .rcomp _ _, hle
    | _, 0, .fct _ _ _ _ _, hle => by omega
  theorem ASubH.mono {Γ : Ctx2} {x y : ASig2} : ∀ {n m : Nat}, ASubH Γ n x y → n ≤ m → ASubH Γ m x y
    | _, m + 1, .ex ts rs hw h, hle => .ex ts rs hw (SubH.mono h (by omega))
    | _, 0, .ex _ _ _ _, hle => by omega
  theorem FSubH.mono {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)} :
      ∀ {n m : Nat}, FSubH Γ n r fs → n ≤ m → FSubH Γ m r fs
    | _, _, .nil, _ => .nil
    | _, _, .cons hm h g, hle => .cons hm (SubH.mono h hle) (FSubH.mono g hle)
end

/-! ## Records -/

theorem FSubH.append {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs gs : List (Label × Sig2)}, FSubH Γ n r fs → FSubH Γ n r gs → FSubH Γ n r (fs ++ gs)
  | _, _, .nil, g => g
  | _, _, .cons hm h g₁, g₂ => .cons hm h (FSubH.append g₁ g₂)

/-- Fields that are already in the row are related by reflexivity. -/
theorem FSubH.of_subset {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {gs : List (Label × Sig2)}, (∀ p ∈ gs, p ∈ r.fields) → FSubH Γ n r gs
  | [], _ => .nil
  | (l, s) :: gs, h => .cons (h _ (by simp)) .refl (FSubH.of_subset (fun p hp => h p (by simp [hp])))

theorem FSubH.inv {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs : List (Label × Sig2)}, FSubH Γ n r fs → ∀ {l s₂}, (l, s₂) ∈ fs →
      ∃ s₁, (l, s₁) ∈ r.fields ∧ SubH Γ n s₁ s₂
  | _, .nil, _, _, hm => by simp at hm
  | _, .cons hm h g, _, _, hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact ⟨_, hm, h⟩
      · exact FSubH.inv g hp

/-- Reflexivity on rows. -/
theorem FSubH.refl {Γ : Ctx2} {n : Nat} (r : Row2) : FSubH Γ n r r.fields :=
  FSubH.of_subset (fun _ h => h)

theorem Row2.TailLe.refl (r : Row2) : r.TailLe r := Or.inr rfl

theorem Row2.TailLe.trans {r₁ r₂ r₃ : Row2} (h₁ : r₁.TailLe r₂) (h₂ : r₂.TailLe r₃) :
    r₁.TailLe r₃ := by
  rcases h₂ with h₂ | h₂
  · exact Or.inl h₂
  · rcases h₁ with h₁ | h₁
    · exact Or.inl (h₂.trans h₁)
    · exact Or.inr (h₂.trans h₁)

/-- Row witnesses respect the levels of the binders `ks`. -/
def WitLv (Γ : Ctx2) (ks : List Kind2) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length) K, ks[i] = .row K → (rs i).LvLe Γ K.lv

theorem WitFits.lv {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2} (h : WitFits Γ ks rs) :
    WitLv Γ ks rs := fun i hi K hk => (h i hi K hk).2

/-! ## Substitutions that respect lacks constraints -/

/-- `σ` maps each row variable of Δ to a tail of its kind (lacks constraint and level) under Γ. -/
def Subst2.LOk (σ : Subst2) (Δ Γ : Ctx2) : Prop :=
  ∀ i L, Δ[i]? = some (.row L) → (σ.row i).FitsK Γ L

theorem Subst2.LOk.lift {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LOk Δ Γ) (ks : List Kind2) :
    (σ.lift ks.length).LOk (ks ++ Δ) (ks ++ Γ) := by
  intro i L hi
  simp only [Subst2.lift]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    have hi' : (ks ++ Γ)[i]? = some (.row L) := by
      rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
    exact Tail2.var_fitsK hi'
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    exact Tail2.FitsK_rename (Ctx2.RenOk.shift Γ ks) (h _ _ hi)

/-- `σ` respects levels. -/
def Subst2.LvOk (σ : Subst2) (Δ Γ : Ctx2) : Prop :=
  ∀ i K, Δ[i]? = some (.row K) → (σ.row i).LvLe Γ K.lv

theorem Subst2.LOk.lv {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LOk Δ Γ) : σ.LvOk Δ Γ :=
  fun i K hi => (h i K hi).2

theorem Subst2.Ok.lok {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) (hv : σ.LvOk Δ Γ) : σ.LOk Δ Γ :=
  fun i L hi => ⟨(h.2 i L hi).2.2, hv i L hi⟩

theorem Subst2.LvOk.lift {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LvOk Δ Γ) (ks : List Kind2) :
    (σ.lift ks.length).LvOk (ks ++ Δ) (ks ++ Γ) := by
  intro i K hi
  simp only [Subst2.lift]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    rw [List.getElem?_append_left hlt] at hi
    exact ⟨K, by rw [List.getElem?_append_left hlt]; exact hi, Nat.le_refl _⟩
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    exact Tail2.LvLe_rename (Ctx2.RenOk.shift Γ ks) _ (h _ _ hi)

mutual
  /-- **A substitution that respects levels does not raise them.** -/
  theorem Sig2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk Δ Γ →
      ∀ s : Sig2, s.LvLe Δ n → (s.subst σ).LvLe Γ n
    | _, _, _, _, .val _, _ => trivial
    | _, _, _, _, .typ _, _ => trivial
    | _, _, _, h, .sig x, hs => ASig2.LvLe_subst h x hs
    | _, _, _, h, .str r, hs => Row2.LvLe_subst h r hs
    | _, _, _, h, .rcomp r, hs => Row2.LvLe_subst h r hs
    | _, _, _, h, .fct ks s x, hs =>
        ⟨hs.1, Sig2.LvLe_subst (h.lift ks) s hs.2.1, ASig2.LvLe_subst (h.lift ks) x hs.2.2⟩
  theorem ASig2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk Δ Γ →
      ∀ x : ASig2, x.LvLe Δ n → (x.subst σ).LvLe Γ n
    | _, _, _, h, .ex ks s, hs => ⟨hs.1, Sig2.LvLe_subst (h.lift ks) s hs.2⟩
  theorem Row2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk Δ Γ →
      ∀ r : Row2, r.LvLe Δ n → (r.subst σ).LvLe Γ n
    | _, _, _, _, .nil, _ => trivial
    | _, _, _, h, .cons _ s r, hs => ⟨Sig2.LvLe_subst h s hs.1, Row2.LvLe_subst h r hs.2⟩
    | _, _, _, h, .tail t, hs => Tail2.LvLe_subst h t hs
  theorem Tail2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk Δ Γ →
      ∀ t : Tail2, t.LvLe Δ n → (t.subst σ).LvLe Γ n
    | _, _, _, h, .var _, ⟨K, h₁, h₂⟩ => Tail2.LvLe.mono h₂ _ (h _ _ h₁)
    | _, _, _, h, .nest r, hs => Row2.LvLe_subst h r hs
end


theorem Tail2.subst_labels (σ : Subst2) (t : Tail2) :
    (t.subst σ).labels = t.labels ++
      (match t.tailVar with | some j => (σ.row j).labels | none => []) := by
  simp only [Tail2.labels, Tail2.subst_fields, List.map_append, List.map_map]
  congr 1
  cases t.tailVar <;> rfl

/-- A tail that fits `L` still fits `L` after a substitution that respects lacks constraints. -/
theorem Tail2.Fits_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LOk Δ Γ) {t : Tail2} {L : List Label}
    (ht : t.Fits Δ L) : (t.subst σ).Fits Γ L := by
  obtain ⟨hnd, hb, hdis, htl⟩ := ht
  have hl := Tail2.subst_labels σ t
  have hv := Tail2.subst_tailVar σ t
  cases htv : t.tailVar with
  | none =>
      simp only [htv, List.append_nil] at hl
      simp only [htv, Option.bind_none] at hv
      refine ⟨hl ▸ hnd, hl ▸ hb, hl ▸ hdis, fun k hk => by simp [hv] at hk⟩
  | some j =>
      simp only [htv] at hl
      simp only [htv, Option.bind_some] at hv
      obtain ⟨L', hj, hsub⟩ := (htl j htv).1.append (htl j htv).2
      obtain ⟨hnd', hb', hdis', htl'⟩ := (h j L' hj).1
      have hL : ∀ l ∈ L, l ∈ L'.lacks := fun l hl => hsub l (List.mem_append_left _ hl)
      have hT : ∀ l ∈ t.labels, l ∈ L'.lacks := fun l hl => hsub l (List.mem_append_right _ hl)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hl, List.nodup_append]
        exact ⟨hnd, hnd', fun a ha b hb'' hab => by subst hab; exact hdis' a hb'' (hT a ha)⟩
      · rw [hl, List.mem_append]
        rintro (h' | h')
        · exact hb h'
        · exact hb' h'
      · intro l hl'
        rw [hl, List.mem_append] at hl'
        rcases hl' with hl' | hl'
        · exact hdis l hl'
        · exact fun hL' => hdis' l hl' (hL l hL')
      · intro k hk
        rw [hv] at hk
        rw [hl]
        exact ⟨(htl' k hk).1.mono hL, ((htl' k hk).1.mono hT).append (htl' k hk).2⟩

theorem Tail2.FitsK_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LOk Δ Γ) {t : Tail2} {K : RowK}
    (ht : t.FitsK Δ K) : (t.subst σ).FitsK Γ K :=
  ⟨Tail2.Fits_subst h ht.1, Tail2.LvLe_subst h.lv t ht.2⟩

theorem WitFits.subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LOk Δ Γ) {ks : List Kind2}
    {rs : Nat → Tail2} (hw : WitFits Δ ks rs) : WitFits Γ ks (fun j => (rs j).subst σ) :=
  fun i hi L hk => Tail2.FitsK_subst h (hw i hi L hk)

/-- An instantiation with fitting row witnesses respects lacks constraints. -/
theorem Subst2.inst_lok {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hw : WitFits (ks' ++ Γ) ks rs) :
    (Subst2.inst ks.length ks'.length ts rs).LOk (ks ++ Γ) (ks' ++ Γ) := by
  intro i L hi
  simp only [Subst2.inst]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hi
    exact hw i hlt L (Option.some.inj hi)
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    refine Tail2.var_fitsK ?_
    rw [List.getElem?_append_right (by omega)]
    simpa using hi

/-! ## S1: stability under substitution -/

theorem Row2.mem_subst_fields {σ : Subst2} {r : Row2} {l : Label} {s : Sig2}
    (h : (l, s) ∈ r.fields) : (l, s.subst σ) ∈ (r.subst σ).fields := by
  rw [Row2.subst_fields]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨(l, s), h, rfl⟩)

mutual
  theorem SubH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) :
      ∀ {n : Nat} {a b : Sig2}, SubH Δ n a b → SubH Γ n (a.subst σ) (b.subst σ)
    | _, _, _, .refl => .refl
    | _, _, _, .sig h₁ h₂ => .sig (ASubH.subst hσ h₁) (ASubH.subst hσ h₂)
    | _, _, _, .rcomp h₁ h₂ => .rcomp (SubH.subst hσ h₁) (SubH.subst hσ h₂)
    | _, _, _, @SubH.str _ _ r₁ r₂ g ht => by
        refine .str ?_ ?_
        · rw [Row2.subst_fields σ r₂]
          refine FSubH.append (FSubH.subst hσ g) (FSubH.of_subset ?_)
          intro p hp
          rcases ht with ht | ht
          · simp [ht] at hp
          · rw [ht] at hp
            rw [Row2.subst_fields]
            cases h₁ : r₁.tailVar with
            | none => simp [h₁] at hp
            | some j => simp only [h₁] at hp ⊢; exact List.mem_append_right _ hp
        · rcases ht with ht | ht
          · left; simp [Row2.subst_tailVar, ht]
          · right; simp [Row2.subst_tailVar, ht]
    | _, _, _, @SubH.fct _ _ ks ks' s x s' x' ts rs hw d c => by
        simp only [Sig2.subst]
        refine .fct ((σ.lift ks'.length).instSubst ts rs).1 ((σ.lift ks'.length).instSubst ts rs).2
          (WitFits.subst (hσ.lift ks') hw) ?_ ?_
        · rw [Sig2.subst_lift_inst]; exact SubH.subst (hσ.lift ks') d
        · rw [ASig2.subst_lift_inst]; exact ASubH.subst (hσ.lift ks') c
  theorem ASubH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) :
      ∀ {n : Nat} {x y : ASig2}, ASubH Δ n x y → ASubH Γ n (x.subst σ) (y.subst σ)
    | _, _, _, @ASubH.ex _ _ ks ks' s s' ts rs hw h => by
        simp only [ASig2.subst]
        refine .ex ((σ.lift ks.length).instSubst ts rs).1 ((σ.lift ks.length).instSubst ts rs).2
          (WitFits.subst (hσ.lift ks) hw) ?_
        rw [Sig2.subst_lift_inst]; exact SubH.subst (hσ.lift ks) h
  theorem FSubH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) :
      ∀ {n : Nat} {r : Row2} {fs : List (Label × Sig2)}, FSubH Δ n r fs →
        FSubH Γ n (r.subst σ) (fs.map (fun p => (p.1, p.2.subst σ)))
    | _, _, _, .nil => .nil
    | _, _, _, .cons hm h g =>
        .cons (Row2.mem_subst_fields hm) (SubH.subst hσ h) (FSubH.subst hσ g)
end

theorem Sub2.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) {a b : Sig2} (h : Sub2 Δ a b) :
    Sub2 Γ (a.subst σ) (b.subst σ) :=
  let ⟨n, h⟩ := h; ⟨n, SubH.subst hσ h⟩

theorem ASub2.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) {x y : ASig2} (h : ASub2 Δ x y) :
    ASub2 Γ (x.subst σ) (y.subst σ) :=
  let ⟨n, h⟩ := h; ⟨n, ASubH.subst hσ h⟩

/-! ## S1: transitivity -/

/-- Records compose, given transitivity on their fields. -/
theorem FSubH.trans_with {Γ : Ctx2} {n₁ n₂ : Nat} {ra rb : Row2}
    (ih : ∀ {sa sb sc}, SubH Γ n₁ sa sb → SubH Γ n₂ sb sc → SubH Γ (n₁ + n₂) sa sc)
    (g₁ : FSubH Γ n₁ ra rb.fields) :
    ∀ {fs : List (Label × Sig2)}, FSubH Γ n₂ rb fs → FSubH Γ (n₁ + n₂) ra fs
  | _, .nil => .nil
  | _, .cons hm h g =>
      let ⟨_, hma, ha⟩ := FSubH.inv g₁ hm
      .cons hma (ih ha h) (FSubH.trans_with ih g₁ g)

mutual
  theorem SubH.trans {Γ : Ctx2} : ∀ (n₁ n₂ : Nat) {a b c : Sig2},
      SubH Γ n₁ a b → SubH Γ n₂ b c → SubH Γ (n₁ + n₂) a c
    | n₁, n₂, _, _, _, h₁, .refl => SubH.mono h₁ (by omega)
    | n₁, n₂, _, _, _, .refl, h₂ => SubH.mono h₂ (by omega)
    | _, _, _, _, _, .sig j₁ j₂, .sig k₁ k₂ => by
        refine SubH.mono (.sig (ASubH.trans _ _ j₁ k₁) ?_) (by omega)
        exact ASubH.mono (ASubH.trans _ _ k₂ j₂) (by omega)
    | _, _, _, _, _, .str g₁ t₁, .str g₂ t₂ =>
        SubH.mono (.str (FSubH.trans_with (fun h h' => SubH.trans _ _ h h') g₁ g₂) (t₁.trans t₂))
          (by omega)
    | _, _, _, _, _, .rcomp h₁ h₂, .rcomp k₁ k₂ => by
        refine SubH.mono (.rcomp (SubH.trans _ _ h₁ k₁) ?_) (by omega)
        exact SubH.mono (SubH.trans _ _ k₂ h₂) (by omega)
    | _, _, _, _, _, @SubH.fct _ n₁ ka kb s x s' x' ts₁ rs₁ hw₁ d₁ c₁,
        @SubH.fct _ n₂ _ kc _ _ s'' x'' ts₂ rs₂ hw₂ d₂ c₂ => by
        have hl := Subst2.inst_lok (ts := ts₂) hw₂
        have e := SubH.subst hl d₁
        have c' := ASubH.subst hl c₁
        rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts₁ rs₁ ts₂ rs₂)] at e
        rw [ASig2.subst_comp, ASig2.subst_ext (Subst2.inst_comp _ _ _ ts₁ rs₁ ts₂ rs₂)] at c'
        refine SubH.mono (.fct _ _ (WitFits.subst hl hw₁) (SubH.trans _ _ d₂ e) ?_) (n := n₂ + n₁ + 1)
          (by omega)
        exact ASubH.mono (ASubH.trans _ _ c' c₂) (by omega)
  termination_by n₁ n₂ => n₁ + n₂
  theorem ASubH.trans {Γ : Ctx2} : ∀ (n₁ n₂ : Nat) {x y z : ASig2},
      ASubH Γ n₁ x y → ASubH Γ n₂ y z → ASubH Γ (n₁ + n₂) x z
    | _, _, _, _, _, @ASubH.ex _ n₁ ka kb s s' ts₁ rs₁ hw₁ h₁,
        @ASubH.ex _ n₂ _ kc _ s'' ts₂ rs₂ hw₂ h₂ => by
        have hl := Subst2.inst_lok (ts := ts₁) hw₁
        have e := SubH.subst hl h₂
        rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts₂ rs₂ ts₁ rs₁)] at e
        exact ASubH.mono (.ex _ _ (WitFits.subst hl hw₂) (SubH.trans _ _ h₁ e)) (by omega)
  termination_by n₁ n₂ => n₁ + n₂
end

theorem Sub2.refl (Γ : Ctx2) (s : Sig2) : Sub2 Γ s s := ⟨0, .refl⟩

theorem Sub2.trans {Γ : Ctx2} {a b c : Sig2} (h₁ : Sub2 Γ a b) (h₂ : Sub2 Γ b c) : Sub2 Γ a c :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; ⟨_, SubH.trans _ _ h₁ h₂⟩

theorem ASub2.trans {Γ : Ctx2} {x y z : ASig2} (h₁ : ASub2 Γ x y) (h₂ : ASub2 Γ y z) :
    ASub2 Γ x z :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; ⟨_, ASubH.trans _ _ h₁ h₂⟩

/-! ## Reflexivity of abstract signatures -/

theorem Subst2.inst_self (n : Nat) : (Subst2.inst n n Ty.var Tail2.var).Eqv Subst2.id := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · simp only [Subst2.inst, Subst2.id]; split <;> simp; omega

theorem ASub2.refl (Γ : Ctx2) : ∀ x : ASig2, ASub2 Γ x x
  | .ex ks s => by
      refine ⟨1, .ex Ty.var Tail2.var ?_ ?_⟩
      · intro i hi L hk
        refine Tail2.var_fitsK ?_
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk]
      · rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact .refl

end RowModules
