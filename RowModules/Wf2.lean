import RowModules.Subst2

/-!
# W4: well-formedness and substitution (spec §2, §8)

    Γ, ρ # L, Γ' ⊢ Σ wf    Γ ⊢ r wf    Γ ⊢ r # L    ⟹    Γ, Γ'[r/ρ] ⊢ Σ[r/ρ] wf

Proved for any substitution `σ` from Δ to Γ that respects kinds and lacks constraints
(`Subst2.Ok`): type variables go to well-kinded types, and a row variable `ρ # L` goes to a tail
that fits it (`Tail2.Fits`): its fields are distinct, avoid `•` and `L`, and its own tail lacks
both `L` and those fields. The condition "a tail lacks its neighbours" (WF, item 2) is exactly
what makes the fields next to `ρ` disjoint from the fields substituted for it.

Renaming (weakening) comes first, since going under a binder shifts the substitution.
-/

namespace RowModules

/-! ## Lacks entailment -/

theorem Ctx2.Lacks.mono {Γ : Ctx2} {k : Nat} {A B : List Label} (h : Γ.Lacks k A)
    (hsub : ∀ l ∈ B, l ∈ A) : Γ.Lacks k B := by
  obtain ⟨L', hk, hA⟩ := h
  exact ⟨L', hk, fun l hl => hA l (hsub l hl)⟩

theorem Ctx2.Lacks.append {Γ : Ctx2} {k : Nat} {A B : List Label} (ha : Γ.Lacks k A)
    (hb : Γ.Lacks k B) : Γ.Lacks k (A ++ B) := by
  obtain ⟨L₁, h₁, hA⟩ := ha
  obtain ⟨L₂, h₂, hB⟩ := hb
  rw [h₁] at h₂
  cases h₂
  exact ⟨L₁, h₁, fun l hl => by
    rcases List.mem_append.mp hl with hl | hl
    · exact hA l hl
    · exact hB l hl⟩

/-! ## The flat view under renaming -/

mutual
  theorem Row2.rename_fields (f : Nat → Nat) : ∀ r : Row2,
      (r.rename f).fields = r.fields.map (fun p => (p.1, p.2.rename f))
    | .nil => rfl
    | .cons l s r => by simp [Row2.rename, Row2.fields, Row2.rename_fields f r]
    | .tail t => by simp [Row2.rename, Row2.fields, Tail2.rename_fields f t]
  theorem Tail2.rename_fields (f : Nat → Nat) : ∀ t : Tail2,
      (t.rename f).fields = t.fields.map (fun p => (p.1, p.2.rename f))
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.fields, Row2.rename_fields f r]
end

mutual
  theorem Row2.rename_tailVar (f : Nat → Nat) : ∀ r : Row2,
      (r.rename f).tailVar = r.tailVar.map f
    | .nil => rfl
    | .cons l s r => by simp [Row2.rename, Row2.tailVar, Row2.rename_tailVar f r]
    | .tail t => by simp [Row2.rename, Row2.tailVar, Tail2.rename_tailVar f t]
  theorem Tail2.rename_tailVar (f : Nat → Nat) : ∀ t : Tail2,
      (t.rename f).tailVar = t.tailVar.map f
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.tailVar, Row2.rename_tailVar f r]
end

/-- The labels of a tail's flat view. -/
def Tail2.labels (t : Tail2) : List Label := t.fields.map Prod.fst

theorem Row2.rename_labels (f : Nat → Nat) (r : Row2) : (r.rename f).labels = r.labels := by
  simp [Row2.labels, Row2.rename_fields, Function.comp_def]

theorem Tail2.rename_labels (f : Nat → Nat) (t : Tail2) : (t.rename f).labels = t.labels := by
  simp [Tail2.labels, Tail2.rename_fields, Function.comp_def]

/-! ## Renaming preserves kinding and well-formedness -/

/-- `f` maps Δ into Γ, keeping kinds. -/
def Ctx2.RenOk (f : Nat → Nat) (Δ Γ : Ctx2) : Prop :=
  ∀ i k, Δ[i]? = some k → Γ[f i]? = some k

theorem Ctx2.RenOk.lift {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) (ks : List Kind2) :
    Ctx2.RenOk (Ren.lift f ks.length) (ks ++ Δ) (ks ++ Γ) := by
  intro i k hi
  simp only [Ren.lift]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    exact h _ _ hi

theorem Ctx2.RenOk.shift (Γ : Ctx2) (ks : List Kind2) :
    Ctx2.RenOk (· + ks.length) Γ (ks ++ Γ) := by
  intro i k hi
  show (ks ++ Γ)[i + ks.length]? = some k
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi

theorem Ctx2.Lacks.rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) {j : Nat}
    {L : List Label} (hl : Δ.Lacks j L) : Γ.Lacks (f j) L := by
  obtain ⟨L', hj, hsub⟩ := hl
  exact ⟨L', h _ _ hj, hsub⟩

theorem Ty.WK_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
    ∀ t : Ty, t.WK Δ → (t.rename f).WK Γ
  | .var _, ht => h _ _ ht
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, ht => ⟨Ty.WK_rename h a ht.1, Ty.WK_rename h b ht.2⟩

mutual
  theorem Sig2.WK_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ s : Sig2, s.WK Δ → (s.rename f).WK Γ
    | .val t, hs => Ty.WK_rename h t hs
    | .typ t, hs => Ty.WK_rename h t hs
    | .sig x, hs => ASig2.WK_rename h x hs
    | .str r, hs => Row2.WK_rename h r hs
    | .rcomp r, hs => Row2.WK_rename h r hs
    | .fct ks s x, hs => ⟨Sig2.WK_rename (h.lift ks) s hs.1, ASig2.WK_rename (h.lift ks) x hs.2⟩
  theorem ASig2.WK_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ x : ASig2, x.WK Δ → (x.rename f).WK Γ
    | .ex ks s, hs => Sig2.WK_rename (h.lift ks) s hs
  theorem Row2.WK_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ r : Row2, r.WK Δ → (r.rename f).WK Γ
    | .nil, _ => trivial
    | .cons _ s r, hs => ⟨Sig2.WK_rename h s hs.1, Row2.WK_rename h r hs.2⟩
    | .tail t, hs => Tail2.WK_rename h t hs
  theorem Tail2.WK_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ t : Tail2, t.WK Δ → (t.rename f).WK Γ
    | .var _, ⟨L, hL⟩ => ⟨L, h _ _ hL⟩
    | .nest r, hs => Row2.WK_rename h r hs
end

mutual
  theorem Sig2.Rooted_rename (f : Nat → Nat) (i : Nat) :
      ∀ s : Sig2, s.Rooted i → (s.rename f).Rooted (f i)
    | .str r, hs => by
        simp only [Sig2.Rooted, Sig2.rename] at hs ⊢
        rcases hs with hs | hs
        · left; simp [Row2.rename_tailVar, hs]
        · right; exact Row2.RootedIn_rename f i r hs
    | .rcomp r, hs => by
        simp only [Sig2.Rooted, Sig2.rename] at hs ⊢
        simp [Row2.rename_tailVar, hs]
    | .val _, hs | .typ _, hs | .sig _, hs | .fct _ _ _, hs => by simp [Sig2.Rooted] at hs
  theorem Row2.RootedIn_rename (f : Nat → Nat) (i : Nat) :
      ∀ r : Row2, r.RootedIn i → (r.rename f).RootedIn (f i)
    | .nil, hs => hs.elim
    | .cons _ s r, hs => by
        rcases hs with hs | hs
        · exact Or.inl (Sig2.Rooted_rename f i s hs)
        · exact Or.inr (Row2.RootedIn_rename f i r hs)
    | .tail t, hs => Tail2.RootedIn_rename f i t hs
  theorem Tail2.RootedIn_rename (f : Nat → Nat) (i : Nat) :
      ∀ t : Tail2, t.RootedIn i → (t.rename f).RootedIn (f i)
    | .var _, hs => hs.elim
    | .nest r, hs => Row2.RootedIn_rename f i r hs
end

theorem Sig2.RootsAll_rename (f : Nat → Nat) {ks : List Kind2} {s : Sig2} (h : s.RootsAll ks) :
    (s.rename (Ren.lift f ks.length)).RootsAll ks := by
  intro i hi hrow
  have := Sig2.Rooted_rename (Ren.lift f ks.length) i s (h i hi hrow)
  simpa [Ren.lift, hi] using this

/-- The record-level conditions of WF (labels, tail lacks its neighbours) under renaming. -/
theorem Row2.top_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) (r : Row2)
    (hlk : ∀ j, r.tailVar = some j → Δ.Lacks j r.labels) :
    ∀ j, (r.rename f).tailVar = some j → Γ.Lacks j (r.rename f).labels := by
  intro j hj
  rw [Row2.rename_tailVar] at hj
  rw [Row2.rename_labels]
  cases htv : r.tailVar with
  | none => simp [htv] at hj
  | some j₀ =>
      simp [htv] at hj
      subst hj
      exact (hlk j₀ htv).rename h

mutual
  theorem Sig2.WF_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ s : Sig2, s.WF Δ → (s.rename f).WF Γ
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .sig x, hs => ASig2.WF_rename h x hs
    | .str r, ⟨hlab, hlk, hw⟩ => by
        refine ⟨?_, Row2.top_rename h r hlk, Row2.WF_rename h r hw⟩
        simpa [Row2.LabelsOk, Row2.rename_labels] using hlab
    | .rcomp r, ⟨hlab, hlk, hw⟩ => by
        refine ⟨?_, Row2.top_rename h r hlk, Row2.WF_rename h r hw⟩
        simpa [Row2.LabelsOk, Row2.rename_labels] using hlab
    | .fct ks s x, ⟨hr, hs, hx⟩ =>
        ⟨Sig2.RootsAll_rename f hr, Sig2.WF_rename (h.lift ks) s hs, ASig2.WF_rename (h.lift ks) x hx⟩
  theorem ASig2.WF_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ x : ASig2, x.WF Δ → (x.rename f).WF Γ
    | .ex ks s, ⟨hr, hs⟩ => ⟨Sig2.RootsAll_rename f hr, Sig2.WF_rename (h.lift ks) s hs⟩
  theorem Row2.WF_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ r : Row2, r.WF Δ → (r.rename f).WF Γ
    | .nil, _ => trivial
    | .cons _ s r, hs => ⟨Sig2.WF_rename h s hs.1, Row2.WF_rename h r hs.2⟩
    | .tail t, hs => Tail2.WF_rename h t hs
  theorem Tail2.WF_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) :
      ∀ t : Tail2, t.WF Δ → (t.rename f).WF Γ
    | .var _, _ => trivial
    | .nest r, hs => Row2.WF_rename h r hs
end

/-! ## Levels -/

/-- Every row binder in `ks` has level below `n`. -/
def KindsLt (ks : List Kind2) (n : Nat) : Prop := ∀ K, .row K ∈ ks → K.lv < n

mutual
  /-- `Γ ⊢ Σ` has level at most `n`. -/
  def Sig2.LvLe (Γ : Ctx2) (n : Nat) : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.LvLe Γ n
    | .str r => r.LvLe Γ n
    | .rcomp r => r.LvLe Γ n
    | .fct ks s x => KindsLt ks n ∧ s.LvLe (ks ++ Γ) n ∧ x.LvLe (ks ++ Γ) n
  def ASig2.LvLe (Γ : Ctx2) (n : Nat) : ASig2 → Prop
    | .ex ks s => KindsLt ks n ∧ s.LvLe (ks ++ Γ) n
  def Row2.LvLe (Γ : Ctx2) (n : Nat) : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.LvLe Γ n ∧ r.LvLe Γ n
    | .tail t => t.LvLe Γ n
  def Tail2.LvLe (Γ : Ctx2) (n : Nat) : Tail2 → Prop
    | .var j => ∃ K, Γ[j]? = some (.row K) ∧ K.lv ≤ n
    | .nest r => r.LvLe Γ n
end

theorem KindsLt.mono {ks : List Kind2} {n m : Nat} (h : KindsLt ks n) (hle : n ≤ m) :
    KindsLt ks m := fun K hk => Nat.lt_of_lt_of_le (h K hk) hle

mutual
  theorem Sig2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (s : Sig2), s.LvLe Γ n → s.LvLe Γ m
    | _, .val _, _ => trivial
    | _, .typ _, _ => trivial
    | _, .sig x, h => ASig2.LvLe.mono hle x h
    | _, .str r, h => Row2.LvLe.mono hle r h
    | _, .rcomp r, h => Row2.LvLe.mono hle r h
    | _, .fct _ s x, h => ⟨h.1.mono hle, Sig2.LvLe.mono hle s h.2.1, ASig2.LvLe.mono hle x h.2.2⟩
  theorem ASig2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (x : ASig2), x.LvLe Γ n → x.LvLe Γ m
    | _, .ex _ s, h => ⟨h.1.mono hle, Sig2.LvLe.mono hle s h.2⟩
  theorem Row2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (r : Row2), r.LvLe Γ n → r.LvLe Γ m
    | _, .nil, _ => trivial
    | _, .cons _ s r, h => ⟨Sig2.LvLe.mono hle s h.1, Row2.LvLe.mono hle r h.2⟩
    | _, .tail t, h => Tail2.LvLe.mono hle t h
  theorem Tail2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (t : Tail2), t.LvLe Γ n → t.LvLe Γ m
    | _, .var _, ⟨K, h₁, h₂⟩ => ⟨K, h₁, Nat.le_trans h₂ hle⟩
    | _, .nest r, h => Row2.LvLe.mono hle r h
end

mutual
  /-- The tail variable of a row is counted in its level. -/
  theorem Row2.LvLe.tailVar {n : Nat} : ∀ {Γ : Ctx2} (r : Row2), r.LvLe Γ n →
      ∀ j, r.tailVar = some j → ∃ K, Γ[j]? = some (.row K) ∧ K.lv ≤ n
    | _, .nil, _, _, hj => by simp [Row2.tailVar] at hj
    | _, .cons _ _ r, h, j, hj => Row2.LvLe.tailVar r h.2 j hj
    | _, .tail t, h, j, hj => Tail2.LvLe.tailVar t h j hj
  theorem Tail2.LvLe.tailVar {n : Nat} : ∀ {Γ : Ctx2} (t : Tail2), t.LvLe Γ n →
      ∀ j, t.tailVar = some j → ∃ K, Γ[j]? = some (.row K) ∧ K.lv ≤ n
    | _, .var _, h, j, hj => by simp only [Tail2.tailVar, Option.some.injEq] at hj; subst hj; exact h
    | _, .nest r, h, j, hj => Row2.LvLe.tailVar r h j hj
end

mutual
  theorem Sig2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ s : Sig2, s.LvLe Δ n → (s.rename f).LvLe Γ n
    | _, _, _, _, .val _, _ => trivial
    | _, _, _, _, .typ _, _ => trivial
    | _, _, _, h, .sig x, hs => ASig2.LvLe_rename h x hs
    | _, _, _, h, .str r, hs => Row2.LvLe_rename h r hs
    | _, _, _, h, .rcomp r, hs => Row2.LvLe_rename h r hs
    | _, _, _, h, .fct ks s x, hs =>
        ⟨hs.1, Sig2.LvLe_rename (h.lift ks) s hs.2.1, ASig2.LvLe_rename (h.lift ks) x hs.2.2⟩
  theorem ASig2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ x : ASig2, x.LvLe Δ n → (x.rename f).LvLe Γ n
    | _, _, _, h, .ex ks s, hs => ⟨hs.1, Sig2.LvLe_rename (h.lift ks) s hs.2⟩
  theorem Row2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ r : Row2, r.LvLe Δ n → (r.rename f).LvLe Γ n
    | _, _, _, _, .nil, _ => trivial
    | _, _, _, h, .cons _ s r, hs => ⟨Sig2.LvLe_rename h s hs.1, Row2.LvLe_rename h r hs.2⟩
    | _, _, _, h, .tail t, hs => Tail2.LvLe_rename h t hs
  theorem Tail2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ t : Tail2, t.LvLe Δ n → (t.rename f).LvLe Γ n
    | _, _, _, h, .var _, ⟨K, h₁, h₂⟩ => ⟨K, h _ _ h₁, h₂⟩
    | _, _, _, h, .nest r, hs => Row2.LvLe_rename h r hs
end

/-! ## Substitutions that respect kinds and lacks constraints -/

/-- A tail `t` may replace `..ρ` with `ρ # L` under Γ: its fields are distinct, avoid `•` and
`L`, and its own tail lacks `L` and those fields. For `t = ..(r)`, this is `Γ ⊢ r wf` (at the
record level) and `Γ ⊢ r # L`. -/
def Tail2.Fits (Γ : Ctx2) (t : Tail2) (L : List Label) : Prop :=
  t.labels.Nodup ∧ tailLabel ∉ t.labels ∧ (∀ l ∈ t.labels, l ∉ L) ∧
    ∀ k, t.tailVar = some k → Γ.Lacks k L ∧ Γ.Lacks k t.labels

/-- A tail of kind `row K` under Γ, as subtyping's witnesses must be: it fits the lacks
constraint, and its level is at most `K`'s. Application asks for `Fits` only. -/
def Tail2.FitsK (Γ : Ctx2) (t : Tail2) (K : RowK) : Prop := t.Fits Γ K.lacks ∧ t.LvLe Γ K.lv

/-- `σ` maps Δ to Γ: types are well-kinded, and each row variable `ρ # L` goes to a well-kinded,
well-formed tail that fits `L`. -/
def Subst2.Ok (σ : Subst2) (Δ Γ : Ctx2) : Prop :=
  (∀ i, Δ[i]? = some .ty → (σ.ty i).WK Γ) ∧
  (∀ i L, Δ[i]? = some (.row L) → (σ.row i).WK Γ ∧ (σ.row i).WF Γ ∧ (σ.row i).Fits Γ L.lacks)

theorem Tail2.Fits_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) {t : Tail2}
    {L : List Label} (ht : t.Fits Δ L) : (t.rename f).Fits Γ L := by
  obtain ⟨hnd, hb, hdis, htl⟩ := ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Tail2.rename_labels]; exact hnd
  · rw [Tail2.rename_labels]; exact hb
  · rw [Tail2.rename_labels]; exact hdis
  · intro k hk
    rw [Tail2.rename_tailVar] at hk
    rw [Tail2.rename_labels]
    cases htv : t.tailVar with
    | none => simp [htv] at hk
    | some k₀ =>
        simp [htv] at hk
        subst hk
        exact ⟨(htl k₀ htv).1.rename h, (htl k₀ htv).2.rename h⟩

theorem Tail2.var_fits {Γ : Ctx2} {j : Nat} {L : RowK} (hj : Γ[j]? = some (.row L)) :
    (Tail2.var j).Fits Γ L.lacks := by
  refine ⟨by simp [Tail2.labels, Tail2.fields], by simp [Tail2.labels, Tail2.fields],
    by simp [Tail2.labels, Tail2.fields], ?_⟩
  intro k hk
  simp only [Tail2.tailVar, Option.some.injEq] at hk
  subst hk
  exact ⟨⟨L, hj, fun _ h => h⟩, ⟨L, hj, by simp [Tail2.labels, Tail2.fields]⟩⟩

theorem Tail2.var_fitsK {Γ : Ctx2} {j : Nat} {K : RowK} (hj : Γ[j]? = some (.row K)) :
    (Tail2.var j).FitsK Γ K := ⟨Tail2.var_fits hj, K, hj, Nat.le_refl _⟩

theorem Tail2.FitsK_rename {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) {t : Tail2}
    {K : RowK} (ht : t.FitsK Δ K) : (t.rename f).FitsK Γ K :=
  ⟨Tail2.Fits_rename h ht.1, Tail2.LvLe_rename h t ht.2⟩

theorem Subst2.Ok.lift {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) (ks : List Kind2) :
    (σ.lift ks.length).Ok (ks ++ Δ) (ks ++ Γ) := by
  have hr := Ctx2.RenOk.shift Γ ks
  constructor
  · intro i hi
    simp only [Subst2.lift, Subst.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true, Ty.WK]
      rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
    · simp only [hlt, ite_false]
      rw [List.getElem?_append_right (by omega)] at hi
      exact Ty.WK_rename hr _ (h.1 _ hi)
  · intro i L hi
    simp only [Subst2.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      have hi' : (ks ++ Γ)[i]? = some (.row L) := by
        rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
      exact ⟨⟨L, hi'⟩, trivial, Tail2.var_fits hi'⟩
    · simp only [hlt, ite_false]
      rw [List.getElem?_append_right (by omega)] at hi
      obtain ⟨hk, hw, hf⟩ := h.2 _ _ hi
      exact ⟨Tail2.WK_rename hr _ hk, Tail2.WF_rename hr _ hw, Tail2.Fits_rename hr hf⟩

/-! ## Substitution preserves kinding -/

theorem Ty.WK_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
    ∀ t : Ty, t.WK Δ → (t.subst σ.ty).WK Γ
  | .var i, ht => h.1 i ht
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, ht => ⟨Ty.WK_subst h a ht.1, Ty.WK_subst h b ht.2⟩

mutual
  theorem Sig2.WK_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ s : Sig2, s.WK Δ → (s.subst σ).WK Γ
    | .val t, hs => Ty.WK_subst h t hs
    | .typ t, hs => Ty.WK_subst h t hs
    | .sig x, hs => ASig2.WK_subst h x hs
    | .str r, hs => Row2.WK_subst h r hs
    | .rcomp r, hs => Row2.WK_subst h r hs
    | .fct ks s x, hs => ⟨Sig2.WK_subst (h.lift ks) s hs.1, ASig2.WK_subst (h.lift ks) x hs.2⟩
  theorem ASig2.WK_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ x : ASig2, x.WK Δ → (x.subst σ).WK Γ
    | .ex ks s, hs => Sig2.WK_subst (h.lift ks) s hs
  theorem Row2.WK_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ r : Row2, r.WK Δ → (r.subst σ).WK Γ
    | .nil, _ => trivial
    | .cons _ s r, hs => ⟨Sig2.WK_subst h s hs.1, Row2.WK_subst h r hs.2⟩
    | .tail t, hs => Tail2.WK_subst h t hs
  theorem Tail2.WK_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ t : Tail2, t.WK Δ → (t.subst σ).WK Γ
    | .var j, ⟨L, hL⟩ => (h.2 j L hL).1
    | .nest r, hs => Row2.WK_subst h r hs
end

/-! ## Roots survive substitution when the root variable maps to itself -/

mutual
  theorem Sig2.Rooted_subst (τ : Subst2) (i : Nat) (hτ : (τ.row i).tailVar = some i) :
      ∀ s : Sig2, s.Rooted i → (s.subst τ).Rooted i
    | .str r, hs => by
        simp only [Sig2.Rooted, Sig2.subst] at hs ⊢
        rcases hs with hs | hs
        · left; simp [Row2.subst_tailVar, hs, hτ]
        · right; exact Row2.RootedIn_subst τ i hτ r hs
    | .rcomp r, hs => by
        simp only [Sig2.Rooted, Sig2.subst] at hs ⊢
        simp [Row2.subst_tailVar, hs, hτ]
    | .val _, hs | .typ _, hs | .sig _, hs | .fct _ _ _, hs => by simp [Sig2.Rooted] at hs
  theorem Row2.RootedIn_subst (τ : Subst2) (i : Nat) (hτ : (τ.row i).tailVar = some i) :
      ∀ r : Row2, r.RootedIn i → (r.subst τ).RootedIn i
    | .nil, hs => hs.elim
    | .cons _ s r, hs => by
        rcases hs with hs | hs
        · exact Or.inl (Sig2.Rooted_subst τ i hτ s hs)
        · exact Or.inr (Row2.RootedIn_subst τ i hτ r hs)
    | .tail t, hs => Tail2.RootedIn_subst τ i hτ t hs
  theorem Tail2.RootedIn_subst (τ : Subst2) (i : Nat) (hτ : (τ.row i).tailVar = some i) :
      ∀ t : Tail2, t.RootedIn i → (t.subst τ).RootedIn i
    | .var _, hs => hs.elim
    | .nest r, hs => Row2.RootedIn_subst τ i hτ r hs
end

theorem Sig2.RootsAll_subst (σ : Subst2) {ks : List Kind2} {s : Sig2} (h : s.RootsAll ks) :
    (s.subst (σ.lift ks.length)).RootsAll ks := by
  intro i hi hrow
  refine Sig2.Rooted_subst _ i ?_ s (h i hi hrow)
  simp [Subst2.lift, hi, Tail2.tailVar]

/-! ## W4 -/

/-- The record-level conditions of WF under substitution: the fields next to `..ρ` are in `L`,
and the fields substituted for `ρ` avoid `L`, so the flat view stays distinct; the new tail lacks
both. -/
theorem Row2.top_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) (r : Row2)
    (hlab : r.LabelsOk) (hlk : ∀ j, r.tailVar = some j → Δ.Lacks j r.labels) :
    (r.subst σ).LabelsOk ∧ ∀ j, (r.subst σ).tailVar = some j → Γ.Lacks j (r.subst σ).labels := by
  have hl := Row2.subst_labels σ r
  have ht := Row2.subst_tailVar σ r
  cases htv : r.tailVar with
  | none =>
      simp only [htv, List.map_nil, List.append_nil] at hl
      simp only [htv, Option.bind_none] at ht
      refine ⟨?_, fun j hj => by simp [ht] at hj⟩
      rw [Row2.LabelsOk, hl]; exact hlab
  | some j =>
      simp only [htv] at hl
      simp only [htv, Option.bind_some] at ht
      obtain ⟨L', hj, hsub⟩ := hlk j htv
      obtain ⟨-, -, hnd, hb, hdis, htl⟩ := h.2 j L' hj
      have hl' : (r.subst σ).labels = r.labels ++ (σ.row j).labels := hl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hl', List.nodup_append]
        refine ⟨hlab.1, hnd, ?_⟩
        intro a ha b hb' hab
        subst hab
        exact hdis a hb' (hsub a ha)
      · rw [hl', List.mem_append]
        rintro (h' | h')
        · exact hlab.2 h'
        · exact hb h'
      · intro k hk
        rw [ht] at hk
        rw [hl']
        exact ((htl k hk).1.mono hsub).append (htl k hk).2

mutual
  theorem Sig2.WF_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ s : Sig2, s.WK Δ → s.WF Δ → (s.subst σ).WF Γ
    | .val _, _, _ => trivial
    | .typ _, _, _ => trivial
    | .sig x, hk, hs => ASig2.WF_subst h x hk hs
    | .str r, hk, ⟨hlab, hlk, hw⟩ =>
        let ⟨h₁, h₂⟩ := Row2.top_subst h r hlab hlk
        ⟨h₁, h₂, Row2.WF_subst h r hk hw⟩
    | .rcomp r, hk, ⟨hlab, hlk, hw⟩ =>
        let ⟨h₁, h₂⟩ := Row2.top_subst h r hlab hlk
        ⟨h₁, h₂, Row2.WF_subst h r hk hw⟩
    | .fct ks s x, hk, ⟨hr, hs, hx⟩ =>
        ⟨Sig2.RootsAll_subst σ hr, Sig2.WF_subst (h.lift ks) s hk.1 hs,
          ASig2.WF_subst (h.lift ks) x hk.2 hx⟩
  theorem ASig2.WF_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ x : ASig2, x.WK Δ → x.WF Δ → (x.subst σ).WF Γ
    | .ex ks s, hk, ⟨hr, hs⟩ => ⟨Sig2.RootsAll_subst σ hr, Sig2.WF_subst (h.lift ks) s hk hs⟩
  theorem Row2.WF_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ r : Row2, r.WK Δ → r.WF Δ → (r.subst σ).WF Γ
    | .nil, _, _ => trivial
    | .cons _ s r, hk, hs => ⟨Sig2.WF_subst h s hk.1 hs.1, Row2.WF_subst h r hk.2 hs.2⟩
    | .tail t, hk, hs => Tail2.WF_subst h t hk hs
  theorem Tail2.WF_subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) :
      ∀ t : Tail2, t.WK Δ → t.WF Δ → (t.subst σ).WF Γ
    | .var j, ⟨L, hL⟩, _ => (h.2 j L hL).2.1
    | .nest r, hk, hs => Row2.WF_subst h r hk hs
end

/-! ## W4 for instantiation, as stated in the spec -/

/-- The witnesses fit the binders `ks` under Γ: types are well-kinded, and each row witness
`rs i = ..(r)` for `ρ_i # L` is well-kinded, well-formed, and fits `L` (`Γ ⊢ r wf`,
`Γ ⊢ r # L`). -/
def Subst2.WitOk (Γ : Ctx2) (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length), match ks[i] with
    | .ty => (ts i).WK Γ
    | .row L => (rs i).WK Γ ∧ (rs i).WF Γ ∧ (rs i).Fits Γ L.lacks

theorem Subst2.inst_ok {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hw : Subst2.WitOk Γ ks ts rs) : (Subst2.inst ks.length 0 ts rs).Ok (ks ++ Γ) Γ := by
  constructor
  · intro i hi
    simp only [Subst2.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hi
      have := hw i hlt
      simp only [Option.some.injEq] at hi
      rw [hi] at this; exact this
    · simp only [hlt, ite_false, Ty.WK]
      rw [List.getElem?_append_right (by omega)] at hi; exact hi
  · intro i L hi
    simp only [Subst2.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hi
      have := hw i hlt
      simp only [Option.some.injEq] at hi
      rw [hi] at this; exact this
    · simp only [hlt, ite_false]
      rw [List.getElem?_append_right (by omega)] at hi
      exact ⟨⟨L, hi⟩, trivial, Tail2.var_fits hi⟩

/-- **W4.** Instantiating the binders `ks` with fitting witnesses keeps a signature well-formed
and well-kinded. -/
theorem Sig2.WF_inst {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} {s : Sig2}
    (hw : Subst2.WitOk Γ ks ts rs) (hk : s.WK (ks ++ Γ)) (hs : s.WF (ks ++ Γ)) :
    (s.subst (Subst2.inst ks.length 0 ts rs)).WF Γ ∧
      (s.subst (Subst2.inst ks.length 0 ts rs)).WK Γ :=
  ⟨Sig2.WF_subst (Subst2.inst_ok hw) s hk hs, Sig2.WK_subst (Subst2.inst_ok hw) s hk⟩

theorem ASig2.WF_inst {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} {x : ASig2}
    (hw : Subst2.WitOk Γ ks ts rs) (hk : x.WK (ks ++ Γ)) (hs : x.WF (ks ++ Γ)) :
    (x.subst (Subst2.inst ks.length 0 ts rs)).WF Γ ∧
      (x.subst (Subst2.inst ks.length 0 ts rs)).WK Γ :=
  ⟨ASig2.WF_subst (Subst2.inst_ok hw) x hk hs, ASig2.WK_subst (Subst2.inst_ok hw) x hk⟩

end RowModules
