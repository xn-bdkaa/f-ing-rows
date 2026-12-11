import RowModules.ElabSound

/-!
# Representation, I1 (step 6f)

Record types in the target are exact: there is no record subtyping and no permutation rule.
So a value's type determines its fields. `Shape Σ v` says that `v` has exactly the fields of
`Σ`, recursively through substructures, in the same order.

* `shape_of_typed`: every value of type `⟦Σ⟧` has shape `Σ` (canonical forms).
* `representation` (**I1**): a value of type `⟦∃n.Σ⟧` is a package `pack ⟨τ̄, w⟩` whose record
  `w` has exactly the fields of `Σ`. The witnesses τ̄ are arbitrary types (System F is
  impredicative); they never change the record structure, because `⟦Σ⟧` has no type variable in
  record position at Layer 1 (`shape_of_typed_fsubst`).
* `elab_representation`: combined with E1, every value of the type of an elaborated module has
  exactly the fields of the module's semantic signature.

This is stated for values *of the elaborated type*. That such values are what evaluation
produces is subject reduction of the target, which is standard for System F and is not
formalized here.
-/

namespace RowModules

inductive Value : Tm → Prop
  | lit (k : Int) : Value (.lit k)
  | lam (A : FTy) (e : Tm) : Value (.lam A e)
  | tlam (n : Nat) (e : Tm) : Value (.tlam n e)
  | pack (ts : List FTy) {v : Tm} (B : FTy) : Value v → Value (.pack ts v B)
  | rnil : Value .rnil
  | rcons (l : Label) {v r : Tm} : Value v → Value r → Value (.rcons l v r)

mutual
  /-- `v` has exactly the fields of `Σ`, recursively. Non-structure components are not
  constrained. -/
  def Shape : Sig → Tm → Prop
    | .str r, v => FShape r v
    | _, _ => True
  def FShape : Fields → Tm → Prop
    | .nil, v => v = .rnil
    | .cons l s r, v => ∃ v₁ v₂, v = .rcons l v₁ v₂ ∧ Shape s v₁ ∧ FShape r v₂
end

/-- The labels of a record value. -/
def Tm.recLabels : Tm → List Label
  | .rcons l _ r => l :: r.recLabels
  | _ => []

theorem FShape.labels : ∀ {r : Fields} {v : Tm}, FShape r v → v.recLabels = r.labels
  | .nil, v, h => by simp only [FShape] at h; subst h; rfl
  | .cons l s r, v, h => by
      simp only [FShape] at h
      obtain ⟨v₁, v₂, rfl, _, h₂⟩ := h
      simp [Tm.recLabels, Fields.labels, FShape.labels h₂]

theorem Shape.subst_labels {σ : Subst} {r : Fields} {v : Tm} (h : FShape (r.subst σ) v) :
    v.recLabels = r.labels := by
  rw [FShape.labels h, Fields.labels_subst]

/-! ## Canonical forms -/

theorem Value.rnil_of_typed {Γ : List FTy} {v : Tm} (hv : Value v)
    (h : Tm.infer Γ v = some .rnil) : v = .rnil := by
  cases hv with
  | lit => simp [Tm.infer] at h
  | lam => simp [Tm.infer] at h
  | tlam => simp [Tm.infer] at h
  | pack ts B _ =>
      simp only [Tm.infer] at h
      split at h
      · split at h <;> cases h
      · cases h
  | rnil => rfl
  | rcons => simp only [Tm.infer] at h; split at h <;> cases h

theorem Value.rcons_of_typed {Γ : List FTy} {v : Tm} {l : Label} {A R : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.rcons l A R)) :
    ∃ v₁ v₂, v = .rcons l v₁ v₂ ∧ Value v₁ ∧ Value v₂ ∧
      Tm.infer Γ v₁ = some A ∧ Tm.infer Γ v₂ = some R := by
  cases hv with
  | lit => simp [Tm.infer] at h
  | lam => simp [Tm.infer] at h
  | tlam => simp [Tm.infer] at h
  | pack ts B _ =>
      simp only [Tm.infer] at h
      split at h
      · split at h <;> cases h
      · cases h
  | rnil => simp [Tm.infer] at h
  | rcons l' h₁ h₂ =>
      simp only [Tm.infer] at h
      split at h
      · rename_i a ar ha har
        cases h
        exact ⟨_, _, rfl, h₁, h₂, ha, har⟩
      · cases h

theorem Value.pack_of_typed {Γ : List FTy} {v : Tm} {n : Nat} {B : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.ex n B)) :
    ∃ ts w, v = .pack ts w B ∧ ts.length = n ∧ Value w ∧
      Tm.infer Γ w = some (B.fsubst (FSubst.inst n (FSubst.ofList ts))) := by
  cases hv with
  | lit => simp [Tm.infer] at h
  | lam => simp [Tm.infer] at h
  | tlam => simp [Tm.infer] at h
  | pack ts B' hw =>
      simp only [Tm.infer] at h
      split at h
      · rename_i a ha
        split at h
        · rename_i hA; cases h; exact ⟨ts, _, rfl, rfl, hw, by rw [ha, hA]⟩
        · cases h
      · cases h
  | rnil => simp [Tm.infer] at h
  | rcons => simp only [Tm.infer] at h; split at h <;> cases h

mutual
  /-- Canonical forms under any type substitution: substituting types never changes the record
  structure of `⟦Σ⟧`. -/
  theorem shape_of_typed_fsubst : ∀ (s : Sig) (σ : FSubst) (Γ : List FTy) (v : Tm), Value v →
      Tm.infer Γ v = some (s.tr.fsubst σ) → Shape s v
    | .str r, σ, Γ, v, hv, h => fshape_of_typed_fsubst r σ Γ v hv h
    | .val _, _, _, _, _, _ => trivial
    | .typ _, _, _, _, _, _ => trivial
    | .sig _, _, _, _, _, _ => trivial
    | .fct _ _ _, _, _, _, _, _ => trivial
  theorem fshape_of_typed_fsubst : ∀ (r : Fields) (σ : FSubst) (Γ : List FTy) (v : Tm), Value v →
      Tm.infer Γ v = some (r.tr.fsubst σ) → FShape r v
    | .nil, _, Γ, v, hv, h => Value.rnil_of_typed hv h
    | .cons l s r, σ, Γ, v, hv, h => by
        obtain ⟨v₁, v₂, rfl, h₁, h₂, t₁, t₂⟩ := Value.rcons_of_typed hv h
        exact ⟨v₁, v₂, rfl, shape_of_typed_fsubst s σ Γ v₁ h₁ t₁,
          fshape_of_typed_fsubst r σ Γ v₂ h₂ t₂⟩
end

theorem shape_of_typed (s : Sig) (Γ : List FTy) (v : Tm) (hv : Value v)
    (h : Tm.infer Γ v = some s.tr) : Shape s v :=
  shape_of_typed_fsubst s FTy.var Γ v hv (by rw [FTy.fsubst_var]; exact h)

/-- **I1.** A value of type `⟦∃n.Σ⟧` is a package whose record has exactly the fields of `Σ`,
recursively, whatever the witnesses. -/
theorem representation {Γ : List FTy} {n : Nat} {s : Sig} {v : Tm} (hv : Value v)
    (h : Tm.infer Γ v = some (ASig.ex n s).tr) :
    ∃ ts w, v = .pack ts w s.tr ∧ ts.length = n ∧ Value w ∧ Shape s w := by
  obtain ⟨ts, w, rfl, hl, hw, ht⟩ := Value.pack_of_typed hv h
  exact ⟨ts, w, rfl, hl, hw, shape_of_typed_fsubst s _ Γ w hw ht⟩

/-- I1 for structures: the record's labels are exactly the signature's labels, in order. -/
theorem representation_labels {Γ : List FTy} {n : Nat} {r : Fields} {v : Tm} (hv : Value v)
    (h : Tm.infer Γ v = some (ASig.ex n (.str r)).tr) :
    ∃ ts w, v = .pack ts w (Sig.str r).tr ∧ w.recLabels = r.labels := by
  obtain ⟨ts, w, hv', _, _, hs⟩ := representation hv h
  exact ⟨ts, w, hv', FShape.labels hs⟩

/-- **E1 + I1.** Every value of the type of an elaborated module has exactly the fields of the
module's semantic signature. -/
theorem elab_representation {M : ModE} {n : Nat} {r : Fields} {e v : Tm}
    (h : elabM [] M = some (.ex n (.str r), e)) (hv : Value v)
    (ht : Tm.infer [] v = Tm.infer [] e) :
    ∃ ts w, v = .pack ts w (Sig.str r).tr ∧ w.recLabels = r.labels := by
  rw [elab_sound h] at ht
  exact representation_labels hv ht

end RowModules
