import RowModules.ElabSound2
import RowModules.ElabCore
import RowModules.TargetSafety

/-!
# Representation with tails, I2

Generalizes Layer 1's I1. Record types in the target are exact, so a value's type determines
its fields. `Shape2 σ Γ Σ v` says that `v` has exactly the fields of `Σ`'s representation,
recursively through substructures and nested tails, with a `•` field exactly where Σ has a tail;
at a tail `..ρ_j`, the `•` field holds a value of the witness type `σ j`.

* `shape2_of_typed`: every value of type `⟦Σ⟧[σ]` has shape `Σ` under σ (canonical forms).
* `representation2` (**I2**): a value of type `⟦∃ks.Σ⟧` is a package `pack ⟨T̄, w⟩` whose record
  `w` has exactly the fields of Σ, each tail holding a value of its witness type.
* `tail_row_witness`: when a tail's witness type is a row translation `⟦r⟧` (as elaboration
  produces), the value there has exactly the fields of `r`. So no field is hidden in a tail that
  the static type does not account for.
* `elab_representation2`: with E2, for elaborated modules.
* `eval_representation2`, `elab_safe`: with type safety of the target (`TargetSafety.lean`), for
  the value an elaborated module evaluates to; evaluation never gets stuck.
-/

namespace RowModules

mutual
  def Shape2 (σ : FSubst) (Γ : List FTy) : Sig2 → Tm → Prop
    | .str r, v => RShape2 σ Γ r v
    | _, _ => True
  def RShape2 (σ : FSubst) (Γ : List FTy) : Row2 → Tm → Prop
    | .nil, v => v = .rnil
    | .cons l s r, v => ∃ v₁ v₂, v = .rcons l v₁ v₂ ∧ Shape2 σ Γ s v₁ ∧ RShape2 σ Γ r v₂
    | .tail t, v => ∃ w, v = .rcons tailLabel w .rnil ∧ TShape2 σ Γ t w
  /-- At `..ρ_j`: a value of the witness type. At `..(r)`: the fields of `r`. -/
  def TShape2 (σ : FSubst) (Γ : List FTy) : Tail2 → Tm → Prop
    | .var j, w => Value w ∧ Tm.infer Γ w = some (σ j)
    | .nest r, w => RShape2 σ Γ r w
end

mutual
  theorem shape2_of_typed : ∀ (s : Sig2) (σ : FSubst) (Γ : List FTy) (v : Tm), Value v →
      Tm.infer Γ v = some (s.tr.fsubst σ) → Shape2 σ Γ s v
    | .str r, σ, Γ, v, hv, h => rshape2_of_typed r σ Γ v hv h
    | .val _, _, _, _, _, _ => trivial
    | .typ _, _, _, _, _, _ => trivial
    | .sig _, _, _, _, _, _ => trivial
    | .rcomp _, _, _, _, _, _ => trivial
    | .fct _ _ _, _, _, _, _, _ => trivial
  theorem rshape2_of_typed : ∀ (r : Row2) (σ : FSubst) (Γ : List FTy) (v : Tm), Value v →
      Tm.infer Γ v = some (r.tr.fsubst σ) → RShape2 σ Γ r v
    | .nil, _, Γ, v, hv, h => Value.rnil_of_typed hv h
    | .cons l s r, σ, Γ, v, hv, h => by
        obtain ⟨v₁, v₂, rfl, h₁, h₂, t₁, t₂⟩ := Value.rcons_of_typed hv h
        exact ⟨v₁, v₂, rfl, shape2_of_typed s σ Γ v₁ h₁ t₁, rshape2_of_typed r σ Γ v₂ h₂ t₂⟩
    | .tail t, σ, Γ, v, hv, h => by
        simp only [Row2.tr, FTy.fsubst] at h
        obtain ⟨v₁, v₂, rfl, h₁, h₂, t₁, t₂⟩ := Value.rcons_of_typed hv h
        refine ⟨v₁, by rw [Value.rnil_of_typed h₂ t₂], tshape2_of_typed t σ Γ v₁ h₁ t₁⟩
  theorem tshape2_of_typed : ∀ (t : Tail2) (σ : FSubst) (Γ : List FTy) (w : Tm), Value w →
      Tm.infer Γ w = some (t.tr.fsubst σ) → TShape2 σ Γ t w
    | .var j, σ, Γ, w, hw, h => ⟨hw, by simpa [Tail2.tr, FTy.fsubst] using h⟩
    | .nest r, σ, Γ, w, hw, h => rshape2_of_typed r σ Γ w hw h
end

/-- **I2.** A value of type `⟦∃ks.Σ⟧` is a package whose record has exactly the fields of Σ's
representation, recursively, with each tail holding a value of its witness type. -/
theorem representation2 {Γ : List FTy} {ks : List Kind2} {s : Sig2} {v : Tm} (hv : Value v)
    (h : Tm.infer Γ v = some (ASig2.ex ks s).tr) :
    ∃ ts w, v = .pack ts w s.tr ∧ ts.length = ks.length ∧ Value w ∧
      Shape2 (FSubst.inst ks.length (FSubst.ofList ts)) Γ s w := by
  obtain ⟨ts, w, rfl, hl, hw, ht⟩ := Value.pack_of_typed hv h
  exact ⟨ts, w, rfl, hl, hw, shape2_of_typed s _ Γ w hw ht⟩

/-- When a tail's witness type is a row translation `⟦r⟧`, the value at that tail has exactly
the fields of `r`'s representation (its own tails then hold values of their variables' types in
the context). -/
theorem tail_row_witness {σ : FSubst} {Γ : List FTy} {j : Nat} {w : Tm} {r : Row2}
    (h : TShape2 σ Γ (.var j) w) (hj : σ j = r.tr) : RShape2 FTy.var Γ r w := by
  obtain ⟨hw, ht⟩ := h
  exact rshape2_of_typed r FTy.var Γ w hw (by rw [FTy.fsubst_var, ← hj]; exact ht)

/-- **E2 + I2.** Every value of the type of an elaborated module has exactly the fields of the
module's semantic signature. -/
theorem elab_representation2 {f : Nat} {M : ModE2} {ks : List Kind2} {s : Sig2} {e v : Tm}
    (h : elabM2 ⟨[], [], [], f⟩ M = some (.ex ks s, e)) (hv : Value v)
    (ht : Tm.infer [] v = Tm.infer [] e) :
    ∃ ts w, v = .pack ts w s.tr ∧ ts.length = ks.length ∧ Value w ∧
      Shape2 (FSubst.inst ks.length (FSubst.ofList ts)) [] s w := by
  have he : Tm.infer [] e = some (ASig2.ex ks s).tr := elabM2_sound _ M _ e h
  rw [he] at ht
  exact representation2 hv ht

/-- **I2 for evaluation** (the caveat removed by type safety, M1.1): a value that an elaborated
module evaluates to has exactly the fields of its signature's representation. -/
theorem eval_representation2 {f : Nat} {M : ModE2} {ks : List Kind2} {s : Sig2} {e v : Tm}
    (h : elabM2 ⟨[], [], [], f⟩ M = some (.ex ks s, e)) (hs : Steps e v) (hv : Value v) :
    ∃ ts w, v = .pack ts w s.tr ∧ ts.length = ks.length ∧ Value w ∧
      Shape2 (FSubst.inst ks.length (FSubst.ofList ts)) [] s w := by
  have he : Tm.infer [] e = some (ASig2.ex ks s).tr := elabM2_sound _ M _ e h
  exact elab_representation2 h hv ((hs.preserve he).trans he.symm)

/-- Evaluation of an elaborated module never gets stuck. -/
theorem elab_safe {f : Nat} {M : ModE2} {ks : List Kind2} {s : Sig2} {e e' : Tm}
    (h : elabM2 ⟨[], [], [], f⟩ M = some (.ex ks s, e)) (hs : Steps e e') :
    Value e' ∨ ∃ e'', Step e' e'' :=
  (type_safety (elabM2_sound _ M _ e h) hs).2

end RowModules
