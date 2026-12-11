import RowModules.Subst2
import RowModules.UnifyFacts

/-!
# Composing Layer 2 substitutions

The de Bruijn algebra needed by the subtyping metatheory (S1), as for Layer 1 in `UnifyFacts`
and `Metatheory`:
* renaming before and after substitution (`Sig2.subst_rename`, `Sig2.rename_subst`);
* composition (`Sig2.subst_comp`);
* instantiation commutes with substitution under binders (`Subst2.lift_inst`) and composes
  (`Subst2.inst_comp`).

The core-type lemmas come from Layer 1 (`Ty.subst_comp`, `Subst.lift_comp`); they move to a
core file when Layer 1's Lean is retired.
-/

namespace RowModules

namespace Subst2

/-- Rename, then substitute: `(τ ∘ f)`. -/
def precomp (τ : Subst2) (f : Nat → Nat) : Subst2 := ⟨fun i => τ.ty (f i), fun i => τ.row (f i)⟩

/-- Substitute, then rename. -/
def postRen (σ : Subst2) (f : Nat → Nat) : Subst2 :=
  ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩

/-- `σ ; τ`: first σ, then τ. -/
def comp (σ τ : Subst2) : Subst2 := ⟨fun i => (σ.ty i).subst τ.ty, fun i => (σ.row i).subst τ⟩

theorem lift_precomp (τ : Subst2) (f : Nat → Nat) (n : Nat) :
    ((τ.lift n).precomp (Ren.lift f n)).Eqv ((τ.precomp f).lift n) := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;>
  · simp only [precomp, lift, Subst.lift, Ren.lift]
    by_cases h : i < n
    · simp [h]
    · simp [h, show ¬ (f (i - n) + n < n) by omega]

end Subst2

mutual
  theorem Sig2.subst_rename (f : Nat → Nat) (τ : Subst2) :
      ∀ s : Sig2, (s.rename f).subst τ = s.subst (τ.precomp f)
    | .val t => by simp [Sig2.rename, Sig2.subst, Ty.rename_eq_subst, Ty.subst_comp]; rfl
    | .typ t => by simp [Sig2.rename, Sig2.subst, Ty.rename_eq_subst, Ty.subst_comp]; rfl
    | .sig x => by simp [Sig2.rename, Sig2.subst, ASig2.subst_rename f τ x]
    | .str r => by simp [Sig2.rename, Sig2.subst, Row2.subst_rename f τ r]
    | .rcomp r => by simp [Sig2.rename, Sig2.subst, Row2.subst_rename f τ r]
    | .fct ks s x => by
        simp only [Sig2.rename, Sig2.subst]
        rw [Sig2.subst_rename _ _ s, ASig2.subst_rename _ _ x,
          Sig2.subst_ext (Subst2.lift_precomp τ f _) s,
          ASig2.subst_ext (Subst2.lift_precomp τ f _) x]
  theorem ASig2.subst_rename (f : Nat → Nat) (τ : Subst2) :
      ∀ x : ASig2, (x.rename f).subst τ = x.subst (τ.precomp f)
    | .ex ks s => by
        simp only [ASig2.rename, ASig2.subst]
        rw [Sig2.subst_rename _ _ s, Sig2.subst_ext (Subst2.lift_precomp τ f _) s]
  theorem Row2.subst_rename (f : Nat → Nat) (τ : Subst2) :
      ∀ r : Row2, (r.rename f).subst τ = r.subst (τ.precomp f)
    | .nil => rfl
    | .cons l s r => by
        simp [Row2.rename, Row2.subst, Sig2.subst_rename f τ s, Row2.subst_rename f τ r]
    | .tail t => by simp [Row2.rename, Row2.subst, Tail2.subst_rename f τ t]
  theorem Tail2.subst_rename (f : Nat → Nat) (τ : Subst2) :
      ∀ t : Tail2, (t.rename f).subst τ = t.subst (τ.precomp f)
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.subst, Row2.subst_rename f τ r]
end

theorem Tail2.rename_rename (f g : Nat → Nat) (t : Tail2) :
    (t.rename f).rename g = t.rename (fun i => g (f i)) := by
  rw [Tail2.rename_eq_subst g, Tail2.subst_rename, Tail2.rename_eq_subst]; rfl

theorem Ty.rename_rename (f g : Nat → Nat) (t : Ty) :
    (t.rename f).rename g = t.rename (fun i => g (f i)) := by
  rw [Ty.rename_eq_subst g, Ty.rename_eq_subst f, Ty.subst_comp, Ty.rename_eq_subst]; rfl

theorem Tail2.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (t : Tail2) :
    t.rename f = t.rename g := by
  rw [Tail2.rename_eq_subst, Tail2.rename_eq_subst]
  exact Tail2.subst_ext ⟨fun i => by simp [Subst2.ofRen, h], fun i => by simp [Subst2.ofRen, h]⟩ t

theorem Ty.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (t : Ty) :
    t.rename f = t.rename g := by
  rw [Ty.rename_eq_subst, Ty.rename_eq_subst]; exact Ty.subst_ext (fun i => by simp [h]) t

theorem Subst2.lift_postRen (σ : Subst2) (f : Nat → Nat) (n : Nat) :
    ((σ.postRen f).lift n).Eqv ((σ.lift n).postRen (Ren.lift f n)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [postRen, lift, Subst.lift]
    by_cases h : i < n
    · simp [h, Ty.rename, Ren.lift]
    · simp only [h, ite_false, Ty.shift]
      rw [Ty.rename_rename, Ty.rename_rename]
      exact Ty.rename_ext (fun j => by
        simp only [Ren.lift, show ¬ (j + n < n) by omega, ite_false, Nat.add_sub_cancel]) _
  · simp only [postRen, lift]
    by_cases h : i < n
    · simp [h, Tail2.rename, Ren.lift]
    · simp only [h, ite_false, Tail2.shift]
      rw [Tail2.rename_rename, Tail2.rename_rename]
      exact Tail2.rename_ext (fun j => by
        simp only [Ren.lift, show ¬ (j + n < n) by omega, ite_false, Nat.add_sub_cancel]) _

mutual
  theorem Sig2.rename_subst (σ : Subst2) (f : Nat → Nat) :
      ∀ s : Sig2, (s.subst σ).rename f = s.subst (σ.postRen f)
    | .val t => by
        simp only [Sig2.rename, Sig2.subst, Subst2.postRen, Ty.rename_eq_subst, Ty.subst_comp]; rfl
    | .typ t => by
        simp only [Sig2.rename, Sig2.subst, Subst2.postRen, Ty.rename_eq_subst, Ty.subst_comp]; rfl
    | .sig x => by simp [Sig2.rename, Sig2.subst, ASig2.rename_subst σ f x]
    | .str r => by simp [Sig2.rename, Sig2.subst, Row2.rename_subst σ f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.subst, Row2.rename_subst σ f r]
    | .fct ks s x => by
        simp only [Sig2.rename, Sig2.subst]
        rw [Sig2.rename_subst _ _ s, ASig2.rename_subst _ _ x,
          Sig2.subst_ext (Subst2.lift_postRen σ f _) s,
          ASig2.subst_ext (Subst2.lift_postRen σ f _) x]
  theorem ASig2.rename_subst (σ : Subst2) (f : Nat → Nat) :
      ∀ x : ASig2, (x.subst σ).rename f = x.subst (σ.postRen f)
    | .ex ks s => by
        simp only [ASig2.rename, ASig2.subst]
        rw [Sig2.rename_subst _ _ s, Sig2.subst_ext (Subst2.lift_postRen σ f _) s]
  theorem Row2.rename_subst (σ : Subst2) (f : Nat → Nat) :
      ∀ r : Row2, (r.subst σ).rename f = r.subst (σ.postRen f)
    | .nil => rfl
    | .cons l s r => by
        simp [Row2.rename, Row2.subst, Sig2.rename_subst σ f s, Row2.rename_subst σ f r]
    | .tail t => by simp [Row2.rename, Row2.subst, Tail2.rename_subst σ f t]
  theorem Tail2.rename_subst (σ : Subst2) (f : Nat → Nat) :
      ∀ t : Tail2, (t.subst σ).rename f = t.subst (σ.postRen f)
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.subst, Row2.rename_subst σ f r]
end

/-- Shifting past a lifted substitution. -/
theorem Tail2.shift_subst_lift (τ : Subst2) (n : Nat) (t : Tail2) :
    (t.shift n).subst (τ.lift n) = (t.subst τ).shift n := by
  rw [Tail2.shift, Tail2.shift, Tail2.subst_rename, Tail2.rename_subst]
  have hn : ∀ i, ¬ (i + n < n) := fun i => by omega
  refine Tail2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ t
  · simp [Subst2.precomp, Subst2.postRen, Subst2.lift, Subst.lift, Ty.shift, hn]
  · simp [Subst2.precomp, Subst2.postRen, Subst2.lift, Tail2.shift, hn]

theorem Subst2.lift_comp (σ τ : Subst2) (n : Nat) :
    ((σ.lift n).comp (τ.lift n)).Eqv ((σ.comp τ).lift n) := by
  refine ⟨Subst.lift_comp σ.ty τ.ty n, fun i => ?_⟩
  simp only [comp, lift]
  by_cases h : i < n
  · simp [h, Tail2.subst]
  · simp only [h, ite_false]
    exact Tail2.shift_subst_lift τ n _

mutual
  theorem Sig2.subst_comp (σ τ : Subst2) : ∀ s : Sig2, (s.subst σ).subst τ = s.subst (σ.comp τ)
    | .val t => by simp [Sig2.subst, Ty.subst_comp]; rfl
    | .typ t => by simp [Sig2.subst, Ty.subst_comp]; rfl
    | .sig x => by simp [Sig2.subst, ASig2.subst_comp σ τ x]
    | .str r => by simp [Sig2.subst, Row2.subst_comp σ τ r]
    | .rcomp r => by simp [Sig2.subst, Row2.subst_comp σ τ r]
    | .fct ks s x => by
        simp only [Sig2.subst]
        rw [Sig2.subst_comp _ _ s, ASig2.subst_comp _ _ x,
          Sig2.subst_ext (Subst2.lift_comp σ τ _) s, ASig2.subst_ext (Subst2.lift_comp σ τ _) x]
  theorem ASig2.subst_comp (σ τ : Subst2) : ∀ x : ASig2, (x.subst σ).subst τ = x.subst (σ.comp τ)
    | .ex ks s => by
        simp only [ASig2.subst]
        rw [Sig2.subst_comp _ _ s, Sig2.subst_ext (Subst2.lift_comp σ τ _) s]
  theorem Row2.subst_comp (σ τ : Subst2) : ∀ r : Row2, (r.subst σ).subst τ = r.subst (σ.comp τ)
    | .nil => rfl
    | .cons l s r => by simp [Row2.subst, Sig2.subst_comp σ τ s, Row2.subst_comp σ τ r]
    | .tail t => by simp [Row2.subst, Tail2.subst_comp σ τ t]
  theorem Tail2.subst_comp (σ τ : Subst2) : ∀ t : Tail2, (t.subst σ).subst τ = t.subst (σ.comp τ)
    | .var _ => rfl
    | .nest r => by simp [Tail2.subst, Row2.subst_comp σ τ r]
end

/-! ## Instantiation and substitution -/

theorem Ty.shift_subst_inst2 (n m : Nat) (ts : Nat → Ty) : ∀ t : Ty,
    (t.shift n).subst (fun i => if i < n then ts i else .var (i - n + m)) = t.shift m
  | .var j => by simp [Ty.shift, Ty.rename, Ty.subst, show ¬ (j + n < n) by omega]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.shift_subst_inst2 n m ts a
      have hb := Ty.shift_subst_inst2 n m ts b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.subst, ha, hb]

/-- The witnesses of an instantiation, substituted. -/
def Subst2.instSubst (u : Subst2) (ts : Nat → Ty) (rs : Nat → Tail2) :
    (Nat → Ty) × (Nat → Tail2) :=
  (fun j => (ts j).subst u.ty, fun j => (rs j).subst u)

theorem Tail2.shift_subst_inst (n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (t : Tail2) :
    (t.shift n).subst (Subst2.inst n m ts rs) = t.shift m := by
  rw [Tail2.shift, Tail2.subst_rename, Tail2.shift, Tail2.rename_eq_subst]
  have hn : ∀ i, ¬ (i + n < n) := fun i => by omega
  refine Tail2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ t <;>
  simp [Subst2.precomp, Subst2.inst, Subst2.ofRen, hn]

/-- Substituting under the binders, then instantiating them, equals instantiating, then
substituting. -/
theorem Subst2.lift_inst (u : Subst2) (n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) :
    ((u.lift n).comp
        (Subst2.inst n m ((u.lift m).instSubst ts rs).1 ((u.lift m).instSubst ts rs).2)).Eqv
      ((Subst2.inst n m ts rs).comp (u.lift m)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [comp, lift, inst, instSubst]
    by_cases h : i < n
    · simp [h, Subst.lift, Ty.subst]
    · simp only [Subst.lift, h, ite_false, Ty.subst]
      rw [Ty.shift_subst_inst2]
      simp [show ¬ (i - n + m < m) by omega, show i - n + m - m = i - n by omega]
  · by_cases h : i < n
    · simp [comp, lift, inst, instSubst, h, Tail2.subst]
    · simp only [comp, lift, h, ite_false]
      rw [Tail2.shift_subst_inst]
      simp [inst, h, Tail2.subst, show ¬ (i - n + m < m) by omega,
        show i - n + m - m = i - n by omega]

theorem Sig2.subst_lift_inst (u : Subst2) (n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2)
    (s : Sig2) :
    (s.subst (u.lift n)).subst
        (Subst2.inst n m ((u.lift m).instSubst ts rs).1 ((u.lift m).instSubst ts rs).2) =
      (s.subst (Subst2.inst n m ts rs)).subst (u.lift m) := by
  rw [Sig2.subst_comp, Sig2.subst_comp, Sig2.subst_ext (Subst2.lift_inst u n m ts rs)]

theorem ASig2.subst_lift_inst (u : Subst2) (n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2)
    (x : ASig2) :
    (x.subst (u.lift n)).subst
        (Subst2.inst n m ((u.lift m).instSubst ts rs).1 ((u.lift m).instSubst ts rs).2) =
      (x.subst (Subst2.inst n m ts rs)).subst (u.lift m) := by
  rw [ASig2.subst_comp, ASig2.subst_comp, ASig2.subst_ext (Subst2.lift_inst u n m ts rs)]

/-- Composing two instantiations. -/
theorem Subst2.inst_comp (k m n : Nat) (ts₂ : Nat → Ty) (rs₂ : Nat → Tail2) (ts₁ : Nat → Ty)
    (rs₁ : Nat → Tail2) :
    ((Subst2.inst k m ts₂ rs₂).comp (Subst2.inst m n ts₁ rs₁)).Eqv
      (Subst2.inst k n ((Subst2.inst m n ts₁ rs₁).instSubst ts₂ rs₂).1
        ((Subst2.inst m n ts₁ rs₁).instSubst ts₂ rs₂).2) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [comp, inst, instSubst]
    split
    · rfl
    · simp [Ty.subst]; omega
  · simp only [comp, inst, instSubst]
    split
    · rfl
    · simp [Tail2.subst]; omega

end RowModules
