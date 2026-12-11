import RowModules.Subst2
import RowModules.Translate

/-!
# Translating Layer 2 signatures to target types (spec §6, D6′: lazy flattening)

    ⟦[τ]⟧        = τ                  ⟦{r}⟧       = ⟦r⟧
    ⟦[= τ]⟧      = τ → {}             ⟦[= r]⟧     = ⟦r⟧ → {}
    ⟦[= Ξ]⟧      = ⟦Ξ⟧ → {}           ⟦∀ks. Σ → Ξ⟧ = ∀|ks|. ⟦Σ⟧ → ⟦Ξ⟧
    ⟦∃ks. Σ⟧     = ∃|ks|. ⟦Σ⟧

    ⟦∅⟧ = {}     ⟦l : Σ, r⟧ = {l : ⟦Σ⟧, ⟦r⟧}     ⟦..ρ⟧ = {• : α_ρ}     ⟦..(r)⟧ = {• : ⟦r⟧}

Row variables become type variables at the same index; lacks constraints are erased.

**T1.** `⟦Σ[σ]⟧ = ⟦Σ⟧[σ.toF Γ]` for well-kinded Σ (`Sig2.tr_subst`). In particular, instantiating
a row binder with `r` substitutes `⟦r⟧` for `α_ρ` (`Sig2.tr_inst`), which is why application needs
no result coercion (D6′).
-/

namespace RowModules

mutual
  def Sig2.tr : Sig2 → FTy
    | .val t => t.toF
    | .typ t => .arr t.toF .rnil
    | .sig x => .arr x.tr .rnil
    | .str r => r.tr
    | .rcomp r => .arr r.tr .rnil
    | .fct ks s x => .all ks.length (.arr s.tr x.tr)
  def ASig2.tr : ASig2 → FTy
    | .ex ks s => .ex ks.length s.tr
  def Row2.tr : Row2 → FTy
    | .nil => .rnil
    | .cons l s r => .rcons l s.tr r.tr
    | .tail t => .rcons tailLabel t.tr .rnil
  /-- The type a tail stands for: `α_ρ`, or the record type of a nested row. -/
  def Tail2.tr : Tail2 → FTy
    | .var j => .var j
    | .nest r => r.tr
end

/-! ## Renaming -/

theorem Ty.toF_rename (f : Nat → Nat) : ∀ t : Ty, (t.rename f).toF = t.toF.fsubst (fun i => .var (f i))
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.rename, Ty.toF, FTy.fsubst, Ty.toF_rename f a, Ty.toF_rename f b]

theorem FSubst.lift_ren (f : Nat → Nat) (n : Nat) :
    ∀ i, FSubst.lift (fun i => .var (f i)) n i = .var (Ren.lift f n i) := by
  intro i; simp only [FSubst.lift, Ren.lift]; split
  · rfl
  · rw [FTy.shift_var]

mutual
  theorem Sig2.tr_rename (f : Nat → Nat) : ∀ s : Sig2,
      (s.rename f).tr = s.tr.fsubst (fun i => .var (f i))
    | .val t => by simp [Sig2.rename, Sig2.tr, Ty.toF_rename]
    | .typ t => by simp [Sig2.rename, Sig2.tr, Ty.toF_rename, FTy.fsubst]
    | .sig x => by simp [Sig2.rename, Sig2.tr, ASig2.tr_rename f x, FTy.fsubst]
    | .str r => by simp [Sig2.rename, Sig2.tr, Row2.tr_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.tr, Row2.tr_rename f r, FTy.fsubst]
    | .fct ks s x => by
        simp only [Sig2.rename, Sig2.tr, FTy.fsubst]
        rw [FTy.fsubst_ext (FSubst.lift_ren f _), FTy.fsubst_ext (FSubst.lift_ren f _),
          Sig2.tr_rename _ s, ASig2.tr_rename _ x]
  theorem ASig2.tr_rename (f : Nat → Nat) : ∀ x : ASig2,
      (x.rename f).tr = x.tr.fsubst (fun i => .var (f i))
    | .ex ks s => by
        simp only [ASig2.rename, ASig2.tr, FTy.fsubst]
        rw [FTy.fsubst_ext (FSubst.lift_ren f _), Sig2.tr_rename _ s]
  theorem Row2.tr_rename (f : Nat → Nat) : ∀ r : Row2,
      (r.rename f).tr = r.tr.fsubst (fun i => .var (f i))
    | .nil => rfl
    | .cons l s r => by simp [Row2.rename, Row2.tr, Sig2.tr_rename f s, Row2.tr_rename f r, FTy.fsubst]
    | .tail t => by simp [Row2.rename, Row2.tr, Tail2.tr_rename f t, FTy.fsubst]
  theorem Tail2.tr_rename (f : Nat → Nat) : ∀ t : Tail2,
      (t.rename f).tr = t.tr.fsubst (fun i => .var (f i))
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.tr, Row2.tr_rename f r]
end

theorem FTy.shift_eq_fsubst (n : Nat) (a : FTy) : a.shift n = a.fsubst (fun i => .var (i + n)) := by
  rw [FTy.shift, FTy.subst_eq_fsubst]; rfl

theorem Tail2.tr_shift (n : Nat) (t : Tail2) : (t.shift n).tr = t.tr.shift n := by
  rw [Tail2.shift, Tail2.tr_rename, FTy.shift_eq_fsubst]

/-! ## T1: translation commutes with substitution -/

/-- The target substitution of `σ` under Γ: `⟦σ.ty i⟧` at type variables, `⟦σ.row i⟧` at row
variables. -/
def Subst2.toF (σ : Subst2) (Γ : Ctx2) : FSubst := fun i =>
  match Γ[i]? with
  | some (.row _) => (σ.row i).tr
  | _ => (σ.ty i).toF

theorem Subst2.toF_lift (σ : Subst2) (Γ : Ctx2) (ks : List Kind2) :
    ∀ i, (σ.lift ks.length).toF (ks ++ Γ) i = (σ.toF Γ).lift ks.length i := by
  intro i
  simp only [Subst2.toF, Subst2.lift, FSubst.lift, Subst.lift]
  by_cases h : i < ks.length
  · rw [List.getElem?_append_left h]
    simp only [h, ite_true, List.getElem?_eq_getElem h]
    cases ks[i] <;> rfl
  · rw [List.getElem?_append_right (by omega)]
    simp only [h, ite_false]
    cases Γ[i - ks.length]? with
    | none => exact Ty.toF_shift _ _
    | some k => cases k with
      | ty => exact Ty.toF_shift _ _
      | row _ => exact Tail2.tr_shift _ _

theorem Ty.toF_subst_wk {Γ : Ctx2} (σ : Subst2) :
    ∀ t : Ty, t.WK Γ → (t.subst σ.ty).toF = t.toF.fsubst (σ.toF Γ)
  | .var i, h => by
      simp only [Ty.WK] at h
      simp [Ty.subst, Ty.toF, FTy.fsubst, Subst2.toF, h]
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp [Ty.subst, Ty.toF, FTy.fsubst, Ty.toF_subst_wk σ a h.1, Ty.toF_subst_wk σ b h.2]

mutual
  theorem Sig2.tr_subst (σ : Subst2) : ∀ {Γ : Ctx2} (s : Sig2), s.WK Γ →
      (s.subst σ).tr = s.tr.fsubst (σ.toF Γ)
    | _, .val t, h => by simp [Sig2.subst, Sig2.tr, Ty.toF_subst_wk σ t h]
    | _, .typ t, h => by simp [Sig2.subst, Sig2.tr, Ty.toF_subst_wk σ t h, FTy.fsubst]
    | _, .sig x, h => by simp [Sig2.subst, Sig2.tr, ASig2.tr_subst σ x h, FTy.fsubst]
    | _, .str r, h => by simp [Sig2.subst, Sig2.tr, Row2.tr_subst σ r h]
    | _, .rcomp r, h => by simp [Sig2.subst, Sig2.tr, Row2.tr_subst σ r h, FTy.fsubst]
    | Γ, .fct ks s x, h => by
        simp only [Sig2.subst, Sig2.tr, FTy.fsubst]
        rw [Sig2.tr_subst _ s h.1, ASig2.tr_subst _ x h.2,
          FTy.fsubst_ext (Subst2.toF_lift σ Γ ks), FTy.fsubst_ext (Subst2.toF_lift σ Γ ks)]
  theorem ASig2.tr_subst (σ : Subst2) : ∀ {Γ : Ctx2} (x : ASig2), x.WK Γ →
      (x.subst σ).tr = x.tr.fsubst (σ.toF Γ)
    | Γ, .ex ks s, h => by
        simp only [ASig2.subst, ASig2.tr, FTy.fsubst]
        rw [Sig2.tr_subst _ s h, FTy.fsubst_ext (Subst2.toF_lift σ Γ ks)]
  theorem Row2.tr_subst (σ : Subst2) : ∀ {Γ : Ctx2} (r : Row2), r.WK Γ →
      (r.subst σ).tr = r.tr.fsubst (σ.toF Γ)
    | _, .nil, _ => rfl
    | _, .cons l s r, h => by
        simp [Row2.subst, Row2.tr, Sig2.tr_subst σ s h.1, Row2.tr_subst σ r h.2, FTy.fsubst]
    | _, .tail t, h => by simp [Row2.subst, Row2.tr, Tail2.tr_subst σ t h, FTy.fsubst]
  theorem Tail2.tr_subst (σ : Subst2) : ∀ {Γ : Ctx2} (t : Tail2), t.WK Γ →
      (t.subst σ).tr = t.tr.fsubst (σ.toF Γ)
    | _, .var j, h => by
        obtain ⟨L, hL⟩ := h
        simp [Tail2.subst, Tail2.tr, FTy.fsubst, Subst2.toF, hL]
    | _, .nest r, h => by simp [Tail2.subst, Tail2.tr, Row2.tr_subst σ r h]
end

/-- The witness types of an instantiation: `⟦rs i⟧` at row binders (`⟦r⟧` for `..(r)`), `τ_i` at
type binders. -/
def Subst2.instF (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : Nat → FTy := fun i =>
  match ks[i]? with
  | some (.row _) => (rs i).tr
  | _ => (ts i).toF

theorem Subst2.toF_inst (ks : List Kind2) (Γ : Ctx2) (ts : Nat → Ty) (rs : Nat → Tail2) :
    ∀ i, (Subst2.inst ks.length 0 ts rs).toF (ks ++ Γ) i =
      FSubst.inst ks.length (Subst2.instF ks ts rs) i := by
  intro i
  by_cases h : i < ks.length
  · simp only [Subst2.toF, Subst2.inst, FSubst.inst, Subst2.instF, h, ite_true,
      List.getElem?_append_left h, List.getElem?_eq_getElem h]
  · simp only [Subst2.toF, Subst2.inst, FSubst.inst, Subst2.instF, h, ite_false, Nat.add_zero,
      List.getElem?_append_right (Nat.le_of_not_lt h)]
    cases Γ[i - ks.length]? with
    | none => rfl
    | some k => cases k <;> rfl

/-- **T1** for instantiation: `⟦Σ[τ̄/ᾱ, r̄/ρ̄]⟧ = ⟦Σ⟧[τ̄/ᾱ, ⟦r̄⟧/ᾱ_ρ]`, with `rs i = ..(r_i)`. -/
theorem Sig2.tr_inst {Γ : Ctx2} {ks : List Kind2} (ts : Nat → Ty) (rs : Nat → Tail2) (s : Sig2)
    (h : s.WK (ks ++ Γ)) :
    (s.subst (Subst2.inst ks.length 0 ts rs)).tr =
      s.tr.fsubst (FSubst.inst ks.length (Subst2.instF ks ts rs)) := by
  rw [Sig2.tr_subst _ s h, FTy.fsubst_ext (Subst2.toF_inst ks Γ ts rs)]

theorem ASig2.tr_inst {Γ : Ctx2} {ks : List Kind2} (ts : Nat → Ty) (rs : Nat → Tail2) (x : ASig2)
    (h : x.WK (ks ++ Γ)) :
    (x.subst (Subst2.inst ks.length 0 ts rs)).tr =
      x.tr.fsubst (FSubst.inst ks.length (Subst2.instF ks ts rs)) := by
  rw [ASig2.tr_subst _ x h, FTy.fsubst_ext (Subst2.toF_inst ks Γ ts rs)]

/-! ## Embedding Layer 1 preserves the translation (K1) -/

mutual
  theorem Sig.tr_emb : ∀ s : Sig, s.emb.tr = s.tr
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig.emb, Sig2.tr, Sig.tr, ASig.tr_emb x]
    | .str r => by simp [Sig.emb, Sig2.tr, Sig.tr, Fields.tr_emb r]
    | .fct n s x => by simp [Sig.emb, Sig2.tr, Sig.tr, Sig.tr_emb s, ASig.tr_emb x]
  theorem ASig.tr_emb : ∀ x : ASig, x.emb.tr = x.tr
    | .ex n s => by simp [ASig.emb, ASig2.tr, ASig.tr, Sig.tr_emb s]
  theorem Fields.tr_emb : ∀ r : Fields, r.emb.tr = r.tr
    | .nil => rfl
    | .cons l s r => by simp [Fields.emb, Row2.tr, Fields.tr, Sig.tr_emb s, Fields.tr_emb r]
end

end RowModules
