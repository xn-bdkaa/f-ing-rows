import RowModules.Translate

/-!
# Elaboration core (shared): source core syntax, repacking, values

Core types and expressions of the source language (`TyE`, `ExpE`), the term-building helpers
used by elaboration (`repack1`, `repack2`, `Tm.under`) with their typing lemmas, and target
values with their canonical forms. (Moved from Layer 1's `Source`, `ElabSound` and
`Representation` when Layer 1 was retired; Layer 2's elaboration, `Source2.lean`, builds on
them.)
-/

namespace RowModules

/-! ## Instantiation lemmas -/

theorem Subst.ofList_range (n : Nat) (ts : Nat → Ty) {i : Nat} (hi : i < n) :
    Subst.ofList ((List.range n).map ts) i = ts i := by
  simp [Subst.ofList, hi]

/-- Instantiating a binder after shifting the outside by `m` = `inst n m`. -/
theorem FTy.subst_shift_lift_inst (A : FTy) (n m : Nat) (ts : Nat → Ty) :
    (A.subst ((Subst.shiftBy m).lift n)).subst
        (Subst.inst n 0 (Subst.ofList ((List.range n).map ts))) =
      A.subst (Subst.inst n m ts) := by
  rw [FTy.subst_comp]; apply FTy.subst_ext; intro i
  simp only [Subst.comp, Subst.lift, Subst.inst, Subst.shiftBy]
  by_cases hi : i < n
  · simp [hi, Ty.subst, Subst.inst, Subst.ofList_range n ts hi]
  · simp only [hi, ite_false, Ty.shift, Ty.rename, Ty.subst, Subst.inst,
      show ¬ (i - n + m + n < n) by omega]
    congr 1; omega

theorem Subst.inst_zero (ts : Nat → Ty) (i : Nat) : Subst.inst 0 0 ts i = .var i := by
  simp [Subst.inst]

/-! ## Source core syntax -/

abbrev SPath := List String

inductive TyE where
  | path : SPath → TyE
  | int : TyE
  | base : String → TyE
  | arr : TyE → TyE → TyE

inductive ExpE where
  | lit : Int → ExpE
  | path : SPath → ExpE
  | lam : String → TyE → ExpE → ExpE
  | app : ExpE → ExpE → ExpE

/-! ## Term-building helpers -/

/-- The identity witnesses `0 … n-1`. -/
def idTs (n : Nat) : List Ty := (List.range n).map Ty.var

/-- `pack ⟨0 … n-1, body⟩ as ∃n.R`, where `body : R` lives under the `n` binders. -/
def repackId (n : Nat) (body : Tm) (R : FTy) : Tm :=
  .pack ((idTs n).map Ty.toF) body (R.subst ((Subst.shiftBy n).lift n))

/-- `unpack ⟨a, y⟩ = e in pack ⟨ᾱ, body⟩`. -/
def repack1 (a : Nat) (e body : Tm) (R : FTy) : Tm := .unpack a e (repackId a body R)

/-- `unpack ⟨a, y⟩ = e₁ in unpack ⟨b, z⟩ = e₂ in pack ⟨ᾱβ̄, body⟩`. -/
def repack2 (a b : Nat) (e₁ e₂ body : Tm) (R : FTy) : Tm :=
  .unpack a e₁ (.unpack b e₂ (repackId (a + b) body R))

/-- Put a term elaborated in `Γ` under `unpack ⟨a, y⟩`. -/
def Tm.under (a : Nat) (e : Tm) : Tm := (e.tsubst (Subst.toF (Subst.shiftBy a))).wk 0

/-! ## Shifts -/

theorem FTy.shift_shift (a b : Nat) (A : FTy) : (A.shift a).shift b = A.shift (a + b) := by
  simp only [FTy.shift, FTy.subst_comp]
  apply FTy.subst_ext; intro i
  simp [Subst.comp, Subst.shiftBy, Ty.subst]; omega

theorem FTy.shift_ex (k n : Nat) (A : FTy) :
    (FTy.ex n A).shift k = .ex n (A.subst ((Subst.shiftBy k).lift n)) := rfl

theorem FTy.subst_inst_zero (ts : Nat → Ty) (A : FTy) : A.subst (Subst.inst 0 0 ts) = A := by
  rw [FTy.subst_ext (Subst.inst_zero ts), FTy.subst_var]

theorem FTy.subst_inst_self (n : Nat) (A : FTy) : A.subst (Subst.inst n n Ty.var) = A := by
  rw [FTy.subst_ext (Subst.inst_var n), FTy.subst_var]

theorem Fields.tr_shift (k : Nat) (r : Fields) : (r.subst (Subst.shiftBy k)).tr = r.tr.shift k := by
  rw [Fields.tr_subst]; rfl

theorem Subst.shiftBy_lift (a b : Nat) (i : Nat) :
    (Subst.shiftBy a).lift b i = Subst.liftShift b a i := by
  simp only [Subst.lift, Subst.liftShift, Subst.shiftBy]
  split
  · rfl
  · simp [Ty.shift, Ty.rename]; omega

theorem Subst.inst_ofList_range (n : Nat) (ts : Nat → Ty) (i : Nat) :
    Subst.inst n 0 (Subst.ofList ((List.range n).map ts)) i = Subst.inst n 0 ts i := by
  simp only [Subst.inst]
  split
  · rename_i hi; exact Subst.ofList_range n ts hi
  · rfl

/-! ## Repacking -/

theorem infer_pack0 {G : List FTy} {t : Tm} {B : FTy} (h : Tm.infer G t = some B) :
    Tm.infer G (.pack [] t B) = some (.ex 0 B) :=
  Tm.infer_pack h (FTy.fsubst_inst_zero _ _).symm

theorem infer_repackId {G : List FTy} {n : Nat} {body : Tm} {R : FTy}
    (h : Tm.infer G body = some R) : Tm.infer G (repackId n body R) = some ((FTy.ex n R).shift n) := by
  have := Tm.infer_packT (ts := idTs n) (B := R.subst ((Subst.shiftBy n).lift n)) h (by
    simp only [idTs, List.length_map, List.length_range]
    rw [FTy.subst_shift_lift_inst, FTy.subst_inst_self])
  rw [show (idTs n).length = n by simp [idTs]] at this
  rw [FTy.shift_ex]; exact this

theorem infer_repack1 {G : List FTy} {a : Nat} {A R : FTy} {e body : Tm}
    (he : Tm.infer G e = some (.ex a A)) (hb : Tm.infer (A :: FCtx.shift a G) body = some R) :
    Tm.infer G (repack1 a e body R) = some (.ex a R) :=
  Tm.infer_unpack he (infer_repackId hb)

theorem infer_repack2 {G : List FTy} {a b : Nat} {A B R : FTy} {e₁ e₂ body : Tm}
    (h₁ : Tm.infer G e₁ = some (.ex a A)) (h₂ : Tm.infer (A :: FCtx.shift a G) e₂ = some (.ex b B))
    (hb : Tm.infer (B :: FCtx.shift b (A :: FCtx.shift a G)) body = some R) :
    Tm.infer G (repack2 a b e₁ e₂ body R) = some (.ex (a + b) R) := by
  have hp := infer_repackId (n := a + b) hb
  rw [← FTy.shift_shift] at hp
  exact Tm.infer_unpack h₁ (Tm.infer_unpack h₂ hp)

theorem infer_under {G : List FTy} {a : Nat} {A T : FTy} {e : Tm} (h : Tm.infer G e = some T) :
    Tm.infer (A :: FCtx.shift a G) (e.under a) = some (T.shift a) :=
  by
    have h' := Tm.infer_tsubst e (Subst.toF (Subst.shiftBy a)) G T h
    have hG : G.map (·.fsubst (Subst.toF (Subst.shiftBy a))) = FCtx.shift a G := by
      simp [FCtx.shift, FTy.shift, FTy.subst_eq_fsubst]
    rw [hG, ← FTy.subst_eq_fsubst] at h'
    exact Tm.infer_wk0 A h'

/-! ## Values and canonical forms -/

inductive Value : Tm → Prop
  | lit (k : Int) : Value (.lit k)
  | lam (A : FTy) (e : Tm) : Value (.lam A e)
  | tlam (n : Nat) (e : Tm) : Value (.tlam n e)
  | pack (ts : List FTy) {v : Tm} (B : FTy) : Value v → Value (.pack ts v B)
  | rnil : Value .rnil
  | rcons (l : Label) {v r : Tm} : Value v → Value r → Value (.rcons l v r)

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


end RowModules
