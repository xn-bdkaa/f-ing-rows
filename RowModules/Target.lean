import RowModules.MatchGenComplete

/-!
# The elaboration target: System F at kind Ω (step 6a)

Every binder of the fragment has kind Ω and functors are generative, so F-ing's Fω target
restricts to System F with

* n-ary `∀ n` / `∃ n` (aligned with `Sig.fct n` and `ASig.ex n`),
* exact record types, written as rows `rnil` / `rcons l T R` (no record subtyping),
* the core types of `Ty`.

Type quantifiers range over **all** types (System F is impredicative): type application and
`pack` take `FTy` witnesses, substituted by `FSubst := Nat → FTy`. Layer 1's witnesses are core
types (`Subst := Nat → Ty`, the special case `Subst.toF`), and Layer 2's row witnesses are record
types (`layer2-spec.md` §6). `FTy.subst_eq_fsubst` relates the two, and the `…T` lemmas
(`infer_tappT`, `infer_packT`) restate the typing rules for core-type witnesses.

Terms are fully annotated (Church style), so typing is the executable checker `infer`.
Kinding is not checked: a type variable out of scope behaves as an opaque constant.

Main results: `Tm.infer_tsubst` (typing is stable under type substitution) and
`Tm.infer_wk` (weakening by a term variable).
-/

namespace RowModules

inductive FTy where
  | var : Nat → FTy
  | int : FTy
  | base : String → FTy
  | arr : FTy → FTy → FTy
  /-- `∀ n. T`: binds `0 … n-1` in `T`. -/
  | all : Nat → FTy → FTy
  /-- `∃ n. T`. -/
  | ex : Nat → FTy → FTy
  /-- The empty record type `{}`. -/
  | rnil : FTy
  /-- `{l : T, R}`: the record type with field `l : T` in front of the fields of `R`. -/
  | rcons : Label → FTy → FTy → FTy
  deriving Repr, DecidableEq, Inhabited

def Ty.toF : Ty → FTy
  | .var i => .var i
  | .int => .int
  | .base b => .base b
  | .arr a b => .arr a.toF b.toF

namespace FTy

def subst (σ : Subst) : FTy → FTy
  | .var i => (σ i).toF
  | .int => .int
  | .base b => .base b
  | .arr a b => .arr (a.subst σ) (b.subst σ)
  | .all n a => .all n (a.subst (σ.lift n))
  | .ex n a => .ex n (a.subst (σ.lift n))
  | .rnil => .rnil
  | .rcons l a r => .rcons l (a.subst σ) (r.subst σ)

def shift (k : Nat) (a : FTy) : FTy := a.subst (Subst.shiftBy k)

/-- Undo `shift k`; fails if a variable below `k` occurs. -/
def unshift (k : Nat) (a : FTy) : Option FTy :=
  let d := a.subst (fun i => .var (i - k))
  if d.shift k = a then some d else none

/-- Field lookup in a record type (first match). -/
def lookup : FTy → Label → Option FTy
  | .rcons l a r, l' => if l' = l then some a else r.lookup l'
  | _, _ => none

end FTy

/-! ## Substitution lemmas for `FTy` -/

theorem Ty.toF_subst (σ : Subst) : ∀ t : Ty, (t.subst σ).toF = t.toF.subst σ
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.subst, Ty.toF, FTy.subst, Ty.toF_subst σ a, Ty.toF_subst σ b]

theorem FTy.subst_ext {σ τ : Subst} (h : ∀ i, σ i = τ i) : ∀ a : FTy, a.subst σ = a.subst τ
  | .var i => by simp [FTy.subst, h]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.subst, FTy.subst_ext h a, FTy.subst_ext h b]
  | .all n a => by simp [FTy.subst, FTy.subst_ext (Subst.lift_ext h n) a]
  | .ex n a => by simp [FTy.subst, FTy.subst_ext (Subst.lift_ext h n) a]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.subst, FTy.subst_ext h a, FTy.subst_ext h r]

theorem FTy.subst_comp (σ τ : Subst) : ∀ a : FTy, (a.subst σ).subst τ = a.subst (σ.comp τ)
  | .var i => by simp [FTy.subst, Subst.comp, Ty.toF_subst]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.subst, FTy.subst_comp σ τ a, FTy.subst_comp σ τ b]
  | .all n a => by
      simp only [FTy.subst, FTy.subst_comp _ _ a]
      rw [FTy.subst_ext (Subst.lift_comp σ τ n)]
  | .ex n a => by
      simp only [FTy.subst, FTy.subst_comp _ _ a]
      rw [FTy.subst_ext (Subst.lift_comp σ τ n)]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.subst, FTy.subst_comp σ τ a, FTy.subst_comp σ τ r]

theorem FTy.subst_var : ∀ a : FTy, a.subst Ty.var = a
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.subst, FTy.subst_var a, FTy.subst_var b]
  | .all n a => by
      simp only [FTy.subst]; rw [FTy.subst_ext (Subst.lift_var n), FTy.subst_var a]
  | .ex n a => by
      simp only [FTy.subst]; rw [FTy.subst_ext (Subst.lift_var n), FTy.subst_var a]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.subst, FTy.subst_var a, FTy.subst_var r]

theorem FTy.shift_subst_lift (σ : Subst) (n : Nat) (a : FTy) :
    (a.shift n).subst (σ.lift n) = (a.subst σ).shift n := by
  simp only [FTy.shift, FTy.subst_comp]
  apply FTy.subst_ext; intro i
  simp only [Subst.comp, Subst.shiftBy, Ty.subst, Subst.lift,
    show ¬ (i + n < n) by omega, ite_false, Nat.add_sub_cancel]
  rw [Ty.shift_eq_subst]

theorem FTy.unshift_shift (k : Nat) (a : FTy) : (a.shift k).unshift k = some a := by
  have : (a.shift k).subst (fun i => .var (i - k)) = a := by
    simp only [FTy.shift, FTy.subst_comp]
    rw [FTy.subst_ext (τ := Ty.var) (fun i => by simp [Subst.comp, Subst.shiftBy, Ty.subst]),
      FTy.subst_var]
  simp [FTy.unshift, this]

theorem FTy.eq_of_unshift {k : Nat} {a d : FTy} (h : a.unshift k = some d) : a = d.shift k := by
  simp only [FTy.unshift] at h
  split at h
  · cases h; rename_i h'; exact h'.symm
  · cases h

theorem FTy.lookup_subst (σ : Subst) (l : Label) :
    ∀ a : FTy, (a.subst σ).lookup l = (a.lookup l).map (·.subst σ)
  | .var i => by
      simp only [FTy.subst, FTy.lookup]
      cases σ i <;> rfl
  | .int => rfl
  | .base _ => rfl
  | .arr _ _ => rfl
  | .all _ _ => rfl
  | .ex _ _ => rfl
  | .rnil => rfl
  | .rcons l' a r => by
      simp only [FTy.subst, FTy.lookup]
      split
      · rfl
      · exact FTy.lookup_subst σ l r

/-- Witness lists as substitutions by core types (out-of-range indices default to `int`). -/
def Subst.ofList (ts : List Ty) : Subst := fun i => ts.getD i .int

/-! ## Substitution by arbitrary types (`FSubst`) -/

abbrev FSubst := Nat → FTy

/-- Go under a binder of arity `n`. -/
def FSubst.lift (σ : FSubst) (n : Nat) : FSubst :=
  fun i => if i < n then .var i else (σ (i - n)).shift n

def FTy.fsubst (σ : FSubst) : FTy → FTy
  | .var i => σ i
  | .int => .int
  | .base b => .base b
  | .arr a b => .arr (a.fsubst σ) (b.fsubst σ)
  | .all n a => .all n (a.fsubst (σ.lift n))
  | .ex n a => .ex n (a.fsubst (σ.lift n))
  | .rnil => .rnil
  | .rcons l a r => .rcons l (a.fsubst σ) (r.fsubst σ)

/-- A substitution by core types, as one by types. -/
def Subst.toF (σ : Subst) : FSubst := fun i => (σ i).toF

/-- Instantiate the `n` innermost variables with `ts`, removing their binders. -/
def FSubst.inst (n : Nat) (ts : Nat → FTy) : FSubst :=
  fun i => if i < n then ts i else .var (i - n)

/-- Witness lists (out-of-range indices default to `int`). -/
def FSubst.ofList (ts : List FTy) : Nat → FTy := fun i => ts.getD i .int

theorem FSubst.lift_ext {σ τ : FSubst} (h : ∀ i, σ i = τ i) (n : Nat) :
    ∀ i, σ.lift n i = τ.lift n i := by
  intro i; unfold FSubst.lift; split <;> simp [h]

theorem FTy.fsubst_ext {σ τ : FSubst} (h : ∀ i, σ i = τ i) : ∀ a : FTy, a.fsubst σ = a.fsubst τ
  | .var i => by simp [FTy.fsubst, h]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.fsubst, FTy.fsubst_ext h a, FTy.fsubst_ext h b]
  | .all n a => by simp [FTy.fsubst, FTy.fsubst_ext (FSubst.lift_ext h n) a]
  | .ex n a => by simp [FTy.fsubst, FTy.fsubst_ext (FSubst.lift_ext h n) a]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.fsubst, FTy.fsubst_ext h a, FTy.fsubst_ext h r]

theorem FTy.shift_var (n j : Nat) : (FTy.var j).shift n = .var (j + n) := rfl

theorem FSubst.lift_var (n : Nat) (i : Nat) : FSubst.lift FTy.var n i = .var i := by
  unfold FSubst.lift; split
  · rfl
  · rw [FTy.shift_var]; congr 1; omega

theorem FTy.fsubst_var : ∀ a : FTy, a.fsubst FTy.var = a
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.fsubst, FTy.fsubst_var a, FTy.fsubst_var b]
  | .all n a => by
      simp only [FTy.fsubst]; rw [FTy.fsubst_ext (FSubst.lift_var n), FTy.fsubst_var a]
  | .ex n a => by
      simp only [FTy.fsubst]; rw [FTy.fsubst_ext (FSubst.lift_var n), FTy.fsubst_var a]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.fsubst, FTy.fsubst_var a, FTy.fsubst_var r]

theorem Ty.toF_shift (n : Nat) (t : Ty) : (t.shift n).toF = t.toF.shift n := by
  rw [Ty.shift_eq_subst, Ty.toF_subst]; rfl

theorem Subst.toF_lift (σ : Subst) (n : Nat) :
    ∀ i, Subst.toF (σ.lift n) i = (Subst.toF σ).lift n i := by
  intro i; simp only [Subst.toF, Subst.lift, FSubst.lift]; split
  · rfl
  · exact Ty.toF_shift n _

/-- Substitution by core types is the special case `Subst.toF`. -/
theorem FTy.subst_eq_fsubst (σ : Subst) : ∀ a : FTy, a.subst σ = a.fsubst (Subst.toF σ)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.subst, FTy.fsubst, FTy.subst_eq_fsubst σ a, FTy.subst_eq_fsubst σ b]
  | .all n a => by
      simp only [FTy.subst, FTy.fsubst]
      rw [FTy.subst_eq_fsubst (σ.lift n) a, FTy.fsubst_ext (Subst.toF_lift σ n)]
  | .ex n a => by
      simp only [FTy.subst, FTy.fsubst]
      rw [FTy.subst_eq_fsubst (σ.lift n) a, FTy.fsubst_ext (Subst.toF_lift σ n)]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.subst, FTy.fsubst, FTy.subst_eq_fsubst σ a, FTy.subst_eq_fsubst σ r]

/-- Shifting a core type commutes with substitution (core types have no binders). -/
theorem Ty.toF_shift_fsubst (n : Nat) (σ : FSubst) :
    ∀ t : Ty, (t.toF.shift n).fsubst (σ.lift n) = (t.toF.fsubst σ).shift n
  | .var j => by
      simp only [Ty.toF, FTy.shift_var, FTy.fsubst, FSubst.lift,
        show ¬ (j + n < n) by omega, ite_false, Nat.add_sub_cancel]
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.toF_shift_fsubst n σ a
      have hb := Ty.toF_shift_fsubst n σ b
      simp only [Ty.toF, FTy.shift, FTy.subst, FTy.fsubst] at ha hb ⊢
      rw [ha, hb]

/-- Ty-substitution, then F-substitution. -/
theorem FTy.subst_fsubst (ρ : Subst) (σ : FSubst) : ∀ a : FTy,
    (a.subst ρ).fsubst σ = a.fsubst (fun i => (ρ i).toF.fsubst σ)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.subst, FTy.fsubst, FTy.subst_fsubst ρ σ a, FTy.subst_fsubst ρ σ b]
  | .all n a => by
      simp only [FTy.subst, FTy.fsubst]
      rw [FTy.subst_fsubst (ρ.lift n) (σ.lift n) a]
      congr 1; apply FTy.fsubst_ext; intro i
      simp only [Subst.lift, FSubst.lift]; split
      · simp [Ty.toF, FTy.fsubst, FSubst.lift, *]
      · rw [Ty.toF_shift, Ty.toF_shift_fsubst]
  | .ex n a => by
      simp only [FTy.subst, FTy.fsubst]
      rw [FTy.subst_fsubst (ρ.lift n) (σ.lift n) a]
      congr 1; apply FTy.fsubst_ext; intro i
      simp only [Subst.lift, FSubst.lift]; split
      · simp [Ty.toF, FTy.fsubst, FSubst.lift, *]
      · rw [Ty.toF_shift, Ty.toF_shift_fsubst]
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.subst, FTy.fsubst, FTy.subst_fsubst ρ σ a, FTy.subst_fsubst ρ σ r]

/-- F-substitution, then Ty-substitution. -/
theorem FTy.fsubst_subst (σ : FSubst) (ρ : Subst) : ∀ a : FTy,
    (a.fsubst σ).subst ρ = a.fsubst (fun i => (σ i).subst ρ)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.subst, FTy.fsubst, FTy.fsubst_subst σ ρ a, FTy.fsubst_subst σ ρ b]
  | .all n a => by
      simp only [FTy.subst, FTy.fsubst]
      rw [FTy.fsubst_subst (σ.lift n) (ρ.lift n) a]
      congr 1; apply FTy.fsubst_ext; intro i
      simp only [FSubst.lift]; split
      · simp [FTy.subst, Subst.lift, Ty.toF, *]
      · exact FTy.shift_subst_lift ρ n _
  | .ex n a => by
      simp only [FTy.subst, FTy.fsubst]
      rw [FTy.fsubst_subst (σ.lift n) (ρ.lift n) a]
      congr 1; apply FTy.fsubst_ext; intro i
      simp only [FSubst.lift]; split
      · simp [FTy.subst, Subst.lift, Ty.toF, *]
      · exact FTy.shift_subst_lift ρ n _
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.subst, FTy.fsubst, FTy.fsubst_subst σ ρ a, FTy.fsubst_subst σ ρ r]

/-- Shifting commutes with substitution under a binder. -/
theorem FTy.shift_fsubst_lift (σ : FSubst) (n : Nat) (a : FTy) :
    (a.shift n).fsubst (σ.lift n) = (a.fsubst σ).shift n := by
  simp only [FTy.shift]
  rw [FTy.subst_fsubst, FTy.fsubst_subst]
  apply FTy.fsubst_ext; intro i
  simp only [Subst.shiftBy, Ty.toF, FTy.fsubst, FSubst.lift,
    show ¬ (i + n < n) by omega, ite_false, Nat.add_sub_cancel, FTy.shift]

theorem FTy.fsubst_comp (σ τ : FSubst) : ∀ a : FTy,
    (a.fsubst σ).fsubst τ = a.fsubst (fun i => (σ i).fsubst τ)
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [FTy.fsubst, FTy.fsubst_comp σ τ a, FTy.fsubst_comp σ τ b]
  | .all n a => by
      simp only [FTy.fsubst]
      rw [FTy.fsubst_comp (σ.lift n) (τ.lift n) a]
      congr 1; apply FTy.fsubst_ext; intro i
      simp only [FSubst.lift]; split
      · simp [FTy.fsubst, FSubst.lift, *]
      · exact FTy.shift_fsubst_lift τ n _
  | .ex n a => by
      simp only [FTy.fsubst]
      rw [FTy.fsubst_comp (σ.lift n) (τ.lift n) a]
      congr 1; apply FTy.fsubst_ext; intro i
      simp only [FSubst.lift]; split
      · simp [FTy.fsubst, FSubst.lift, *]
      · exact FTy.shift_fsubst_lift τ n _
  | .rnil => rfl
  | .rcons l a r => by simp [FTy.fsubst, FTy.fsubst_comp σ τ a, FTy.fsubst_comp σ τ r]

/-- Instantiating the `n` binders a shift introduced gives back the type. -/
theorem FTy.shift_fsubst_inst (n : Nat) (ts : Nat → FTy) (a : FTy) :
    (a.shift n).fsubst (FSubst.inst n ts) = a := by
  simp only [FTy.shift]
  rw [FTy.subst_fsubst]
  conv => rhs; rw [← FTy.fsubst_var a]
  apply FTy.fsubst_ext; intro i
  simp only [Subst.shiftBy, Ty.toF, FTy.fsubst, FSubst.inst,
    show ¬ (i + n < n) by omega, ite_false, Nat.add_sub_cancel]

theorem FTy.fsubst_inst_zero (ts : Nat → FTy) (a : FTy) : a.fsubst (FSubst.inst 0 ts) = a := by
  conv => rhs; rw [← FTy.fsubst_var a]
  apply FTy.fsubst_ext; intro i; simp [FSubst.inst]

theorem FSubst.ofList_map (σ : FSubst) (ts : List FTy) (j : Nat) :
    FSubst.ofList (ts.map (·.fsubst σ)) j = (FSubst.ofList ts j).fsubst σ := by
  simp only [FSubst.ofList, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ts[j]? <;> rfl

/-- Instantiating after substituting under the binder = substituting after instantiating. -/
theorem FTy.fsubst_lift_inst (σ : FSubst) (n : Nat) (ts : List FTy) (b : FTy) :
    (b.fsubst (σ.lift n)).fsubst (FSubst.inst n (FSubst.ofList (ts.map (·.fsubst σ)))) =
      (b.fsubst (FSubst.inst n (FSubst.ofList ts))).fsubst σ := by
  rw [FTy.fsubst_comp, FTy.fsubst_comp]
  apply FTy.fsubst_ext; intro i
  simp only [FSubst.lift, FSubst.inst]; split
  · simp [FTy.fsubst, FSubst.inst, *, FSubst.ofList_map]
  · rw [FTy.shift_fsubst_inst]; rfl

theorem FTy.lookup_fsubst (σ : FSubst) (l : Label) :
    ∀ (a A : FTy), a.lookup l = some A → (a.fsubst σ).lookup l = some (A.fsubst σ)
  | .rcons l' a r, A, h => by
      simp only [FTy.lookup] at h
      simp only [FTy.fsubst, FTy.lookup]
      split at h
      · cases h; simp [*]
      · simp [*, FTy.lookup_fsubst σ l r A h]
  | .var _, _, h => by simp [FTy.lookup] at h
  | .int, _, h => by simp [FTy.lookup] at h
  | .base _, _, h => by simp [FTy.lookup] at h
  | .arr _ _, _, h => by simp [FTy.lookup] at h
  | .all _ _, _, h => by simp [FTy.lookup] at h
  | .ex _ _, _, h => by simp [FTy.lookup] at h
  | .rnil, _, h => by simp [FTy.lookup] at h

/-- Core-type witnesses: instantiation by `FSubst` agrees with Layer 1's `Subst.inst`. -/
theorem FTy.fsubst_inst_toF (n : Nat) (ts : List Ty) (b : FTy) :
    b.fsubst (FSubst.inst n (FSubst.ofList (ts.map Ty.toF))) =
      b.subst (Subst.inst n 0 (Subst.ofList ts)) := by
  rw [FTy.subst_eq_fsubst]
  apply FTy.fsubst_ext; intro i
  simp only [FSubst.inst, Subst.toF, Subst.inst]; split
  · simp only [FSubst.ofList, Subst.ofList, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ts[i]? <;> rfl
  · simp [Ty.toF]

/-! ## Terms -/


inductive Tm where
  | var : Nat → Tm
  | lit : Int → Tm
  | lam : FTy → Tm → Tm
  | app : Tm → Tm → Tm
  /-- `Λ n. e` -/
  | tlam : Nat → Tm → Tm
  /-- `e [τ̄]`, with arbitrary types τ̄ -/
  | tapp : Tm → List FTy → Tm
  /-- `pack ⟨τ̄, e⟩ as ∃|τ̄|. T`; the annotation `T` binds `|τ̄|` variables. -/
  | pack : List FTy → Tm → FTy → Tm
  /-- `unpack ⟨n, x⟩ = e₁ in e₂`: binds `n` type variables and term variable 0 in `e₂`. -/
  | unpack : Nat → Tm → Tm → Tm
  /-- The empty record. -/
  | rnil : Tm
  /-- `{l = e, r}` -/
  | rcons : Label → Tm → Tm → Tm
  | proj : Tm → Label → Tm
  deriving Repr, Inhabited

/-- Shift the free type variables of every context entry under `n` type binders. -/
abbrev FCtx.shift (n : Nat) (Γ : List FTy) : List FTy := Γ.map (·.shift n)

/-- The type checker. -/
def Tm.infer (Γ : List FTy) : Tm → Option FTy
  | .var i => Γ[i]?
  | .lit _ => some .int
  | .lam a e => (Tm.infer (a :: Γ) e).map (.arr a)
  | .app f e =>
      match Tm.infer Γ f, Tm.infer Γ e with
      | some (.arr a b), some a' => if a' = a then some b else none
      | _, _ => none
  | .tlam n e => (Tm.infer (FCtx.shift n Γ) e).map (.all n)
  | .tapp e ts =>
      match Tm.infer Γ e with
      | some (.all n b) =>
          if ts.length = n then some (b.fsubst (FSubst.inst n (FSubst.ofList ts))) else none
      | _ => none
  | .pack ts e b =>
      match Tm.infer Γ e with
      | some a =>
          if a = b.fsubst (FSubst.inst ts.length (FSubst.ofList ts)) then some (.ex ts.length b)
          else none
      | none => none
  | .unpack n e₁ e₂ =>
      match Tm.infer Γ e₁ with
      | some (.ex m b) =>
          if m = n then (Tm.infer (b :: FCtx.shift n Γ) e₂).bind (·.unshift n) else none
      | _ => none
  | .rnil => some .rnil
  | .rcons l e r =>
      match Tm.infer Γ e, Tm.infer Γ r with
      | some a, some ar => some (.rcons l a ar)
      | _, _ => none
  | .proj e l => (Tm.infer Γ e).bind (·.lookup l)

/-! ## The typing rules, as lemmas -/

namespace Tm

theorem infer_var {Γ : List FTy} {i : Nat} {A : FTy} (h : Γ[i]? = some A) :
    infer Γ (.var i) = some A := h

theorem infer_lam {Γ : List FTy} {A B : FTy} {e : Tm} (h : infer (A :: Γ) e = some B) :
    infer Γ (.lam A e) = some (.arr A B) := by simp [infer, h]

theorem infer_app {Γ : List FTy} {A B : FTy} {f e : Tm} (hf : infer Γ f = some (.arr A B))
    (he : infer Γ e = some A) : infer Γ (.app f e) = some B := by simp [infer, hf, he]

theorem infer_tlam {Γ : List FTy} {n : Nat} {B : FTy} {e : Tm}
    (h : infer (FCtx.shift n Γ) e = some B) : infer Γ (.tlam n e) = some (.all n B) := by
  simp [infer, h]

theorem infer_tapp {Γ : List FTy} {n : Nat} {B : FTy} {e : Tm} {ts : List FTy}
    (h : infer Γ e = some (.all n B)) (hl : ts.length = n) :
    infer Γ (.tapp e ts) = some (B.fsubst (FSubst.inst n (FSubst.ofList ts))) := by
  simp [infer, h, hl]

theorem infer_pack {Γ : List FTy} {A B : FTy} {e : Tm} {ts : List FTy}
    (h : infer Γ e = some A) (hA : A = B.fsubst (FSubst.inst ts.length (FSubst.ofList ts))) :
    infer Γ (.pack ts e B) = some (.ex ts.length B) := by
  simp [infer, h, hA]

/-- `infer_tapp` for core-type witnesses (Layer 1). -/
theorem infer_tappT {Γ : List FTy} {n : Nat} {B : FTy} {e : Tm} {ts : List Ty}
    (h : infer Γ e = some (.all n B)) (hl : ts.length = n) :
    infer Γ (.tapp e (ts.map Ty.toF)) = some (B.subst (Subst.inst n 0 (Subst.ofList ts))) := by
  rw [infer_tapp h (by simp [hl]), FTy.fsubst_inst_toF]

/-- `infer_pack` for core-type witnesses (Layer 1). -/
theorem infer_packT {Γ : List FTy} {A B : FTy} {e : Tm} {ts : List Ty}
    (h : infer Γ e = some A) (hA : A = B.subst (Subst.inst ts.length 0 (Subst.ofList ts))) :
    infer Γ (.pack (ts.map Ty.toF) e B) = some (.ex ts.length B) := by
  have := infer_pack (ts := ts.map Ty.toF) (B := B) h (by rw [List.length_map, FTy.fsubst_inst_toF, hA])
  simpa using this

theorem infer_unpack {Γ : List FTy} {n : Nat} {B C : FTy} {e₁ e₂ : Tm}
    (h₁ : infer Γ e₁ = some (.ex n B)) (h₂ : infer (B :: FCtx.shift n Γ) e₂ = some (C.shift n)) :
    infer Γ (.unpack n e₁ e₂) = some C := by
  simp only [infer, h₁, ite_true, h₂, Option.bind_some, FTy.unshift_shift]

theorem infer_rcons {Γ : List FTy} {A R : FTy} {l : Label} {e r : Tm}
    (he : infer Γ e = some A) (hr : infer Γ r = some R) :
    infer Γ (.rcons l e r) = some (.rcons l A R) := by simp [infer, he, hr]

theorem infer_proj {Γ : List FTy} {A R : FTy} {l : Label} {e : Tm}
    (he : infer Γ e = some R) (hl : R.lookup l = some A) : infer Γ (.proj e l) = some A := by
  simp [infer, he, hl]

end Tm

/-! ## Type substitution on terms -/

def Tm.tsubst (σ : FSubst) : Tm → Tm
  | .var i => .var i
  | .lit k => .lit k
  | .lam a e => .lam (a.fsubst σ) (e.tsubst σ)
  | .app f e => .app (f.tsubst σ) (e.tsubst σ)
  | .tlam n e => .tlam n (e.tsubst (σ.lift n))
  | .tapp e ts => .tapp (e.tsubst σ) (ts.map (·.fsubst σ))
  | .pack ts e b => .pack (ts.map (·.fsubst σ)) (e.tsubst σ) (b.fsubst (σ.lift ts.length))
  | .unpack n e₁ e₂ => .unpack n (e₁.tsubst σ) (e₂.tsubst (σ.lift n))
  | .rnil => .rnil
  | .rcons l e r => .rcons l (e.tsubst σ) (r.tsubst σ)
  | .proj e l => .proj (e.tsubst σ) l

theorem FCtx.shift_fsubst (σ : FSubst) (n : Nat) (Γ : List FTy) :
    (FCtx.shift n Γ).map (·.fsubst (σ.lift n)) = FCtx.shift n (Γ.map (·.fsubst σ)) := by
  simp [FCtx.shift, FTy.shift_fsubst_lift]

/-- **Typing is stable under type substitution.** -/
theorem Tm.infer_tsubst :
    ∀ (e : Tm) (σ : FSubst) (Γ : List FTy) (T : FTy), Tm.infer Γ e = some T →
      Tm.infer (Γ.map (·.fsubst σ)) (e.tsubst σ) = some (T.fsubst σ)
  | .var i, σ, Γ, T, h => by
      simp only [Tm.infer, Tm.tsubst, List.getElem?_map] at h ⊢; rw [h]; rfl
  | .lit _, σ, Γ, T, h => by simp only [Tm.infer] at h; cases h; rfl
  | .lam a e, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer (a :: Γ) e with
      | none => rw [he] at h; cases h
      | some B =>
          rw [he] at h; cases h
          have := Tm.infer_tsubst e σ _ _ he
          simp only [List.map_cons] at this
          simp [Tm.infer, Tm.tsubst, this, FTy.fsubst]
  | .app f e, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases hf : Tm.infer Γ f with
      | none => rw [hf] at h; cases h
      | some F =>
        cases he : Tm.infer Γ e with
        | none => rw [hf, he] at h; cases F <;> cases h
        | some A' =>
          rw [hf, he] at h
          cases F with
          | arr A B =>
              simp only at h
              split at h
              · cases h; rename_i hA; subst hA
                have h1 := Tm.infer_tsubst f σ _ _ hf
                have h2 := Tm.infer_tsubst e σ _ _ he
                simp [Tm.infer, Tm.tsubst, h1, h2, FTy.fsubst]
              · cases h
          | _ => cases h
  | .tlam n e, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer (FCtx.shift n Γ) e with
      | none => rw [he] at h; cases h
      | some B =>
          rw [he] at h; cases h
          have := Tm.infer_tsubst e (σ.lift n) _ _ he
          rw [FCtx.shift_fsubst] at this
          simp only [Tm.infer, Tm.tsubst]; rw [this]; rfl
  | .tapp e ts, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some F =>
          rw [he] at h
          cases F with
          | all n b =>
              simp only at h
              split at h
              · cases h; rename_i hl
                have h1 := Tm.infer_tsubst e σ _ _ he
                simp only [Tm.infer, Tm.tsubst, h1, FTy.fsubst, List.length_map, hl, ite_true]
                rw [← hl, FTy.fsubst_lift_inst]
              · cases h
          | _ => cases h
  | .pack ts e b, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some A =>
          rw [he] at h
          simp only at h
          split at h
          · cases h; rename_i hA
            have h1 := Tm.infer_tsubst e σ _ _ he
            simp only [Tm.infer, Tm.tsubst, h1, List.length_map]
            rw [FTy.fsubst_lift_inst, ← hA]
            simp [FTy.fsubst]
          · cases h
  | .unpack n e₁ e₂, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e₁ with
      | none => rw [he] at h; cases h
      | some F =>
          rw [he] at h
          cases F with
          | ex m b =>
              simp only at h
              split at h
              · rename_i hm; subst hm
                cases h2 : Tm.infer (b :: FCtx.shift m Γ) e₂ with
                | none => rw [h2] at h; cases h
                | some C =>
                    rw [h2] at h
                    simp only [Option.bind_some] at h
                    have hC := FTy.eq_of_unshift h
                    have h1 := Tm.infer_tsubst e₁ σ _ _ he
                    have h2' := Tm.infer_tsubst e₂ (σ.lift m) _ _ h2
                    simp only [List.map_cons, FCtx.shift_fsubst] at h2'
                    simp only [Tm.infer, Tm.tsubst, h1, FTy.fsubst, ite_true, h2', Option.bind_some]
                    rw [hC, FTy.shift_fsubst_lift, FTy.unshift_shift]
              · cases h
          | _ => cases h
  | .rnil, σ, Γ, T, h => by simp only [Tm.infer] at h; cases h; rfl
  | .rcons l e r, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some A =>
        cases hr : Tm.infer Γ r with
        | none => rw [he, hr] at h; cases h
        | some R =>
          rw [he, hr] at h; cases h
          have h1 := Tm.infer_tsubst e σ _ _ he
          have h2 := Tm.infer_tsubst r σ _ _ hr
          simp [Tm.infer, Tm.tsubst, h1, h2, FTy.fsubst]
  | .proj e l, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some R =>
          rw [he] at h
          simp only [Option.bind_some] at h
          have h1 := Tm.infer_tsubst e σ _ _ he
          simp [Tm.infer, Tm.tsubst, h1, FTy.lookup_fsubst σ l R _ h]

/-! ## Weakening by a term variable -/

/-- Insert a term variable at position `c`. -/
def Tm.wk (c : Nat) : Tm → Tm
  | .var i => .var (if i < c then i else i + 1)
  | .lit k => .lit k
  | .lam a e => .lam a (e.wk (c + 1))
  | .app f e => .app (f.wk c) (e.wk c)
  | .tlam n e => .tlam n (e.wk c)
  | .tapp e ts => .tapp (e.wk c) ts
  | .pack ts e b => .pack ts (e.wk c) b
  | .unpack n e₁ e₂ => .unpack n (e₁.wk c) (e₂.wk (c + 1))
  | .rnil => .rnil
  | .rcons l e r => .rcons l (e.wk c) (r.wk c)
  | .proj e l => .proj (e.wk c) l

theorem List.getElem?_insertIdx_wk {α} (Γ : List α) (c : Nat) (A : α) (hc : c ≤ Γ.length) (i : Nat) :
    (Γ.take c ++ A :: Γ.drop c)[if i < c then i else i + 1]? = Γ[i]? := by
  split
  · rename_i hi
    rw [List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_take]; simp [hi]
  · rename_i hi
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, show min c Γ.length = c by omega]
    rw [show i + 1 - c = (i - c) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
    congr 1; omega

theorem FCtx.shift_insert (m c : Nat) (Γ : List FTy) (A : FTy) :
    FCtx.shift m (Γ.take c ++ A :: Γ.drop c) =
      (FCtx.shift m Γ).take c ++ A.shift m :: (FCtx.shift m Γ).drop c := by
  simp [FCtx.shift, List.map_take, List.map_drop]

/-- **Weakening**: inserting a term variable (of any type) at position `c ≤ |Γ|`. -/
theorem Tm.infer_wk :
    ∀ (e : Tm) (Γ : List FTy) (c : Nat) (A : FTy) (T : FTy), c ≤ Γ.length →
      Tm.infer Γ e = some T → Tm.infer (Γ.take c ++ A :: Γ.drop c) (e.wk c) = some T
  | .var i, Γ, c, A, T, hc, h => by
      simp only [Tm.infer, Tm.wk] at h ⊢; rw [List.getElem?_insertIdx_wk Γ c A hc]; exact h
  | .lit _, Γ, c, A, T, hc, h => h
  | .lam a e, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer (a :: Γ) e with
      | none => rw [he] at h; cases h
      | some B =>
          rw [he] at h; cases h
          have := Tm.infer_wk e (a :: Γ) (c + 1) A B (by simp; omega) he
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append] at this
          simp [Tm.infer, Tm.wk, this]
  | .app f e, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases hf : Tm.infer Γ f with
      | none => rw [hf] at h; cases h
      | some F =>
        cases he : Tm.infer Γ e with
        | none => rw [hf, he] at h; cases F <;> cases h
        | some A' =>
          rw [hf, he] at h
          have h1 := Tm.infer_wk f Γ c A _ hc hf
          have h2 := Tm.infer_wk e Γ c A _ hc he
          simp only [Tm.infer, Tm.wk, h1, h2]; exact h
  | .tlam n e, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer (FCtx.shift n Γ) e with
      | none => rw [he] at h; cases h
      | some B =>
          rw [he] at h; cases h
          have := Tm.infer_wk e (FCtx.shift n Γ) c (A.shift n) B (by simp [hc]) he
          simp only [Tm.infer, Tm.wk]; rw [FCtx.shift_insert, this]; rfl
  | .tapp e ts, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some F =>
          rw [he] at h
          have h1 := Tm.infer_wk e Γ c A _ hc he
          simp only [Tm.infer, Tm.wk, h1]; exact h
  | .pack ts e b, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some F =>
          rw [he] at h
          have h1 := Tm.infer_wk e Γ c A _ hc he
          simp only [Tm.infer, Tm.wk, h1]; exact h
  | .unpack n e₁ e₂, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e₁ with
      | none => rw [he] at h; cases h
      | some F =>
          rw [he] at h
          cases F with
          | ex m b =>
              simp only at h
              split at h
              · rename_i hm; subst hm
                cases h2 : Tm.infer (b :: FCtx.shift m Γ) e₂ with
                | none => rw [h2] at h; cases h
                | some C =>
                    rw [h2] at h
                    have h1 := Tm.infer_wk e₁ Γ c A _ hc he
                    have h2' := Tm.infer_wk e₂ (b :: FCtx.shift m Γ) (c + 1) (A.shift m) C
                      (by simp [hc]) h2
                    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append] at h2'
                    simp only [Tm.infer, Tm.wk, h1, ite_true]
                    rw [FCtx.shift_insert, h2']; exact h
              · cases h
          | _ => cases h
  | .rnil, Γ, c, A, T, hc, h => h
  | .rcons l e r, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some B =>
        cases hr : Tm.infer Γ r with
        | none => rw [he, hr] at h; cases h
        | some R =>
          rw [he, hr] at h
          have h1 := Tm.infer_wk e Γ c A _ hc he
          have h2 := Tm.infer_wk r Γ c A _ hc hr
          simp only [Tm.infer, Tm.wk, h1, h2]; exact h
  | .proj e l, Γ, c, A, T, hc, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some R =>
          rw [he] at h
          have h1 := Tm.infer_wk e Γ c A _ hc he
          simp only [Tm.infer, Tm.wk, h1]; exact h

/-- Weakening at the front. -/
theorem Tm.infer_wk0 {e : Tm} {Γ : List FTy} {T : FTy} (A : FTy) (h : Tm.infer Γ e = some T) :
    Tm.infer (A :: Γ) (e.wk 0) = some T := by
  have := Tm.infer_wk e Γ 0 A T (Nat.zero_le _) h
  simpa using this

/-! ## Tests -/

namespace TargetTests

-- Λα. λx:α. x  :  ∀1. α → α
#guard Tm.infer [] (.tlam 1 (.lam (.var 0) (.var 0))) = some (.all 1 (.arr (.var 0) (.var 0)))
-- (Λα. λx:α. x) [int] 3 : int
#guard Tm.infer [] (.app (.tapp (.tlam 1 (.lam (.var 0) (.var 0))) [.int]) (.lit 3)) = some .int
-- pack ⟨int, {x = 3}⟩ as ∃1.{x : α}
#guard Tm.infer [] (.pack [.int] (.rcons "x" (.lit 3) .rnil) (.rcons "x" (.var 0) .rnil)) =
  some (.ex 1 (.rcons "x" (.var 0) .rnil))
-- unpack ⟨1, y⟩ = (that) in y.x  : rejected (α escapes)
#guard Tm.infer []
  (.unpack 1 (.pack [.int] (.rcons "x" (.lit 3) .rnil) (.rcons "x" (.var 0) .rnil))
    (.proj (.var 0) "x")) = none
-- unpack ⟨1, y⟩ = (that) in {}  : {}
#guard Tm.infer []
  (.unpack 1 (.pack [.int] (.rcons "x" (.lit 3) .rnil) (.rcons "x" (.var 0) .rnil)) .rnil) =
  some .rnil

end TargetTests

-- Witnesses may be any type: here a record type, as Layer 2's row witnesses are.
-- (Λα. λx:α. x) [{x : int}]  :  {x : int} → {x : int}
#guard Tm.infer [] (.tapp (.tlam 1 (.lam (.var 0) (.var 0))) [.rcons "x" .int .rnil]) =
  some (.arr (.rcons "x" .int .rnil) (.rcons "x" .int .rnil))
-- An open record `{a : int, ..ρ}` is `{a : int, • : α_ρ}`; instantiating α_ρ with the
-- remainder `{b : int}` gives the nested representation `{a : int, • : {b : int}}`.
#guard Tm.infer [] (.tapp (.tlam 1 (.lam (.rcons "a" .int (.rcons "•" (.var 0) .rnil)) (.var 0)))
    [.rcons "b" .int .rnil]) =
  some (.arr (.rcons "a" .int (.rcons "•" (.rcons "b" .int .rnil) .rnil))
    (.rcons "a" .int (.rcons "•" (.rcons "b" .int .rnil) .rnil)))
-- pack ⟨{b : int}, {a = 1, • = {b = 2}}⟩ as ∃α. {a : int, • : α}   (an abstract row, Layer 2b)
#guard Tm.infer [] (.pack [.rcons "b" .int .rnil]
    (.rcons "a" (.lit 1) (.rcons "•" (.rcons "b" (.lit 2) .rnil) .rnil))
    (.rcons "a" .int (.rcons "•" (.var 0) .rnil))) =
  some (.ex 1 (.rcons "a" .int (.rcons "•" (.var 0) .rnil)))

end RowModules
