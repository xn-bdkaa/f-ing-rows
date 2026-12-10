import RowModules.Syntax

/-!
# Parallel substitution on types and signatures

Core types are binder-free, so substitution on `Ty` needs no lifting.
Signature binders (`∃ n` and `∀ n`) are handled by `Subst.lift σ n`, which keeps
the first `n` indices and shifts everything coming from `σ` past them.
-/

namespace RowModules

abbrev Subst := Nat → Ty

namespace Ty

def rename (f : Nat → Nat) : Ty → Ty
  | .var i => .var (f i)
  | .int => .int
  | .base b => .base b
  | .arr a b => .arr (a.rename f) (b.rename f)

def shift (k : Nat) (t : Ty) : Ty := t.rename (· + k)

def subst (σ : Subst) : Ty → Ty
  | .var i => σ i
  | .int => .int
  | .base b => .base b
  | .arr a b => .arr (a.subst σ) (b.subst σ)

theorem subst_var (t : Ty) : t.subst Ty.var = t := by
  induction t with
  | var => rfl
  | int => rfl
  | base => rfl
  | arr a b iha ihb => simp [subst, iha, ihb]

theorem subst_ext {σ τ : Subst} (h : ∀ i, σ i = τ i) (t : Ty) : t.subst σ = t.subst τ := by
  induction t with
  | var i => simp [subst, h]
  | int => rfl
  | base => rfl
  | arr a b iha ihb => simp [subst, iha, ihb]

end Ty

namespace Subst

/-- Go under a binder of arity `n`. -/
def lift (σ : Subst) (n : Nat) : Subst :=
  fun i => if i < n then .var i else (σ (i - n)).shift n

/-- `inst n m ts`: instantiate the `n` innermost variables with `ts`, and move the
outer context from depth 0 to depth `m` (i.e. shift the remaining variables by `m`
after removing the `n` binders). Used by matching: the target `∃ n. Σ'` lives in Γ,
the source lives in Γ extended with `m` fresh variables. -/
def inst (n m : Nat) (ts : Nat → Ty) : Subst :=
  fun i => if i < n then ts i else .var (i - n + m)

theorem lift_var (n : Nat) (i : Nat) : lift Ty.var n i = .var i := by
  unfold lift
  split
  · rfl
  · simp [Ty.shift, Ty.rename]; omega

theorem inst_var (n : Nat) (i : Nat) : inst n n Ty.var i = .var i := by
  unfold inst
  split
  · rfl
  · simp; omega

end Subst

mutual
  def Sig.subst (σ : Subst) : Sig → Sig
    | .val t => .val (t.subst σ)
    | .typ t => .typ (t.subst σ)
    | .sig x => .sig (x.subst σ)
    | .str r => .str (r.subst σ)
    | .fct n s x => .fct n (s.subst (σ.lift n)) (x.subst (σ.lift n))
  def ASig.subst (σ : Subst) : ASig → ASig
    | .ex n s => .ex n (s.subst (σ.lift n))
  def Fields.subst (σ : Subst) : Fields → Fields
    | .nil => .nil
    | .cons l s r => .cons l (s.subst σ) (r.subst σ)
end

/-- Lifting respects pointwise equality of substitutions. -/
theorem Subst.lift_ext {σ τ : Subst} (h : ∀ i, σ i = τ i) (n : Nat) :
    ∀ i, σ.lift n i = τ.lift n i := by
  intro i; unfold Subst.lift; split <;> simp [h]

mutual
  theorem Sig.subst_ext {σ τ : Subst} (h : ∀ i, σ i = τ i) : ∀ s : Sig, s.subst σ = s.subst τ
    | .val t => by simp [Sig.subst, Ty.subst_ext h]
    | .typ t => by simp [Sig.subst, Ty.subst_ext h]
    | .sig x => by simp [Sig.subst, ASig.subst_ext h x]
    | .str r => by simp [Sig.subst, Fields.subst_ext h r]
    | .fct n s x => by
        simp [Sig.subst, Sig.subst_ext (Subst.lift_ext h n) s, ASig.subst_ext (Subst.lift_ext h n) x]
  theorem ASig.subst_ext {σ τ : Subst} (h : ∀ i, σ i = τ i) : ∀ x : ASig, x.subst σ = x.subst τ
    | .ex n s => by simp [ASig.subst, Sig.subst_ext (Subst.lift_ext h n) s]
  theorem Fields.subst_ext {σ τ : Subst} (h : ∀ i, σ i = τ i) : ∀ r : Fields, r.subst σ = r.subst τ
    | .nil => rfl
    | .cons l s r => by simp [Fields.subst, Sig.subst_ext h s, Fields.subst_ext h r]
end

mutual
  theorem Sig.subst_var : ∀ s : Sig, s.subst Ty.var = s
    | .val t => by simp [Sig.subst, Ty.subst_var]
    | .typ t => by simp [Sig.subst, Ty.subst_var]
    | .sig x => by simp [Sig.subst, ASig.subst_var x]
    | .str r => by simp [Sig.subst, Fields.subst_var r]
    | .fct n s x => by
        simp only [Sig.subst]
        rw [Sig.subst_ext (Subst.lift_var n) s, ASig.subst_ext (Subst.lift_var n) x,
          Sig.subst_var s, ASig.subst_var x]
  theorem ASig.subst_var : ∀ x : ASig, x.subst Ty.var = x
    | .ex n s => by
        simp only [ASig.subst]
        rw [Sig.subst_ext (Subst.lift_var n) s, Sig.subst_var s]
  theorem Fields.subst_var : ∀ r : Fields, r.subst Ty.var = r
    | .nil => rfl
    | .cons l s r => by simp [Fields.subst, Sig.subst_var s, Fields.subst_var r]
end

/-- Instantiating `n` binders with themselves, keeping depth `n`, is the identity. -/
theorem Sig.subst_inst_self (n : Nat) (s : Sig) : s.subst (Subst.inst n n Ty.var) = s := by
  rw [Sig.subst_ext (Subst.inst_var n) s, Sig.subst_var]

theorem ASig.subst_inst_self (n : Nat) (x : ASig) : x.subst (Subst.inst n n Ty.var) = x := by
  rw [ASig.subst_ext (Subst.inst_var n) x, ASig.subst_var]

end RowModules
