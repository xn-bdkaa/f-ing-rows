import RowModules.MatchGenComplete

/-!
# The elaboration target: System F at kind Ω (step 6a)

Every binder of the fragment has kind Ω and functors are generative, so F-ing's Fω target
restricts to System F with

* n-ary `∀ n` / `∃ n` (aligned with `Sig.fct n` and `ASig.ex n`),
* exact record types, written as rows `rnil` / `rcons l T R` (no record subtyping),
* the core types of `Ty`.

Type quantifiers range over core types: every witness in the fragment is a `Ty`. Type
substitution therefore reuses `Subst := Nat → Ty` and `Subst.lift`.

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

/-! ## Terms -/

/-- Witness lists as substitutions (out-of-range indices default to `int`). -/
def Subst.ofList (ts : List Ty) : Subst := fun i => ts.getD i .int

inductive Tm where
  | var : Nat → Tm
  | lit : Int → Tm
  | lam : FTy → Tm → Tm
  | app : Tm → Tm → Tm
  /-- `Λ n. e` -/
  | tlam : Nat → Tm → Tm
  /-- `e [τ̄]` -/
  | tapp : Tm → List Ty → Tm
  /-- `pack ⟨τ̄, e⟩ as ∃|τ̄|. T`; the annotation `T` binds `|τ̄|` variables. -/
  | pack : List Ty → Tm → FTy → Tm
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
          if ts.length = n then some (b.subst (Subst.inst n 0 (Subst.ofList ts))) else none
      | _ => none
  | .pack ts e b =>
      match Tm.infer Γ e with
      | some a =>
          if a = b.subst (Subst.inst ts.length 0 (Subst.ofList ts)) then some (.ex ts.length b)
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

theorem infer_tapp {Γ : List FTy} {n : Nat} {B : FTy} {e : Tm} {ts : List Ty}
    (h : infer Γ e = some (.all n B)) (hl : ts.length = n) :
    infer Γ (.tapp e ts) = some (B.subst (Subst.inst n 0 (Subst.ofList ts))) := by
  simp [infer, h, hl]

theorem infer_pack {Γ : List FTy} {A B : FTy} {e : Tm} {ts : List Ty}
    (h : infer Γ e = some A) (hA : A = B.subst (Subst.inst ts.length 0 (Subst.ofList ts))) :
    infer Γ (.pack ts e B) = some (.ex ts.length B) := by
  simp [infer, h, hA]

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

def Tm.tsubst (σ : Subst) : Tm → Tm
  | .var i => .var i
  | .lit k => .lit k
  | .lam a e => .lam (a.subst σ) (e.tsubst σ)
  | .app f e => .app (f.tsubst σ) (e.tsubst σ)
  | .tlam n e => .tlam n (e.tsubst (σ.lift n))
  | .tapp e ts => .tapp (e.tsubst σ) (ts.map (·.subst σ))
  | .pack ts e b => .pack (ts.map (·.subst σ)) (e.tsubst σ) (b.subst (σ.lift ts.length))
  | .unpack n e₁ e₂ => .unpack n (e₁.tsubst σ) (e₂.tsubst (σ.lift n))
  | .rnil => .rnil
  | .rcons l e r => .rcons l (e.tsubst σ) (r.tsubst σ)
  | .proj e l => .proj (e.tsubst σ) l

theorem Subst.ofList_map (σ : Subst) (ts : List Ty) (j : Nat) :
    Subst.ofList (ts.map (·.subst σ)) j = (Subst.ofList ts j).subst σ := by
  simp only [Subst.ofList, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ts[j]? <;> rfl

/-- Instantiating after substituting under the binder = substituting after instantiating. -/
theorem FTy.subst_lift_inst0 (σ : Subst) (n : Nat) (ts : List Ty) (b : FTy) :
    (b.subst (σ.lift n)).subst (Subst.inst n 0 (Subst.ofList (ts.map (·.subst σ)))) =
      (b.subst (Subst.inst n 0 (Subst.ofList ts))).subst σ := by
  rw [FTy.subst_comp, FTy.subst_comp]
  apply FTy.subst_ext; intro i
  have h := Subst.lift_inst σ n 0 (Subst.ofList ts) i
  rw [Subst.comp, Subst.comp] at h ⊢
  have e1 : ∀ j, Subst.inst n 0 (Subst.ofList (ts.map (·.subst σ))) j =
      Subst.inst n 0 (fun j => (Subst.ofList ts j).subst (σ.lift 0)) j := by
    intro j; simp only [Subst.inst]; split
    · rw [Subst.ofList_map]; exact Ty.subst_ext (fun k => (Subst.lift_zero σ k).symm) _
    · rfl
  rw [Ty.subst_ext e1, h, Ty.subst_ext (Subst.lift_zero σ)]

theorem FCtx.shift_subst (σ : Subst) (n : Nat) (Γ : List FTy) :
    (FCtx.shift n Γ).map (·.subst (σ.lift n)) = FCtx.shift n (Γ.map (·.subst σ)) := by
  simp [FCtx.shift, FTy.shift_subst_lift]

/-- **Typing is stable under type substitution.** -/
theorem Tm.infer_tsubst :
    ∀ (e : Tm) (σ : Subst) (Γ : List FTy) (T : FTy), Tm.infer Γ e = some T →
      Tm.infer (Γ.map (·.subst σ)) (e.tsubst σ) = some (T.subst σ)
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
          simp [Tm.infer, Tm.tsubst, this, FTy.subst]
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
                simp [Tm.infer, Tm.tsubst, h1, h2, FTy.subst]
              · cases h
          | _ => cases h
  | .tlam n e, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer (FCtx.shift n Γ) e with
      | none => rw [he] at h; cases h
      | some B =>
          rw [he] at h; cases h
          have := Tm.infer_tsubst e (σ.lift n) _ _ he
          rw [FCtx.shift_subst] at this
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
                simp only [Tm.infer, Tm.tsubst, h1, FTy.subst, List.length_map, hl, ite_true]
                rw [← hl, FTy.subst_lift_inst0]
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
            rw [FTy.subst_lift_inst0, ← hA]
            simp [FTy.subst]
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
                    simp only [List.map_cons, FCtx.shift_subst] at h2'
                    simp only [Tm.infer, Tm.tsubst, h1, FTy.subst, ite_true, h2', Option.bind_some]
                    rw [hC, FTy.shift_subst_lift, FTy.unshift_shift]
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
          simp [Tm.infer, Tm.tsubst, h1, h2, FTy.subst]
  | .proj e l, σ, Γ, T, h => by
      simp only [Tm.infer] at h
      cases he : Tm.infer Γ e with
      | none => rw [he] at h; cases h
      | some R =>
          rw [he] at h
          simp only [Option.bind_some] at h
          have h1 := Tm.infer_tsubst e σ _ _ he
          simp [Tm.infer, Tm.tsubst, h1, FTy.lookup_subst, h]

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

end RowModules
