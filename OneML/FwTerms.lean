import OneML.FwTypes

/-!
# The target with type constructors: terms, and type safety

As `RowModules/Target.lean` and `RowModules/TargetSafety.lean`, from which it is adapted. The only new thing is
what type application and packages take: constructors `λᾱ. τ`, with plain types as the case of no parameters.

* `Tm.infer`: the type checker. Types are compared by plain equality.
* `Tm.infer_tsubst`: typing is stable under filling in types and constructors.
* `type_safety`: a closed well-typed term never gets stuck.
-/

namespace OneML.Fw

/-! ## Terms -/

inductive Tm where
  | var : Nat → Tm
  | lit : Int → Tm
  | lam : FTy → Tm → Tm
  | app : Tm → Tm → Tm
  /-- `Λ n. e` -/
  | tlam : Nat → Tm → Tm
  /-- `e [τ̄]`, with constructors τ̄ -/
  | tapp : Tm → List Con → Tm
  /-- `pack ⟨τ̄, e⟩ as ∃|τ̄|. T`; the annotation `T` binds `|τ̄|` variables. -/
  | pack : List Con → Tm → FTy → Tm
  /-- `unpack ⟨n, x⟩ = e₁ in e₂`: binds `n` type variables and term variable 0 in `e₂`. -/
  | unpack : Nat → Tm → Tm → Tm
  /-- The empty record. -/
  | rnil : Tm
  /-- `{l = e, r}` -/
  | rcons : Label → Tm → Tm → Tm
  | proj : Tm → Label → Tm
  /-- `roll e : (μβ. λᾱ. b) τ̄`, from its unfolding. -/
  | roll : Nat → FTy → FTys → Tm → Tm
  | unroll : Tm → Tm
  /-- `l e : ⟨r⟩` -/
  | inj : Label → Tm → FTy → Tm
  /-- `case e of h : t`, where `h` is a record with one function for each alternative. -/
  | case_ : Tm → Tm → FTy → Tm
  /-- `fix x : t. e` -/
  | fix : FTy → Tm → Tm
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
          if ts.length = n then some (b.subst (FSub.inst n ts)) else none
      | _ => none
  | .pack ts e b =>
      match Tm.infer Γ e with
      | some a =>
          if a = b.subst (FSub.inst ts.length ts) then some (.ex ts.length b)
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
  | .roll n b as e =>
      match Tm.infer Γ e with
      | some a => if a = .unfold n b as then some (.mu n b as) else none
      | none => none
  | .unroll e =>
      match Tm.infer Γ e with
      | some (.mu n b as) => some (.unfold n b as)
      | _ => none
  | .inj l e r =>
      match Tm.infer Γ e, r.lookup l with
      | some a, some a' => if a = a' ∧ r.closed then some (.sum r) else none
      | _, _ => none
  | .case_ e h t =>
      match Tm.infer Γ e, Tm.infer Γ h with
      | some (.sum r), some b => if b = r.handlers t ∧ r.closed then some t else none
      | _, _ => none
  | .fix t e => if Tm.infer (t :: Γ) e = some t then some t else none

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

theorem infer_tapp {Γ : List FTy} {n : Nat} {B : FTy} {e : Tm} {ts : List Con}
    (h : infer Γ e = some (.all n B)) (hl : ts.length = n) :
    infer Γ (.tapp e ts) = some (B.subst (FSub.inst n ts)) := by
  simp [infer, h, hl]

theorem infer_pack {Γ : List FTy} {A B : FTy} {e : Tm} {ts : List Con}
    (h : infer Γ e = some A) (hA : A = B.subst (FSub.inst ts.length ts)) :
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

theorem infer_roll {Γ : List FTy} {n : Nat} {b : FTy} {as : FTys} {e : Tm}
    (h : infer Γ e = some (.unfold n b as)) : infer Γ (.roll n b as e) = some (.mu n b as) := by simp [infer, h]

theorem infer_unroll {Γ : List FTy} {n : Nat} {b : FTy} {as : FTys} {e : Tm}
    (h : infer Γ e = some (.mu n b as)) : infer Γ (.unroll e) = some (.unfold n b as) := by simp [infer, h]

theorem inv_roll {Γ : List FTy} {n : Nat} {b : FTy} {as : FTys} {e : Tm} {T : FTy}
    (h : infer Γ (.roll n b as e) = some T) : infer Γ e = some (.unfold n b as) ∧ T = .mu n b as := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some A =>
    simp only [he] at h
    split at h
    · rename_i hA; cases h; exact ⟨by rw [hA], rfl⟩
    · cases h

theorem inv_unroll {Γ : List FTy} {e : Tm} {T : FTy} (h : infer Γ (.unroll e) = some T) :
    ∃ n b as, infer Γ e = some (.mu n b as) ∧ T = .unfold n b as := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some A => cases A <;> simp only [he, reduceCtorEq, Option.some.injEq] at h; exact ⟨_, _, _, rfl, h.symm⟩

theorem infer_inj {Γ : List FTy} {l : Label} {e : Tm} {r a : FTy} (he : infer Γ e = some a) (hl : r.lookup l = some a)
    (hc : r.closed = true) : infer Γ (.inj l e r) = some (.sum r) := by simp [infer, he, hl, hc]

theorem infer_case {Γ : List FTy} {e h : Tm} {r t : FTy} (he : infer Γ e = some (.sum r))
    (hh : infer Γ h = some (r.handlers t)) (hc : r.closed = true) : infer Γ (.case_ e h t) = some t := by
  simp [infer, he, hh, hc]

theorem infer_fix {Γ : List FTy} {e : Tm} {t : FTy} (he : infer (t :: Γ) e = some t) : infer Γ (.fix t e) = some t := by
  simp [infer, he]

theorem inv_inj {Γ : List FTy} {l : Label} {e : Tm} {r T : FTy} (h : infer Γ (.inj l e r) = some T) :
    ∃ a, infer Γ e = some a ∧ r.lookup l = some a ∧ r.closed = true ∧ T = .sum r := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some a =>
    cases hl : r.lookup l with
    | none => simp [he, hl] at h
    | some a' =>
      simp only [he, hl] at h
      split at h
      · rename_i e; cases h; exact ⟨a, rfl, by rw [e.1], e.2, rfl⟩
      · cases h

theorem inv_case {Γ : List FTy} {e k : Tm} {t T : FTy} (h : infer Γ (.case_ e k t) = some T) :
    ∃ r, infer Γ e = some (.sum r) ∧ infer Γ k = some (r.handlers t) ∧ r.closed = true ∧ T = t := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some A =>
    cases hk : infer Γ k with
    | none => cases A <;> simp [he, hk] at h
    | some B =>
      cases A with
      | sum r =>
        simp only [he, hk] at h
        split at h
        · rename_i e; cases h; exact ⟨r, rfl, by rw [e.1], e.2, rfl⟩
        · cases h
      | _ => simp [he, hk] at h

theorem inv_fix {Γ : List FTy} {e : Tm} {t T : FTy} (h : infer Γ (.fix t e) = some T) :
    infer (t :: Γ) e = some t ∧ T = t := by
  simp only [infer] at h
  split at h
  · rename_i he; cases h; exact ⟨he, rfl⟩
  · cases h

end Tm

/-! ## Type substitution on terms -/

def Tm.tsubst (σ : FSub) : Tm → Tm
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
  | .roll n b as e => .roll n (b.subst (σ.lift (n + 1))) (as.subst σ) (e.tsubst σ)
  | .unroll e => .unroll (e.tsubst σ)
  | .inj l e r => .inj l (e.tsubst σ) (r.subst σ)
  | .case_ e h t => .case_ (e.tsubst σ) (h.tsubst σ) (t.subst σ)
  | .fix t e => .fix (t.subst σ) (e.tsubst σ)

theorem FCtx.shift_fsubst (σ : FSub) (n : Nat) (Γ : List FTy) :
    (FCtx.shift n Γ).map (·.subst (σ.lift n)) = FCtx.shift n (Γ.map (·.subst σ)) := by
  simp [FCtx.shift, FTy.shift_subst]

/-- **Typing is stable under type substitution.** -/
theorem Tm.infer_tsubst :
    ∀ (e : Tm) (σ : FSub) (Γ : List FTy) (T : FTy), Tm.infer Γ e = some T →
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
                simp only [Tm.infer, Tm.tsubst, h1, FTy.subst, List.length_map, hl, ite_true]
                rw [← hl, FTy.subst_lift_inst]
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
            rw [FTy.subst_lift_inst, ← hA]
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
                    simp only [List.map_cons, FCtx.shift_fsubst] at h2'
                    simp only [Tm.infer, Tm.tsubst, h1, FTy.subst, ite_true, h2', Option.bind_some]
                    rw [hC, FTy.shift_subst, FTy.unshift_shift]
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
          simp [Tm.infer, Tm.tsubst, h1, FTy.lookup_subst σ l h]
  | .roll n b as e, σ, Γ, T, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_roll h
      exact Tm.infer_roll (by rw [Tm.infer_tsubst e σ _ _ he, FTy.unfold_subst])
  | .unroll e, σ, Γ, T, h => by
      obtain ⟨n, b, as, he, rfl⟩ := Tm.inv_unroll h
      rw [FTy.unfold_subst]
      exact Tm.infer_unroll (Tm.infer_tsubst e σ _ _ he)
  | .inj l e r, σ, Γ, T, h => by
      obtain ⟨a, he, hl, hc, rfl⟩ := Tm.inv_inj h
      exact Tm.infer_inj (Tm.infer_tsubst e σ _ _ he) (FTy.lookup_subst σ l hl) (FTy.closed_subst σ hc)
  | .case_ e k t, σ, Γ, T, h => by
      obtain ⟨r, he, hk, hc, rfl⟩ := Tm.inv_case h
      exact Tm.infer_case (r := r.subst σ) (Tm.infer_tsubst e σ _ _ he)
        (by rw [← FTy.handlers_subst σ _ hc]; exact Tm.infer_tsubst k σ _ _ hk) (FTy.closed_subst σ hc)
  | .fix t e, σ, Γ, T, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_fix h
      exact Tm.infer_fix (Tm.infer_tsubst e σ _ _ he)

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
  | .roll n b as e => .roll n b as (e.wk c)
  | .unroll e => .unroll (e.wk c)
  | .inj l e r => .inj l (e.wk c) r
  | .case_ e h t => .case_ (e.wk c) (h.wk c) t
  | .fix t e => .fix t (e.wk (c + 1))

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
  | .roll n b as e, Γ, c, A, T, hc, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_roll h
      exact Tm.infer_roll (Tm.infer_wk e Γ c A _ hc he)
  | .unroll e, Γ, c, A, T, hc, h => by
      obtain ⟨n, b, as, he, rfl⟩ := Tm.inv_unroll h
      exact Tm.infer_unroll (Tm.infer_wk e Γ c A _ hc he)
  | .inj l e r, Γ, c, A, T, hc, h => by
      obtain ⟨a, he, hl, hr, rfl⟩ := Tm.inv_inj h
      exact Tm.infer_inj (Tm.infer_wk e Γ c A _ hc he) hl hr
  | .case_ e k t, Γ, c, A, T, hc, h => by
      obtain ⟨r, he, hk, hr, rfl⟩ := Tm.inv_case h
      exact Tm.infer_case (Tm.infer_wk e Γ c A _ hc he) (Tm.infer_wk k Γ c A _ hc hk) hr
  | .fix t e, Γ, c, A, T, hc, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_fix h
      have := Tm.infer_wk e (T :: Γ) (c + 1) A T (by simp; omega) he
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append] at this
      exact Tm.infer_fix this

/-- Weakening at the front. -/
theorem Tm.infer_wk0 {e : Tm} {Γ : List FTy} {T : FTy} (A : FTy) (h : Tm.infer Γ e = some T) :
    Tm.infer (A :: Γ) (e.wk 0) = some T := by
  have := Tm.infer_wk e Γ 0 A T (Nat.zero_le _) h
  simpa using this


/-! ## Values -/

inductive Value : Tm → Prop
  | lit (k : Int) : Value (.lit k)
  | lam (A : FTy) (e : Tm) : Value (.lam A e)
  | tlam (n : Nat) (e : Tm) : Value (.tlam n e)
  | pack (ts : List Con) {v : Tm} (B : FTy) : Value v → Value (.pack ts v B)
  | rnil : Value .rnil
  | rcons (l : Label) {v r : Tm} : Value v → Value r → Value (.rcons l v r)
  | roll (n : Nat) (b : FTy) (as : FTys) {v : Tm} : Value v → Value (.roll n b as v)
  | inj (l : Label) {v : Tm} (r : FTy) : Value v → Value (.inj l v r)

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
  | roll => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT
  | inj => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT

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
  | roll => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT
  | inj => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT

theorem Value.pack_of_typed {Γ : List FTy} {v : Tm} {n : Nat} {B : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.ex n B)) :
    ∃ ts w, v = .pack ts w B ∧ ts.length = n ∧ Value w ∧
      Tm.infer Γ w = some (B.subst (FSub.inst n ts)) := by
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
  | roll => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT
  | inj => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT

/-! ## Substitution -/

/-- Shift the free type variables of a term by `n` (going under `n` type binders). -/
def Tm.tshift (n : Nat) (e : Tm) : Tm := e.tsubst (fun i => .ren (i + n))

/-- Replace term variable `j` by `v` (removing it); `v` lives in the resulting context. -/
def Tm.subst : Tm → Nat → Tm → Tm
  | .var i, j, v => if i < j then .var i else if i = j then v else .var (i - 1)
  | .lit k, _, _ => .lit k
  | .lam a e, j, v => .lam a (e.subst (j + 1) (v.wk 0))
  | .app f e, j, v => .app (f.subst j v) (e.subst j v)
  | .tlam n e, j, v => .tlam n (e.subst j (v.tshift n))
  | .tapp e ts, j, v => .tapp (e.subst j v) ts
  | .pack ts e b, j, v => .pack ts (e.subst j v) b
  | .unpack n e₁ e₂, j, v => .unpack n (e₁.subst j v) (e₂.subst (j + 1) ((v.tshift n).wk 0))
  | .rnil, _, _ => .rnil
  | .rcons l e r, j, v => .rcons l (e.subst j v) (r.subst j v)
  | .proj e l, j, v => .proj (e.subst j v) l
  | .roll n b as e, j, v => .roll n b as (e.subst j v)
  | .unroll e, j, v => .unroll (e.subst j v)
  | .inj l e r, j, v => .inj l (e.subst j v) r
  | .case_ e h t, j, v => .case_ (e.subst j v) (h.subst j v) t
  | .fix t e, j, v => .fix t (e.subst (j + 1) (v.wk 0))

/-! ## Inversion of the typing rules -/

namespace Tm

theorem inv_lam {Γ : List FTy} {a : FTy} {e : Tm} {T : FTy} (h : infer Γ (.lam a e) = some T) :
    ∃ B, infer (a :: Γ) e = some B ∧ T = .arr a B := by
  simp only [infer] at h
  cases he : infer (a :: Γ) e with
  | none => simp [he] at h
  | some B => simp only [he, Option.map_some, Option.some.injEq] at h; exact ⟨B, rfl, h.symm⟩

theorem inv_app {Γ : List FTy} {f e : Tm} {T : FTy} (h : infer Γ (.app f e) = some T) :
    ∃ A, infer Γ f = some (.arr A T) ∧ infer Γ e = some A := by
  simp only [infer] at h
  cases hf : infer Γ f with
  | none => simp [hf] at h
  | some F =>
    cases he : infer Γ e with
    | none => cases F <;> simp [hf, he] at h
    | some A' =>
      cases F with
      | arr a b =>
        simp only [hf, he] at h
        split at h
        · rename_i hA; cases h; subst hA; exact ⟨A', rfl, rfl⟩
        · cases h
      | _ => simp [hf, he] at h

theorem inv_tlam {Γ : List FTy} {n : Nat} {e : Tm} {T : FTy} (h : infer Γ (.tlam n e) = some T) :
    ∃ B, infer (FCtx.shift n Γ) e = some B ∧ T = .all n B := by
  simp only [infer] at h
  cases he : infer (FCtx.shift n Γ) e with
  | none => simp [he] at h
  | some B => simp only [he, Option.map_some, Option.some.injEq] at h; exact ⟨B, rfl, h.symm⟩

theorem inv_tapp {Γ : List FTy} {e : Tm} {ts : List Con} {T : FTy}
    (h : infer Γ (.tapp e ts) = some T) :
    ∃ n B, infer Γ e = some (.all n B) ∧ ts.length = n ∧
      T = B.subst (FSub.inst n ts) := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some E =>
    cases E with
    | all n B =>
      simp only [he] at h
      split at h
      · rename_i hl; cases h; exact ⟨n, B, rfl, hl, rfl⟩
      · cases h
    | _ => simp [he] at h

theorem inv_pack {Γ : List FTy} {ts : List Con} {e : Tm} {b T : FTy}
    (h : infer Γ (.pack ts e b) = some T) :
    infer Γ e = some (b.subst (FSub.inst ts.length ts)) ∧
      T = .ex ts.length b := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some A =>
    simp only [he] at h
    split at h
    · rename_i hA; cases h; exact ⟨by rw [hA], rfl⟩
    · cases h

theorem inv_unpack {Γ : List FTy} {n : Nat} {e₁ e₂ : Tm} {T : FTy}
    (h : infer Γ (.unpack n e₁ e₂) = some T) :
    ∃ b C, infer Γ e₁ = some (.ex n b) ∧ infer (b :: FCtx.shift n Γ) e₂ = some C ∧
      C.unshift n = some T := by
  simp only [infer] at h
  cases he : infer Γ e₁ with
  | none => simp [he] at h
  | some E =>
    cases E with
    | ex m b =>
      simp only [he] at h
      split at h
      · rename_i hm; subst hm
        cases h₂ : infer (b :: FCtx.shift m Γ) e₂ with
        | none => simp [h₂] at h
        | some C => simp only [h₂, Option.bind_some] at h; exact ⟨b, C, rfl, h₂, h⟩
      · cases h
    | _ => simp [he] at h

theorem inv_rcons {Γ : List FTy} {l : Label} {e r : Tm} {T : FTy}
    (h : infer Γ (.rcons l e r) = some T) :
    ∃ A R, infer Γ e = some A ∧ infer Γ r = some R ∧ T = .rcons l A R := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some A =>
    cases hr : infer Γ r with
    | none => simp [he, hr] at h
    | some R => simp only [he, hr, Option.some.injEq] at h; exact ⟨A, R, rfl, rfl, h.symm⟩

theorem inv_proj {Γ : List FTy} {e : Tm} {l : Label} {T : FTy}
    (h : infer Γ (.proj e l) = some T) : ∃ R, infer Γ e = some R ∧ R.lookup l = some T := by
  simp only [infer] at h
  cases he : infer Γ e with
  | none => simp [he] at h
  | some R => simp only [he, Option.bind_some] at h; exact ⟨R, rfl, h⟩

end Tm

/-! ## The substitution lemma -/

theorem FCtx.shift_eq_map (n : Nat) (Γ : List FTy) :
    Γ.map (·.subst (fun i => .ren (i + n))) = FCtx.shift n Γ := by
  simp [FCtx.shift, FTy.shift, FTy.subst_ren (· + n)]

theorem Tm.infer_tshift {Γ : List FTy} {v : Tm} {A : FTy} (n : Nat) (h : Tm.infer Γ v = some A) :
    Tm.infer (FCtx.shift n Γ) (v.tshift n) = some (A.shift n) := by
  have := Tm.infer_tsubst v (fun i => .ren (i + n)) Γ A h
  rwa [FCtx.shift_eq_map, FTy.subst_ren (· + n)] at this

/-- **Substitution**: replacing a variable of type A by a term of type A keeps the type. -/
theorem Tm.infer_subst : ∀ (e : Tm) (Γ₁ Γ₂ : List FTy) (A : FTy) (v : Tm) (T : FTy),
    Tm.infer (Γ₁ ++ Γ₂) v = some A → Tm.infer (Γ₁ ++ A :: Γ₂) e = some T →
      Tm.infer (Γ₁ ++ Γ₂) (e.subst Γ₁.length v) = some T
  | .var i, Γ₁, Γ₂, A, v, T, hv, h => by
      simp only [Tm.infer] at h
      simp only [Tm.subst]
      by_cases h₁ : i < Γ₁.length
      · rw [ite_eq_left h₁]
        rw [List.getElem?_append_left h₁] at h
        simp only [Tm.infer]; rw [List.getElem?_append_left h₁]; exact h
      · rw [ite_eq_right h₁]
        by_cases h₂ : i = Γ₁.length
        · rw [ite_eq_left h₂]; subst h₂
          rw [List.getElem?_append_right (Nat.le_refl _)] at h
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
          rw [← h]; exact hv
        · rw [ite_eq_right h₂]
          rw [List.getElem?_append_right (by omega),
            show i - Γ₁.length = (i - 1 - Γ₁.length) + 1 by omega, List.getElem?_cons_succ] at h
          simp only [Tm.infer]
          rw [List.getElem?_append_right (by omega)]; exact h
  | .lit _, _, _, _, _, _, _, h => h
  | .lam a e, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨B, hB, rfl⟩ := Tm.inv_lam h
      have := Tm.infer_subst e (a :: Γ₁) Γ₂ A (v.wk 0) B (Tm.infer_wk0 a hv) hB
      exact Tm.infer_lam this
  | .app f e, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨B, hf, he⟩ := Tm.inv_app h
      exact Tm.infer_app (Tm.infer_subst f Γ₁ Γ₂ A v _ hv hf) (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he)
  | .tlam n e, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨B, hB, rfl⟩ := Tm.inv_tlam h
      have hv' := Tm.infer_tshift n hv
      simp only [FCtx.shift, List.map_append, List.map_cons] at hB hv'
      have := Tm.infer_subst e (FCtx.shift n Γ₁) (FCtx.shift n Γ₂) (A.shift n) (v.tshift n) B hv' hB
      simp only [FCtx.shift, List.length_map] at this
      refine Tm.infer_tlam ?_
      simp only [FCtx.shift, List.map_append]
      exact this
  | .tapp e ts, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨n, B, he, hl, rfl⟩ := Tm.inv_tapp h
      exact Tm.infer_tapp (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) hl
  | .pack ts e b, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_pack h
      exact Tm.infer_pack (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) rfl
  | .unpack n e₁ e₂, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨b, C, h₁, h₂, hC⟩ := Tm.inv_unpack h
      have hv' := Tm.infer_wk0 b (Tm.infer_tshift n hv)
      simp only [FCtx.shift, List.map_append, List.map_cons] at h₂ hv'
      have := Tm.infer_subst e₂ (b :: FCtx.shift n Γ₁) (FCtx.shift n Γ₂) (A.shift n)
        ((v.tshift n).wk 0) C hv' h₂
      simp only [FCtx.shift, List.length_map, List.length_cons, List.cons_append] at this
      refine Tm.infer_unpack (Tm.infer_subst e₁ Γ₁ Γ₂ A v _ hv h₁) ?_
      rw [← FTy.eq_of_unshift hC]
      simp only [FCtx.shift, List.map_append]
      exact this
  | .rnil, _, _, _, _, _, _, h => h
  | .rcons l e r, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨B, R, he, hr, rfl⟩ := Tm.inv_rcons h
      exact Tm.infer_rcons (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) (Tm.infer_subst r Γ₁ Γ₂ A v _ hv hr)
  | .proj e l, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨R, he, hl⟩ := Tm.inv_proj h
      exact Tm.infer_proj (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) hl
  | .roll n b as e, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_roll h
      exact Tm.infer_roll (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he)
  | .unroll e, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨n, b, as, he, rfl⟩ := Tm.inv_unroll h
      exact Tm.infer_unroll (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he)
  | .inj l e r, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨a, he, hl, hr, rfl⟩ := Tm.inv_inj h
      exact Tm.infer_inj (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) hl hr
  | .case_ e k t, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨r, he, hk, hr, rfl⟩ := Tm.inv_case h
      exact Tm.infer_case (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) (Tm.infer_subst k Γ₁ Γ₂ A v _ hv hk) hr
  | .fix t e, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨he, rfl⟩ := Tm.inv_fix h
      have := Tm.infer_subst e (T :: Γ₁) Γ₂ A (v.wk 0) T (Tm.infer_wk0 T hv) he
      exact Tm.infer_fix this

/-! ## Small-step semantics (call by value, left to right) -/

inductive Step : Tm → Tm → Prop
  | beta {a : FTy} {e v : Tm} : Value v → Step (.app (.lam a e) v) (e.subst 0 v)
  | tbeta {n : Nat} {e : Tm} {ts : List Con} :
      Step (.tapp (.tlam n e) ts) (e.tsubst (FSub.inst n ts))
  | unpackPack {n : Nat} {ts : List Con} {v : Tm} {b : FTy} {e : Tm} : Value v →
      Step (.unpack n (.pack ts v b) e) ((e.tsubst (FSub.inst n ts)).subst 0 v)
  | projHit {l : Label} {v r : Tm} : Value v → Value r → Step (.proj (.rcons l v r) l) v
  | projMiss {l l' : Label} {v r : Tm} : Value v → Value r → l' ≠ l →
      Step (.proj (.rcons l v r) l') (.proj r l')
  | appL {f f' e : Tm} : Step f f' → Step (.app f e) (.app f' e)
  | appR {f e e' : Tm} : Value f → Step e e' → Step (.app f e) (.app f e')
  | tapp {e e' : Tm} {ts : List Con} : Step e e' → Step (.tapp e ts) (.tapp e' ts)
  | pack {ts : List Con} {e e' : Tm} {b : FTy} : Step e e' → Step (.pack ts e b) (.pack ts e' b)
  | unpack {n : Nat} {e₁ e₁' e₂ : Tm} : Step e₁ e₁' → Step (.unpack n e₁ e₂) (.unpack n e₁' e₂)
  | rconsL {l : Label} {e e' r : Tm} : Step e e' → Step (.rcons l e r) (.rcons l e' r)
  | rconsR {l : Label} {v r r' : Tm} : Value v → Step r r' → Step (.rcons l v r) (.rcons l v r')
  | proj {e e' : Tm} {l : Label} : Step e e' → Step (.proj e l) (.proj e' l)
  | unrollRoll {n : Nat} {b : FTy} {as : FTys} {v : Tm} : Value v → Step (.unroll (.roll n b as v)) v
  | roll {n : Nat} {b : FTy} {as : FTys} {e e' : Tm} : Step e e' → Step (.roll n b as e) (.roll n b as e')
  | unroll {e e' : Tm} : Step e e' → Step (.unroll e) (.unroll e')
  | caseInj {l : Label} {v h : Tm} {r t : FTy} : Value v → Value h →
      Step (.case_ (.inj l v r) h t) (.app (.tapp (.proj h l) []) v)
  | inj {l : Label} {e e' : Tm} {r : FTy} : Step e e' → Step (.inj l e r) (.inj l e' r)
  | caseL {e e' h : Tm} {t : FTy} : Step e e' → Step (.case_ e h t) (.case_ e' h t)
  | caseR {e h h' : Tm} {t : FTy} : Value e → Step h h' → Step (.case_ e h t) (.case_ e h' t)
  | fix {t : FTy} {e : Tm} : Step (.fix t e) (e.subst 0 (.fix t e))

/-- Many steps. -/
inductive Steps : Tm → Tm → Prop
  | refl (e : Tm) : Steps e e
  | step {e e' e'' : Tm} : Step e e' → Steps e' e'' → Steps e e''

/-! ## Preservation -/

theorem FCtx.shift_inst (n : Nat) (ts : List Con) :
    ∀ Γ : List FTy, (FCtx.shift n Γ).map (·.subst (FSub.inst n ts)) = Γ
  | [] => rfl
  | a :: Γ => by
    have ih := FCtx.shift_inst n ts Γ
    simp only [FCtx.shift, List.map_cons] at ih ⊢
    rw [FTy.shift_inst, ih]

/-- **Preservation**: a step keeps the type, in any context. -/
theorem Step.preserve {Γ : List FTy} {e e' : Tm} (hs : Step e e') :
    ∀ {T : FTy}, Tm.infer Γ e = some T → Tm.infer Γ e' = some T := by
  induction hs with
  | beta _ =>
    intro T h
    obtain ⟨A, hf, hv⟩ := Tm.inv_app h
    obtain ⟨B, hB, he⟩ := Tm.inv_lam hf
    cases he
    exact Tm.infer_subst _ [] Γ _ _ T hv hB
  | @tbeta n e ts =>
    intro T h
    obtain ⟨m, B, he, hl, rfl⟩ := Tm.inv_tapp h
    obtain ⟨B', hB, hE⟩ := Tm.inv_tlam he
    cases hE
    have := Tm.infer_tsubst e (FSub.inst n ts) _ _ hB
    have hΓ : (FCtx.shift n Γ).map (·.subst (FSub.inst n ts)) = Γ := by
      exact FCtx.shift_inst n _ Γ
    rwa [hΓ] at this
  | @unpackPack n ts v b e _ =>
    intro T h
    obtain ⟨b', C, h₁, h₂, hC⟩ := Tm.inv_unpack h
    obtain ⟨hv, hE⟩ := Tm.inv_pack h₁
    cases hE
    have := Tm.infer_tsubst e (FSub.inst ts.length ts) _ _ h₂
    have hΓ : (FCtx.shift ts.length Γ).map (·.subst (FSub.inst ts.length ts)) = Γ := by
      exact FCtx.shift_inst _ _ Γ
    rw [List.map_cons, hΓ, FTy.eq_of_unshift hC, FTy.shift_inst] at this
    exact Tm.infer_subst _ [] Γ _ v T hv this
  | projHit _ _ =>
    intro T h
    obtain ⟨R, he, hl⟩ := Tm.inv_proj h
    obtain ⟨A, R', hv, _, rfl⟩ := Tm.inv_rcons he
    simp only [FTy.lookup, ite_true, Option.some.injEq] at hl
    rw [← hl]; exact hv
  | projMiss _ _ hne =>
    intro T h
    obtain ⟨R, he, hl⟩ := Tm.inv_proj h
    obtain ⟨A, R', _, hr, rfl⟩ := Tm.inv_rcons he
    simp only [FTy.lookup, hne, ite_false] at hl
    exact Tm.infer_proj hr hl
  | appL _ ih =>
    intro T h
    obtain ⟨A, hf, he⟩ := Tm.inv_app h
    exact Tm.infer_app (ih hf) he
  | appR _ _ ih =>
    intro T h
    obtain ⟨A, hf, he⟩ := Tm.inv_app h
    exact Tm.infer_app hf (ih he)
  | tapp _ ih =>
    intro T h
    obtain ⟨n, B, he, hl, rfl⟩ := Tm.inv_tapp h
    exact Tm.infer_tapp (ih he) hl
  | pack _ ih =>
    intro T h
    obtain ⟨he, rfl⟩ := Tm.inv_pack h
    exact Tm.infer_pack (ih he) rfl
  | unpack _ ih =>
    intro T h
    obtain ⟨b, C, h₁, h₂, hC⟩ := Tm.inv_unpack h
    rw [FTy.eq_of_unshift hC] at h₂
    exact Tm.infer_unpack (ih h₁) h₂
  | rconsL _ ih =>
    intro T h
    obtain ⟨A, R, he, hr, rfl⟩ := Tm.inv_rcons h
    exact Tm.infer_rcons (ih he) hr
  | rconsR _ _ ih =>
    intro T h
    obtain ⟨A, R, he, hr, rfl⟩ := Tm.inv_rcons h
    exact Tm.infer_rcons he (ih hr)
  | proj _ ih =>
    intro T h
    obtain ⟨R, he, hl⟩ := Tm.inv_proj h
    exact Tm.infer_proj (ih he) hl
  | unrollRoll _ =>
    intro T h
    obtain ⟨n, b, as, he, rfl⟩ := Tm.inv_unroll h
    obtain ⟨hv, hT⟩ := Tm.inv_roll he
    cases hT; exact hv
  | roll _ ih =>
    intro T h
    obtain ⟨he, rfl⟩ := Tm.inv_roll h
    exact Tm.infer_roll (ih he)
  | unroll _ ih =>
    intro T h
    obtain ⟨n, b, as, he, rfl⟩ := Tm.inv_unroll h
    exact Tm.infer_unroll (ih he)
  | @caseInj l v h r t _ _ =>
    intro T hT
    obtain ⟨r', he, hk, hc, rfl⟩ := Tm.inv_case hT
    obtain ⟨a, hv, hl, -, hr⟩ := Tm.inv_inj he
    cases hr
    have := Tm.infer_tapp (ts := []) (Tm.infer_proj hk (FTy.handlers_lookup _ l hl)) rfl
    rw [FTy.subst_ext (τ := fun i => .ren i) (fun i => by simp [FSub.inst]), FTy.subst_id] at this
    exact Tm.infer_app this hv
  | inj _ ih =>
    intro T h
    obtain ⟨a, he, hl, hr, rfl⟩ := Tm.inv_inj h
    exact Tm.infer_inj (ih he) hl hr
  | caseL _ ih =>
    intro T h
    obtain ⟨r, he, hk, hr, rfl⟩ := Tm.inv_case h
    exact Tm.infer_case (ih he) hk hr
  | caseR _ _ ih =>
    intro T h
    obtain ⟨r, he, hk, hr, rfl⟩ := Tm.inv_case h
    exact Tm.infer_case he (ih hk) hr
  | fix =>
    intro T h
    obtain ⟨he, rfl⟩ := Tm.inv_fix h
    exact Tm.infer_subst _ [] Γ T _ T h he

theorem Steps.preserve {Γ : List FTy} {e e' : Tm} (hs : Steps e e') :
    ∀ {T : FTy}, Tm.infer Γ e = some T → Tm.infer Γ e' = some T := by
  induction hs with
  | refl => exact id
  | step s _ ih => exact fun h => ih (s.preserve h)

/-! ## Canonical forms -/

theorem Value.lam_of_typed {Γ : List FTy} {v : Tm} {A B : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.arr A B)) : ∃ e, v = .lam A e := by
  cases hv with
  | lam a e => obtain ⟨_, _, hT⟩ := Tm.inv_lam h; cases hT; exact ⟨e, rfl⟩
  | lit => simp [Tm.infer] at h
  | tlam => obtain ⟨_, _, hT⟩ := Tm.inv_tlam h; cases hT
  | pack => obtain ⟨_, hT⟩ := Tm.inv_pack h; cases hT
  | rnil => simp [Tm.infer] at h
  | rcons => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_rcons h; cases hT
  | roll => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT
  | inj => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT

theorem Value.tlam_of_typed {Γ : List FTy} {v : Tm} {n : Nat} {B : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.all n B)) : ∃ e, v = .tlam n e := by
  cases hv with
  | tlam m e => obtain ⟨_, _, hT⟩ := Tm.inv_tlam h; cases hT; exact ⟨e, rfl⟩
  | lit => simp [Tm.infer] at h
  | lam => obtain ⟨_, _, hT⟩ := Tm.inv_lam h; cases hT
  | pack => obtain ⟨_, hT⟩ := Tm.inv_pack h; cases hT
  | rnil => simp [Tm.infer] at h
  | rcons => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_rcons h; cases hT
  | roll => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT
  | inj => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT

theorem Value.roll_of_typed {Γ : List FTy} {v : Tm} {n : Nat} {b : FTy} {as : FTys} (hv : Value v)
    (h : Tm.infer Γ v = some (.mu n b as)) : ∃ w, v = .roll n b as w ∧ Value w := by
  cases hv with
  | roll n b as hw => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT; exact ⟨_, rfl, hw⟩
  | inj => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT
  | lit => simp [Tm.infer] at h
  | lam => obtain ⟨_, _, hT⟩ := Tm.inv_lam h; cases hT
  | tlam => obtain ⟨_, _, hT⟩ := Tm.inv_tlam h; cases hT
  | pack => obtain ⟨_, hT⟩ := Tm.inv_pack h; cases hT
  | rnil => simp [Tm.infer] at h
  | rcons => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_rcons h; cases hT

theorem Value.inj_of_typed {Γ : List FTy} {v : Tm} {r : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.sum r)) : ∃ l w, v = .inj l w r ∧ Value w := by
  cases hv with
  | inj l r' hw => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_inj h; cases hT; exact ⟨l, _, rfl, hw⟩
  | roll => obtain ⟨_, hT⟩ := Tm.inv_roll h; cases hT
  | lit => simp [Tm.infer] at h
  | lam => obtain ⟨_, _, hT⟩ := Tm.inv_lam h; cases hT
  | tlam => obtain ⟨_, _, hT⟩ := Tm.inv_tlam h; cases hT
  | pack => obtain ⟨_, hT⟩ := Tm.inv_pack h; cases hT
  | rnil => simp [Tm.infer] at h
  | rcons => obtain ⟨_, _, _, _, hT⟩ := Tm.inv_rcons h; cases hT

/-- Projecting a field the type has, from a record value, steps. -/
theorem Value.proj_steps {Γ : List FTy} {v : Tm} {R A : FTy} {l : Label} (hv : Value v)
    (h : Tm.infer Γ v = some R) (hl : R.lookup l = some A) : ∃ e', Step (.proj v l) e' := by
  cases R with
  | rcons l' A' R' =>
    obtain ⟨v₁, v₂, rfl, h₁, h₂, -, -⟩ := Value.rcons_of_typed hv h
    by_cases e : l = l'
    · subst e; exact ⟨_, .projHit h₁ h₂⟩
    · exact ⟨_, .projMiss h₁ h₂ e⟩
  | _ => simp [FTy.lookup] at hl

/-! ## Progress and type safety -/

/-- **Progress**: a closed well-typed term is a value or steps. -/
theorem Tm.progress : ∀ (e : Tm) {T : FTy}, Tm.infer [] e = some T → Value e ∨ ∃ e', Step e e'
  | .var i, _, h => by simp [Tm.infer] at h
  | .lit k, _, _ => .inl (.lit k)
  | .lam a e, _, _ => .inl (.lam a e)
  | .tlam n e, _, _ => .inl (.tlam n e)
  | .rnil, _, _ => .inl .rnil
  | .app f e, _, h => by
    obtain ⟨A, hf, he⟩ := Tm.inv_app h
    rcases Tm.progress f hf with vf | ⟨f', sf⟩
    · rcases Tm.progress e he with ve | ⟨e', se⟩
      · obtain ⟨b, rfl⟩ := Value.lam_of_typed vf hf
        exact .inr ⟨_, .beta ve⟩
      · exact .inr ⟨_, .appR vf se⟩
    · exact .inr ⟨_, .appL sf⟩
  | .tapp e ts, _, h => by
    obtain ⟨n, B, he, -, -⟩ := Tm.inv_tapp h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · obtain ⟨b, rfl⟩ := Value.tlam_of_typed ve he
      exact .inr ⟨_, .tbeta⟩
    · exact .inr ⟨_, .tapp se⟩
  | .pack ts e b, _, h => by
    obtain ⟨he, -⟩ := Tm.inv_pack h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · exact .inl (.pack ts b ve)
    · exact .inr ⟨_, .pack se⟩
  | .unpack n e₁ e₂, _, h => by
    obtain ⟨b, C, h₁, -, -⟩ := Tm.inv_unpack h
    rcases Tm.progress e₁ h₁ with v₁ | ⟨e₁', s₁⟩
    · obtain ⟨ts, w, rfl, -, vw, -⟩ := Value.pack_of_typed v₁ h₁
      exact .inr ⟨_, .unpackPack vw⟩
    · exact .inr ⟨_, .unpack s₁⟩
  | .rcons l e r, _, h => by
    obtain ⟨A, R, he, hr, -⟩ := Tm.inv_rcons h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · rcases Tm.progress r hr with vr | ⟨r', sr⟩
      · exact .inl (.rcons l ve vr)
      · exact .inr ⟨_, .rconsR ve sr⟩
    · exact .inr ⟨_, .rconsL se⟩
  | .proj e l, _, h => by
    obtain ⟨R, he, hl⟩ := Tm.inv_proj h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · exact .inr (Value.proj_steps ve he hl)
    · exact .inr ⟨_, .proj se⟩
  | .roll n b as e, _, h => by
    obtain ⟨he, -⟩ := Tm.inv_roll h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · exact .inl (.roll n b as ve)
    · exact .inr ⟨_, .roll se⟩
  | .unroll e, _, h => by
    obtain ⟨n, b, as, he, -⟩ := Tm.inv_unroll h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · obtain ⟨w, rfl, vw⟩ := Value.roll_of_typed ve he
      exact .inr ⟨_, .unrollRoll vw⟩
    · exact .inr ⟨_, .unroll se⟩
  | .inj l e r, _, h => by
    obtain ⟨a, he, -, -, -⟩ := Tm.inv_inj h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · exact .inl (.inj l r ve)
    · exact .inr ⟨_, .inj se⟩
  | .case_ e k t, _, h => by
    obtain ⟨r, he, hk, -, -⟩ := Tm.inv_case h
    rcases Tm.progress e he with ve | ⟨e', se⟩
    · rcases Tm.progress k hk with vk | ⟨k', sk⟩
      · obtain ⟨l, w, rfl, vw⟩ := Value.inj_of_typed ve he
        exact .inr ⟨_, .caseInj vw vk⟩
      · exact .inr ⟨_, .caseR ve sk⟩
    · exact .inr ⟨_, .caseL se⟩
  | .fix t e, _, _ => .inr ⟨_, .fix⟩

/-- **Type safety**: every term a closed well-typed term reduces to has the same type, and is a
value or steps further. -/
theorem type_safety {e e' : Tm} {T : FTy} (h : Tm.infer [] e = some T) (hs : Steps e e') :
    Tm.infer [] e' = some T ∧ (Value e' ∨ ∃ e'', Step e' e'') :=
  have h' := hs.preserve h
  ⟨h', Tm.progress e' h'⟩

/-! ## Tests: a hidden constructor

`{one : ∀α. α → β α, get : ∀α. β α → α}` with `β` hidden, implemented as `λα. {item : α}`. -/

private def boxTy : FTy :=
  .rcons "one" (.all 1 (.arr (.var 0 .nil) (.var 1 (.cons (.var 0 .nil) .nil))))
    (.rcons "get" (.all 1 (.arr (.var 1 (.cons (.var 0 .nil) .nil)) (.var 0 .nil))) .rnil)

private def box : Tm :=
  .pack [⟨1, .rcons "item" (.var 0 .nil) .rnil⟩]
    (.rcons "one" (.tlam 1 (.lam (.var 0 .nil) (.rcons "item" (.var 0) .rnil)))
      (.rcons "get" (.tlam 1 (.lam (.rcons "item" (.var 0 .nil) .rnil) (.proj (.var 0) "item"))) .rnil)) boxTy

#guard Tm.infer [] box = some (.ex 1 boxTy)
-- unpack box; get [int] (one [int] 3) : int
#guard Tm.infer [] (.unpack 1 box (.app (.tapp (.proj (.var 0) "get") [⟨0, .int⟩])
  (.app (.tapp (.proj (.var 0) "one") [⟨0, .int⟩]) (.lit 3)))) = some .int
-- the hidden representation cannot be used
#guard Tm.infer [] (.unpack 1 box (.proj (.app (.tapp (.proj (.var 0) "one") [⟨0, .int⟩]) (.lit 3)) "item")) = none

end OneML.Fw
