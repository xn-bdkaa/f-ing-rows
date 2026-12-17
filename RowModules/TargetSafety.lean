import RowModules.ElabCore

/-!
# Type safety of the target (M1.1)

A call-by-value small-step semantics for the target terms `Tm`, and the standard results:

* **preservation** (`Step.preserve`): a step keeps the type, in any context;
* **progress** (`Tm.progress`): a closed well-typed term is a value or steps;
* **type safety** (`type_safety`): a closed well-typed term never gets stuck.

Type abstraction and packages are erased by no step: `(Λn. e) [τ̄]` steps to `e[τ̄]`, and
`unpack ⟨n, x⟩ = pack ⟨τ̄, v⟩ in e` to `e[τ̄][v/x]`. Kinding is not checked by `Tm.infer`
(an out-of-scope type variable is an opaque constant), and safety does not need it.

Term substitution `Tm.subst j v` replaces variable `j` by `v`, where `v` is given in the
context the substitution produces: it is weakened under term binders and its free type
variables are shifted under type binders.
-/

namespace RowModules

/-! ## Substitution -/

/-- Shift the free type variables of a term by `n` (going under `n` type binders). -/
def Tm.tshift (n : Nat) (e : Tm) : Tm := e.tsubst (Subst.toF (Subst.shiftBy n))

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

theorem inv_tapp {Γ : List FTy} {e : Tm} {ts : List FTy} {T : FTy}
    (h : infer Γ (.tapp e ts) = some T) :
    ∃ n B, infer Γ e = some (.all n B) ∧ ts.length = n ∧
      T = B.fsubst (FSubst.inst n (FSubst.ofList ts)) := by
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

theorem inv_pack {Γ : List FTy} {ts : List FTy} {e : Tm} {b T : FTy}
    (h : infer Γ (.pack ts e b) = some T) :
    infer Γ e = some (b.fsubst (FSubst.inst ts.length (FSubst.ofList ts))) ∧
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
    Γ.map (·.fsubst (Subst.toF (Subst.shiftBy n))) = FCtx.shift n Γ := by
  simp [FCtx.shift, FTy.shift, FTy.subst_eq_fsubst]

theorem Tm.infer_tshift {Γ : List FTy} {v : Tm} {A : FTy} (n : Nat) (h : Tm.infer Γ v = some A) :
    Tm.infer (FCtx.shift n Γ) (v.tshift n) = some (A.shift n) := by
  have := Tm.infer_tsubst v (Subst.toF (Subst.shiftBy n)) Γ A h
  rwa [FCtx.shift_eq_map, ← FTy.subst_eq_fsubst] at this

/-- **Substitution**: replacing a variable of type A by a term of type A keeps the type. -/
theorem Tm.infer_subst : ∀ (e : Tm) (Γ₁ Γ₂ : List FTy) (A : FTy) (v : Tm) (T : FTy),
    Tm.infer (Γ₁ ++ Γ₂) v = some A → Tm.infer (Γ₁ ++ A :: Γ₂) e = some T →
      Tm.infer (Γ₁ ++ Γ₂) (e.subst Γ₁.length v) = some T
  | .var i, Γ₁, Γ₂, A, v, T, hv, h => by
      simp only [Tm.infer] at h
      simp only [Tm.subst]
      by_cases h₁ : i < Γ₁.length
      · rw [if_pos h₁]
        rw [List.getElem?_append_left h₁] at h
        simp only [Tm.infer]; rw [List.getElem?_append_left h₁]; exact h
      · rw [if_neg h₁]
        by_cases h₂ : i = Γ₁.length
        · rw [if_pos h₂]; subst h₂
          rw [List.getElem?_append_right (Nat.le_refl _)] at h
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
          rw [← h]; exact hv
        · rw [if_neg h₂]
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
      simp only [Tm.subst, FCtx.shift, List.map_append]
      exact this
  | .rnil, _, _, _, _, _, _, h => h
  | .rcons l e r, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨B, R, he, hr, rfl⟩ := Tm.inv_rcons h
      exact Tm.infer_rcons (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) (Tm.infer_subst r Γ₁ Γ₂ A v _ hv hr)
  | .proj e l, Γ₁, Γ₂, A, v, T, hv, h => by
      obtain ⟨R, he, hl⟩ := Tm.inv_proj h
      exact Tm.infer_proj (Tm.infer_subst e Γ₁ Γ₂ A v _ hv he) hl

/-! ## Small-step semantics (call by value, left to right) -/

inductive Step : Tm → Tm → Prop
  | beta {a : FTy} {e v : Tm} : Value v → Step (.app (.lam a e) v) (e.subst 0 v)
  | tbeta {n : Nat} {e : Tm} {ts : List FTy} :
      Step (.tapp (.tlam n e) ts) (e.tsubst (FSubst.inst n (FSubst.ofList ts)))
  | unpackPack {n : Nat} {ts : List FTy} {v : Tm} {b : FTy} {e : Tm} : Value v →
      Step (.unpack n (.pack ts v b) e) ((e.tsubst (FSubst.inst n (FSubst.ofList ts))).subst 0 v)
  | projHit {l : Label} {v r : Tm} : Value v → Value r → Step (.proj (.rcons l v r) l) v
  | projMiss {l l' : Label} {v r : Tm} : Value v → Value r → l' ≠ l →
      Step (.proj (.rcons l v r) l') (.proj r l')
  | appL {f f' e : Tm} : Step f f' → Step (.app f e) (.app f' e)
  | appR {f e e' : Tm} : Value f → Step e e' → Step (.app f e) (.app f e')
  | tapp {e e' : Tm} {ts : List FTy} : Step e e' → Step (.tapp e ts) (.tapp e' ts)
  | pack {ts : List FTy} {e e' : Tm} {b : FTy} : Step e e' → Step (.pack ts e b) (.pack ts e' b)
  | unpack {n : Nat} {e₁ e₁' e₂ : Tm} : Step e₁ e₁' → Step (.unpack n e₁ e₂) (.unpack n e₁' e₂)
  | rconsL {l : Label} {e e' r : Tm} : Step e e' → Step (.rcons l e r) (.rcons l e' r)
  | rconsR {l : Label} {v r r' : Tm} : Value v → Step r r' → Step (.rcons l v r) (.rcons l v r')
  | proj {e e' : Tm} {l : Label} : Step e e' → Step (.proj e l) (.proj e' l)

/-- Many steps. -/
inductive Steps : Tm → Tm → Prop
  | refl (e : Tm) : Steps e e
  | step {e e' e'' : Tm} : Step e e' → Steps e' e'' → Steps e e''

/-! ## Preservation -/

theorem FCtx.shift_inst (n : Nat) (ts : Nat → FTy) :
    ∀ Γ : List FTy, (FCtx.shift n Γ).map (·.fsubst (FSubst.inst n ts)) = Γ
  | [] => rfl
  | a :: Γ => by
    have ih := FCtx.shift_inst n ts Γ
    simp only [FCtx.shift, List.map_cons] at ih ⊢
    rw [FTy.shift_fsubst_inst, ih]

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
    have := Tm.infer_tsubst e (FSubst.inst n (FSubst.ofList ts)) _ _ hB
    have hΓ : (FCtx.shift n Γ).map (·.fsubst (FSubst.inst n (FSubst.ofList ts))) = Γ := by
      exact FCtx.shift_inst n _ Γ
    rwa [hΓ] at this
  | @unpackPack n ts v b e _ =>
    intro T h
    obtain ⟨b', C, h₁, h₂, hC⟩ := Tm.inv_unpack h
    obtain ⟨hv, hE⟩ := Tm.inv_pack h₁
    cases hE
    have := Tm.infer_tsubst e (FSubst.inst ts.length (FSubst.ofList ts)) _ _ h₂
    have hΓ : (FCtx.shift ts.length Γ).map (·.fsubst (FSubst.inst ts.length (FSubst.ofList ts))) = Γ := by
      exact FCtx.shift_inst _ _ Γ
    rw [List.map_cons, hΓ, FTy.eq_of_unshift hC, FTy.shift_fsubst_inst] at this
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

theorem Value.tlam_of_typed {Γ : List FTy} {v : Tm} {n : Nat} {B : FTy} (hv : Value v)
    (h : Tm.infer Γ v = some (.all n B)) : ∃ e, v = .tlam n e := by
  cases hv with
  | tlam m e => obtain ⟨_, _, hT⟩ := Tm.inv_tlam h; cases hT; exact ⟨e, rfl⟩
  | lit => simp [Tm.infer] at h
  | lam => obtain ⟨_, _, hT⟩ := Tm.inv_lam h; cases hT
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

/-- **Type safety**: every term a closed well-typed term reduces to has the same type, and is a
value or steps further. -/
theorem type_safety {e e' : Tm} {T : FTy} (h : Tm.infer [] e = some T) (hs : Steps e e') :
    Tm.infer [] e' = some T ∧ (Value e' ∨ ∃ e'', Step e' e'') :=
  have h' := hs.preserve h
  ⟨h', Tm.progress e' h'⟩

end RowModules
