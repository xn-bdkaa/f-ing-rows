import OneML.Source
import OneML.WellFormed

/-!
# OneML: the declarative rules

What the checker and the elaborator should be sound for. The one real difference is in the choices
for bound variables: here **any** valid choice will do (`Wits.Valid`), where the checker reads one off the other side
(`wits`). So the rules accept more; `misses_AC` is the example from `docs/1ml.md`.

Types only; the System F terms are left to `elabE`.
-/

namespace OneML

open RowModules (Label)

mutual
  /-- `Γ ⊢ Σ ≤ Σ'` -/
  inductive Sub : KCtx → STy → STy → Prop
    | var {Γ i} : Sub Γ (.var i) (.var i)
    | int {Γ} : Sub Γ .int .int
    | bool {Γ} : Sub Γ .bool .bool
    /-- Type components are compared both ways. -/
    | typ {Γ x y} : SubA Γ x y → SubA Γ y x → Sub Γ (.typ x) (.typ y)
    | str {Γ r r'} : SubR Γ r r' → Sub Γ (.str r) (.str r')
    | fn {Γ ks s x ks' s' x'} (w : Wits) : w.Valid (ks' ++ Γ) ks →
        Sub (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubA (ks' ++ Γ) (x.subst (w.inst ks.length ks'.length)) x' →
        Sub Γ (.fn ks s x) (.fn ks' s' x')
  /-- `Γ ⊢ Ξ ≤ Ξ'` -/
  inductive SubA : KCtx → ATy → ATy → Prop
    | ex {Γ ks s ks' s'} (w : Wits) : w.Valid (ks ++ Γ) ks' →
        Sub (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length)) → SubA Γ (.ex ks s) (.ex ks' s')
  /-- `Γ ⊢ r ≤ r'`: every field of `r'` is in `r`; other fields of `r` may be dropped. -/
  inductive SubR : KCtx → Row → Row → Prop
    | nil {Γ r} : SubR Γ r .nil
    | cons {Γ r l t rest p s} : r.access l = some (p, s) → Sub Γ s t → SubR Γ r rest →
        SubR Γ r (.cons l t rest)
    | rest {Γ r j} : r.rest = some j → SubR Γ r (.tail (.var j))
    | nest {Γ r r'} : SubR Γ r r' → SubR Γ r (.tail (.nest r'))
end

/-- The variable `x` has type `s`. -/
def Ctx.Has (C : Ctx) (x : String) (s : STy) : Prop := ∃ e, findVar x C.env 0 = some (s, e)

mutual
  /-- `Γ ⊢ T ⇝ Ξ` -/
  inductive ElabT : Ctx → Ty → ATy → Prop
    | path {C e ks x y} : ElabE C e (.ex ks (.typ x)) → x.unshift ks.length = some y →
        ElabT C (.path e) y
    | int {C} : ElabT C .int (.ex [] .int)
    | bool {C} : ElabT C .bool (.ex [] .bool)
    | type {C} : ElabT C .type (.ex [.ty] (.typ (.ex [] (.var 0))))
    | rcd {C Ds ks r} : ElabDs C [] .nil Ds ks r → ElabT C (.rcd Ds) (.ex ks (.str r))
    /-- An unknown rest is a new row variable without the fields next to it, and without `L`. -/
    | open_ {C Ds L ks r} : ElabDs C [] .nil Ds ks r → r.rest = none →
        ElabT C (.open_ Ds L) (.ex (.row (r.labels ++ L) :: ks)
          (.str (.ofFlat (r.rename (· + 1)).fields (some 0))))
    | openAs {C Ds e L ks r ks' s r'} : ElabDs C [] .nil Ds ks r → r.rest = none →
        ElabE ((C.bind ks).push none (.str r)) e (.ex ks' s) → s.unshift ks'.length = some (.str r') →
        (∀ j, r'.rest = some j → KCtx.lacksB (ks ++ C.kinds) j (r.labels ++ L) = true) →
        ElabT C (.openAs Ds e L) (.ex ks (.str (.ofFlat
          (r.fields ++ r'.fields.filter fun f => !(r.labels ++ L).contains f.1) r'.rest)))
    | fn {C x T₁ T₂ ks s y} : ElabT C T₁ (.ex ks s) → ElabT ((C.bind ks).push (some x) s) T₂ y →
        ElabT C (.fn x T₁ T₂) (.ex [] (.fn ks s y))
    | eqTy {C T x} : ElabT C T x → ElabT C (.eqTy T) (.ex [] (.typ x))
    | eqAnn {C e T ks' s' s₁ ks s} (w : Wits) : ElabE C e (.ex ks' s') → s'.unshift ks'.length = some s₁ →
        ElabT C T (.ex ks s) → w.Valid C.kinds ks → Sub C.kinds s₁ (s.subst (w.inst ks.length 0)) →
        ElabT C (.eqAnn e T) (.ex [] (s.subst (w.inst ks.length 0)))
  /-- `ElabDs C ks r D̄ ks' r'`: after `∃ks. {r}`, the declarations give `∃ks'. {r'}`. -/
  inductive ElabDs : Ctx → List Kind → Row → Decs → List Kind → Row → Prop
    | nil {C ks r} : ElabDs C ks r .nil ks r
    | field {C ks r l T Ds k s r₁ ks' r'} : ElabT ((C.bind ks).push none (.str r)) T (.ex k s) →
        seqRow (k ++ ks ++ C.kinds) false (r.rename (· + k.length)) (.cons l s .nil) = some r₁ →
        ElabDs C (k ++ ks) r₁ Ds ks' r' → ElabDs C ks r (.field l T Ds) ks' r'
    | incl {C ks r T Ds k r₂ r₁ ks' r'} : ElabT ((C.bind ks).push none (.str r)) T (.ex k (.str r₂)) →
        seqRow (k ++ ks ++ C.kinds) false (r.rename (· + k.length)) r₂ = some r₁ →
        ElabDs C (k ++ ks) r₁ Ds ks' r' → ElabDs C ks r (.incl T Ds) ks' r'
  /-- `Γ ⊢ E : Ξ` -/
  inductive ElabE : Ctx → Exp → ATy → Prop
    | var {C x s} : C.Has x s → ElabE C (.var x) (.ex [] s)
    | lit {C k} : ElabE C (.lit k) (.ex [] .int)
    | true {C} : ElabE C .true (.ex [] .bool)
    | false {C} : ElabE C .false (.ex [] .bool)
    | ite {C x e₁ e₂ T y y₁ y₂} : C.Has x .bool → ElabT C T y →
        ElabE (C.push none (.str .nil)) e₁ y₁ → ElabE (C.push none (.str .nil)) e₂ y₂ →
        SubA C.kinds y₁ y → SubA C.kinds y₂ y → ElabE C (.ite x e₁ e₂ T) y
    | ty {C T x} : ElabT C T x → ElabE C (.ty T) (.ex [] (.typ x))
    | rcd {C Bs x} : ElabBs C Bs x → ElabE C (.rcd Bs) x
    | dot {C e l ks r p s} : ElabE C e (.ex ks (.str r)) → r.access l = some (p, s) →
        ElabE C (.dot e l) (.ex ks s)
    | fn {C x T e ks s y} : ElabT C T (.ex ks s) → ElabE ((C.bind ks).push (some x) s) e y →
        ElabE C (.fn x T e) (.ex [] (.fn ks s y))
    | app {C f x ks s y s'} (w : Wits) : C.Has f (.fn ks s y) → C.Has x s' → w.Valid C.kinds ks →
        Sub C.kinds s' (s.subst (w.inst ks.length 0)) →
        ElabE C (.app f x) (y.subst (w.inst ks.length 0))
    | seal {C x T s y} : C.Has x s → ElabT C T y → SubA C.kinds (.ex [] s) y → ElabE C (.seal x T) y
  inductive ElabBs : Ctx → Binds → ATy → Prop
    | nil {C} : ElabBs C .nil (.ex [] (.str .nil))
    | field {C l e Bs ks s ks₂ r₂ r'} : ElabE C e (.ex ks s) →
        ElabBs ((C.bind ks).push (some l) s) Bs (.ex ks₂ (.str r₂)) →
        seqRow (ks₂ ++ ks ++ C.kinds) true ((Row.cons l s .nil).rename (· + ks₂.length)) r₂ = some r' →
        ElabBs C (.field l e Bs) (.ex (ks₂ ++ ks) (.str r'))
    | incl {C e Bs ks r ks₂ r₂ r'} : ElabE C e (.ex ks (.str r)) →
        ElabBs ((C.bind ks).push none (.str r)) Bs (.ex ks₂ (.str r₂)) →
        seqRow (ks₂ ++ ks ++ C.kinds) true (r.rename (· + ks₂.length)) r₂ = some r' →
        ElabBs C (.incl e Bs) (.ex (ks₂ ++ ks) (.str r'))
end

/-! ## The rules accept more than the checker

`A = (X : {...}) → (Y : {...X}) → int` can be used as `C = {a, b} → {a} → int`, by choosing `{a}` for
the rest. The checker chooses `{a, b}`, and fails. -/

private def recA : Row := .cons "a" .int .nil
private def recAB : Row := .cons "a" .int recB
where recB : Row := .cons "b" .int .nil
private def tyA : STy :=
  .fn [.row []] (.str (.tail (.var 0))) (.ex [] (.fn [] (.str (.tail (.var 0))) (.ex [] .int)))
private def tyC : STy := .fn [] (.str recAB) (.ex [] (.fn [] (.str recA) (.ex [] .int)))

#guard (sub [] tyA tyC).isNone

theorem misses_AC : Sub [] tyA tyC := by
  let w : Wits := ⟨fun _ => .int, fun _ => .nest recA⟩
  let w₀ : Wits := ⟨fun _ => .int, fun _ => .nest .nil⟩
  have a : ∀ r p, Row.access "a" r = some (p, .int) → SubR [] r recA := fun _ _ h =>
    .cons h .int .nil
  have v₀ : w₀.Valid [] [] := ⟨fun i h => by simp at h, fun i L h => by simp at h⟩
  have v : w.Valid [] [.row []] := by
    refine ⟨fun i h => ?_, fun i L h => ?_⟩
    · cases i <;> simp at h
    · have hL : L = [] := by cases i with
        | zero => simpa using h.symm
        | succ i => simp at h
      subst hL
      have ok : (Row.tail (.nest recA)).Ok [] := ⟨by decide, by decide, fun j hj => by cases hj⟩
      exact ⟨rfl, ⟨⟨trivial, trivial⟩, ok, trivial, trivial⟩, ⟨by simp, fun j hj => by cases hj⟩⟩
  exact .fn w v (.str (.nest (a _ _ (by rfl))))
    (.ex w₀ v₀ (.fn w₀ v₀ (.str (.nest (a _ _ (by rfl)))) (.ex w₀ v₀ .int)))

end OneML
