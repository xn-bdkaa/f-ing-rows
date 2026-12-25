import OneML.Source

/-!
# OneML: the declarative rules

What the checker and the elaborator should be sound for. The one real difference is in the choices for bound
variables: here **any** valid choice will do (`Wits.ok`), where the checker reads one off the other side (`choose`).
So the rules accept more; `misses_AC` is the example from `docs/1ml.md`.

A valid constructor is small and well-formed, and its body is in canonical form (flat, fields sorted). The last
condition picks one representative of types that differ only in the order of fields, so that arguments can be
compared by plain equality (rule `var`).

Types only; the target terms are left to `elabE`.
-/

namespace OneML

mutual
  /-- `Γ ⊢ Σ ≤ Σ'` -/
  inductive Sub : KCtx → STy → STy → Prop
    | var {Γ i as} : Sub Γ (.var i as) (.var i as)
    /-- A recursive type fits only itself; to and from its unfolding one goes with `roll` and `unroll`. -/
    | mu {Γ n b as} : Sub Γ (.mu n b as) (.mu n b as)
    | int {Γ} : Sub Γ .int .int
    | bool {Γ} : Sub Γ .bool .bool
    /-- Type components are compared both ways. -/
    | typ {Γ x y} : SubA Γ x y → SubA Γ y x → Sub Γ (.typ x) (.typ y)
    | str {Γ r r'} : SubR Γ r r' → Sub Γ (.str r) (.str r')
    /-- Fewer alternatives fit where more are expected. -/
    | sum {Γ r r'} : SubV Γ r r' → Sub Γ (.sum r) (.sum r')
    | fn {Γ ks s x ks' s' x'} (w : Wits) : w.ok (ks' ++ Γ) ks = true →
        Sub (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubA (ks' ++ Γ) (x.subst (w.inst ks.length ks'.length)) x' →
        Sub Γ (.fn ks s x) (.fn ks' s' x')
    | pfn {Γ ks s t ks' s' t'} (w : Wits) : w.ok (ks' ++ Γ) ks = true →
        Sub (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        Sub (ks' ++ Γ) (t.subst (w.inst ks.length ks'.length)) t' →
        Sub Γ (.pfn ks s t) (.pfn ks' s' t')
    /-- A pure function may be used as an impure one. -/
    | pfnFn {Γ ks s t ks' s' x'} (w : Wits) : w.ok (ks' ++ Γ) ks = true →
        Sub (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubA (ks' ++ Γ) (.ex [] (t.subst (w.inst ks.length ks'.length))) x' →
        Sub Γ (.pfn ks s t) (.fn ks' s' x')
  /-- `Γ ⊢ Ξ ≤ Ξ'` -/
  inductive SubA : KCtx → ATy → ATy → Prop
    | ex {Γ ks s ks' s'} (w : Wits) : w.ok (ks ++ Γ) ks' = true →
        Sub (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length)) → SubA Γ (.ex ks s) (.ex ks' s')
  /-- `Γ ⊢ r ≤ r'`: every field of `r'` is in `r`; other fields of `r` may be dropped. -/
  inductive SubR : KCtx → Row → Row → Prop
    | nil {Γ r} : SubR Γ r .nil
    | cons {Γ r l t rest p s} : r.access l = some (p, s) → Sub Γ s t → SubR Γ r rest →
        SubR Γ r (.cons l t rest)
    | rest {Γ r j} : r.rest = some j → SubR Γ r (.tail (.var j))
    | nest {Γ r r'} : SubR Γ r r' → SubR Γ r (.tail (.nest r'))
  /-- Every alternative of `r` is in `r'`. -/
  inductive SubV : KCtx → Row → Row → Prop
    | nil {Γ r'} : SubV Γ .nil r'
    | cons {Γ r' l s rest p t} : r'.access l = some (p, t) → Sub Γ s t → SubV Γ rest r' →
        SubV Γ (.cons l s rest) r'
end

/-- The variable `x` has type `s`. -/
def Ctx.Has (C : Ctx) (x : String) (s : STy) : Prop := ∃ e, findVar x C.env 0 = some (s, e)

mutual
  /-- `Γ ⊢ T ⇝ Ξ` -/
  inductive ElabT : Ctx → Ty → ATy → Prop
    /-- Only a pure expression can be used as a type. -/
    | path {C e x} : ElabE C e true (.ex [] (.typ x)) → ElabT C (.path e) x
    | int {C} : ElabT C .int (.ex [] .int)
    | bool {C} : ElabT C .bool (.ex [] .bool)
    | type {C} : ElabT C .type (.ex [.ty 0] (.typ (.ex [] (.var 0 .nil))))
    | rcd {C Ds ks r} : ElabDs C [] .nil Ds ks r → ElabT C (.rcd Ds) (.ex ks (.str r))
    /-- An unknown rest is a new row variable without the fields next to it, and without `L`. -/
    | open_ {C Ds L ks r} : ElabDs C [] .nil Ds ks r → r.rest = none →
        ElabT C (.open_ Ds L) (.ex (.row (r.labels ++ L) :: ks)
          (.str (.ofFlat (r.rename (· + 1)).fields (some 0))))
    | openAs {C Ds e L ks r r'} : ElabDs C [] .nil Ds ks r → r.rest = none →
        ElabE ((C.bind ks).push none (.str r)) e true (.ex [] (.str r')) →
        (∀ j, r'.rest = some j → KCtx.lacksB (ks ++ C.kinds) j (r.labels ++ L) = true) →
        ElabT C (.openAs Ds e L) (.ex ks (.str (.ofFlat
          (r.fields ++ r'.fields.filter fun f => !(r.labels ++ L).contains f.1) r'.rest)))
    | fn {C x T₁ T₂ ks s y} : ElabT C T₁ (.ex ks s) → ElabT ((C.bind ks).push (some x) s) T₂ y →
        ElabT C (.fn x T₁ T₂) (.ex [] (.fn ks s y))
    /-- The hidden types of a pure function are chosen outside it, as constructors over its type parameters
    (`liftPure`). It hides no rest. -/
    | pfn {C x T₁ T₂ ks s ks₂ t} : ElabT C T₁ (.ex ks s) →
        ElabT ((C.bind ks).push (some x) s) T₂ (.ex ks₂ t) → ks₂.any Kind.isRow = false →
        ElabT C (.pfn x T₁ T₂) (.ex (liftPure ks ks₂ t).1
          (.pfn ks (s.rename (liftR ks.length (· + ks₂.length))) (liftPure ks ks₂ t).2))
    | eqTy {C T x} : ElabT C T x → ElabT C (.eqTy T) (.ex [] (.typ x))
    | sum {C Ds r} : ElabDs C [] .nil Ds [] r → r.closed = Bool.true → ElabT C (.sum Ds) (.ex [] (.sum r))
    | eqAnn {C e T s₁ ks s} (w : Wits) : ElabE C e true (.ex [] s₁) →
        ElabT C T (.ex ks s) → w.ok C.kinds ks = true → Sub C.kinds s₁ (s.subst (w.inst ks.length 0)) →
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
  /-- `Γ ⊢ E :_η Ξ`; `η` is `true` for a pure expression. -/
  inductive ElabE : Ctx → Exp → Bool → ATy → Prop
    | var {C x s} : C.Has x s → ElabE C (.var x) true (.ex [] s)
    | lit {C k} : ElabE C (.lit k) true (.ex [] .int)
    | true {C} : ElabE C .true true (.ex [] .bool)
    | false {C} : ElabE C .false true (.ex [] .bool)
    | ite {C x e₁ e₂ T y η₁ y₁ η₂ y₂} : C.Has x .bool → ElabT C T y →
        ElabE (C.push none (.str .nil)) e₁ η₁ y₁ → ElabE (C.push none (.str .nil)) e₂ η₂ y₂ →
        SubA C.kinds y₁ y → SubA C.kinds y₂ y → ElabE C (.ite x e₁ e₂ T) (η₁ && η₂ && y.eff) y
    | ty {C T x} : ElabT C T x → ElabE C (.ty T) true (.ex [] (.typ x))
    | rcd {C Bs η x} : ElabBs C Bs η x → ElabE C (.rcd Bs) η x
    | dot {C e l η ks r p s} : ElabE C e η (.ex ks (.str r)) → r.access l = some (p, s) →
        ElabE C (.dot e l) η (.ex ks s)
    /-- A function with a pure body is pure. -/
    | pfn {C x T e ks s s'} : ElabT C T (.ex ks s) → ElabE ((C.bind ks).push (some x) s) e true (.ex [] s') →
        ElabE C (.fn x T e) true (.ex [] (.pfn ks s s'))
    | fn {C x T e ks s η y} : ElabT C T (.ex ks s) → ElabE ((C.bind ks).push (some x) s) e η y →
        (η && y.eff) = false → ElabE C (.fn x T e) true (.ex [] (.fn ks s y))
    | app {C f x ks s y s'} (w : Wits) : C.Has f (.fn ks s y) → C.Has x s' → w.ok C.kinds ks = true →
        Sub C.kinds s' (s.subst (w.inst ks.length 0)) →
        ElabE C (.app f x) false (y.subst (w.inst ks.length 0))
    | appP {C f x ks s t s'} (w : Wits) : C.Has f (.pfn ks s t) → C.Has x s' → w.ok C.kinds ks = true →
        Sub C.kinds s' (s.subst (w.inst ks.length 0)) →
        ElabE C (.app f x) true (.ex [] (t.subst (w.inst ks.length 0)))
    | seal {C x T s y} : C.Has x s → ElabT C T y → SubA C.kinds (.ex [] s) y → ElabE C (.seal x T) y.eff y
    /-- The body is a small type; it is taken in canonical form. -/
    | rec_ {C t ps T b} : ElabT (C.recCtx t ps) T (.ex [] b) → recOk C.kinds ps.length b.canon = true →
        ElabE C (.rec_ t ps T) true (.ex [] (recTy ps.length b.canon))
    | roll {C x T s n b as} : C.Has x s → ElabT C T (.ex [] (.mu n b as)) → Sub C.kinds s (.unfold n b as) →
        ElabE C (.roll x T) true (.ex [] (.mu n b as))
    | unroll {C x n b as} : C.Has x (.mu n b as) → ElabE C (.unroll x) true (.ex [] (.unfold n b as))
    | inj {C l x T s r p s'} : C.Has x s → ElabT C T (.ex [] (.sum r)) → r.access l = some (p, s') →
        Sub C.kinds s s' → ElabE C (.inj l x T) true (.ex [] (.sum r))
    | case_ {C x h T r s y} : C.Has x (.sum r) → C.Has h s → ElabT C T y → Sub C.kinds s (.str (r.handlers y)) →
        ElabE C (.case_ x h T) false y
    /-- A recursive function is impure: nothing says that it returns. -/
    | fix {C f x T U e ks s y η y'} : ElabT C T (.ex ks s) → ElabT ((C.bind ks).push (some x) s) U y →
        ElabE (((C.push (some f) (.fn ks s y)).bind ks).push (some x) s) e η y' → SubA (ks ++ C.kinds) y' y →
        ElabE C (.fix f x T U e) true (.ex [] (.fn ks s y))
  inductive ElabBs : Ctx → Binds → Bool → ATy → Prop
    | nil {C} : ElabBs C .nil true (.ex [] (.str .nil))
    | field {C l e Bs η ks s η₂ ks₂ r₂ r'} : ElabE C e η (.ex ks s) →
        ElabBs ((C.bind ks).push (some l) s) Bs η₂ (.ex ks₂ (.str r₂)) →
        seqRow (ks₂ ++ ks ++ C.kinds) true ((Row.cons l s .nil).rename (· + ks₂.length)) r₂ = some r' →
        ElabBs C (.field l e Bs) (η && η₂) (.ex (ks₂ ++ ks) (.str r'))
    | incl {C e Bs η ks r η₂ ks₂ r₂ r'} : ElabE C e η (.ex ks (.str r)) →
        ElabBs ((C.bind ks).push none (.str r)) Bs η₂ (.ex ks₂ (.str r₂)) →
        seqRow (ks₂ ++ ks ++ C.kinds) true (r.rename (· + ks₂.length)) r₂ = some r' →
        ElabBs C (.incl e Bs) (η && η₂) (.ex (ks₂ ++ ks) (.str r'))
end

/-! ## The rules accept more than the checker

`A = (X : {...}) → (Y : {...X}) → int` can be used as `C = {a, b} → {a} → int`, by choosing `{a}` for
the rest. The checker chooses `{a, b}`, and fails. -/

private def recA : Row := .cons "a" .int .nil
private def recAB : Row := .cons "a" .int (.cons "b" .int .nil)
private def tyA : STy :=
  .fn [.row []] (.str (.tail (.var 0))) (.ex [] (.fn [] (.str (.tail (.var 0))) (.ex [] .int)))
private def tyC : STy := .fn [] (.str recAB) (.ex [] (.fn [] (.str recA) (.ex [] .int)))

#guard (sub [] tyA tyC).isNone

theorem misses_AC : Sub [] tyA tyC := by
  let w : Wits := ⟨fun _ => ⟨0, .int⟩, fun _ => .nest recA⟩
  have a : ∀ r p, Row.access "a" r = some (p, .int) → SubR [] r recA := fun _ _ h => .cons h .int .nil
  exact .fn w (by decide) (.str (.nest (a _ _ (by rfl))))
    (.ex w (by decide) (.fn w (by decide) (.str (.nest (a _ _ (by rfl)))) (.ex w (by decide) .int)))

end OneML
