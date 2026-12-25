import OneML.ElabComplete

/-!
# 1ML's rules, without pure functions

Transcribed from Figures 7 and 8 of Rossberg, *1ML: Core and Modules United* (JFP), with the paper's rule
names. Types only; the System F terms are left out.

What is left out or changed, and why:

* **No pure functions.** The paper gives a function with a pure body a pure type (rule E-Fun) and lifts
  abstract types over pure arrows (T-PFun). Here every function is impure, so every application is.
* **No `where`** (T-Where), which our kernel does not have.
* **Choices are guessed.** The paper's subtyping looks up each abstract type when it reaches it (S-Forget).
  It says this is a technical change to the rule of F-ing modules, which guesses a substitution. Here it is
  guessed: `Pick`. It must be small, as S-Forget demands.
* **`int` is added**, treated as `bool`.
* **Labels** are any string but `•`, as the paper reserves labels of its own.
* `(= E)` is allowed for `type T` and `E : T`. The paper also allows `E :> T`, but only when `T` hides nothing,
  and then it means `T`.
-/

namespace OneML.ML

open RowModules (Label)

/-- Purity: `P` pure, `I` impure. -/
inductive Eff where
  | P : Eff
  | I : Eff
  deriving DecidableEq

def Eff.join : Eff → Eff → Eff
  | .P, .P => .P
  | _, _ => .I

/-- `η(Ξ)`: making abstract types is impure. -/
def eff : ATy → Eff
  | .ex [] _ => .P
  | .ex (_ :: _) _ => .I

/-- `δ` chooses a small type for each of the type variables `ks`. -/
structure Pick (Γ : KCtx) (ks : List Kind) (δ : Nat → STy) : Prop where
  types : ∀ k ∈ ks, k = .ty
  small : ∀ i, i < ks.length → (δ i).small = true ∧ (δ i).Fine Γ

/-- Fill in the choices, moving under `m` new binders. -/
def fill (δ : Nat → STy) (n m : Nat) : Subst := Wits.inst ⟨δ, fun _ => .nest .nil⟩ n m

/-! ## Subtyping -/

mutual
  inductive S : KCtx → STy → STy → Prop
    | path {Γ i} : S Γ (.var i) (.var i)
    | bool {Γ} : S Γ .bool .bool
    | int {Γ} : S Γ .int .int
    | type {Γ x y} : SA Γ x y → SA Γ y x → S Γ (.typ x) (.typ y)
    /-- S-Empty and S-Str: each field on the right has a partner on the left. -/
    | str {Γ r r'} : r'.rest = none → (∀ l c', r'.look l = some c' → (r.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → S Γ c c') → S Γ (.str r) (.str r')
    /-- S-Fun, for impure arrows. -/
    | fun_ {Γ ks s x ks' s' x'} (δ : Nat → STy) : Pick (ks' ++ Γ) ks δ →
        S (ks' ++ Γ) s' (s.subst (fill δ ks.length ks'.length)) →
        SA (ks' ++ Γ) (x.subst (fill δ ks.length ks'.length)) x' → S Γ (.fn ks s x) (.fn ks' s' x')
  inductive SA : KCtx → ATy → ATy → Prop
    | abs {Γ ks s ks' s'} (δ : Nat → STy) : Pick (ks ++ Γ) ks' δ →
        S (ks ++ Γ) s (s'.subst (fill δ ks'.length ks.length)) → SA Γ (.ex ks s) (.ex ks' s')
end

/-! ## Elaboration -/

/-- `{r₁, r₂}`, as a flat row. -/
def Row.app (r₁ r₂ : Row) : Row := Row.ofFlat (r₁.fields ++ r₂.fields) none

/-- `r₁` without the labels of `r₂`. -/
def Row.minus (r₁ r₂ : Row) : Row := Row.ofFlat (r₁.fields.filter fun f => !r₂.labels.contains f.1) none

mutual
  /-- `Γ ⊢ T ⇝ Ξ` -/
  inductive T : Ctx → Ty → ATy → Prop
    /-- T-Path: the expression must be pure, and make no abstract types. -/
    | path {C e x} : E C e .P (.ex [] (.typ x)) → T C (.path e) x
    | type {C} : T C .type (.ex [.ty] (.typ (.ex [] (.var 0))))
    | bool {C} : T C .bool (.ex [] .bool)
    | int {C} : T C .int (.ex [] .int)
    | str {C Ds ks r} : D C Ds ks r → T C (.rcd Ds) (.ex ks (.str r))
    | fun_ {C x T₁ T₂ ks s y} : T C T₁ (.ex ks s) → T ((C.bind ks).push (some x) s) T₂ y →
        T C (.fn x T₁ T₂) (.ex [] (.fn ks s y))
    /-- T-Sing, for `type T`. -/
    | singT {C U x} : T C U x → T C (.eqTy U) (.ex [] (.typ x))
    /-- T-Sing, for `E : T`, which 1ML defines as `(fun (X : T) ⇒ X) E`. -/
    | singA {C e U s' ks s} (δ : Nat → STy) : E C e .P (.ex [] s') → T C U (.ex ks s) → Pick C.kinds ks δ →
        S C.kinds s' (s.subst (fill δ ks.length 0)) → T C (.eqAnn e U) (.ex [] (s.subst (fill δ ks.length 0)))
  /-- `Γ ⊢ D ⇝ ∃ks. {r}`: rules D-Var, D-Incl, D-Empty, each combined with D-Seq. -/
  inductive D : Ctx → Decs → List Kind → Row → Prop
    | empty {C} : D C .nil [] .nil
    | var {C l U Ds k s k' r} : l ≠ restLabel → T C U (.ex k s) → D ((C.bind k).push (some l) s) Ds k' r →
        l ∉ r.labels → D C (.field l U Ds) (k' ++ k) (Row.app (.cons l (s.rename (· + k'.length)) .nil) r)
    | incl {C U Ds k q k' r} : T C U (.ex k (.str q)) → D ((C.bind k).push none (.str q)) Ds k' r →
        (∀ l ∈ q.labels, l ∉ r.labels) →
        D C (.incl U Ds) (k' ++ k) (Row.app (q.rename (· + k'.length)) r)
  /-- `Γ ⊢ E :η Ξ` -/
  inductive E : Ctx → Exp → Eff → ATy → Prop
    | var {C x s} : C.Has x s → E C (.var x) .P (.ex [] s)
    | type {C U x} : T C U x → E C (.ty U) .P (.ex [] (.typ x))
    | true {C} : E C .true .P (.ex [] .bool)
    | false {C} : E C .false .P (.ex [] .bool)
    | lit {C k} : E C (.lit k) .P (.ex [] .int)
    | if_ {C x e₁ e₂ U η₁ η₂ y y₁ y₂} : C.Has x .bool → E (C.push none (.str .nil)) e₁ η₁ y₁ →
        E (C.push none (.str .nil)) e₂ η₂ y₂ → T C U y → SA C.kinds y₁ y → SA C.kinds y₂ y →
        E C (.ite x e₁ e₂ U) ((η₁.join η₂).join (eff y)) y
    | str {C Bs η x} : B C Bs η x → E C (.rcd Bs) η x
    | dot {C e l η ks r s} : E C e η (.ex ks (.str r)) → r.look l = some s → E C (.dot e l) η (.ex ks s)
    /-- E-Fun, with every function impure. -/
    | fun_ {C x U e η ks s y} : T C U (.ex ks s) → E ((C.bind ks).push (some x) s) e η y →
        E C (.fn x U e) .P (.ex [] (.fn ks s y))
    | app {C f x ks s y s'} (δ : Nat → STy) : C.Has f (.fn ks s y) → C.Has x s' → Pick C.kinds ks δ →
        S C.kinds s' (s.subst (fill δ ks.length 0)) → E C (.app f x) .I (y.subst (fill δ ks.length 0))
    | seal {C x U s y} : C.Has x s → T C U y → SA C.kinds (.ex [] s) y → E C (.seal x U) (eff y) y
  /-- `Γ ⊢ B :η Ξ`: rules B-Var, B-Incl, B-Empty, each combined with B-Seq. -/
  inductive B : Ctx → Binds → Eff → ATy → Prop
    | empty {C} : B C .nil .P (.ex [] (.str .nil))
    | var {C l e Bs η η' k s k' r} : l ≠ restLabel → E C e η (.ex k s) →
        B ((C.bind k).push (some l) s) Bs η' (.ex k' (.str r)) →
        B C (.field l e Bs) (η.join η') (.ex (k' ++ k)
          (.str (Row.app (Row.minus (.cons l (s.rename (· + k'.length)) .nil) r) r)))
    | incl {C e Bs η η' k q k' r} : E C e η (.ex k (.str q)) →
        B ((C.bind k).push none (.str q)) Bs η' (.ex k' (.str r)) →
        B C (.incl e Bs) (η.join η') (.ex (k' ++ k)
          (.str (Row.app (Row.minus (q.rename (· + k'.length)) r) r)))
end

end OneML.ML
