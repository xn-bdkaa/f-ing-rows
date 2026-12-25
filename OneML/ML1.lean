import OneML.ElabComplete

/-!
# 1ML's rules

Transcribed from Figures 6, 7 and 8 of Rossberg, *1ML: Core and Modules United* (JFP), with the paper's rule names.
Types only; the terms of the target are left out.

What is left out or changed, and why:

* **Pure functors over constructors.** In rule T-PFun a hidden type becomes a constructor over *all* type parameters
  `ᾱ₁` of the functor, which may be constructors themselves. Our constructors take types only. So the rule is limited to
  functors that hide nothing or whose parameters are all plain types (`FirstOrder`); there it is the paper's rule
  (`params_eq`). The limit is a parameter `A` of all judgements: with `FirstOrder` they are 1ML's, on this fragment.
  With `Any` a hidden type may be a constructor over those parameters that are plain types, which is what we do.
* **No `where`** (T-Where), which our kernel does not have.
* **Choices are guessed.** The paper's subtyping looks up each abstract type when it reaches it (S-Forget). It says this
  is a technical change to the rule of F-ing modules, which guesses a substitution. Here it is guessed: `Pick`. As in
  S-Forget, what is chosen is a constructor `λᾱ. σ` with a small body.
* **Records are finite maps** in the paper. Here a record is a list of fields, and rule S-Path compares arguments of
  constructors by equality. So what is chosen is taken in canonical form, with its fields sorted.
* **`int` is added**, treated as `bool`.
* **Sums and recursive functions** are added.
* **Recursive types** are added. The paper only sketches them; its prototype has them, equal only to themselves, with
  `roll` and `unroll`.
* **Labels** are any string but `•`, as the paper reserves labels of its own.
* `(= E)` is allowed for `type T` and `E : T`. The paper also allows `E :> T`, but only when `T` hides nothing,
  and then it means `T`.

Purity `P` is `true` and `I` is `false`, so `η ∨ η'` is `&&`, and `η(Ξ)` is `ATy.eff`.
-/

namespace OneML.ML

/-- A functor with type parameters `ks` may hide the types `ks₂`: it hides nothing, or takes plain types only. -/
def FirstOrder (ks ks₂ : List Kind) : Prop := ks₂ = [] ∨ ∀ k ∈ ks, k = .ty 0

def Any (_ _ : List Kind) : Prop := True

/-- Then a hidden type depends on all type parameters, as in the paper. -/
theorem params_eq {ks : List Kind} (h : ∀ k ∈ ks, k = .ty 0) : params ks = List.range ks.length := by
  refine List.filter_eq_self.mpr fun i hi => ?_
  have hlt := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hlt, h _ (List.getElem_mem hlt)]; rfl

/-- `δ` chooses `λᾱ. σ`, with `σ` small, for each of the type variables `ks`. -/
structure Pick (Γ : KCtx) (ks : List Kind) (δ : Nat → Con) : Prop where
  types : AllTy ks
  small : ∀ i n, ks[i]? = some (.ty n) → (δ i).arity = n ∧ (δ i).body.small = true ∧
    (δ i).body.canon = (δ i).body ∧ (δ i).body.Fine (tyKinds n ++ Γ)

/-- Fill in the choices, moving under `m` new binders. -/
def fill (δ : Nat → Con) (n m : Nat) : Subst := Wits.inst ⟨δ, fun _ => .nest .nil⟩ n m

/-! ## Subtyping -/

mutual
  inductive S : KCtx → STy → STy → Prop
    | path {Γ i as} : S Γ (.var i as) (.var i as)
    /-- Recursive types are not in the paper's figures; this is the rule of its prototype. -/
    | rec_ {Γ n b as} : S Γ (.mu n b as) (.mu n b as)
    | bool {Γ} : S Γ .bool .bool
    | int {Γ} : S Γ .int .int
    | type {Γ x y} : SA Γ x y → SA Γ y x → S Γ (.typ x) (.typ y)
    /-- S-Empty and S-Str: each field on the right has a partner on the left. -/
    | str {Γ r r'} : r'.rest = none → (∀ l c', r'.look l = some c' → (r.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → S Γ c c') → S Γ (.str r) (.str r')
    /-- Sums, which the paper does not have: fewer alternatives fit where more are expected. -/
    | sum {Γ r r'} : (∀ l c, r.look l = some c → (r'.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → S Γ c c') → S Γ (.sum r) (.sum r')
    /-- S-Fun, `I ≤ I`. -/
    | funI {Γ ks s x ks' s' x'} (δ : Nat → Con) : Pick (ks' ++ Γ) ks δ →
        S (ks' ++ Γ) s' (s.subst (fill δ ks.length ks'.length)) →
        SA (ks' ++ Γ) (x.subst (fill δ ks.length ks'.length)) x' → S Γ (.fn ks s x) (.fn ks' s' x')
    /-- S-Fun, `P ≤ P`. -/
    | funP {Γ ks s t ks' s' t'} (δ : Nat → Con) : Pick (ks' ++ Γ) ks δ →
        S (ks' ++ Γ) s' (s.subst (fill δ ks.length ks'.length)) →
        S (ks' ++ Γ) (t.subst (fill δ ks.length ks'.length)) t' → S Γ (.pfn ks s t) (.pfn ks' s' t')
    /-- S-Fun, `P ≤ I`. -/
    | funPI {Γ ks s t ks' s' x'} (δ : Nat → Con) : Pick (ks' ++ Γ) ks δ →
        S (ks' ++ Γ) s' (s.subst (fill δ ks.length ks'.length)) →
        SA (ks' ++ Γ) (.ex [] (t.subst (fill δ ks.length ks'.length))) x' → S Γ (.pfn ks s t) (.fn ks' s' x')
  inductive SA : KCtx → ATy → ATy → Prop
    | abs {Γ ks s ks' s'} (δ : Nat → Con) : Pick (ks ++ Γ) ks' δ →
        S (ks ++ Γ) s (s'.subst (fill δ ks'.length ks.length)) → SA Γ (.ex ks s) (.ex ks' s')
end

/-! ## Elaboration -/

/-- `{r₁, r₂}`, as a flat row. -/
def Row.app (r₁ r₂ : Row) : Row := Row.ofFlat (r₁.fields ++ r₂.fields) none

/-- `r₁` without the labels of `r₂`. -/
def Row.minus (r₁ r₂ : Row) : Row := Row.ofFlat (r₁.fields.filter fun f => !r₂.labels.contains f.1) none

variable (A : List Kind → List Kind → Prop)

mutual
  /-- `Γ ⊢ T ⇝ Ξ` -/
  inductive T : Ctx → Ty → ATy → Prop
    | path {C e x} : E C e true (.ex [] (.typ x)) → T C (.path e) x
    | type {C} : T C .type (.ex [.ty 0] (.typ (.ex [] (.var 0 .nil))))
    | bool {C} : T C .bool (.ex [] .bool)
    | int {C} : T C .int (.ex [] .int)
    | str {C Ds ks r} : D C Ds ks r → T C (.rcd Ds) (.ex ks (.str r))
    | fun_ {C x T₁ T₂ ks s y} : T C T₁ (.ex ks s) → T ((C.bind ks).push (some x) s) T₂ y →
        T C (.fn x T₁ T₂) (.ex [] (.fn ks s y))
    /-- T-PFun. `liftPure` moves `∃ᾱ₂` outside: `∃ᾱ'₂. ∀ᾱ₁. Σ₁ →P Σ₂[ᾱ'₂ ᾱ₁ / ᾱ₂]`. -/
    | pfun {C x T₁ T₂ ks s ks₂ t} : T C T₁ (.ex ks s) → T ((C.bind ks).push (some x) s) T₂ (.ex ks₂ t) → A ks ks₂ →
        T C (.pfn x T₁ T₂) (.ex (liftPure ks ks₂ t).1
          (.pfn ks (s.rename (liftR ks.length (· + ks₂.length))) (liftPure ks ks₂ t).2))
    | sum {C Ds r} : D C Ds [] r → r.closed = Bool.true → T C (.sum Ds) (.ex [] (.sum r))
    /-- T-Sing, for `type T`. -/
    | singT {C U x} : T C U x → T C (.eqTy U) (.ex [] (.typ x))
    /-- T-Sing, for `E : T`, which 1ML defines as `(fun (X : T) ⇒ X) E`. -/
    | singA {C e U s' ks s} (δ : Nat → Con) : E C e true (.ex [] s') → T C U (.ex ks s) → Pick C.kinds ks δ →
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
  inductive E : Ctx → Exp → Bool → ATy → Prop
    | var {C x s} : C.Has x s → E C (.var x) true (.ex [] s)
    | type {C U x} : T C U x → E C (.ty U) true (.ex [] (.typ x))
    | true {C} : E C .true true (.ex [] .bool)
    | false {C} : E C .false true (.ex [] .bool)
    | lit {C k} : E C (.lit k) true (.ex [] .int)
    | if_ {C x e₁ e₂ U η₁ η₂ y y₁ y₂} : C.Has x .bool → E (C.push none (.str .nil)) e₁ η₁ y₁ →
        E (C.push none (.str .nil)) e₂ η₂ y₂ → T C U y → SA C.kinds y₁ y → SA C.kinds y₂ y →
        E C (.ite x e₁ e₂ U) (η₁ && η₂ && y.eff) y
    | str {C Bs η x} : B C Bs η x → E C (.rcd Bs) η x
    | dot {C e l η ks r s} : E C e η (.ex ks (.str r)) → r.look l = some s → E C (.dot e l) η (.ex ks s)
    /-- E-Fun, for a pure body. It makes no abstract types, as the paper notes. -/
    | funP {C x U e ks s s'} : T C U (.ex ks s) → E ((C.bind ks).push (some x) s) e true (.ex [] s') →
        E C (.fn x U e) true (.ex [] (.pfn ks s s'))
    /-- E-Fun, for an impure body. -/
    | funI {C x U e ks s y} : T C U (.ex ks s) → E ((C.bind ks).push (some x) s) e false y →
        E C (.fn x U e) true (.ex [] (.fn ks s y))
    /-- E-App, for an impure function. -/
    | appI {C f x ks s y s'} (δ : Nat → Con) : C.Has f (.fn ks s y) → C.Has x s' → Pick C.kinds ks δ →
        S C.kinds s' (s.subst (fill δ ks.length 0)) → E C (.app f x) false (y.subst (fill δ ks.length 0))
    /-- E-App, for a pure function. -/
    | appP {C f x ks s t s'} (δ : Nat → Con) : C.Has f (.pfn ks s t) → C.Has x s' → Pick C.kinds ks δ →
        S C.kinds s' (s.subst (fill δ ks.length 0)) → E C (.app f x) true (.ex [] (t.subst (fill δ ks.length 0)))
    | seal {C x U s y} : C.Has x s → T C U y → SA C.kinds (.ex [] s) y → E C (.seal x U) y.eff y
    /-- Recursive types, as in the prototype, where `rec (X : type => type) => fun (a : type) => type T` defines one.
    Here they are a form of their own, their body is small, and `T` is taken in canonical form. -/
    | rec_ {C t ps U b} : T (C.recCtx t ps) U (.ex [] b) → recOk C.kinds ps.length b.canon = Bool.true →
        E C (.rec_ t ps U) Bool.true (.ex [] (recTy ps.length b.canon))
    | roll {C x U s n b as} : C.Has x s → T C U (.ex [] (.mu n b as)) → S C.kinds s (.unfold n b as) →
        E C (.roll x U) Bool.true (.ex [] (.mu n b as))
    | unroll {C x n b as} : C.Has x (.mu n b as) → E C (.unroll x) Bool.true (.ex [] (.unfold n b as))
    | inj {C l x U s r s'} : C.Has x s → T C U (.ex [] (.sum r)) → r.look l = some s' → S C.kinds s s' →
        E C (.inj l x U) Bool.true (.ex [] (.sum r))
    | case_ {C x h U r s y} : C.Has x (.sum r) → C.Has h s → T C U y → S C.kinds s (.str (r.handlers y)) →
        E C (.case_ x h U) Bool.false y
    /-- Recursive functions, which the paper gets from a primitive `fix`; they are impure there too. -/
    | fix {C f x U V e ks s y η y'} : T C U (.ex ks s) → T ((C.bind ks).push (some x) s) V y →
        E (((C.push (some f) (.fn ks s y)).bind ks).push (some x) s) e η y' → SA (ks ++ C.kinds) y' y →
        E C (.fix f x U V e) Bool.true (.ex [] (.fn ks s y))
  /-- `Γ ⊢ B :η Ξ`: rules B-Var, B-Incl, B-Empty, each combined with B-Seq. -/
  inductive B : Ctx → Binds → Bool → ATy → Prop
    | empty {C} : B C .nil true (.ex [] (.str .nil))
    | var {C l e Bs η η' k s k' r} : l ≠ restLabel → E C e η (.ex k s) →
        B ((C.bind k).push (some l) s) Bs η' (.ex k' (.str r)) →
        B C (.field l e Bs) (η && η') (.ex (k' ++ k)
          (.str (Row.app (Row.minus (.cons l (s.rename (· + k'.length)) .nil) r) r)))
    | incl {C e Bs η η' k q k' r} : E C e η (.ex k (.str q)) →
        B ((C.bind k).push none (.str q)) Bs η' (.ex k' (.str r)) →
        B C (.incl e Bs) (η && η') (.ex (k' ++ k)
          (.str (Row.app (Row.minus (q.rename (· + k'.length)) r) r)))
end

end OneML.ML
