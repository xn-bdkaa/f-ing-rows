# Layer 2 on paper: row-polymorphic functors over F-ing signatures

Status: worked design (2026-12-10). This refines `design.md` §4. Everything here is argued on
paper; nothing is mechanised yet. The precise rules are in `layer2-spec.md` (2026-12-11). The decision points are collected in §9, grouped by kind (calculus, proof, surface).

> **Review, 2026-12-10.** A problem-hunting pass over D1–D6 (§9) changed three proposals and
> sharpened one:
> * **D2:** forbidding `include` on open rows is kept, and gets a real replacement: module-level
>   `M with B` (bindings in M's scope, allowed to override; only M's *named* components come
>   into scope). This mirrors Layer 1's `S with D`.
> * **D4:** "one tail per record" is too strict for bodies: `X + Y` of two open arguments needs
>   `{…, ..ρ₁, ..ρ₂}`. Refined: several tails are allowed in *results and bodies* (combined by
>   Rose's `⊙` with disjointness), but still **one tail per record in functor domains**, where
>   matching must split the remainder.
> * **D6:** option (b) made concrete: open records are represented as
>   `{named} × α_ρ`, with iso coercions `split`/`join` inserted at instantiation.
> * **D1, D3, D5:** proposals kept. Notes added (non-monotonicity of exact remainder; L for
>   unannotated results; join on open rows).

Notation follows F-ing:

* `[τ]` is a value component, `[= τ]` a type component (kind Ω only, as in the Lean skeleton);
* `Ξ = ∃α.Σ` is an abstract signature;
* `Γ` binds type variables (`α`), row variables (`ρ`), module variables (`X : Σ`, always with
  a *concrete* Σ, as in F-ing) and lacks constraints.

---

## 1. Syntax

    rows        r ::= ∅ | l : Σ, r | ρ              (at most one row variable, only in the tail)
    concrete    Σ ::= [τ] | [= τ] | [= Ξ] | {r} | ∀α ρ̄. P ⇒ Σ → Ξ
    abstract    Ξ ::= ∃α.Σ
    constraints P ::= ρ # L                          (ρ lacks every label in the finite set L)

`{r}` with a closed `r` is an ordinary F-ing structure signature. `{l : Σ, ..ρ}` is an *open*
structure signature. Row variables are bound only by functor signatures (`∀α ρ̄`), and in Γ
while checking a functor body. Binding them by `∃` (*abstract rows*) is decided (D3) and
scheduled after `∀ρ`; see §7, Example 6, and §9.1.

**Row-variable occurrences.** ρ may occur in a functor's domain Σ and in its codomain Ξ, at
any depth, always as the tail of some record.

## 2. Well-formedness

    Γ ⊢ ∅ ok_L
    Γ ⊢ Σ ok    l ∉ L    Γ ⊢ r ok_{L ∪ {l}}
    ─────────────────────────────────────── (field)
    Γ ⊢ (l : Σ, r) ok_L

    ρ # L' ∈ Γ    L ⊆ L'
    ──────────────────── (tail)
    Γ ⊢ ρ ok_L

    Γ ⊢ r ok_∅
    ──────────
    Γ ⊢ {r} ok

A record is well-formed if its named labels are distinct *and* the tail row variable is known
to lack all of them.

**Functor signatures.** The constraint on ρ must cover **every** label that appears next to ρ,
in the domain *and* in the codomain:

    Γ, α, ρ, ρ # L ⊢ Σ ok    Γ, α, ρ, ρ # L ⊢ Ξ ok
    ───────────────────────────────────────────── (fct-ok)
    Γ ⊢ ∀α ρ. ρ # L ⇒ Σ → Ξ ok

In practice L is *inferred* as the union of all named labels sitting next to ρ anywhere in Σ
and Ξ. The programmer never writes it. Example 2 (§7) shows what goes wrong without the
codomain part.

## 3. Subtyping with row tails

F-ing's rules are unchanged on closed records. For tails:

    Γ ⊢ r₁ ≤ r₂  (F-ing width/depth on the named parts)
    ────────────────────────────────────────────────── (open-open)
    Γ ⊢ {r₁, ..ρ} ≤ {r₂, ..ρ}

    Γ ⊢ r₁ ≤ r₂
    ─────────────────────── (open-closed: forget the tail)
    Γ ⊢ {r₁, ..ρ} ≤ {r₂}

* **No rule for `{r₁} ≤ {r₂, ..ρ}` with a *rigid* ρ.** A closed record cannot be shown to
  contain an unknown row. (A *flexible* ρ is solved by matching, §4.)
* **No rule for `{r₁, ..ρ₁} ≤ {r₂, ..ρ₂}` with ρ₁ ≠ ρ₂.** Different rigid tails are unrelated.
* Both rules have coercions that rebuild the record (keep the named fields of `r₂`, and keep or
  drop the tail). This preserves **invariant I1** (`design.md` §4.5): run-time records have
  exactly their static fields. Coercion `(open-closed)` needs record *restriction* in the
  target; `(open-open)` needs restriction plus extension. Both exist in Rω (§6).

## 4. Matching with row variables

F-ing matching is `Γ ⊢ Σ ≤ ∃α.Σ' ↑ τ`: find τ by *lookup* (each α is rooted at some `[= α]` in
Σ'), then check `Σ ≤ Σ'[τ/α]`. Matching against a functor *domain* additionally solves the
functor's row variables.

### 4.1 The exact-remainder rule

    Γ ⊢ Σ ≤ ∀α ρ.(ρ # L ⇒ Σ_dom → Ξ)  ↑ τ, r     iff
      (1) τ found by lookup as in F-ing,
      (2) r := rem(Σ, Σ_dom) as defined below,
      (3) Γ ⊢ r lacks L                          (no label of L in dom(r)),
      (4) Γ ⊢ Σ ≤ Σ_dom[τ/α, r/ρ].

`rem` walks Σ_dom and Σ in parallel and solves each row variable at the record where it sits:

    rem({l₁ : Σ₁ … lₙ : Σₙ, k₁ : Σ'₁ …}, {l₁ : Σ''₁ … lₙ : Σ''ₙ, ..ρ}) = [ρ ↦ {k₁ : Σ'₁, …}] ∪ ⋃ᵢ rem(Σᵢ, Σ''ᵢ)

That is, ρ is assigned the source's fields that the target does not name. If the source record
is itself open, its rigid tail goes into the remainder too:

    rem({l̄ : Σ̄, k̄ : Σ̄', ..ρ'}, {l̄ : Σ̄'', ..ρ}) = [ρ ↦ {k̄ : Σ̄', ..ρ'}] ∪ …

**Determinism.** τ is unique by F-ing's lookup lemma. r is a function of the two signatures.
So matching is deterministic and decidable whenever F-ing's is.

### 4.2 Why *exact*, and the variance trap

Declaratively, any r with `Σ ≤ Σ_dom[τ/α, r/ρ]` would make condition (4) hold. For example, r
could be a width or depth *supertype* of the remainder, or could drop some of it. So the
declarative relation has many solutions. Is the exact remainder *principal*, i.e. does it give
the best result type?

* If ρ occurs in the codomain Ξ only **covariantly**, then yes. The exact remainder r₀ is below
  every other solution r, and `Ξ[r₀] ≤ Ξ[r]` by monotonicity. So r₀ gives the most precise
  result.
* If ρ occurs **contravariantly** in Ξ (for example, the result contains a functor that takes
  `{..ρ}`), monotonicity flips. The exact remainder gives the *least* useful result in that
  position, and there need not be a best solution.

**Decision (proposed):** make the declarative rule itself require the exact remainder
(`r = rem(Σ, Σ_dom)`). The declarative and algorithmic relations then coincide, and the
principality question disappears. The lost flexibility can be recovered explicitly: a client
who wants a coarser ρ first coerces the argument (`(X :> S')` or `X − l`) and then applies the
functor. Example 4 (§7) shows the contravariant case.

The alternative, restricting ρ to covariant occurrences in Ξ, keeps a declarative "any
solution" rule principal but forbids useful signatures. See §9, decision D1.

### 4.3 Functor-signature subtyping

F-ing's rule `∀α.Σ → Ξ ≤ ∀α'.Σ' → Ξ'` introduces α', matches `Σ' ≤ ∃α.Σ ↑ τ`, and checks
`Ξ[τ/α] ≤ Ξ'`. With rows:

    Γ, α', ρ', ρ' # L' ⊢ Σ' ≤ ∀α ρ.(ρ # L ⇒ Σ → ·)  ↑ τ, r
    Γ, α', ρ', ρ' # L' ⊢ Ξ[τ/α, r/ρ] ≤ Ξ'
    ──────────────────────────────────────────────────────────
    Γ ⊢ ∀α ρ.(ρ # L ⇒ Σ → Ξ) ≤ ∀α' ρ'.(ρ' # L' ⇒ Σ' → Ξ')

* Here the source Σ' is open with the rigid ρ'. So `rem` yields `r = {k̄ : Σ̄', ..ρ'}` (§4.1),
  where k̄ are the labels Σ' names but Σ does not. Condition (3), `r lacks L`, splits into
  `k̄ ∩ L = ∅` and `ρ' lacks L`. The latter follows from Γ's `ρ' # L'` exactly when **L ⊆ L'**.
  So a **more polymorphic functor is below a less polymorphic one when its lacks constraint is
  implied** (and the extra named fields avoid it).
* If Σ' names a label that Σ also leaves to ρ, fine: it lands in r. If Σ names a label that Σ'
  only has inside ρ', matching **fails**, because the rigid tail cannot be inspected. This is
  sound and principal, at the price of incompleteness w.r.t. a semantic notion of "ρ' might
  contain l". That is the standard behaviour of rigid row variables.

## 5. Elaboration of modules

F-ing's module rules are kept. The changes are: Γ may bind row variables and lacks
constraints; module variables still get **concrete** signatures (possibly open); and two new
forms build open-row results.

### 5.1 Functors

    Γ ⊢ S ⇝ ∀-header: ∃α.Σ_dom with row variables ρ̄ (each record tail written `..ρ` in S)
    L = labels next to ρ in S and in the result signature (inferred)
    Γ, α, ρ̄, ρ̄ # L, X : Σ_dom ⊢ M : Ξ ⇝ e
    ─────────────────────────────────────────────────────────────── (fun)
    Γ ⊢ fun X : S ⇒ M : ∀α ρ̄. ρ̄ # L ⇒ Σ_dom → Ξ  ⇝  Λα ρ̄. λX:Σ_dom. e

Surface syntax for an open signature: `sig val run : unit → unit; ..ρ end`, with ρ a
row-variable name scoped to the functor header and result annotation.

### 5.2 Application

    Γ(X₁) = ∀α ρ̄. P ⇒ Σ_dom → Ξ     Γ(X₂) = Σ     Γ ⊢ Σ ≤ ∀α ρ̄.(P ⇒ Σ_dom → ·) ↑ τ, r ⇝ f
    ────────────────────────────────────────────────────────────────────────────────────── (app)
    Γ ⊢ X₁ X₂ : Ξ[τ/α, r/ρ̄]  ⇝  X₁ τ r (f X₂)

This is literally F-ing's rule, with `r` passed alongside `τ`. Because Γ(X₂) is concrete
(F-ing's invariant: every module variable is bound after unpacking), any abstract types
mentioned in r are **already variables in Γ**. Their scope and generativity are handled by the
enclosing unpack/repack exactly as in F-ing (Example 3, §7).

### 5.3 Building open results without `include`

Inside a functor body, X has an open signature `{named, ..ρ}`. How does the body produce
`{named', ..ρ}`? Not with `include X`. F-ing's `include M` binds one identifier per component
label, and the labels in ρ are unknown. This is **Rossberg's `include` obstacle**, which already
arises in F-ing as soon as Γ contains open signatures.

Answer: use the Layer 1 **module operations**, which work on whole records:

    Γ ⊢ M₁ : ∃α₁.{r₁, ..ρ} ⇝ e₁    Γ ⊢ M₂ : ∃α₂.{r₂} ⇝ e₂    dom(r₂) ∩ dom(r₁) = ∅    Γ ⊢ ρ lacks dom(r₂)
    ───────────────────────────────────────────────────────────────────────────────────────────── (ext-open)
    Γ ⊢ M₁ + M₂ : ∃α₁α₂.{r₁, r₂, ..ρ}     ⇝ unpack/repack, with record extension in the target

    Γ ⊢ M : ∃α.{l : Σ, r, ..ρ} ⇝ e
    ─────────────────────────────── (remove-open)
    Γ ⊢ M − l : ∃α.{r, ..ρ}          ⇝ unpack/repack, with record restriction in the target

    Γ ⊢ M₁ : ∃α₁.{r₁, ..ρ} ⇝ e₁    Γ ⊢ M₂ : ∃α₂.{r₂} ⇝ e₂    Γ ⊢ ρ lacks dom(r₂)
    ──────────────────────────────────────────────────────────────── (override-open)
    Γ ⊢ M₂ // M₁ : ∃α₁α₂.{r₂, (r₁ ∖ dom r₂), ..ρ}

**Rule for `include`:** `include M` is allowed only when M's signature is closed. For open M,
the programmer writes `M + struct … end`, or names the components they need (`val run = X.run`).
This is option 3 of `design.md` §9.2, and it suffices for all the examples below.

**Module-level `M with B` (added in review).** The dependent counterpart of Layer 1's `S with D`
(`layer1.md` §2a). It is the natural replacement for `include M; B` in functor bodies:

    Γ ⊢ M : ∃α.{r, ..ρ} ⇝ e       Γ, α, (named components of r in scope) ⊢ B : ∃β.{r_B} ⇝ e_B
    Γ ⊢ ρ lacks (dom r_B ∖ dom r)
    ─────────────────────────────────────────────────────────────────────────────────── (with-open)
    Γ ⊢ M with B : ∃αβ.{(r ∖ dom r_B) ⊎ r_B, ..ρ}

* Only the **named** components of M are brought into scope for B. The unknown components in ρ
  are not, which is exactly why `include` cannot be supported.
* B may **override** named components (`val getWeatherData = memoise X.getWeatherData`) and
  **add** new ones, provided ρ lacks them.
* With it, Example 1's body reads naturally:

      = X with struct
          val getWeatherData = memoise X.getWeatherData
          val flush = …
        end

* It is elaborated with `restrict` and `concat` (`layer1.md` §5), so I1 holds.

**The lacks side-conditions are discharged from Γ.** In `fun X : S ⇒ X + struct val log = … end`,
the constraint `ρ # {log}` comes from the inferred L of rule (fun), because `log` appears next
to ρ in the result.

## 6. Target and invariant I1

Layer 2 elaborates into an Fω extended with:

* row kind, row variables in records, and type/row abstraction and application;
* lacks predicates as erasable assumptions;
* record **extension** `e with {l = e'}` (precondition: l absent), **restriction** `e ∖ l`, and
  projection.

These are a fragment of Rω (Hubers–Morris), instantiated with a *disjoint* (non-overwriting)
row theory. Soundness of elaboration is then: *if Γ ⊢ M : Ξ ⇝ e, then ⟦Γ⟧ ⊢_Rω e : Ξ*.
Soundness of the language is inherited from Rω, just as F-ing inherits it from Fω.

**Alternative (D6):** compile rows away into **plain Fω** by evidence passing, following Rose's
translation into System F (`prior-art.md` §4, `design.md` §4.3 option (b)).

*Made concrete in review: the product representation.*
* An open record type `{named, ..ρ}` is represented in Fω as the product
  `{named} × α_ρ`, where `α_ρ` is an ordinary type variable standing for the closed record of
  ρ's fields.
* A row-polymorphic functor `∀α ρ. … ⇒ {named, ..ρ} → Ξ` becomes `∀α α_ρ. {named} × α_ρ → Ξ•`.
  No evidence arguments are needed for the *exact-remainder* discipline.
* At application with `r = rem(Σ, Σ_dom)`, two **isomorphisms** are inserted, both computable
  from the (known) concrete signatures:
  * `split : {named ∪ r} → {named} × {r}` on the argument;
  * `join : {named'} × {r} → {named' ∪ r}` on every occurrence of ρ in the result.

  For ρ in contravariant positions of the result (e.g. inside a functor component), the
  coercion is applied in the opposite direction. Since split and join are inverse isos, both
  directions exist. This is the same kind of type-directed coercion F-ing's matching already
  synthesises.
* Several tails in a body (D4 refinement) are products of several `α_ρ`s.
* **I1 holds trivially:** every value is a closed record or a product of closed records, and
  split/join rebuild exactly.

Option (a) (an Rω target) needs no coercions, but relies on Rω's metatheory, which has not been
checked here (whether it is mechanised is unknown). After this review, (b) is the stronger
proposal.

**I1 holds by construction:** every value of type `{r, ..ρ}` in the target is a record with
exactly those fields. All coercions are total record rebuilds (§3), extension requires absence
(no hidden field can collide), and ρ is instantiated with the exact remainder (§4.1), so no
"forgotten" field is ever passed through.

## 7. Worked examples

Abbreviations: `loc`, `day` are core types. `δ, ω, θ, γ` are abstract type variables.

### Example 1: `Cached` on `WEATHER` (the motivating case)

    signature WEATHER = sig
      type data; val getWeatherData : loc → day → data
      type wind; val getWind : loc → day → wind
      type temp; val getTemp : loc → day → temp
    end
    ⟹ ∃δ ω θ. {data : [= δ], getWeatherData : [loc → day → δ],
                wind : [= ω], getWind : [loc → day → ω],
                temp : [= θ], getTemp : [loc → day → θ]}

    functor Cached (X : sig type data; val getWeatherData : loc → day → data; ..ρ end)
      : sig type data = X.data; val getWeatherData : loc → day → data; val flush : unit → unit; ..ρ end
      = (X − getWeatherData) + struct
          val getWeatherData = memoise X.getWeatherData
          val flush = …
        end

**Signature.** The labels next to ρ are `{data, getWeatherData, flush}`, so

    Cached : ∀δ ρ. ρ # {data, getWeatherData, flush} ⇒
               {data : [= δ], getWeatherData : [loc → day → δ], ..ρ}
             → ∃∅. {data : [= δ], getWeatherData : [loc → day → δ], flush : [unit → unit], ..ρ}

**Body.** With `X : {data : [= δ], getWeatherData : […], ..ρ}`:

* `X − getWeatherData : {data : [= δ], ..ρ}` (remove-open);
* the struct has `{getWeatherData : [loc → day → δ], flush : [unit → unit]}`;
* `+` needs `ρ lacks {getWeatherData, flush}`, which follows from Γ (ext-open);
* the result is `{data, getWeatherData, flush, ..ρ}`, equal to the declared result up to
  field order. ✓

**Application.** `structure W :> WEATHER = …`, then `structure C = Cached W`:

* After unpacking W, Γ has `δ ω θ` and `W : {data : [= δ], getWeatherData : …, wind, getWind, temp, getTemp}`.
* Lookup gives τ = δ (rooted at `data`).
* `rem` gives `r = {wind : [= ω], getWind : [loc → day → ω], temp : [= θ], getTemp : [loc → day → θ]}`.
* `r lacks {data, getWeatherData, flush}`. ✓
* Result: `{data : [= δ], getWeatherData : …, flush : …, wind : [= ω], getWind : …, temp : [= θ], getTemp : …}`.

Two things to notice:

* `C.wind` **is** `W.wind` (both `ω`), so sharing is preserved through the functor, with no
  `where type` needed.
* `C` matches `WEATHER` again (with a `flush` extra), so it can be sealed or passed to other
  functors expecting `WEATHER`.
* *Corrected 2026-12-11 (prototype, `ProtoRowsTests.lean`):* `Cached C` is **rejected**. The
  exact remainder of `C` now contains `flush`, which ρ must lack. `Cached (C − flush)` works.
  This is D1 and Example 2 working as designed; the earlier claim that `Cached` composes with
  itself directly was wrong.

**With F-ing alone (width subtyping):** the result could only mention `data` and
`getWeatherData`, and `wind` and `temp` would be lost.

### Example 2: why L must include codomain labels

Suppose L were taken from the domain only: `Cached : ∀δ ρ. ρ # {data, getWeatherData} ⇒ …`.
Apply it to a module that already has a `flush` field:

    W' : {data : [= δ], getWeatherData : …, flush : [int]}
    r = {flush : [int]}         (lacks {data, getWeatherData}: passes)
    result: {data, getWeatherData, flush : [unit → unit], flush : [int]}   ✗ duplicate label

The body's `+` would also be unjustified: it needs `ρ lacks {flush}`, which Γ no longer
provides. With L from rule (fun), condition (3) of matching rejects the application with a
clear message ("argument already has `flush`"). The user can then write `Cached (W' − flush)`.

### Example 3: abstract types inside ρ, then sealing

    structure W :> WEATHER = …
    structure C = Cached W
    structure C' :> WEATHER = C          (* seal again *)

* `C : {…, wind : [= ω], …}` with ω from W's unpack (in Γ).
* At top level, F-ing's binding-sequence rule repacks:
  `structure W = …; structure C = Cached W` has signature `∃δ ω θ. {W : {…}, C : {…}}`.
  ω occurs in both, so sharing is visible to clients: `C.wind = W.wind`.
* Sealing `C :> WEATHER` matches the concrete signature of C against WEATHER's ∃. It finds τ by
  lookup and **packs fresh** abstract types, so `C'.wind ≠ W.wind`. This is standard F-ing
  generativity, and ρ played no part.

**Conclusion:** abstract types flowing through ρ need **no new mechanism**. They are ordinary
Γ-variables because module variables are bound with concrete signatures. This resolves the
"check carefully" note of `design.md` §4.1.

### Example 4: contravariant ρ (why the remainder is exact)

    F : ∀ρ. ρ # {a} ⇒ {a : [int], ..ρ} → ∃∅.{use : [= ∀β̄ … ]}   (schematically)
    where the result contains a functor  Use : ∀∅.{..ρ} → ∃∅.{}

Applied to `{a : [int], b : [int], c : [int]}`, the exact remainder is `r₀ = {b, c}`, so
`Use : {b : [int], c : [int]} → …`. A client might prefer `r = {b}`, giving `Use : {b} → …`,
which is *more* applicable since it requires less. Neither r₀ nor `{b}` is best for all
clients. Under the exact-remainder rule, F returns `Use : {b, c} → …`. The client who wants
`{b}` applies `F (X − c)` instead, which is explicit and predictable. (Decision D1.)

### Example 5: functor-signature subtyping with rigid rows

    G₁ : ∀ρ. ρ # {a}    ⇒ {a : [int], ..ρ} → ∃∅.{a : [int], ..ρ}
    G₂ : ∀ρ'. ρ' # {a, b} ⇒ {a : [int], b : [int], ..ρ'} → ∃∅.{a : [int], b : [int], ..ρ'}

Is `G₁ ≤ G₂` (can G₁ be used where G₂ is expected)?

* Introduce ρ' with `ρ' # {a, b}`. Match `{a, b, ..ρ'} ≤ G₁'s domain`.
* `rem` gives `r = {b : [int], ..ρ'}`. `r lacks {a}` holds: `k̄ = {b}` avoids `{a}`, and
  `L = {a} ⊆ L' = {a, b}`. ✓
* Codomain: `{a, ..ρ}[r/ρ] = {a, b, ..ρ'} ≤ {a, b, ..ρ'}`. ✓ So `G₁ ≤ G₂`.

Is `G₂ ≤ G₁`? Introduce ρ with `ρ # {a}`. Match `{a, ..ρ} ≤ G₂'s domain {a, b, ..ρ'}`. This
needs `b` in the source, but `b` could only be inside the rigid ρ, so matching **fails**. This
is correct: G₂ needs a `b` that G₁'s callers need not provide.

### Example 6: abstract rows (D3)

A server library hands out request handlers that carry internals it needs back later. Clients
wrap handlers with their own middleware, but must not see, use or forge the internals.

    signature SERVER = sig
      row internal                                  (* abstract row *)
      structure H : sig val serve : req → resp; ..internal end
      functor Register (X : sig val serve : req → resp; ..internal end) : sig end
    end
    ⟹ ∃ρ. ρ # {serve} ⇒ { H        : {serve : [req → resp], ..ρ},
                           Register : {serve : [req → resp], ..ρ} → ∃∅.{} }

The implementation seals with `ρ := {metrics : [Metrics.t], trace : [Trace.t]}`. A client's
middleware is ordinary row-polymorphic code:

    functor Timed (X : sig val serve : req → resp; ..σ end)
      : sig val serve : req → resp; ..σ end
      = X with struct val serve = fun r → time (fun () → X.serve r) end

    structure T = Timed S.H         (* σ := ρ: the exact remainder of S.H is the abstract row *)
    structure _ = S.Register T      (* the library gets metrics and trace back *)

* `Timed S.H` needs `ρ # {serve}`, which is packed in SERVER.
* `T.metrics` is rejected: ρ is abstract.
* `T + struct val metrics = … end` is rejected: ρ is not known to lack `metrics`.
* `S.Register (struct val serve = … end)` is rejected: `{}` is not ρ, so handlers cannot be
  forged. The library may change its internals without breaking clients.
* Without `∃ρ`: exposing the internals loses abstraction; sealing `H` to `{serve}` deletes them
  at run time (coercive subtyping), so `Register` cannot get them back.

## 8. Things that do *not* change, or are deliberately excluded

1. **Generativity** of functors (`→ ∃β`) is untouched. Row variables are universally bound and
   carry no generativity. Applicative functors (JFP F-ing) are not considered here.
2. **Avoidance** still never arises. Signatures keep all abstract types (F-ing). `rem` and the
   row operations only rearrange fields over variables already in scope.
3. **Row variables under `∃` come second.** Abstract rows `∃ρ.{a, ..ρ}` are part of Layer 2
   (D3, decided), but the rules in §1–§6 cover `∀ρ` only; `∃ρ` is added afterwards as a
   conservative extension (§9.1).
4. **One row variable per record in functor *domains*.** Matching would otherwise have to split
   the source's remainder between ρ₁ and ρ₂, which is ambiguous. *(Refined in review:* in
   *results and bodies*, several tails are allowed, e.g. `X + Y` for `X : {a, ..ρ₁}`,
   `Y : {b, ..ρ₂}` gives `{a, b, ..ρ₁, ..ρ₂}`. This needs the constraint `ρ₁ # ρ₂` (Rose's
   `ρ₁ ⊙ ρ₂ ∼ ρ₃` in the simple row theory), inferred like L. It is never solved by matching, so
   determinism is unaffected.)
5. **Kind Ω only.** Matching lookup for higher kinds follows F-ing, and `rem` is
   kind-independent. To be checked when higher kinds are added.

## 9. Decision points

*Restructured 2026-12-11.* The decisions are of three different kinds, and only the first kind
narrows the research:

* **Tier 1, the calculus:** decisions that change which programs are typable, or what types they
  get. These are made now, and each alternative is recorded as a point in the design space.
* **Tier 2, semantics and proof:** decisions about how soundness is shown. The source typing
  rules are the same whatever is chosen. They are made on proof cost, except where they carry a
  research claim (D6).
* **Tier 3, surface language:** source syntax and conveniences. They do not belong in the
  calculus. As in Layer 1 (`layer1.md` §2.4), Layer 2's source language stays a kernel with
  explicit lacks constraints, and these decisions are deferred.

**General framework vs. one instance.** The framework level is the semantic signatures with
tails, with subtyping and matching over them. It could be parametrised by a row theory, as Rose
is (`prior-art.md` §4): a scoped theory, where duplicate labels shadow, would give override
directly. The cost is that matching needs a computable remainder in each theory, and the Lean
development becomes abstract before one instance works. **Approach:** formalize one concrete
instance (simple rows), and state the points where it generalises (D3, D4, the row theory).
Extract the generic version afterwards, once the proofs show what they use.

### 9.1 Tier 1: the calculus

* **D1. Exact remainder.** **[decided 2026-12-11]** At application, ρ is instantiated with
  `r = rem(Σ, Σ_dom)`, required by the declarative rule itself. Matching stays a function, and
  the declarative and algorithmic relations coincide.
  * *Rationale: it is the ML choice.* ML module systems determine witnesses at the application
    (F-ing's lookup gives a unique τ; `rem` gives a unique r) and make subtyping explicit
    (sealing, `X − l`); they do not defer choices to constraints. The precedent is OCaml's
    objects and polymorphic variants: row variables are solved by unification, i.e. exactly the
    remainder, and subtyping is a separate explicit coercion `(x :> t)`. The type checker never
    forgets fields on its own to choose ρ.
  * *Consequence, stated as a property, not fixed:* application is **non-monotone** in the
    argument when ρ occurs contravariantly in the result: a wider argument gives a result that
    is not a subtype (Example 4). This is harmless in F-ing, where module variables keep their
    concrete signature and subsumption is explicit (sealing); a client who wants a coarser ρ
    coerces the argument first.
  * *Considered, not taken:* allow any solution, and restrict ρ to covariant occurrences in the
    codomain. This keeps a declarative "any solution" rule principal but forbids useful
    signatures (Example 4).
  * *Considered, future work:* **Rose-style constrained row variables.** The passed-through
    row stays a variable `r'` with a constraint such as `r' ≲ r` (Rose's containment), chosen
    by whoever uses the result and resolved at the use site; principality is kept by qualified
    types. It is strictly more general: every exact-remainder typing is the instance `r' = r`,
    and it removes the variance trap of §4.2 without explicit coercions. The cost is a
    different calculus: qualified types on module types, constraint inference at module level,
    and the ambiguity problems of type classes. It is the Haskell-style point of the design
    space; exact remainder is the ML-style one. See `roadmap.md` M3.
* **D3. Both row quantifiers: abstract rows.** **[decided 2026-12-11]** Layer 2 has `∃ρ` as
  well as `∀ρ`, mirroring F-ing's two type quantifiers:

  |  | types (F-ing) | rows (Layer 2) |
  |---|---|---|
  | `∀`: the caller chooses | functor parameters `∀α. Σ → Ξ` | row-polymorphic functors `∀ρ. {a, ..ρ} → …` |
  | `∃`: the implementer chooses and hides | abstract types `∃α. {t : [= α], …}` | abstract rows `∃ρ. {a, ..ρ}` |

  * *Why:* `∃α` hides what a type *is*; `∃ρ` hides which *components exist*, while the
    implementation still sees them. A lone `∃ρ.{a, ..ρ}` is equivalent to `{a}` up to subtyping
    (it only avoids the sealing copy); `∃ρ` matters when the hidden row is **shared** between
    components (Example 6). Without it, hiding a component means losing it: F-ing's subtyping
    is coercive. The workaround, one field of abstract type, holds only values and reserves a
    label. OCaml's private row types are the core-level precedent; at module level, our survey
    found none. Rossberg's 1ML remark ("width subtyping … recast as universal and existential
    quantification over row variables") is the inference-motivated use of the same pair.
  * *Shape:* `∃ρ` is hoisted to the outer prefix with the type variables, and its lacks
    constraints are packed with it: `Ξ ::= ∃ᾱ ρ̄. P ⇒ Σ`. Sealing solves ρ by the exact
    remainder (D1 covers both quantifiers). Functor results may mint fresh abstract rows
    (generativity). Under the product representation, `∃ρ` is `∃α_ρ` (no new target feature).
  * *Costs:* I1 becomes "exact, with some fields behind an opaque tail" (the tail is still a
    real value); sealing gets a remainder case; `nf`/N1 order and collect row variables too;
    `include` of a structure with an abstract row is ruled out by D2.
  * *Timing:* `∀ρ` first; `∃ρ` is the next M2 milestone, as a conservative extension that
    reuses the remainder, lacks constraints and product representation.
* **D4. Tails per record.** **[decided 2026-12-11]** **One tail per record everywhere** in
  Layer 2. `X + Y` of two open arguments is rejected.
  * *Why:* with one tail, row unification has a most general unifier (Rémy), so row sharing in
    the join (C8) has a most general solution (principal among maximally absorbing joins, spec J4), and anonymous abstract rows (D7 (c)) are well-defined by the
    exact remainder. Unifying `{..ρ₁, ..ρ₂}` with `{..ρ₃}` is like AC-unification and has
    several incomparable solutions.
  * *Workarounds:* nest instead of merging
    (`struct structure L = X; structure D = Y end`, each substructure with its own tail), or
    close one side by naming what is needed (`X + struct val db = Y.db end`).
  * *Never, in any version:* two tails in a **functor domain**. Matching `{a, b, c}` against
    `{a, ..ρ₁, ..ρ₂}` can split `{b, c}` four ways, so there is no exact remainder (D1).
  * *Generalisation point, recorded:* **several tails in results and bodies**,
    e.g. `{a, b, ..ρ₁, ..ρ₂}`, with the constraint `ρ₁ # ρ₂` (Rose's `ρ₁ ⊙ ρ₂ ∼ ρ₃` in the simple
    row theory), inferred like L and never solved by matching, so determinism is unaffected.
    It also needs subtyping up to reordering of tails, and products `{named} × α₁ × α₂` in the
    target. A conservative extension, but it costs C8's principality.
  * *Join on open rows:* Layer 1's `\/` is defined on closed signatures, or on open signatures
    with the *same* tail. Two different tails need several tails, as above.

* **D7. Naming and rooting abstract rows.** **[decided 2026-12-11: (c)]** *(From the
  correspondence check, §11.1.)* Abstract rows are **named** by row components `row r` /
  `row r = sig … end` and found by lookup, as type components are; when the component is removed,
  the row stays as an **anonymous** abstract row, rooted at a tail and found by the exact
  remainder; rows with neither root are excluded (C6). This mirrors Layer 1's rooted and unrooted
  abstract types. Rejected: (a) anonymous only (no paths, no `where row`); (b) named only (Layer 1
  operations such as `S − internal` would stop being total).

* **D8. Row witnesses in functor subtyping.** **[decided 2026-12-11: option 1″, with the gap stated]**
  *Found by the prototype's law checks (`prototype-plan.md` P2.8), not by design.*

  **The problem.** Rule (fct) (`layer2-spec.md` §3) instantiates the source functor's row
  variables by the exact remainder, as application does (D1). That makes functor subtyping
  **not transitive**:

      F₃ = ∀π # {a, b}. {a, ..π} → {b, ..π}      F₄ = ∀π # {a}. {a, ..π} → {}
      F₃ ≤ ({a} → {}) ≤ F₄,   but  F₃ ≰ F₄

  F₃ can serve as F₄ (drop the caller's tail, run F₃ with `π := ∅`). But (fct) tries only
  `π := π'`, and π' is not known to lack `b`. On the test universe this breaks transitivity on
  108 triples and N1 on 144 pairs.

  **Framing.**
  * The options are different models, not right and wrong.
  * All are sound: whatever they accept has a coercion.
  * They differ in completeness w.r.t. the reference relation "F can be used as G if *some*
    instantiation of F's rows fits". They also differ in decidability, determinism and proof
    cost.
  * D1 is unaffected for application, where the client's argument determines an observable
    result. Only (fct) is in question, because there the checker chooses the witness itself.
    *(Stage 2b showed that the same holds for rule (ex) and sealing. The extension is recorded
    below.)*

  **Options.**
  1. *Search for a witness* below the exact remainder (variants below).
  2. *Keep the exact rule* and drop transitivity. This is a coherent but weaker model:
     subtyping becomes "what the algorithm accepts". **Ruled out by our goals.** The thesis
     ("rows behave like types"), N1 and J2 all presume a preorder, as in F-ing, where witnesses
     are unique and the problem never arises.
  3. *Rose-style constrained row variables* (M3.5). The general answer, but a different
     calculus (qualified types on module types).

  **Exploration of option 1.** Each variant was run against the law universe and against a
  family of functors with record-valued fields and mixed-variance results
  (`ProtoRowsLaws.lean`):

  | Variant | Witnesses tried in (fct) | Transitivity failures (depth family) |
  |---|---|---|
  | spec | the exact remainder | 44 |
  | 1 | width-sub-remainders: drop named fields and/or the tail | 1 |
  | 1′ | as 1, and a kept field may take a component the target puts next to its own row | 0, but beaten by a constructed case |
  | 1″ (proposed) | **computed from bounds**, below | — |

  * **Variant 1 is beaten** when the witness needs a *supertype* of the argument's field, taken
    from the target. Example: `ρ` is used both covariantly and contravariantly in the result,
    and the target speaks of `b : {}` where the argument has `b : {y : int}`.
  * **Variant 1′ is beaten** when the witness must be the *greatest lower bound* of two upper
    bounds. Example: `b : {y}` and `b : {z}` force `b : {y, z}`, which appears nowhere in either
    functor.

  **Lesson.** Searching among components that appear literally can always be defeated. Each
  use of ρ in the domain and codomain bounds the witness from one side:
  * covariant uses give **upper bounds** on each field and may require the tail;
  * contravariant uses and the domain give **lower bounds**.

  **Proposed variant 1″: solve the bounds.**
  * For each label, the component is the glb of its upper bounds (Layer 1's meet), checked
    against the lower bounds.
  * A label with no upper bound is dropped.
  * The tail is kept iff a covariant use requires it.
  * The lacks constraint is then checked on the result.

  The witness is computed, not searched, and it is principal when the glbs exist. Where they may
  not, for functor components, the gap is the same as Layer 1's J3 caveat. Option 1″ is the
  *local, decidable* fragment of option 3: constraints are solved inside one subtyping check,
  instead of being carried in types.

  **Exploration of 1″** (`Ctx.fctSearch := 3`; `collect`, `solveRow`, `glbS`, `lubS` in
  `ProtoRows.lean`):
  * The first version took the glb with Layer 1's meet. It failed on a third family,
    *functor-valued fields*: the meet only *checks* shared functor components, which is right for
    the join with unification (J2) but too weak here.
  * With a real glb, the results are clean. The glb of two monomorphic functors is
    `∀.(D₁ ⊔ D₂) → (C₁ ⊓ C₂)`, which needs the lub of records (keep the shared fields).

  | Family | functors | spec | 1 | 1′ | 1″ |
  |---|---|---|---|---|---|
  | main | 87 | 108 / 144 | 0 / 0 | 0 / 0 | 0 / 0 |
  | record-valued fields, mixed variance | 37 | 44 / 4 | 1 / 0 | 0 / 0 | 0 / 0 |
  | functor-valued fields | 13 | 3 / 0 | 3 / 0 | 0 / 0 (by luck) | 0 / 0 |

  The entries are transitivity / N1 failures. Both constructed counterexamples pass under 1″.

  **Residual gap of 1″ (confirmed, a test):** fields whose upper bounds are *polymorphic*
  functors. Their glb is taken only when they are equivalent, so `b : ∀α.… → {x}` and
  `b : ∀α.… → {y}` do not yield `∀α.… → {x, y}`. This is the same kind of limit as Layer 1's J3
  caveat for functor components, and it is what M3.1 (polymorphic core) would revisit.

  **Decision (2026-12-11): adopt 1″ for the core, with the gap stated.** Rule (fct)
  (`layer2-spec.md` §3) tries the exact remainder first and otherwise solves the bounds. It uses a
  glb/lub defined for values, types, records and monomorphic functors. The prototype uses it by
  default (`Ctx.fctSearch := 3`); level 0 keeps the old rule, to show the counterexamples.
  * *Why 1″ over the alternatives:* option 2 contradicts our claims (S1, N1, J2). Searches (1,
    1′) can always be defeated. Option 3 changes the calculus and stays future work (M3.5).
  * *Follow-up, not core:* close polymorphic functor components, e.g. take the glb when the
    functors' binders and domains coincide up to `nf`. This belongs with M3.1.
  * *Extension* **[decided 2026-12-11: (a)]** *(found by the stage 2b law checks):* the same rule applies wherever
    the checker picks the witness, i.e. rule (ex) and sealing. With the exact remainder there,
    `{H : {a, b}} ≤ {H : {a}} ≤ ∃ρ#{a,b}.{H : {a, ..ρ}}` but not directly; transitivity failed
    on 100 triples of the 2b universe and N1 on 4 pairs. With the extension, both hold. Rows
    found by lookup at a row component are unaffected: components are invariant, so the witness
    is forced. Only application keeps the exact remainder alone.
    Options weighed: **(a)** this extension; **(b)** exact remainder only in (ex) and sealing
    (predictable, never drops fields from a row's position, but transitivity and N1 fail and
    users coerce by hand); **(c)** exact by default plus an explicit witness on `seal`
    (`with ρ = r`; user control, new syntax, ≤ still not transitive). Chose (a): it keeps the
    laws and uses one rule wherever the checker picks a witness; the price is that sealing may
    drop fields sitting in a row's position, which the ordinary coercion does.

### 9.2 Tier 2: semantics and proof

* **D6. Target language.** **[decided 2026-12-11: (b), plain Fω]** Follow F-ing: Layer 2
  elaborates into plain Fω, without extending the calculus. Options:
  * **(a)** an Rω fragment (§6): row kind, record extension and restriction in the target. No
    coercions, but it relies on Rω's metatheory, which has not been checked here.
  * **(b)** plain Fω with the **product representation** `{named} × α_ρ`, where `α_ρ` is an
    ordinary type variable of kind Ω (§6). No new kinds or term forms: it is the existing
    `Target`, and E1/I1 carry over.

  *Research claim attached:* (b) means *row modules are a mode of use of plain Fω*, with
  soundness inherited from F-ing's own target; (a) means they need a richer core.

  *Checked against tier 1* (2026-12-11). Every Layer 2 construct maps to existing target forms:

  | Layer 2 | Target |
  |---|---|
  | `∀ρ` | `∀α_ρ` |
  | `{named, ..ρ}` | `{named} × α_ρ`, written `{named, • : α_ρ}` with a reserved label (`layer2-spec.md` §6) |
  | `∃ρ` (D3) | `∃α_ρ` |
  | row component `[= ρ]` (D7) | `{• : α_ρ} → {}`, as type components |
  | `where row`, row sharing in the join (C7, C8) | substitution on `α_ρ`; signature level only |
  | lacks constraints `ρ # L` | erased: static only |

  *No evidence is needed*, unlike Rose or Gaster–Jones, because no program inspects a row at run
  time: ρ is passed through whole (exact remainder, D1), body operations touch only named fields,
  and removing a label that might lie inside ρ is an error (L5). `α_ρ` stands for a record type,
  so it has kind Ω: System F at kind Ω suffices unchanged. *(Spec, 2026-12-11:* the calculus is
  unchanged, but the Lean `Target` restricts instantiation to core types `Ty`; a row witness is a
  record type, so instantiation must be generalised to `FTy`. System F is impredicative, so this
  is the calculus, not an extension of it.)
* **D6′. Flattening under (b).** **[decided 2026-12-11: lazy flattening]** (`layer2-spec.md`
  §6). Application keeps F-ing's rule with no result coercion (the translation commutes with
  substitution, T1), and flattening is done by the existing `coe` where subtyping is used anyway;
  split/join would need a second, variance-directed coercion generator. The cost is that
  signatures may contain nested tails, so judgements are stated on flat views.
  * **split/join** (§6): substitution flattens `Σ[r/ρ]`, and the iso coercions `split`/`join`
    are inserted on the argument and on every occurrence of ρ in the result, flipping direction
    in contravariant positions.
  * **lazy flattening** (proposed): `Σ[r/ρ]` keeps the nested tail `{named, ..{r}}`. The
    translation then commutes with substitution, `⟦Σ[r/ρ]⟧ = ⟦Σ⟧[⟦r⟧/α_ρ]`, so application
    needs no coercion on the result. Flattening happens only where subtyping is used anyway
    (matching, sealing, `nf`), and `coe` already rebuilds records by label.

### 9.3 Tier 3: surface language (deferred)

* **D2. `include` with open rows.** Forbid (proposed), and offer module-level **`M with B`**
  (§5.3): bindings in M's scope, allowed to override; only M's *named* components come into
  scope. Alternative: row-polymorphic environments, which is Rossberg's harder option. The kernel
  calculus needs neither: `+`, `−` and `//` on whole records suffice (§5.3).
* **D5. Inferred L.** Infer lacks constraints from all labels next to ρ, in the domain and in
  the result (proposed), or require annotations. When the functor's result signature is not
  annotated, L is collected from the body's `+`, `with` and `//`; for signatures written in
  interfaces, L is read off the written signature. The kernel calculus carries L explicitly.
  (In Rose's terms, `ρ # L` is the definedness of `named ⊙ ρ ∼ ζ` in the simple row theory, so
  lacks constraints and combination predicates are interchangeable.)

## 10. What to prove (feeds `design.md` §7)

1. **Matching is deterministic and decidable** (lookup lemma plus `rem` is a function).
2. **Exact remainder is sound:** `Σ ≤ Σ_dom[τ/α, rem(Σ, Σ_dom)/ρ]` whenever the named parts
   match.
3. **Lacks propagation:** rule (fun)'s L makes every `+` in a well-typed body justified, and
   makes the instantiated result well-formed (no duplicates; Example 2).
4. **Subtyping with tails** is reflexive and transitive. Functor subtyping corresponds to
   lacks implication (Example 5).
5. **Elaboration soundness into the Rω fragment, including I1.**
6. **Conservativity:** with no row variables, every rule reduces to F-ing's.
7. **Abstract rows (D3, D7, §11):** sealing with `∃ρ` is sound (lookup at row components,
   exact remainder for anonymous rows; D7 (c)); row sharing in the join (C8) is sound, and principal among lower bounds that absorb as the join does (plain principality fails when an absorbing row also occurs exactly; spec J4); packed lacks
   constraints justify the operations on the abstract row; I1 holds with opaque tails; the
   `∀ρ` rules are unchanged (conservative extension).

## 11. Correspondence check: type mechanisms and their row counterparts

*Added 2026-12-11.* The thesis (`roadmap.md`) says rows behave like types. This section walks
every mechanism F-ing has for types and gives its row counterpart a verdict: **in** (part of
Layer 2), **follows** (in, with no new design: a consequence of other rows), **open** (a decision
is needed), **deferred** or **out**. Verdicts are proposals unless marked decided.

| # | F-ing, for types | Row counterpart | Verdict |
|---|---|---|---|
| C1 | `∀α`: functor type parameters | `∀ρ`: row-polymorphic functors | **in**, designed (§1–§6) |
| C2 | `∃α`: abstract types | `∃ρ`: abstract rows | **in**, decided (D3); after `∀ρ` |
| C3 | Type components `type t` / `[= α]`: give abstract types a *name* and a *root* | Row components `row r` / `[= ρ]` of kind Row | **in**, decided (D7 (c)) |
| C4 | Manifest types `type t = τ` | Manifest rows `row r = sig … end` (row aliases) | **follows** from D7 (c) |
| C5 | Lookup: witnesses of rooted `α` found at their type component | Witness of `∀ρ` found by exact remainder at its tail (D1); witness of named `∃ρ` by lookup at its row component, of anonymous `∃ρ` by remainder (D7 (c)) | **in** |
| C6 | Unrooted abstract types (Layer 1, L1): solved by unification on value types | Unrooted rows: a row variable with no tail occurrence in a positive position (e.g. `SERVER` without `H`: ρ only in `Register`'s domain) | **out** for now: rows do not occur in core types, so no unification can find them, and functor domains give non-unique witnesses. Well-formedness requires every row variable to be rooted (R-row) |
| C7 | `where type t = τ`: substitute for a hoisted `α` | `where row r = r'`: substitute for a hoisted `ρ`, checking `r'` against ρ's lacks constraint | **in** with `∃ρ` (D7 (c)) |
| C8 | Join as sharing: unify hoisted `α₁ = α₂` | Join unifies hoisted rows: `{a, ..ρ₁} \/ {a, ..ρ₂}` gives `ρ₁ = ρ₂`; `{a, b, ..ρ₁} \/ {a, ..ρ₂}` gives `ρ₂ = {b, ..ρ₁}` (Rémy-style row unification, principal for single tails, with a lacks check) | **in** with `∃ρ`, as row *sharing*; J1–J3 restated. Layer 1's "same tail only" becomes the special case |
| C9 | Override ≠ `where type` (O1): overriding a type field disconnects it | Overriding a row component disconnects it from the tails that use ρ | **follows** from D7 (c), by the same argument; L3's warning applies |
| C10 | Generativity: functors mint fresh `∃α` per application | Functors mint fresh `∃ρ` per application | **follows** from hoisting |
| C11 | `nf`: canonical order and gc of the `∃α` prefix (L4) | `nf` orders and collects row variables, with their lacks constraints | **in** with `∃ρ`; N1 extended |
| C12 | Width subtyping: forget fields | Forget the tail (`{r, ..ρ} ≤ {r}`) | **in**, designed (§3) |
| C13 | Depth subtyping on fields | No subtyping inside ρ: the remainder is exact | **in**, designed (D1) |
| C14 | Sealing `M :> S` packs fresh `∃α` | Sealing packs fresh `∃ρ` | **in** with `∃ρ` |
| C15 | Higher kinds `κ → κ'` (type operators) | Row operators (type-level functions on rows, Rω's maps) | **out**, as higher kinds are for Layer 1 |
| C16 | Type variables in core types (`[α → α]`) | Rows in core types (records in the core language) | **out**: the core stays monomorphic and row-free |

### 11.1 The new decision: D7, naming and rooting abstract rows

F-ing gives every abstract type a **type component** that names it (`S.t`) and *roots* it: at
sealing, the witness is found by lookup at that component. The `SERVER` example (§7, Example 6)
already wrote `row internal`, which presumes the row counterpart. Two options:

* **(a) Anonymous abstract rows.** `∃ρ` is rooted only at a record tail, and its witness is
  found by the exact remainder at that tail. No new component sort. But a row cannot be named by
  path, so there is no `where row` (C7), no manifest rows (C4), and other signatures cannot
  mention `S.internal`.
* **(b) Row components** `row r` (abstract, `[= ρ]` of kind Row) and `row r = sig … end`
  (manifest). This is F-ing-faithful: an abstract row is named and rooted at its component, and
  sealing finds its witness by **lookup**, as for types; tails that use ρ are then *checked*
  against it. It gives paths (`S.internal`), `where row` and manifest rows for free. The cost is
  a new component sort in semantic signatures, with its kinding, subtyping and coercion cases.
  *Implementations must define the row* (`row internal = sig val metrics : …; val trace : … end`),
  as they must define abstract types.

  `∀ρ` in functor domains keeps tail rooting and the exact remainder: an argument module is an
  arbitrary structure and has no row component to look up.

* **(c) Both** *(decided 2026-12-11)*. Named rows as in (b), found by lookup. Removing the row
  component (`S − internal`) leaves an **anonymous** abstract row, still rooted at a tail and
  found by the exact remainder, as in (a). Rows with neither a component nor a positive tail
  occurrence are excluded (C6). This mirrors Layer 1 exactly:

  |  | types (Layer 1) | rows (D7 (c)) |
  |---|---|---|
  | named | `type t` / `[= α]`: lookup | `row r` / `[= ρ]`: lookup |
  | name removed, still used | unrooted α: unification on value types (L1) | anonymous ρ: exact remainder at a tail |
  | no root | higher kinds: excluded | only in functor domains: excluded (C6) |

  The remainder already exists for `∀ρ` (D1), so (c) adds no mechanism beyond (b), and it is the
  only option under which every Layer 1 operation stays total on Layer 2 signatures. (b)-only
  would make `S − internal` an error; (a)-only loses paths and `where row`.

  *Caveat:* manifest rows partly overlap with Layer 1's algebra (`S + LOGGING` already composes
  interfaces). Their role is the transparent side of abstract rows (`where row`, revealing a
  row), not a second way to compose signatures.

### 11.2 Summary

* Already designed: C1, C12, C13.
* Part of the `∃ρ` step: C2, C3, C5, C7, C8, C11, C14.
* Follow without new design: C4, C9 (with D7 (c)) and C10.
* Excluded, with reasons: C6 (unrooted rows), C15, C16.
* Genuinely new: **D7** (row components, decided (c)), and **row sharing in the join** (C8), which extends
  Layer 1's join to abstract rows.
