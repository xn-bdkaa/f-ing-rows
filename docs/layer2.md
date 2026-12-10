# Layer 2 on paper: row-polymorphic functors over F-ing signatures

Status: worked design (2026-12-10). This refines `design.md` §4. Everything here is argued on
paper; nothing is mechanised yet. The open decision points are collected in §9.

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
while checking a functor body. They are never bound by `∃`; see §8.3.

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
* `C` matches `WEATHER` again (with a `flush` extra), so `Cached` can be applied repeatedly or
  composed.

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

## 8. Things that do *not* change, or are deliberately excluded

1. **Generativity** of functors (`→ ∃β`) is untouched. Row variables are universally bound and
   carry no generativity. Applicative functors (JFP F-ing) are not considered here.
2. **Avoidance** still never arises. Signatures keep all abstract types (F-ing). `rem` and the
   row operations only rearrange fields over variables already in scope.
3. **No row variables under `∃`.** `∃ρ.{a, ..ρ}` ("some unknown extra fields") would be a sealed
   open structure. It is not needed for the examples, and it would make first-class packages
   and `include` harder. Excluded for now (D3).
4. **One row variable per record in functor *domains*.** Matching would otherwise have to split
   the source's remainder between ρ₁ and ρ₂, which is ambiguous. *(Refined in review:* in
   *results and bodies*, several tails are allowed, e.g. `X + Y` for `X : {a, ..ρ₁}`,
   `Y : {b, ..ρ₂}` gives `{a, b, ..ρ₁, ..ρ₂}`. This needs the constraint `ρ₁ # ρ₂` (Rose's
   `ρ₁ ⊙ ρ₂ ∼ ρ₃` in the simple row theory), inferred like L. It is never solved by matching, so
   determinism is unaffected.)
5. **Kind Ω only.** Matching lookup for higher kinds follows F-ing, and `rem` is
   kind-independent. To be checked when higher kinds are added.

## 9. Decision points

* **D1. Exact remainder.** Declaratively require `r = rem(Σ, Σ_dom)` (proposed), or allow any
  solution and restrict ρ to covariant occurrences in the codomain. *Proposed: exact.*
  *(Review note:* exact remainder makes application **non-monotone** in the argument when ρ
  occurs contravariantly in the result: a wider argument gives a result that is not a subtype.
  This is harmless in F-ing, where module variables keep their concrete signature and
  subsumption is always explicit (sealing). It should be stated as a known property, not
  "fixed".)
* **D2. `include` with open rows.** Forbid (proposed), and use module-level **`M with B`** (§5.3,
  added in review) or `+`, `−`, `//` instead. `M with B` brings only the named components into
  scope. The alternative is row-polymorphic environments, which is Rossberg's harder option.
* **D3. `∃ρ`.** Excluded for now. Revisit for first-class packages.
* **D4. Multiple tails.** *Refined in review:* allowed in results and bodies (with inferred
  `ρᵢ # ρⱼ` constraints, Rose's `⊙` in simple rows), but **one tail per record in functor
  domains**, so matching stays deterministic.
* **D5. Inferred L.** Infer lacks constraints from all labels next to ρ (proposed), or require
  annotations. *(Review note:* when the functor's result signature is not annotated, L is
  collected from the body's `+`, `with` and `//`. For signatures written in interfaces, L is
  read off the written signature.) (In Rose's terms, `ρ # L` is the definedness of `named ⊙ ρ ∼ ζ` in the simple
  row theory, so lacks constraints and combination predicates are interchangeable.)
* **D6. Target language.** An Rω fragment (§6), or plain Fω with the **product representation**
  `{named} × α_ρ` and split/join isos at instantiation (§6, made concrete in review).
  *Proposed after review: plain Fω.* It keeps F-ing's target, needs no new metatheory, and makes
  I1 trivial.
* **Join on open rows (review note).** Layer 1's `\/` is defined only on closed signatures, or on
  open signatures with the *same* tail ρ. Two different tails would need combination, as in D4.

**Input to D1 from Rose.** Rose does not fix a projected sub-row to an "exact remainder": the
result row of `prj` is a variable chosen by the context, and principality is kept with qualified
types. A module-level analogue would keep the passed-through part as a *constrained row variable
resolved at the use site*. That might remove the variance trap of §4.2, at the cost of
qualified-type inference at module level.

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
