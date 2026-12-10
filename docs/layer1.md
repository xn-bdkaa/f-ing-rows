# Layer 1 on paper: row operations on F-ing signatures and modules

Status: worked design (2026-12-10). The precise rules are in [`layer1-spec.md`](layer1-spec.md). This refines `design.md` §3. It is argued on paper, with
nothing mechanised. New decision points are named **L0–L5** (§7). All were **decided on
2026-12-10 by accepting the proposed defaults** (§7). D1–D6 of `layer2.md` remain open.

Notation as in `layer2.md`: `[τ]` value, `[= τ]` type (kind Ω), `[= Ξ]` signature component,
`{r}` structure, `∃α.Σ` abstract signature. A variable of the `∃` prefix is **rooted** if some
type component `[= α]` names it (at any depth, outside nested binders).

All operations are on **closed** records here. Section 5 states how each one is written so that
Layer 2 (open rows) can reuse it unchanged.

> **Review, 2026-12-10.** A problem-hunting pass over L1–L5 revised several proposals. The
> sections below include the revisions; this is the summary:
> * **New: dependent `S with D`** (§2a). Binary operations elaborate their operands
>   independently, so neither operand can mention the other's abstract types. `S with D` fixes
>   this for the common cases; `//` stays for independent operands.
> * **L1:** variables without a root are solved by first-order *unification* (not matching), and
>   only need to exist, not be unique (parametricity). Restricted to kind Ω.
> * **L2:** with a polymorphic core, `\/` has no glb in general. It is redefined as *sharing*,
>   and the glb is claimed only for the fragment without core polymorphism.
> * **L3:** the disconnection warning moves to `S with D`; path syntax added.
> * **L4:** normalisation is recursive, and covers functor quantifiers.
> * **L5:** unchanged; one Layer 2 edge case noted.

---

## 1. A loose end that was not on the list: unrooted abstract types

### 1.1 The problem

F-ing's matching `Σ ≤ ∃α.Σ' ↑ τ` finds τ by **lookup**. Every α must be rooted in Σ', so that τ
can be read off the corresponding type component of Σ. All signatures F-ing elaborates have this
property.

Layer 1 operations can **break it**:

    S          = ∃α. {t : [= α], f : [α → α]}
    S − t      = ∃α. {f : [α → α]}                 α is now unrooted
    S // {t : [= int]} = ∃α. {t : [= int], f : [α → α]}   α unrooted (and t disconnected, §3)
    S \\ {t}   = same as S − t

`∃α.{f : [α → α]}` is a perfectly meaningful signature: it is Mitchell–Plotkin's existential, "f
on some hidden type". But matching a module against it can no longer *look up* α.

### 1.2 Options

* **(a) Forbid.** An operation that leaves a used, unrooted variable is an error ("removing `t`
  hides the type of `f`; remove `f` too, or keep `t`"). Simple, and keeps F-ing's lookup
  unchanged. It loses a natural use: hiding a type's *name* while keeping it abstract.
* **(b) Solve unrooted variables by first-order unification on value types.** For each value
  component `[σ]` of the source and `[τ'[α]]` of the target, unify the instantiated scheme
  `σ[β̄ fresh]` with `τ'[α]`, with the unrooted α flexible. This is decidable and principal for
  rank-1 type schemes.
  * **Uniqueness is not needed.** With a polymorphic core, α may be under-determined: matching
    `f : ∀β.β→β` against `[α → α]` allows any α. But clients see α only abstractly, so by
    parametricity every valid witness gives the same erased program. Elaboration may pick any
    solution, e.g. the mgu with leftover variables instantiated to a fixed type.
  * Variables that no longer occur at all are garbage-collected (§4).

  So lookup is extended: rooted variables by lookup, the rest by unification on the value
  components where they occur.
  *(Revised in review: an earlier draft said "first-order matching, unique when α occurs". That
  is false with polymorphic values.)*
* **(c) Keep a hidden root.** Removal of a type component whose variable is still used turns it
  into an *inaccessible* component with a fresh internal label (`#t : [= α]`). Lookup still
  works, as in Harper–Stone's hidden fields. Its run-time value is a dummy, so it does not
  threaten I1 in any meaningful way. It adds a second, invisible namespace and makes signatures
  print strangely.

**Proposed (L1): (b) for variables of kind Ω; (a) for higher kinds.** A higher-kinded unrooted
variable (e.g. occurring as `α int`) would need higher-order unification, which is undecidable.
So an operation that leaves a *higher-kinded* variable used but unrooted is an error.

The relaxed invariant, replacing F-ing's "every α is rooted":

> **(R) Rootedness.** Every `∃`-variable is rooted, or has kind Ω.

Elaboration checks (R) after each Layer 1 operation and reports a violation as the error of
option (a).

**Usability cost.** An unrooted type cannot be named by clients (no component denotes it), so it
cannot appear in their type annotations. This is the same experience as OCaml's escaping
existential types. Error messages need a printable name for it (e.g. "the abstract type formerly
known as `t`").

---

## 2. The join `S₁ \/ S₂`

### 2.1 Definition

    Γ ⊢ S₁ ⇝ ∃α₁.{r₁}    Γ ⊢ S₂ ⇝ ∃α₂.{r₂}    (α₁, α₂ disjoint and fresh)
    θ = mgu_{α₁α₂}( meet-equations(r₁, r₂) )
    ───────────────────────────────────────────────────────────── (join)
    Γ ⊢ S₁ \/ S₂ ⇝ nf( ∃(α₁α₂ ∖ dom θ). θ{ meet(r₁, r₂) } )

Only the `∃`-variables `α₁α₂` are **flexible**. Variables of Γ are rigid. `nf` is the normal
form of §4, which includes garbage collection.

`meet(r₁, r₂)` takes the labels of both rows. At a label present in only one row, that row's
component is kept. At a label present in both, the components are **met** by cases:

| Component on both sides | Meet | Equations produced |
|---|---|---|
| `[= τ₁]`, `[= τ₂]` | `[= τ₁]` | `τ₁ ≐ τ₂` |
| `[τ₁]`, `[τ₂]` | `[τ₁]` | `τ₁ ≐ τ₂` (no core subtyping) |
| `{r}`, `{r'}` | `{meet(r, r')}` | recursively (**deep**: see L2) |
| `[= Ξ₁]`, `[= Ξ₂]` | `[= Ξ₁]` | structural equality of Ξ₁, Ξ₂ up to field order and α-renaming of their *own* binders, which are rigid and subject to an escape check |
| functor, functor | first one | structural equality, as for `[= Ξ]` |
| components of different sorts (e.g. `[= τ]` vs `[τ]`) | — | **error** |

**Failure** occurs when unification fails (a clash such as `int ≐ bool`, an occurs check, or a
rigid Γ-variable against something else) or the sorts differ. The message names the label path:
"`A.t` is `int` in one signature and `bool` in the other".

### 2.2 What it means

* **Sharing.** `{t : [= α₁]} \/ {t : [= α₂]}` gives `θ = [α₂ ↦ α₁]`, i.e. one abstract `t`. The
  join is the semantic counterpart of SML's `sharing type`, and it identifies types *by label
  path across two signatures* rather than by two paths within one.
* **Specialisation.** `{type t; val x : t} \/ {type t = int}` gives `θ = [α₁ ↦ int]`, i.e.
  `{t : [= int], x : [int]}`. Joining with a transparent specification acts like `where type`.
  This is consistent with `\/` being the most specific common refinement.
* **Through dependencies.** `{type t; type u; val f : t → u} \/ {type t = u → int; type u}`
  gives `t = u → int` with `u` still abstract. Unification handles this; F-ing's `where type`
  cannot express it without naming `u` first.

### 2.3 Intended property: greatest lower bound (fragment only), and sharing in general

**Revised in review.** With a polymorphic core, a greatest lower bound **does not exist in
general**:

    {type t; val x : t} \/ {type t; val x : int}

* `∃α.{t : [= α], x : [∀a.a]}` is below both;
* `{t : [= int], x : [int]}` is below both;
* neither is below the other.

So `\/` is defined as **sharing**:
* unify the hoisted variables (and the monotype parts of value specifications, keeping each
  scheme's own bound variables rigid);
* require common value specifications to be equal after the substitution.

The general claim is **principality among sharing joins**: any identification of the hoisted
variables that makes the two signatures agree factors through θ.

In the **fragment without core polymorphism** (the Lean fragment), the stronger property holds:

> If Ξ ≤ S₁ and Ξ ≤ S₂ (matching), then Ξ ≤ S₁ \/ S₂. Also S₁ \/ S₂ ≤ S₁ and S₁ \/ S₂ ≤ S₂.

Proof sketch:
* Matching Ξ against Sᵢ produces witnesses τᵢ for αᵢ, and at every common label both targets
  are matched by the *same* component of Ξ. So `[α₁ ↦ τ₁, α₂ ↦ τ₂]` solves the meet equations.
* It therefore factors through the mgu θ.
* That factorisation gives the witnesses for matching against the join. Deep meet is needed so
  that nested common structures also factor.

The two "≤ Sᵢ" directions follow from width subtyping and from θ being a substitution of
flexible variables only. With functor and `[= Ξ]` components *required* equal, no contravariant
meet is needed. That restriction is what keeps this a simple first-order argument.

### 2.4 On modules

As decided in `design.md` §3.5: **signatures only**. Two module implementations of a shared
component cannot be checked equal statically.

---

## 2a. Dependent extension and override: `S with D` *(added in review)*

**The problem.** Every binary rule elaborates `S₁` and `S₂` independently, so neither can mention
the other's abstract types:

    WEATHER // sig val getWeatherData : loc → day → data end   -- `data` is out of scope
    WEATHER + sig val log : data → unit end                     -- same

This did not show up in the original Haskell example, which has no abstract types. With modules
it is the common case.

* `+` can be expressed via the join: `WEATHER \/ sig type data; val log : data → unit end`
  unifies the two `data`.
* `//` cannot: the join would report a clash.

**The form.**

    Γ ⊢ S ⇝ ∃α.{r}       Γ, α, (components of r in scope as in F-ing's include) ⊢ D ⇝ ∃β.{r_D}
    ───────────────────────────────────────────────────────────────────────────────────── (with)
    Γ ⊢ S with D ⇝ nf(∃αβ.{(r ∖ dom r_D) ⊎ r_D})

* This is F-ing's `include S; D` with one rule relaxed: **D may redeclare S's labels**, and the
  redeclaration replaces them (override). Signature sequences otherwise keep F-ing's disjointness
  condition.
* D is elaborated in S's scope, so `S with val getWeatherData : loc → day → data` refers to S's
  own `data`.
* Disconnection (§3) can only arise here when D redeclares a *type* component that other
  components of S still use. The warning lives on this rule.

**Division of labour after the review:**

| Need | Form |
|---|---|
| add or replace components, referring to S's types | `S with D` |
| combine two independent signatures | `+`, `//` |
| combine two signatures, identifying their abstract types | `\/` |
| hide components | `−`, `\\` (with paths, §3) |

## 3. Override `//` on type components

`S₁ // S₂` keeps S₁'s components and adds S₂'s other components (Rose's update:
`S₁ ⋆ prj S₂`). On value and signature components this is unproblematic. On type components
(or on substructures containing them), it can **disconnect** a variable:

    S                       = ∃α. {t : [= α], f : [α → α]}
    {t : [= int]} // S      = ∃α. {t : [= int], f : [α → α]}    α no longer rooted at t
    S where type t = int    =     {t : [= int], f : [int → int]}

With L1 (b), the overridden form is legal: α is determined through f. It is a different
signature from the `where` form and strictly more abstract for clients (`f` cannot be applied
to an `int`).

**Definition.** `S₁ // S₂` **disconnects** α if α is rooted in a component of S₂ that S₁
overrides, and α still occurs in the result.

**Proposed (L3): allow, but warn on disconnection**, and suggest `where type` / `with type`.
*(Revised in review: the warning belongs mainly on `S with D` (§2a), where a redeclared type
component can disconnect uses within the same signature. For `S₁ // S₂` with independent
operands, it fires only when S₁ overrides a component that roots a variable of S₂.)*

**Paths (added in review).** Removal and `with` take label paths: `S − A.t`,
`S with module A : …`. Both primitives (`restrict`, and the record rebuild in `with`) work at
depth, so this is syntax plus a recursive rule.
The warning is precise (it names α's old root and the components still using it). It fires only
in this one situation. The alternatives:
* forbid disconnection, which is simpler but loses a legitimate if rare use;
* stay silent, which is surprising, and the original note's Haskell intuition would not
  anticipate it.

---

## 4. Normal form (packages, equality, printing)

    nf(∃α.Σ) =
      1. drop every α ∉ fv(Σ)                                  (garbage collection)
      2. sort every record's fields by label                    (records are unordered)
      3. order α by first occurrence in a left-to-right traversal of the sorted Σ,
         taking rooted occurrences ([= α]) before value occurrences

Step 3 follows F-ing (JFP) for first-class packages, which sorts quantifiers canonically so that
mutually subtyping signatures give equal package types. Rooted occurrences go first so that the
order agrees with F-ing's whenever every variable is rooted.

**Where `nf` is applied:** after `−`, `\\`, `//`, `\/` and `with` (each may drop or merge
variables), and in `pack`.

**Recursive (added in review).**
* Normalise inside `[= Ξ]` components and functor signatures as well: `[= Ξ]` is compared by
  mutual subtyping, so its contents must also be canonical.
* Order a functor's `∀` variables by the same rule, as F-ing does.

**Intended property (L4):** if S ≤ S' and S' ≤ S, then nf(S) = nf(S') up to renaming. F-ing
proves this for its signatures. What needs re-checking is the unrooted case (L1 (b)): two
unrooted variables in symmetric positions, e.g. `∃αβ.{f : [α → β], g : [β → α]}`, are ordered by
first occurrence, which is deterministic once fields are sorted. So the property should survive,
but it is the case to test.

---

## 5. Module operations, written for reuse by Layer 2

All module operations unpack their operands, build the result record from **two target
primitives**, and repack:

* `restrict_L(e)`: the record with exactly the fields in label set L (Rose's `prj`);
* `concat(e₁, e₂)`: concatenation of records with disjoint labels (Rose's `⋆`).

On closed records both are just record construction from projections in plain Fω. Layer 2
reinterprets them on open rows, as Rω operations or as evidence arguments (decision D6). **The
rules below do not change.**

    Γ ⊢ M₁ : ∃α₁.{r₁} ⇝ e₁    Γ ⊢ M₂ : ∃α₂.{r₂} ⇝ e₂    dom r₁ ∩ dom r₂ = ∅
    ───────────────────────────────────────────────────────────────────── (ext)
    Γ ⊢ M₁ + M₂ : ∃α₁α₂.{r₁ ⊎ r₂}
       ⇝ unpack ⟨α₁, y₁⟩ = e₁ in unpack ⟨α₂, y₂⟩ = e₂ in pack ⟨α₁α₂, concat(y₁, y₂)⟩

    Γ ⊢ M : ∃α.{r} ⇝ e    l ∈ dom r    (R) holds for the result
    ───────────────────────────────────────────────────────────── (remove)
    Γ ⊢ M − l : nf(∃α.{r ∖ l})
       ⇝ unpack ⟨α, y⟩ = e in pack ⟨α', restrict_{dom r − l}(y)⟩     (α' = α after nf)

    Γ ⊢ M₁ : ∃α₁.{r₁} ⇝ e₁    Γ ⊢ M₂ : ∃α₂.{r₂} ⇝ e₂    L = dom r₂ ∖ dom r₁    (R) holds
    ───────────────────────────────────────────────────────────────────────────────────── (override)
    Γ ⊢ M₁ // M₂ : nf(∃α₁α₂.{r₁ ⊎ (r₂ restricted to L)})
       ⇝ unpack … in pack ⟨…, concat(y₁, restrict_L(y₂))⟩        (+ disconnection warning, L3)

Notes:

* **Invariant I1** (`design.md` §4.5) holds by construction. Results are built only by
  `restrict` and `concat`, so the record has exactly the static fields.
* **`pack` after `nf`** may drop witnesses for collected variables. The witness list follows
  `nf`'s order. This is the same bookkeeping F-ing does in its binding-sequence rule.
* **`M₁ // M₂` subsumes F-ing's binding sequence `B₂; B₁`** (shadowing). So no new expressive
  power on modules, only first-class syntax.
* **Removal of a type component** from a module value is harmless at run time: type components
  are dummy values. Statically, its variable may become unrooted, which L1 governs.
* Signature-level `−`, `\\`, `+` and `//` are the same rules without terms. `\/` exists only on
  signatures (§2.4).

**Proposed (L5):** fix `restrict` and `concat` as *the* two primitives of Layer 1 elaboration,
so that D6 later only changes their implementation.

**Layer 2 edge (noted in review):** on an open record, removing a label that is not named
(`{a, ..ρ} − b`) is an error. Whether ρ contains `b` is unknown, so the result type cannot be
stated.

---

## 6. Worked examples

**E1, removal hides a name but keeps abstraction.**

    signature COUNTER = sig type t; val zero : t; val incr : t → t; val get : t → int end
    ⟹ ∃α. {t : [= α], zero : [α], incr : [α → α], get : [α → int]}
    COUNTER − t ⟹ ∃α. {zero : [α], incr : [α → α], get : [α → int]}

* α is unrooted and of kind Ω, so (R) holds.
* A module `struct type t = int; val zero = 0; … end` matches it with α := int, found by unifying
  `zero : [int]` with `[α]`.
* Clients can use `get (incr zero)` but cannot name the type. This is Mitchell–Plotkin's ADT
  existential, obtained by removal.

**E2, an under-determined witness, which is fine.**

With a polymorphic core, if `zero : ∀β. β list` matched against `[α list]` were the only
occurrence, α would be unconstrained. Any witness works and clients cannot tell (parametricity),
so elaboration picks one.

**E2', removal that violates (R).** `sig type 'a t; val x : int t end − t` leaves a higher-kinded
α used in `[α int]`. That is an error under L1.

**E3, join as sharing.**

    SET  = ∃α₁ β₁. {elem : [= α₁], set : [= β₁], insert : [α₁ → β₁ → β₁]}
    ORD  = ∃α₂.    {elem : [= α₂], compare : [α₂ → α₂ → int]}
    SET \/ ORD
      equations: α₁ ≐ α₂ (at elem)      θ = [α₂ ↦ α₁]
      ⟹ ∃α₁ β₁. {compare : [α₁ → α₁ → int], elem : [= α₁], insert : […], set : [= β₁]}
    One abstract elem, shared by the set and its ordering, as SML's
    `sharing type Set.elem = Ord.elem` would give.

**E4, join clash.**

    {t : [= int]} \/ {t : [= bool]}      error: `t` is int in one signature and bool in the other

**E5, override warning.**

    (sig type t = int end) // COUNTER
    ⟹ ∃α. {get, incr, t : [= int], zero}       (α determined by zero)
    warning: overriding `t` disconnects the abstract type previously named `t`
             (still used by zero, incr, get); did you mean `COUNTER where type t = int`?

**E6, the weather note's operations** (value-only methods, as in the Haskell original): all
reduce to plain record algebra, matching Data.Row:

    Methods − getWeatherData        restrict
    Methods \\ X                     restrict
    X // Methods                     concat ∘ restrict   (Rose update)
    Methods \/ Methods = Methods     (θ = id, idempotent)

This is the sanity check that, restricted to value components, Layer 1 coincides with simple
rows (`design.md` §5).

---

## 7. Decision points

> **Decided 2026-12-10: all proposed defaults accepted.** L0–L3 were genuine choices, accepted
> as proposed. L4 and L5 were effectively forced by the review. The alternatives are kept below
> for the record.

* **L0 (new). Dependent forms.** **[decided]** Add `S with D`, with D in S's scope and allowed to redeclare
  S's labels (proposed). `//` stays for independent operands.
* **L1. Unrooted abstract types.** **[decided]** (b) unification on value types for kind Ω, existence only
  (by parametricity), with invariant (R) "rooted or kind Ω". Higher kinds must stay rooted.
  Alternative: (c) hidden roots.
* **L2. Join.** **[decided]** Defined as *sharing* (unify hoisted variables, value specifications equal after
  substitution), *deep* on substructures. Glb claimed only without core polymorphism.
  Alternative: shallow.
* **L3. Override disconnection.** **[decided]** *Allow with warning*, mainly on `S with D` (proposed); path
  syntax for `−` and `with`. Alternatives: forbid, or silent.
* **L4. Normal form.** **[decided]** gc + sorted fields + F-ing quantifier order (rooted occurrences first),
  applied recursively inside `[= Ξ]` and functors, including `∀` order (proposed).
* **L5. Elaboration primitives.** **[decided]** `restrict` and `concat` only (proposed); removing an unnamed
  label from an open record is an error.

## 8. What to prove (feeds `design.md` §7, Layer 1)

1. **Operations are total and well-formed** on well-formed signatures: no duplicate labels,
   (R) preserved or reported.
2. **Width facts** (`design.md` §3.3): removal and difference are supertypes, extension is a
   subtype of both parts, override is below its left operand.
3. **Join is the glb** (§2.3), under L2-deep, kind Ω, *no core polymorphism*. In general:
   principality among sharing joins.
4. **Unrooted witnesses** (L1 (b)): unification finds a witness whenever one exists (kind Ω,
   rank-1 schemes). Any two witnesses give the same erased program.
4a. **`S with D`** is well-formed, and coincides with `include S; D` when D's labels are new.
5. **Normal form** respects mutual subtyping (§4).
6. **Override is not below `where`** when it disconnects (E5 vs `where type`).
7. **Elaboration soundness**: the elaborated terms have the elaborated Fω types, and I1 holds.
