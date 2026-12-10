# Layer 1 on paper: row operations on F-ing signatures and modules

Status: worked design (2026-12-10). This refines `design.md` §3. It is argued on paper, with
nothing mechanised. New decision points are named **L1–L5** (§7). Like D1–D6 of `layer2.md`,
each has a proposed default and can be postponed.

Notation as in `layer2.md`: `[τ]` value, `[= τ]` type (kind Ω), `[= Ξ]` signature component,
`{r}` structure, `∃α.Σ` abstract signature. A variable of the `∃` prefix is **rooted** if some
type component `[= α]` names it (at any depth, outside nested binders).

All operations are on **closed** records here. Section 5 states how each one is written so that
Layer 2 (open rows) can reuse it unchanged.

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
* **(b) Solve unrooted variables by first-order matching on value types.** In this fragment
  (kind Ω, no core subtyping in `[τ] ≤ [τ']`, which is type equality), matching
  `[σ] ≤ [α → α]` is first-order matching. It is decidable, and the solution is **unique when α
  occurs**. Variables that no longer occur at all are garbage-collected (§4). So lookup is
  extended: rooted variables by lookup, the rest by matching on the value components where they
  occur.
* **(c) Keep a hidden root.** Removal of a type component whose variable is still used turns it
  into an *inaccessible* component with a fresh internal label (`#t : [= α]`). Lookup still
  works, as in Harper–Stone's hidden fields. Its run-time value is a dummy, so it does not
  threaten I1 in any meaningful way. It adds a second, invisible namespace and makes signatures
  print strangely.

**Proposed (L1): (b) for kind Ω, falling back to (a) beyond it.** Option (b) is exact for this
fragment. With higher kinds, or with a polymorphic core where `[τ] ≤ [τ']` is instantiation
rather than equality, first-order matching stops being unique or decidable. There, an operation
that unroots a used variable is an error.

The relaxed invariant, replacing F-ing's "every α is rooted":

> **(R) Determinacy.** Every `∃`-variable is either rooted, or occurs in some value component
> where first-order matching determines it.

Elaboration checks (R) after each Layer 1 operation and reports a violation as the error of
option (a).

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

### 2.3 Intended property: greatest lower bound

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

**Where `nf` is applied:** after `−`, `\\`, `//` and `\/` (each may drop or merge variables),
and in `pack`.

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

---

## 6. Worked examples

**E1, removal hides a name but keeps abstraction.**

    signature COUNTER = sig type t; val zero : t; val incr : t → t; val get : t → int end
    ⟹ ∃α. {t : [= α], zero : [α], incr : [α → α], get : [α → int]}
    COUNTER − t ⟹ ∃α. {zero : [α], incr : [α → α], get : [α → int]}

* α is unrooted but determined by `zero` (first-order matching), so (R) holds.
* A module `struct type t = int; val zero = 0; … end` matches it with α := int, found from `zero : [int]`.
* Clients can use `get (incr zero)` but cannot name the type. This is Mitchell–Plotkin's ADT
  existential, obtained by removal.

**E2, removal that violates (R) (with polymorphic core, outside this fragment).**

If the core had polymorphic value types and `zero : ∀β. β list` were the only occurrence, first-
order matching would not determine α uniquely. Under L1, outside kind Ω without polymorphism,
this is reported as an error.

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

## 7. Decision points (all postponable; proposed defaults)

* **L1. Unrooted abstract types.** (b) first-order matching for kind Ω with invariant (R),
  falling back to (a) "forbid" outside it. Alternative: (c) hidden roots.
* **L2. Depth of `\/`.** *Deep* meet on structure components (proposed), required for the glb
  property. Alternative: shallow, requiring nested structures to be equal.
* **L3. Override disconnection.** *Allow with warning* (proposed). Alternatives: forbid, or
  silent.
* **L4. Normal form.** gc + sorted fields + F-ing quantifier order, rooted occurrences first
  (proposed).
* **L5. Elaboration primitives.** `restrict` and `concat` only (proposed), so that D6 changes
  just their implementation.

## 8. What to prove (feeds `design.md` §7, Layer 1)

1. **Operations are total and well-formed** on well-formed signatures: no duplicate labels,
   (R) preserved or reported.
2. **Width facts** (`design.md` §3.3): removal and difference are supertypes, extension is a
   subtype of both parts, override is below its left operand.
3. **Join is the glb** (§2.3), under L2-deep, kind Ω.
4. **Unrooted matching** (L1 (b)) is sound, complete and deterministic for kind Ω.
5. **Normal form** respects mutual subtyping (§4).
6. **Override is not below `where`** when it disconnects (E5 vs `where type`).
7. **Elaboration soundness**: the elaborated terms have the elaborated Fω types, and I1 holds.
