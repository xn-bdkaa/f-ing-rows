# Row-typed signatures on top of F-ing modules: design notes

Status: design draft (2026-12-10). Layer 1's signature-level properties (W1–W3, O1, J1–J3,
M1, N1) are proved in Lean (`RowModules/`) for all well-formed kind-Ω signatures, functors and
nested signatures included. J3 is restated: shared functor components are checked, not
unified. Elaboration into System F at kind Ω is formalized too: elaborated terms have the
translated signature (E1), and values have exactly their signature's fields (I1). See the
status table in [`layer1-spec.md`](layer1-spec.md) §9.

**Current focus (2026-12-11): Layer 2 design.** Layer 1 is formalized. Layer 2's calculus
decisions and its target (D6: plain Fω, following F-ing) are settled; see §8 and `layer2.md` §9. Layer 1 is specified precisely in
[`layer1-spec.md`](layer1-spec.md), Layer 2 in [`layer2-spec.md`](layer2-spec.md) (draft).

**Scope:** the design is based on **F-ing modules**. 1ML (which elaborates into the same
semantic signatures, and is where row polymorphism was first suggested) is **future work**
(§9). Prior art is collected in [`prior-art.md`](prior-art.md).

## 0. Goal

The starting point is the 2023 note *Row types and modules*:

| Term language | Module language |
|---|---|
| records | modules / signatures |
| row types | **?** |

In Haskell's Handle pattern, an interface is a record of methods, and row types give
interfaces an algebra: extension `.+`, removal `.-`, difference `.\\`, left-biased override
`.//` and minimum join `.\/`. The question is what that algebra means for **ML signatures and
modules**. ML signatures differ from records in two ways:

1. they contain **abstract type components**, and
2. later components may **depend** on earlier ones (`type t; val f : t → t`).

The literature search found no system that combines ML-style signatures, abstract types
included, with row operations or row polymorphism:

* Makholm–Wells's Martini (ICFP 2005) types first-class mixins of *values* by record concatenation.
* Rose / Rω (Morris–McKinna 2019, Hubers–Morris 2023) is a core-language row theory.
* 1ML lists "row polymorphism instead of width subtyping" as future work.

1ML itself names row polymorphism as future work, for type inference (see `prior-art.md` §1).
This design fills that gap by building on F-ing modules, and leaves the 1ML port as future work.

**Aim and thesis** *(restated 2026-12-11; `roadmap.md`)*. Make rows first-class at the level of
signatures, in the way types are at the level of values: signatures can be *computed with* (the
row algebra, Layer 1), *quantified over universally* (row-polymorphic functors, `∀ρ`) and
*abstracted existentially* (abstract rows, `∃ρ`). On F-ing's semantic signatures, rows behave
like types, and all three elaborate into plain Fω. "In the presence of abstract types" means
*alongside* `∃α`; abstract rows are a separate, row-level abstraction.

## 1. Why F-ing is the right base

F-ing (Rossberg–Russo–Dreyer) gives every signature a **semantic signature**, which is a plain
System Fω type:

    Ξ ::= ∃α.Σ
    Σ ::= [τ] | [= τ : κ] | [= Ξ] | {l : Σ, …} | ∀α.Σ → Ξ

All abstract types are **hoisted** into the outer `∃`, and each type field records its identity
transparently:

    sig type t; val f : t → t end   ⟹   ∃α. { t : [= α], f : [α → α] }

The dependency of `f` on `t` has become a dependency of both fields on the **bound variable
α**. The record part is an ordinary non-dependent row: fields never refer to each other by
label. This is the property Russo already observed in 1999: semantic structures are unordered
finite maps.

**Consequence (the key observation):** row operations on the record part are *always
well-scoped*. Removing `t` from the signature above gives `∃α.{f : [α → α]}`. That is
well-formed, and it is the right thing: a module whose `t` is hidden but whose `f` still works
on the hidden type. In a syntactic, dependent signature, the same removal leaves `f : t → t`
dangling. That would require an **avoidance** step (find a supersignature without `t`), which
has no principal solution in general.

So F-ing's representation turns the hard part of "rows for modules" into bookkeeping on `∃`
prefixes.

## 2. What F-ing already has

Several row operations already exist in F-ing, implicitly:

| Row operation | Already in F-ing as | Notes |
|---|---|---|
| `.+` (disjoint extension) | `include S`; declaration sequences `D₁; D₂` with `l₁ ∩ l₂ = ∅` | signature level only |
| `.-`, `.\\` (removal) | width subtyping, by coercion | implicit: you can *forget* fields, but not *name* the result |
| `.//` (override) | shadowing in binding sequences `B₁; B₂` (fields `l₁ − l₂` survive) | module level only, not on signatures |
| `.\/` (join) | — | absent |
| row variables | — | absent: width subtyping forgets extra fields, nothing passes them through |

The design adds two layers:

* **Layer 1:** first-class row *operations* on signatures and modules. This stays inside plain
  Fω, so F-ing's soundness carries over.
* **Layer 2:** row *polymorphism* (row variables in functor signatures). This needs a richer
  target (Rω-style).

## 3. Layer 1: row operations on signatures

> Worked out in detail in [`layer1.md`](layer1.md): join, override on type components, normal form,
> module operations, and a new issue, *unrooted abstract types* (decisions L1–L5). This section
> is the overview.

### 3.1 Source syntax

    S ::= … | S₁ + S₂          (disjoint extension)
            | S − l             (remove a component)
            | S₁ \\ S₂          (difference: remove S₂'s labels)
            | S₁ // S₂          (left-biased override: S₁'s components win)
            | S₁ \/ S₂          (minimum join: union, overlapping components must agree)
            | S with l = S'     (component override, sugar for S' // S at one label)

`where type X = T` is kept *separately*. Section 3.4 shows why it must not be confused with
override.

### 3.2 Elaboration (semantic rules)

All rules work on the record part and concatenate existential prefixes. Write
`r₁ ⊎ r₂` for the union of rows with disjoint labels, `r ∖ L` for removal of the labels in L,
and `dom(r)` for the labels of r.

    Γ ⊢ S₁ ⇝ ∃α₁.{r₁}    Γ ⊢ S₂ ⇝ ∃α₂.{r₂}    dom(r₁) ∩ dom(r₂) = ∅
    ───────────────────────────────────────────────────────────── (ext)
    Γ ⊢ S₁ + S₂ ⇝ ∃α₁α₂.{r₁ ⊎ r₂}

    Γ ⊢ S ⇝ ∃α.{r}
    ─────────────────────────── (remove)
    Γ ⊢ S − l ⇝ gc(∃α.{r ∖ {l}})

    Γ ⊢ S₁ ⇝ ∃α₁.{r₁}    Γ ⊢ S₂ ⇝ ∃α₂.{r₂}
    ─────────────────────────────────────────── (diff)
    Γ ⊢ S₁ \\ S₂ ⇝ gc(∃α₁.{r₁ ∖ dom(r₂)})

    Γ ⊢ S₁ ⇝ ∃α₁.{r₁}    Γ ⊢ S₂ ⇝ ∃α₂.{r₂}
    ─────────────────────────────────────────── (override)
    Γ ⊢ S₁ // S₂ ⇝ gc(∃α₁α₂.{r₁ ⊎ (r₂ ∖ dom(r₁))})

    Γ ⊢ S₁ ⇝ ∃α₁.{r₁}    Γ ⊢ S₂ ⇝ ∃α₂.{r₂}    agree(r₁, r₂) ↑ θ
    ────────────────────────────────────────────────────────────── (join)
    Γ ⊢ S₁ \/ S₂ ⇝ gc(θ(∃α₁α₂.{r₁ ⊎ (r₂ ∖ dom(r₁))}))

Notes:

* **Garbage collection `gc`** drops `∃`-variables that no longer occur. It is semantically
  harmless (`∃α.Σ ≡ Σ` when α ∉ fv(Σ) up to mutual subtyping). It matters for **first-class
  modules**, because F-ing normalises package types by their quantifier prefix, so unused
  quantifiers would make `pack` types differ spuriously.
* **`agree` in the join** is the interesting case. Two components at the same label must be
  *the same*, but they may mention different abstract types. `{t : [= α₁]} \/ {t : [= α₂]}`
  should succeed by **unifying α₁ with α₂**, i.e. *sharing*. So `agree` returns a substitution θ
  on the hoisted variables: first-order unification of the two records at the common labels,
  where only `∃`-bound variables are flexible. This makes `\/` the semantic counterpart of SML's
  `sharing` constraints.
  * Because F-ing types here are first-order (kind Ω), the unifier is principal.
  * With higher kinds, `agree` must be restricted to "rooted" variables (as F-ing's matching
    lookup is) to stay decidable.

### 3.3 Subtyping facts (to prove)

On well-formed record signatures (no duplicate labels, recursively):

1. `{r} ≤ {r ∖ L}` for any L. **Removal and difference give supertypes.**
2. `{r₁ ⊎ r₂} ≤ {r₁}` and `≤ {r₂}`. **Extension gives a subtype of both parts.**
3. `{r₁ // r₂} ≤ {r₁}`. It is *not* ≤ `{r₂}` in general (the override replaced fields).
4. If `agree(r₁, r₂)` holds with θ = id, then `{r₁ \/ r₂}` is the **greatest lower bound** of
   `{r₁}` and `{r₂}`: it is below both, and every Σ below both is below it.
5. On abstract signatures, removal needs no avoidance:
   `∃α.{r} ≤ ∃α.{r ∖ L}`, witnessed by the identity instantiation.

Facts 1, 2 and 5 are just F-ing width subtyping, *named*. Fact 4 is new.

### 3.4 Override versus `where type`: the subtle case

Consider overriding a type component:

    S        = sig type t; val f : t → t end       ⟹  ∃α.{t : [= α], f : [α → α]}
    (sig type t = int end) // S                    ⟹  ∃α.{t : [= int], f : [α → α]}
    S where type t = int                           ⟹      {t : [= int], f : [int → int]}

These are different:

* **`where type`** *substitutes* for the hoisted variable (F-ing's rule:
  `∃α₁α α₂.Σ ⟶ ∃α₁α₂.Σ[τ/α]`). Every use of `t` learns that it is `int`.
* **Override** replaces only the *field*. α survives (still used by `f`) but is now disconnected
  from `t`. The client sees `f : α → α` for an α it can neither name nor produce. The signature
  is well-formed, but sharing between `t` and `f` is **lost**.

Both behaviours are legitimate, and the design must offer both and name them differently.
Proposed rule:

* `S // S'` is plain record override, for any component kind.
* `S with type l = T` is sugar for `where type`. It only applies when `S.l = [= α]` with α
  bound by the outer `∃`, as in F-ing.
* Optionally, **warn** when `//` overrides a type field whose variable still occurs elsewhere
  ("override of `t` disconnects `f`").

Fact to prove: the override result is *not* below the `where` result. A module implementing
`S where type t = int` matches both signatures, but a client typed against the override cannot
apply `f` to an `int`.

### 3.5 Module-level operations

The same operations on modules elaborate with F-ing's unpack/repack idiom:

    Γ ⊢ M₁ : ∃α₁.{r₁} ⇝ e₁    Γ ⊢ M₂ : ∃α₂.{r₂} ⇝ e₂    dom(r₁) ∩ dom(r₂) = ∅
    ───────────────────────────────────────────────────────────────────────────
    Γ ⊢ M₁ + M₂ : ∃α₁α₂.{r₁ ⊎ r₂}
       ⇝ unpack ⟨α₁, y₁⟩ = e₁ in unpack ⟨α₂, y₂⟩ = e₂ in
         pack ⟨α₁α₂, {l = y₁.l | l ∈ dom r₁} ∪ {l = y₂.l | l ∈ dom r₂}⟩

* `M − l`: record projection of the remaining fields, repacked with the same (or collected) α.
* `M₁ // M₂`: F-ing's binding sequence `B₁; B₂` *is* this, so it needs no new rule, only syntax.
* `M₁ \/ M₂`: needs the two implementations of shared components to be **the same module**,
  which is not statically decidable for values. So restrict `\/` to *signatures*. On modules,
  only `+`, `−` and `//` are offered.

Everything in Layer 1 elaborates to plain Fω, so **soundness is inherited from F-ing**. The new
proof obligations are only that the elaborated terms have the elaborated types.

## 4. Layer 2: row polymorphism in functor signatures

> Worked out in detail (rules, matching, `include`, examples, decision points) in
> [`layer2.md`](layer2.md). This section is the overview.

Layer 1 gives an *algebra* of signatures. The bigger expressive gain is **row variables**, which
let a functor pass through components it does not know about:

    functor AddLogging (X : sig val run : unit → unit; ..ρ end)
      : sig val run : unit → unit; val log : string → unit; ..ρ end

With width subtyping alone (F-ing, SML, OCaml), the result can only mention components *named*
in the argument signature, and everything else is forgotten. With ρ, the result keeps them.
This is the module-level version of the Handle pattern in the original note: wrap an interface,
add or override some methods, keep the rest.

### 4.1 Semantic signatures with rows

    Σ  ::= … | {r}
    r  ::= ∅ | l : Σ, r | ρ                 (rows, optionally ending in a row variable)
    Σf ::= ∀α ρ. (P ⇒ Σ → Ξ)                (functors quantify over types and rows)
    P  ::= ρ # L                            (lacks constraints: ρ has none of the labels L)

* Row variables have kind `Row`, and only appear in the tail of a record.
* `ρ # L` is the classic *lacks* predicate (Gaster–Jones; Rose's `≲` / disjointness), needed so
  that `{l : Σ, ..ρ}` is well-formed.
* **Abstract types inside ρ.** When ρ is instantiated, its fields may mention abstract types.
  As in F-ing, the matched module's existentials are already unpacked into Γ, so ρ is
  instantiated with a row *over Γ*. Generativity propagates as before: the functor result
  `∃β.{…, ..ρ}` is repacked together with the argument's unpacked variables. No new mechanism
  is needed. (Validated in `layer2.md`, Example 3: module variables are bound with concrete
  signatures, so abstract types in ρ are ordinary Γ-variables.)

### 4.2 Matching with row variables

F-ing's matching finds τ for each `∃`-bound α by **lookup**: α is "rooted" at a type field
`[= α]` of the target signature. Extend this:

* To match concrete `{r_src}` against `{r_tgt, ..ρ}` (one row variable, in the tail): match the
  named fields of `r_tgt` as before, then set **ρ := r_src ∖ dom(r_tgt)**. This is the remaining
  fields, **without** subtyping on them, which is why the solution is principal.
* At most one row variable per record keeps matching deterministic. Multiple row variables
  (`{..ρ₁, ..ρ₂}`) need Rose-style row-theory constraints. Leave them for later.

Depth subtyping still applies to the named fields. The ρ-part is passed through exactly. The
alternative (allowing ρ := any supertype of the remainder) loses principality.

### 4.3 Elaboration target

Plain Fω has no rows, so Layer 2 needs one of these. **Decided (D6, 2026-12-11): (b), plain
Fω**, following F-ing; no evidence is needed (`layer2.md` §9.2). The options were
(`layer2.md` §9):

* **(a) Target Rω** (Hubers–Morris 2023, an extension of Fω with row types), or a fragment with
  only tail row variables and lacks constraints. Soundness is then inherited from Rω, just as
  F-ing inherits it from Fω. The slogan becomes *ML modules with rows are a mode of use of Rω*.
* **(b) Evidence passing into plain Fω.** Row-polymorphic functors become type-polymorphic over
  the record type, and take the row evidence as extra arguments: projection/restriction and
  concatenation functions, or equivalently `split : {r, ..ρ} → {r} × α_ρ` and `join`.
  **Rose (Morris–McKinna 2019) is the precedent:** it gives row polymorphism a typing-directed
  translation into System F with products and sums, where predicates are interpreted by
  exactly such evidence, and proves principality, soundness of translation and coherence
  (`prior-art.md` §4). This keeps **F-ing's own target**, and the slogan *ML modules with rows
  are still a mode of use of Fω*. The cost is a type-directed, evidence-producing translation
  (F-ing already synthesises coercion terms, so the machinery is familiar).

Rose shifts the balance towards (b), which was previously listed as the heavier fallback.

**Basis for Layer 1 operations.** In Rose's terms, Layer 1 needs only the *simple* row theory
and two primitives, `prj` and disjoint `⋆`:
* `−` and `\\` are `prj`;
* `+` is `⋆`;
* `//` is `⋆ ∘ prj` (Rose's update encoding);
* `\/` is `⋆ ∘ prj` plus agreement.

No overwriting or shadowing theory is needed.

### 4.4 Rows complement subtyping; they do not replace it

Tang et al. (OOPSLA 2023) prove, for core records and variants, that **full structural subtyping
cannot be encoded by row and presence polymorphism**; only restricted forms can. So Layer 2
**keeps** F-ing's width and depth subtyping and adds row variables *alongside* it:

* named fields are matched with depth subtyping, as in F-ing;
* the row variable captures the remaining fields **exactly** (no subtyping on the ρ part);
* width subtyping (forgetting fields) remains available wherever no row variable is used.

Which F-ing uses of width subtyping could be *replaced* by row variables (the inference question
1ML cares about) is deferred to the 1ML future work (§9).

### 4.5 Soundness hazard: rows together with width subtyping

Typed Racket allows row polymorphism on class types but **forbids width subtyping on them,
because the combination is unsound** (Takikawa et al., OOPSLA 2012; ECOOP 2015).

* **The cause:** Racket's width subtyping is *non-coercive*. A forgotten method is hidden from
  the type but still present at run time, so a mixin that adds a method of the same name
  collides with it.
* **Why F-ing avoids it:** F-ing's subtyping is **coercive**. Matching synthesises a coercion
  that rebuilds the record with only the target's fields (`λx.{l₁ = f(x.l₁)}` in Fig. 10).
  Forgotten fields are really gone at run time, so disjoint extension `M₁ + M₂` and row
  pass-through cannot meet a hidden field.

**Design invariant (I1):** the run-time representation of a module always has exactly the
fields of its static semantic signature. Consequences:

* coercions from width subtyping must not be erased or optimised into no-ops;
* in Layer 2, instantiating ρ must pass exactly the remaining fields (by Rω record
  restriction, or by the `split`/`join` evidence of option (b));
* a soundness proof for Layer 2 should state I1 explicitly as a lemma.

A cheaper implementation that shares records without copying would have to give up `+` on
modules, or adopt Typed Racket's restriction.

## 5. Connection to the Handle pattern and type classes

* A Handle is `Rec Methods`. In this design it is a **structure with no type components**, so
  the whole Layer 1 algebra degenerates to Data.Row's record algebra. That is a sanity check:
  restricted to value-only signatures, the design should coincide with Rose's record fragment.
* With type components, a Handle becomes a real module with abstract types.
  `Methods .- "getWeatherData"` stays well-typed even if other methods used a type introduced
  next to `getWeatherData`, because of §1.
* Modular implicits' structural resolution (`sum` needs only `Add`; `Num` matches) is width
  matching. With Layer 2, an implicit parameter could be **row-polymorphic**:
  `{N : sig type t; val (+) : t → t → t; ..ρ end}` keeps ρ available to the callee.

## 6. Worked example (the note's weather providers, as modules)

    signature WIND = sig type wind; val getWind : location → day → wind end
    signature TEMP = sig type temp; val getTemp : location → day → temp end
    signature WEATHER =
      sig type data; val getWeatherData : location → day → data end + WIND + TEMP

    WEATHER                                 ⟹ ∃δ ω θ. {data : [= δ], getWeatherData : [loc → day → δ],
                                                         wind : [= ω], getWind : [loc → day → ω],
                                                         temp : [= θ], getTemp : [loc → day → θ]}
    WEATHER − getWeatherData                ⟹ ∃δ ω θ. {data, wind, getWind, temp, getTemp}   (δ still used by data)
    WEATHER \\ sig type data; val getWeatherData : … end
                                            ⟹ ∃ω θ. {wind, getWind, temp, getTemp}   (δ collected)
    (sig val getWeatherData : loc → day → int end) // WEATHER
                                            ⟹ ∃δ ω θ. {getWeatherData : [loc → day → int], data : [= δ], …}
                                               (δ now disconnected from getWeatherData: §3.4)
    WEATHER \/ WEATHER                      ⟹ WEATHER  (agree unifies the two copies' variables)

A row-polymorphic functor:

    functor Cached (X : sig type data; val getWeatherData : location → day → data; ..ρ end)
      : sig type data = X.data; val getWeatherData : location → day → data; ..ρ end
    ⟹ ∀δ ρ. ρ # {data, getWeatherData} ⇒
         {data : [= δ], getWeatherData : [loc → day → δ], ..ρ}
       → ∃∅. {data : [= δ], getWeatherData : [loc → day → δ], ..ρ}

Applied to a `WEATHER` implementation, this gives ρ := {wind, getWind, temp, getTemp}, and the
result keeps them.

## 7. Metatheory plan (for the later Lean formalization)

The scaffolding already in `RowModules/` covers semantic signatures (kind Ω), substitution, and
F-ing subtyping and matching (with reflexivity proved). In order:

1. **Layer 1, semantic:** facts 1–5 of §3.3, and the "override is not below `where`" fact of
   §3.4. These are purely about semantic signatures and need no term language.
2. **`agree`:** soundness (θ makes the common fields equal) and principality (any unifier
   factors through θ), for kind Ω.
3. **Layer 1, elaboration:** a small source language (signatures plus modules with the
   operations), an Fω target, and the theorem *if Γ ⊢ M : Ξ ⇝ e then Γ ⊢_Fω e : Ξ*.
   Restricting to first-order functors at first, and needing transitivity of subtyping, which
   requires substitution-stability lemmas.
4. **Layer 2:** semantic rows with one tail variable and lacks constraints. Include invariant I1
   (§4.5): elaborated terms have exactly the fields of their semantic signature. Principality and
   decidability of matching (§4.2). Elaboration into an Rω fragment, with soundness relative to
   it.

## 8. Open questions

Status as of 2026-12-11. The roadmap is in [`roadmap.md`](roadmap.md).

### 8.1 Settled

* **Depth in rows.** *Settled by L2 (`layer1.md` §7).* `\/` is deep, and it means *sharing*: it
  unifies hoisted variables and requires value specifications to be equal after substitution.
  Shared functor components are *checked*, not unified, because unifying them breaks the glb
  (counterexample in `layer1-spec.md` §4 and `JoinTests`). Proved: J1 (`ASig.join_sub`),
  J2 (`ASig.join_glb`, the glb in a monomorphic core), and J3 as restated (`ASig.join_defined`).
* **Normal form (needed for first-class packages).** *Settled by L4.* `nf` = gc, then sorted
  fields, then F-ing quantifier order, applied recursively. Proved: `ASig.nf_good`,
  `ASig.nf_subst`, N1 (`ASig.nf_unique`, converse `ASig.equiv_of_nf`). Packages themselves are
  not yet in the source language (open, §8.2).
* **Override warnings.** *Settled by L3.* Overriding a type component is allowed, with a warning
  when it disconnects sharing (mainly on `S with D`). It is not forbidden. O1 proves that the
  disconnected result is not below `where type` (`O1.not_override_le_where`).
* **Higher kinds, unrooted variables.** *Decided by L1, not formalized.* Unrooted variables are
  allowed at kind Ω only, and are solved by first-order unification. Higher-kinded variables
  must stay rooted, giving invariant (R) "rooted or kind Ω".
* **Dependent extension.** *Settled by L0.* `S with D` (D sees S's scope and may redeclare its
  labels) is separate from `//`, which takes independent operands.
* **Elaboration primitives.** *Settled by L5 and formalized.* `restrict` and `concat` only, with
  one coercion generator (`coe`) for matching, sealing, application and `nf`. Proved: C1
  (`coe_typed`, `coe_complete`), E1 (`elab_sound`), I1 (`elab_representation`).
* **Matching with unrooted variables.** *Settled and formalized:* sound and complete for all
  well-formed signatures (M1: `matchG_sound`, `matchG_complete`). Functor witnesses are found
  from the domain and codomain together. Witnesses are unique only on first-order targets.
* **Layer 2, D1: exact remainder.** *Decided 2026-12-11 (`layer2.md` §9.1).* At application, ρ
  is the exact remainder of the argument. This is the ML choice (OCaml's row variables work the
  same way, with explicit subtyping). Rose-style constrained row variables are recorded as
  future work (§8.2).
* **Layer 2, D3: both row quantifiers.** *Decided 2026-12-11 (`layer2.md` §9.1).* Layer 2 has
  abstract rows `∃ρ` as well as row-polymorphic functors `∀ρ`, mirroring F-ing's `∃α`/`∀α`.
  `∀ρ` is formalized first; `∃ρ` follows as a conservative extension.
* **Layer 2, D4: one tail per record everywhere.** *Decided 2026-12-11.* Keeps row unification,
  and so row sharing in the join, principal. Several tails in results are a recorded
  generalisation point; functor domains never get two.
* **Layer 2, D7: naming abstract rows.** *Decided 2026-12-11, option (c).* Row components
  `row r` name and root abstract rows (lookup); removing one leaves an anonymous row rooted at a
  tail (exact remainder); unrooted rows are excluded. The mirror of Layer 1's rooted and unrooted
  abstract types.
* **Layer 2, D6: target language.** *Decided 2026-12-11.* Plain Fω, following F-ing: open
  records are `{named} × α_ρ`, `∀ρ`/`∃ρ` are `∀α_ρ`/`∃α_ρ`, lacks constraints are erased. No
  extension of the calculus: System F at kind Ω suffices (Lean's `Target` must allow
  instantiation by any type, not only core types).
* **Layer 2, D6′: flattening.** *Decided 2026-12-11.* Lazy flattening: substitution keeps nested
  tails, so the translation commutes with it and application needs no result coercion; `coe`
  flattens where subtyping is used anyway (`layer2-spec.md` §6).
* **Layer 2, D8: witnesses in functor subtyping.** *Decided 2026-12-11.* Found by the prototype:
  with the exact remainder, functor subtyping is not transitive. Rule (fct) now tries the exact
  remainder, then solves the witness from its bounds (glb of upper bounds per label). The stated
  gap is polymorphic functor components. The decision record is in `layer2.md` §9.1.
* **Recursive modules** stay out of scope.

### 8.2 Open

* **Layer 2 decisions D2, D5** (`layer2.md` §9): tier 3 (surface, deferred). Tier 1, D6 and D6′
  are settled (§8.1).
* **Rose-style constrained row variables** (future work, the alternative to D1): more general
  than exact remainder, but needs qualified types on module types.
* **Higher kinds** for `\/` and for row matching with κ ≠ Ω: restrict to rooted variables as
  F-ing does, or give up principality?
* **Applicative functors** (F-ing JFP 2014): how do row variables interact with
  applicativity / purity?
* **Polymorphic core.** The glb property (J2) and unique unrooted witnesses rely on a
  monomorphic core. What survives with core polymorphism?
* **First-class packages** in the source language (the normal form they need exists).

## 9. Future work: porting to 1ML

*A concrete proposal, after an experiment in the 1ML prototype, is in [`1ml.md`](1ml.md).*

1ML elaborates into the same semantic signatures as F-ing, plus a small/large type distinction,
first-class modules everywhere, pure/impure function types and type inference. Layers 1–2
should carry over unchanged at the semantic level. The 1ML-specific work:

1. **Rows for inference (Rossberg's motivation).** 1ML's inference is incomplete because of
   width subtyping on records. Rossberg proposes recasting width subtyping as ∀/∃ over row
   variables. Given Tang et al.'s result (§4.4), the realistic goal is to identify the
   *fragment* of width subtyping uses that rows can replace, and to measure how much
   completeness that recovers.
2. **`include`.** `include E` extends the scope with bindings determined by E's structure type.
   If that type ends in a row variable, the bound names are unknown. Options:
   * forbid `include` of open-row structures;
   * make environments row-polymorphic (Γ, ..ρ);
   * restrict `include` to the named part and keep ρ accessible only through the original
     module.
3. **Small vs large types.** Rossberg warns that "many current uses of subtyping on small types
   will require large types once they involve quantification of row variables". Decide whether
   row variables are small (keeping predicativity bounds) or large, and what that costs.
4. **Purity / applicativity.** How row-polymorphic functors interact with 1ML's pure (⇒) vs.
   impure (→) arrows, and with generativity polymorphism (*1ML with Special Effects*).
5. **The Handle pattern natively.** In 1ML, modules are values, so a Handle *is* a module and
   the row algebra applies to ordinary values. This is the most direct realisation of the
   original note.

## 10. References

* Rossberg, Russo, Dreyer. *F-ing Modules.* TLDI 2010 (JFP 2014 for applicative functors).
* Russo. *Non-Dependent Types for Standard ML Modules.* PPDP 1999.
* Rossberg. *1ML: Core and Modules United.* ICFP 2015 / JFP 2018 (row polymorphism as future work).
* Makholm, Wells. *Type inference, principal typings, and let-polymorphism for first-class mixin modules.* ICFP 2005.
* Harper, Pierce. *A record calculus based on symmetric concatenation.* POPL 1991.
* Gaster, Jones. *A polymorphic type system for extensible records and variants.* 1996 (lacks predicates).
* Leijen. *Extensible records with scoped labels.* TFP 2005.
* Morris, McKinna. *Abstracting Extensible Data Types (Rose).* POPL 2019; Hubers, Morris. *Generic Programming with Extensible Data Types (Rω).* ICFP 2023.
* Garrigue. *Private Row Types: Abstracting the Unnamed.* APLAS 2006.
* Dreyer, Rossberg. *Mixin' Up the ML Module System.* ICFP 2008 (merge without overriding; renaming/removal as future work).
* White, Bour, Yallop. *Modular Implicits.* 2014.
* Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley. *Structural Subtyping as Parametric Polymorphism.* OOPSLA 2023.
* Takikawa, Strickland, Dimoulas, Tobin-Hochstadt, Felleisen. *Gradual Typing for First-Class Classes.* OOPSLA 2012; Takikawa et al. *Towards Practical Gradual Typing.* ECOOP 2015.
* Rossberg. *1ML with Special Effects.* WadlerFest 2016.
* See [`prior-art.md`](prior-art.md) for the annotated list.
