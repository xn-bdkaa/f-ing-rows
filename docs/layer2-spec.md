# Layer 2: precise specification

Status: specification draft (2026-12-11). This turns `layer2.md` (design, examples, and the
decisions of §9: D1, D3, D4, D6, D7 decided) into rules precise enough for Lean. Where
`layer2.md` explains *why*, this document only states *what*. It extends `layer1-spec.md`: every
definition there carries over unless a section here says otherwise. Section numbers are
independent of `layer2.md`.

This document also settles **D6′** (§6): lazy flattening.

## 0. Scope: the fragment

Layer 1's fragment (`layer1-spec.md` §0: kind Ω, monomorphic core, generative functors, kernel
syntax), extended with rows in two stages:

* **Stage 2a, `∀ρ`:** row-polymorphic functors. Row variables are bound by functor signatures
  and carry lacks constraints. Roadmap M2, steps 4–9.
* **Stage 2b, `∃ρ`:** abstract rows (D3). Row variables are also bound by `∃` prefixes, named by
  row components (D7 (c)), substituted by `where row`, and unified by the join (row sharing).
  Roadmap M2, step 10. Stage 2b is a conservative extension of stage 2a.

Rules marked **[2b]** belong to stage 2b. Everything else is stage 2a.

Restrictions, each decided in `layer2.md` §9:
* **One tail per record** (D4), everywhere.
* **Exact remainder** (D1): a row variable is instantiated with exactly the fields a matched
  record has beyond the named ones.
* **Every row variable is rooted** (C6): unrooted rows are excluded.
* **Kernel source**: lacks constraints are written explicitly; there is no `include` of open
  signatures and no inference of L (D2 and D5 are deferred).

Out of scope: several tails per record, Rose-style constrained row variables (M3.5), row
operators (C15), rows in core types (C16), and everything Layer 1 leaves out.

## 1. Semantic objects

    τ ::= α | int | τ → τ                                   core types (unchanged; no rows, C16)
    Σ ::= [τ] | [= τ] | [= Ξ] | {r}
        | [= r]                                             row component              [2b]
        | ∀ᾱ ρ̄. P ⇒ Σ → Ξ                                  functors
    r ::= ∅ | l : Σ, r | ..ρ | ..(r)                         rows
    P ::= ρ₁ # L₁, …, ρₙ # Lₙ                               lacks constraints (Lᵢ finite label sets)
    Ξ ::= ∃ᾱ ρ̄. P. Σ                                        abstract signatures (ρ̄ = ∅ in 2a)

Layer 1's objects are the case `ρ̄ = ∅`, `P = ∅`, rows ending in `∅`, and no row components.

**Rows.** A row is a list of fields ending in a *tail*:
* `∅`: closed;
* `..ρ`: a row variable;
* `..(r)`: a **nested** row. Nested rows arise only by substituting a row for a row variable
  (§1, substitution). They are the representation choice of D6′ (§6) and never written in source.

**Flat view.** All judgements on signatures look at a record through its flat view
`⌊r⌋ = (F, t)`, where F is a finite map from labels to signatures and t is `∅` or a row variable:

    ⌊∅⌋        = (∅, ∅)
    ⌊..ρ⌋      = (∅, ρ)
    ⌊..(r)⌋    = ⌊r⌋
    ⌊l : Σ, r⌋ = ({l : Σ} ⊎ F, t)        where (F, t) = ⌊r⌋;  undefined if l ∈ dom F

`flat(r)` is the row `F, ..t` with no nesting. Each field l of `⌊r⌋` has an **access path**: the
sequence of `•` steps through nested tails, then l. The tail has an access path of `•` steps
only. Access paths are used only by the translation and the term-level primitives (§6–§7);
`•` is a reserved label that source programs cannot use.

**Notation.** Layer 1's notation applies to flat views: `dom r` is `dom F`, `r(l)` is `F(l)`,
`r|_L` and `r ∖ L` restrict F and keep t. `tail(r)` is t. `fv(Σ)` now includes free row
variables.

**Label paths and lookup.** `Σ.l = F(l)` if `Σ = {r}` and `⌊r⌋ = (F, t)`. Paths go through nested
tails transparently. As in Layer 1, paths do not enter `[= Ξ]`, `[= r]` or functor components.

**Substitution.** `Σ[r/ρ]` replaces each tail `..ρ` by `..(r)`. This is the only way nesting
arises. It is capture-avoiding, as for types.

**Contexts.** Γ binds type variables, row variables with their lacks constraints, and module
variables with *concrete* signatures (as in F-ing).

**Lacks entailment.**

    Γ ⊢ ρ # L     iff  L ⊆ ⋃ { L' | ρ # L' ∈ Γ }
    Γ ⊢ r # L     iff  ⌊r⌋ = (F, t),  dom F ∩ L = ∅,  and  t = ∅ or Γ ⊢ t # L
    Γ ⊢ P[r̄/ρ̄]   iff  Γ ⊢ rᵢ # Lᵢ  for each ρᵢ # Lᵢ ∈ P

**Polarity.** An occurrence in Σ is *positive* at the top level and in functor codomains and
`∃` bodies. A functor domain flips the polarity. Inside `[= Ξ]` and `[= r]`, occurrences are
*invariant*.

**Roots of a row variable.** ρ is rooted in Σ at a label path p if:
* **tail root:** `Σ.p = {r}` with `tail(r) = ρ`, or `Σ = {r}` with `tail(r) = ρ` (p empty);
* **component root [2b]:** `Σ.p = [= r]` with `tail(r) = ρ`.

The **first root** of ρ comes from traversing Σ as `nf` does (labels sorted, depth first). All
component roots come before all tail roots (lookup first, as for named types, D7 (c)).

## 2. Well-formedness

`Γ ⊢ Σ wf` extends Layer 1's conditions (distinct labels, free variables in scope):

1. **Flat views exist:** in every record and every row component, `⌊r⌋` is defined, i.e. labels
   are distinct across nested tails.
2. **Lacks (tail):** for every record or row component with `⌊r⌋ = (F, ρ)`, `Γ ⊢ ρ # dom F`. The
   row variable is known to lack every label sitting next to it. This covers both the domain
   and the codomain of a functor. Example 2 of `layer2.md` §7 is rejected by this rule.
3. **Binders:** `∀ᾱ ρ̄. P ⇒ Σ → Ξ` is well-formed under Γ if Σ and Ξ are well-formed under
   `Γ, ᾱ, ρ̄, P`, and P constrains only ρ̄. Likewise for `∃ᾱ ρ̄. P. Σ` **[2b]**.
4. **Rooting (R-row):**
   * every ρ bound by a functor's `∀` is rooted in its domain;
   * every ρ bound by an `∃` is rooted in the body **[2b]**.

   A row variable that is not rooted could not be found by matching (C6).

There is still no rootedness condition on type variables (Layer 1, L1).

**Substitution lemma (W4, §8).** If `Γ, ρ, ρ # L, Γ' ⊢ Σ wf`, `Γ ⊢ r wf` and `Γ ⊢ r # L`, then
`Γ, Γ'[r/ρ] ⊢ Σ[r/ρ] wf`. Condition 2 is what makes it hold: the named fields next to ρ are in
L, and r lacks L.

## 3. Subtyping with tails

F-ing's subtyping, as in Layer 1, with records compared through flat views. Only rigid row
variables (those bound in Γ) occur here: matching (§4) substitutes the flexible ones first.

    ⌊r₁⌋ = (F₁, t₁)    ⌊r₂⌋ = (F₂, t₂)    dom F₂ ⊆ dom F₁
    Γ ⊢ F₁(l) ≤ F₂(l)  for each l ∈ dom F₂
    t₂ = ∅,  or  t₂ = t₁ = ρ
    ───────────────────────────────────────────────── (rec)
    Γ ⊢ {r₁} ≤ {r₂}

This single rule covers `layer2.md` §3's open-open (`t₂ = t₁ = ρ`) and open-closed (`t₂ = ∅`)
rules, with Layer 1's width and depth rule when both tails are `∅`. There is no rule for a closed
or differently-tailed source against a target with a rigid tail. Nesting is invisible:
`{r}` and `{flat(r)}` are subtypes of each other.

    Γ ⊢ {r₁} ≤ {r₂}    Γ ⊢ {r₂} ≤ {r₁}
    ─────────────────────────────────── (row-comp)                  [2b]
    Γ ⊢ [= r₁] ≤ [= r₂]

The rule is equivalence, as for `[= Ξ]`. In particular, the tails must be the same.

    Γ' = Γ, ᾱ', ρ̄', P'
    τ̄, r̄₀ := the witnesses of matching Σ' against ∃ᾱ ρ̄. P. Σ   (§4, steps 1–2)
    r̄ := r̄₀ if it satisfies the premises below, else solve(ρ̄; Σ' ≤ Σ, Ξ ≤ Ξ')   (D8)
    Γ' ⊢ P[r̄/ρ̄]      Γ' ⊢ Σ' ≤ Σ[τ̄/ᾱ, r̄/ρ̄]      Γ' ⊢ Ξ[τ̄/ᾱ, r̄/ρ̄] ≤ Ξ'
    ──────────────────────────────────────────────────────────────────── (fct)
    Γ ⊢ ∀ᾱ ρ̄. P ⇒ Σ → Ξ  ≤  ∀ᾱ' ρ̄'. P' ⇒ Σ' → Ξ'

    Γ, ᾱ, ρ̄, P ⊢ Σ ≤ Ξ' ↑ τ̄, r̄
    ────────────────────────── (ex)
    Γ ⊢ ∃ᾱ ρ̄. P. Σ ≤ Ξ'

* As in Layer 1, the type witnesses τ̄ in (fct) are found from the domain and the codomain
  together (`layer1-spec.md` §9, `fctProbSrc`).
* The row witnesses r̄ are **not** fixed to the exact remainder (D8, decided 2026-12-11).
  Declaratively, (fct) holds if *some* r̄ satisfies the three premises. Algorithmically, the
  exact remainder r̄₀ is tried first. Otherwise r̄ is computed from its bounds, as below.
* The coercion uses the chosen r̄.
* Only **application** keeps the exact remainder alone (D1): there the client's argument
  determines an observable result type. Wherever the checker picks the witness, i.e. in (fct),
  (ex) and sealing (§4), the same rule as here applies: the exact remainder first, otherwise the
  witness solved from its bounds. *(Extended to (ex) and sealing, decided 2026-12-11; found by the stage 2b law checks:
  with the exact rule, `{H : {a, b}} ≤ {H : {a}} ≤ ∃ρ#{a,b}.{H : {a, ..ρ}}` but not directly,
  and N1 fails.)*

**Why.** With the exact remainder alone, (fct) is not transitive. Counterexample:

    F₃ = ∀π # {a, b}. {a, ..π} → {b, ..π}      F₄ = ∀π # {a}. {a, ..π} → {}
    F₃ ≤ ({a} → {}) ≤ F₄,   but  F₃ ≰ F₄  with π := π'

F₃ serves as F₄ with `π := ∅`. The decision record, with the variants tried and the
counterexamples that beat them, is `layer2.md` §9.1, D8.

**Solving the bounds**, `solve(ρ̄; Σ' ≤ Σ, Ξ ≤ Ξ')`.

1. **Collect.** Walk the two checks `Σ' ≤ Σ` and `Ξ ≤ Ξ'` in parallel, swapping sides in
   functor domains. At every pair of records `{r₁} ≤ {r₂}` where `tail(r₁) = ρ ∈ ρ̄`:
   * each label l that r₂ names and r₁ does not must come from ρ. Its component in r₂ is an
     **upper bound** `U(ρ, l)`;
   * if `tail(r₂)` is a rigid π, then ρ **requires** the tail π.

   Inside row components `[= r]` and `[= Ξ]` the walk goes **both ways** (they ask for
   subtyping both ways), so invariant uses of ρ also give bounds (2026-12-19; found by the M4
   probe, `D8ProbeTests.lean`).
2. **Solve.** `r_ρ := {l : ⊓ U(ρ, l) | l with an upper bound, ..π if required}`.
   * Labels without an upper bound are left out, and the tail is left out unless required.
     This minimal choice is best for all the other constraints: the lower bounds, the labels
     allowed by contravariant uses, and the lacks constraint.
   * Those other constraints are therefore not solved, only checked by the premises.
   * Two different required tails, or a missing glb, mean no witness.

**Greatest lower bound** `⊓` and **least upper bound** `⊔` of concrete signatures, used only
here:

    [τ] ⊓ [τ] = [τ]              [= τ] ⊓ [= τ] = [= τ]               (otherwise none)
    {r₁} ⊓ {r₂}   = union of the labels, ⊓ at shared ones; tails as in the meet (§5.2)
    (∀.D₁ → C₁) ⊓ (∀.D₂ → C₂) = ∀.(D₁ ⊔ D₂) → (C₁ ⊓ C₂)              (monomorphic functors)
    F₁ ⊓ F₂ = F₁ if nf(F₁) = nf(F₂)                                  (polymorphic functors)

    {r₁} ⊔ {r₂}   = the shared labels whose components have a ⊔; the tail if both have it
    (∀.D₁ → C₁) ⊔ (∀.D₂ → C₂) = ∀.(D₁ ⊓ D₂) → (C₁ ⊔ C₂)              (if D₁ ⊓ D₂ exists)
    otherwise as for ⊓, with "none" for a failed ⊔

A record lub always exists, since unshared labels are dropped. ⊓ differs from the join's meet
(§5.2): the meet only *checks* shared functor components, because unifying through them would
break J2. Here there are no flexible type variables, so a real glb is safe.

**Not a true glb** (found 2026-12-19). ⊓ of monomorphic functors is greatest only among
*monomorphic* lower bounds: `c = ∀ρ'. {..ρ'} → {..ρ'}` is below `{a} → {a}` and `{b} → {b}`
(instantiating ρ' differently) but not below their ⊓ `{} → {a, b}`. So the solved witness can
miss one that exists (`D8ProbeTests.lean`, the counterexample to M4 below).

**Stated gap.** ⊓ of two *polymorphic* functors exists here only when they are equivalent.
So a row field whose upper bounds are different polymorphic functors gets no witness, even
when one exists. This is the same kind of limit as Layer 1's J3 caveat; M3.1 (polymorphic core)
revisits it. The prototype keeps the case as a test.

**Consequence (Example 5 of `layer2.md`).** Functor subtyping with rigid rows corresponds to
lacks implication. Rule (fct) introduces ρ' with `ρ' # L'`. The exact remainder is
`r = (k̄ ; ρ')`, and its lacks check `Γ ⊢ r # L` holds iff `k̄ ∩ L = ∅` and `L ⊆ L'`. When the
codomain does not need all of r, the solved witness may drop fields or the tail and succeed
where the exact one does not.

## 4. Matching

    Γ ⊢ Σ ≤ ∃ᾱ ρ̄. P. Σ'  ↑ τ̄, r̄

This one judgement is used:
* for functor application, where the target is the functor's domain with its `∀` read as `∃`;
* for sealing and functor subtyping;
* in stage 2b, for `∃` on the right.

Σ is concrete and its free variables are rigid. ᾱ ρ̄ are the unknowns. The steps are:

1. **Row witnesses, by exact remainder (D1).** For each ρ ∈ ρ̄, take its first root p in Σ'
   (§1). Then `Σ'.p` is `{r'}` or `[= r']` with `⌊r'⌋ = (F', ρ)`. Require `Σ.p` to be of the same
   sort (`{r_s}`, or `[= r_s]`), with `⌊r_s⌋ = (F_s, t_s)` and `dom F' ⊆ dom F_s`, and set

       r_ρ := rem(r_s, r') = (F_s ∖ dom F', ..t_s)

   * At a **tail root**, this is `layer2.md` §4.1: the source's unnamed fields, plus its own
     rigid tail if it has one.
   * At a **component root** **[2b]**, it is lookup, as for type components (D7 (c)). An abstract
     row component `[= ..ρ]` gives `r_ρ = r_s`.

   Root paths go through named fields only, so the witnesses do not depend on each other.
2. **Type witnesses**, as in `layer1-spec.md` §7.3: by lookup for rooted α, and by unification
   during step 4 for unrooted α.
3. **Lacks:** `Γ ⊢ P[r̄/ρ̄]`. If this fails, the error names the label, e.g. "argument already
   has `flush`" (`layer2.md` Example 2).
4. **Check:** `Γ ⊢ Σ ≤ Σ'[τ̄/ᾱ, r̄/ρ̄]` (§3).
   * Other occurrences of ρ are *checked*, not solved. A second tail occurrence `{F'', ..ρ}`
     accepts any source that is at least as wide as `F'' ∪ r_ρ`.
   * This refines `layer2.md` §4.1, which took the union of the remainders at all roots: one
     root is used, as F-ing does for types.

**Properties.**
* Matching is a **function** of Σ and Ξ: the first root is fixed, `rem` is a function, and
  Layer 1's matcher is a function.
* Row witnesses are unique.
* At their root, row witnesses are **exact**: there is no depth or width subtyping inside ρ
  (C13). The declarative rule requires this remainder (D1), so declarative and algorithmic
  matching coincide on rows.

**Sealing [2b].** `Σ ≤ ∃ᾱ ρ̄. P. Σ'` packs fresh abstract types and rows. The packed lacks
constraints P are checked in step 3 and are known to clients after unpacking.
* As in (fct) (§3, D8), the checker picks the row witnesses here. So if the exact remainder
  fails steps 3–4, the witnesses are solved from their bounds.
* A row found by lookup at a component is forced: row components are invariant. So the
  extension only matters for anonymous rows.
* The same holds for rule (ex) on the right.

## 5. Row operations, join and normal form

### 5.1 Layer 1's operations on open records

`layer1-spec.md` §3, with operands taken through their flat views. D4 holds throughout: **at
most one operand of a binary operation may have a tail**, unless both have the same tail (only
for `\/` and `\\`, below). The **side conditions on lacks** are decided from Γ and the
operands' prefixes.

    remove(∃ᾱρ̄P.Σ, p)        as Layer 1. Every label on p is named; a label that could only be
                             inside a tail is an error ("no component p"; L5).
    diff({r₁}, {r₂})         {r₁ ∖ dom r₂}. The tail of r₁ is kept, unless t₂ = t₁, in which
                             case it is removed too. t₂ must be ∅ or t₁.
    ext({r₁}, {r₂})          {F₁ ⊎ F₂, ..t}, t the non-∅ tail, if any.
                             Needs dom F₁ ∩ dom F₂ = ∅ and Γ ⊢ t # (labels of the other operand).
    override({r₁}, {r₂})     {F₁ ⊎ F₂|_{dom F₂ ∖ dom F₁}, ..t}. Needs Γ ⊢ t # (labels the other
                             operand contributes). If t = t₂, also t₂ # dom F₁: a field of r₁
                             must not hide inside t₂, where override could not see it.
    S with D, M with B       {(F ∖ dom r_D) ⊎ r_D, ..t}. Needs Γ ⊢ t # (dom r_D ∖ dom F).
                             Only the named components of S or M come into scope for D or B
                             (`layer2.md` §5.3).

* The prefixes combine as in Layer 1: `∃ᾱ₁ρ̄₁.P₁` and `∃ᾱ₂ρ̄₂.P₂` give `∃ᾱ₁ᾱ₂ρ̄₁ρ̄₂.P₁P₂`.
* For a flexible `∃`-bound tail **[2b]**, the lacks side condition is checked against its
  packed constraint in P, not added to it.
* Results are flat (no nesting) and are put in normal form, as in Layer 1.

**Removing a row component [2b].** `S − r`:
* If ρ is still rooted at a tail of the result, it stays as an *anonymous* abstract row (D7
  (c)).
* If ρ no longer occurs, it is collected (`nf` collects it; module operations, whose terms
  follow field order, drop the binder in place and coerce).
* Otherwise, the result is an error: "removing `r` leaves its row unrooted" (C6).

Disconnection warnings (L3) extend to row components in the same way (C9).

### 5.2 Join with tails and row sharing

`layer1-spec.md` §4. The operands' prefixes are renamed apart. Their variables, now including
the `∃`-bound rows **[2b]**, are flexible. Γ's variables are rigid. Two kinds of row constraint
are solved together with Layer 1's type equations:

**Record meet** (`meetΣ({r₁}, {r₂})`, at a common label or at the top level).
* Notation: `⌊rᵢ⌋ = (Fᵢ, tᵢ)`, `K₁ = dom F₁ ∖ dom F₂`, `K₂ = dom F₂ ∖ dom F₁`.
* The fields are `meet(F₁, F₂)`, as in Layer 1.
* The tail is given by the table. The case with `t₁` and `t₂` swapped is symmetric.

| `t₁` | `t₂` | result tail | effect |
|---|---|---|---|
| `∅` | `∅` | `∅` | none (Layer 1) |
| rigid ρ | rigid ρ | ρ | check `Γ ⊢ ρ # K₁ ∪ K₂` |
| rigid ρ | `∅` | ρ | check `Γ ⊢ ρ # K₂` |
| rigid ρ | rigid ρ' ≠ ρ | | error "different row tails" |
| flexible ρ₁ **[2b]** | `∅` | fresh flexible ρ' | `ρ₁ ↦ (K₂ ; ..ρ')` |
| flexible ρ₁ **[2b]** | rigid ρ | ρ | `ρ₁ ↦ (K₂ ; ..ρ)`; check `Γ ⊢ ρ # K₁` |
| flexible ρ₁ **[2b]** | flexible ρ₂ | fresh flexible ρ' | `ρ₁ ↦ (K₂ ; ..ρ')`, `ρ₂ ↦ (K₁ ; ..ρ')` |

* In stage 2a there are no flexible rows: the join is defined on closed records and on records
  with the same rigid tail (`layer2.md` §9.1, D4).
* **Row sharing [2b] (C8).** A flexible tail absorbs the fields the other side names, and the
  substitution applies *everywhere* the variable occurs. This is how the join makes two views
  of a hidden row the same row, as SML `sharing` does for types. When `t₂ = ∅`, the closed side
  is read as width-open, so ρ₁ keeps a fresh tail. `nf` collapses that tail when nothing
  observes it (§5.3).
* **Sharing is exact** *(decided 2026-12-12)*. Each row of the table is an equation of Rémy's
  unification: the two views of a shared record are unified, with a closed side read as
  width-open (a fresh tail) and a rigid tail kept. A flexible row absorbs *all* of `K`. Lacks
  constraints act as kinds: if the solution puts a label into a row that lacks it, the join is
  undefined (two views that disagree on whether a component has a label do not share).
  * *Superseded refinement (2026-12-11).* The stage 2b law checks found that plain J3 failed on
    528 pairs, e.g. `∃ρ#{a,b}.{H : {a, ..ρ}} \/ ∃ρ#{a,b}.{H : {a, b, ..ρ}}` was rejected
    although the right operand is a lower bound. The refinement let a row absorb only the
    labels it may contain, leaving excluded labels next to it, and solved exact equations
    first.
  * *Why it was dropped.* It made absorption optional, which is no longer unification. The
    join then depended on the order of fields: `∃ρ.{A : {..ρ}, B : {..ρ}} \/
    ∃τ, σ#{l}.{A : {l, ..τ}, B : {..σ}}` was undefined, and defined with `B` before `A`
    (`Join2bTests.lean`). No declarative statement of "maximal absorption" made it principal.
  * With exact sharing, the 528 pairs are not failures of the restricted J3 of J4: their lower
    bounds do not unify the two views. The prototype (`ProtoRowsAbs.lean`) still implements the
    refinement.
* **Lacks.** A fresh ρ' gets the constraint
  `L₁ ∪ L₂ ∪ dom F₁ ∪ dom F₂` (with `Lᵢ` from ρᵢ's packed constraint).
  A substitution `ρ₁ ↦ (K ; t)` requires `K ∩ L₁ = ∅`. Otherwise it is an error naming the
  label.

**Row equations [2b]** (`r₁ ≐ r₂`). These are emitted by `meetΣ([= r₁], [= r₂])` and by
structural comparison inside `[= Ξ]`. Rémy's row unification, exact rather than
width-respecting:
* common labels give component equations;
* the remaining fields must be absorbed by the tails: `t₁ ≐ (K₂ ; t')`, `t₂ ≐ (K₁ ; t')`, with
  `t'` fresh;
* a `∅` or rigid tail absorbs nothing;
* there is an occurs check and the lacks check above.

With one tail per record (D4), the most general unifier is unique up to renaming.

**Functor components** are checked, not unified, after solving, as in Layer 1.

**The result.**

    join(Ξ₁, Ξ₂) = nf(∃(ᾱ₁ᾱ₂ ∖ dom θ)(ρ̄₁ρ̄₂ρ̄' ∖ dom θ). θ(P₁P₂P'). θ{meet(r₁, r₂)})

### 5.3 Normal form

`layer1-spec.md` §5, extended:

1. **Flatten:** replace every row by `flat(r)` (no nested tails).
2. **Collapse inert rows.** Substitute `∅` for a row variable and drop its constraint if:
   * it is `∃`-bound **[2b]** and every occurrence is a tail at a positive position; or
   * it is `∀`-bound in `∀ᾱρ̄.P ⇒ Σ → Ξ` and every occurrence is a tail at a positive position of
     Σ or a negative position of Ξ.

   Such a variable is unobservable: `∃ρ.{a, ..ρ}` and `{a}` are subtypes of each other (witness
   `ρ := ∅` one way, forgetting the tail the other). The same holds for
   `∀ρ.{a, ..ρ} → Ξ` and `{a} → Ξ` when ρ ∉ fv(Ξ). Without this step, N1 fails. Layer 1 has
   no counterpart, because a type variable can be forgotten only through `∃`, never by width.
3. **Collect garbage:** drop row variables that do not occur, with their constraints.
4. **Sort** rows by label (Layer 1).
5. **Order prefixes.** Types first, as in Layer 1. Then rows, by first root (component roots,
   then tail roots, in traversal order). A functor's `∀ρ̄` is ordered by first root in the
   normalised domain.
6. **Constraints:** one constraint `ρ # L` per variable, with the union of its sets.
   Constraints are not shrunk: `∃ρ. ρ # {a, b}. Σ` and `∃ρ. ρ # {a}. Σ` are different, because
   clients may extend the first with `b`.
7. Rename canonically.

## 6. Target and translation (D6, D6′)

**Target: plain System F at kind Ω (D6).** This is the target of `layer1-spec.md` §9 (exact
records, n-ary `∀`/`∃`), with one generalisation: type application and `pack` may instantiate a
variable with *any* type, not only with a core type. System F is impredicative, so this is no
extension of the calculus. A row witness is a record type, so it is needed.

**Translation.** Each row variable ρ becomes a type variable `α_ρ`. A tail becomes a field of the
reserved label `•`, which is the product `{named} × α_ρ` of `layer2.md` §6 written as a record.

    ⟦[τ]⟧ = τ        ⟦[= τ]⟧ = τ → {}        ⟦[= Ξ]⟧ = ⟦Ξ⟧ → {}        ⟦[= r]⟧ = ⟦r⟧ → {}
    ⟦{r}⟧ = ⟦r⟧
    ⟦∅⟧ = {}         ⟦l : Σ, r⟧ = {l : ⟦Σ⟧, ⟦r⟧…}        ⟦..ρ⟧ = {• : α_ρ}        ⟦..(r)⟧ = {• : ⟦r⟧}
    ⟦∀ᾱ ρ̄. P ⇒ Σ → Ξ⟧ = ∀ᾱ α_ρ̄. ⟦Σ⟧ → ⟦Ξ⟧
    ⟦∃ᾱ ρ̄. P. Σ⟧    = ∃ᾱ α_ρ̄. ⟦Σ⟧

* Lacks constraints are erased (`layer2.md` §9.2: no evidence is needed).
* `{• : …}` is not a source label, so I1's "exactly the fields of Σ" includes `•` exactly when
  Σ has a tail.

**D6′ decided: lazy flattening.** Substitution keeps the nesting (`..ρ` becomes `..(r)`), so
the translation commutes with it:

    (T1)   ⟦Σ[τ̄/ᾱ, r̄/ρ̄]⟧ = ⟦Σ⟧[τ̄/ᾱ, ⟦r̄⟧/α_ρ̄]

**Rationale.**
* **Application needs no result coercion.** `X₁ [τ̄, ⟦r̄⟧] (f X₂)` has type
  `⟦Ξ[τ̄/ᾱ, r̄/ρ̄]⟧` by T1. The rule stays literally F-ing's, and E2's application case is
  Layer 1's plus T1.
* **Flattening is a coercion that already exists.** It happens only where subtyping is used
  anyway: matching, sealing, the row operations and `nf`. There, `coe` rebuilds records by label
  through access paths, so a nested source and a flat target need no new case.
* **The alternative needs a second coercion generator.** Split/join (eager flattening) needs the
  iso `join` at every occurrence of ρ in the result, flipping direction in contravariant
  positions. That is a second, variance-directed coercion generator next to `coe`, with its own
  typing proof.
* **Cost.** Signatures may contain nested tails, so every signature-level judgement is stated on
  flat views (§1). That is one function, `⌊·⌋`, used uniformly.

**Term-level primitives.** `layer1-spec.md` §7, with fields read through access paths:
* `select_p(y)` follows p's access path, e.g. `C.wind` becomes `C.•.wind` after an application.
* `restrict_L(y)` and `concat(y₁, y₂)` build a flat record. A tail value is copied whole from the
  operand that has it: `• = y.•ⁿ`.
* `coe` for (rec) builds the target's representation from the source's access paths. For a
  target tail `..ρ` it copies the source's ρ-tail value; for a nested target tail `..(r)` it
  builds the nested record.

**Lean note.** *Done 2026-12-11.* The Lean `Target` used to restrict instantiation to core
types. Now `tapp`/`pack` take `List FTy`, substituted by `FSubst := Nat → FTy`
(`FTy.fsubst`), and `Tm.infer_tsubst` holds for any `FSubst`. Layer 1 keeps its statements
through `FTy.subst_eq_fsubst` and the wrappers `infer_tappT`/`infer_packT`. I1 became stronger
and simpler: a value of type `⟦∃n.Σ⟧` has exactly the fields of Σ, whatever the witnesses.

## 7. Source language and elaboration

### 7.1 Syntax (kernel)

    S ::= …                                          Layer 1 signatures
        | sig D̄ ; ..t end                            open structure signature
        | [ρ̄ # L̄] (X : S) → S                        row-polymorphic functor signature
        | S where row p = S                                                   [2b]
    t ::= ρ                                          a row variable from a functor header
        | P.r                                        a row component, by path                 [2b]
    D ::= … | row r # L                              abstract row component                   [2b]
            | row r = S                              manifest row component                   [2b]
    M ::= … | fun [ρ̄ # L̄] (X : S) ⇒ M               row-polymorphic functor
    B ::= … | row r = S                              row binding                              [2b]

* Application `X₁ X₂` is unchanged. Rows are never applied explicitly, as types are not in F-ing:
  matching finds them.
* Lacks sets L are written (D5 deferred).
* In `row r = S`, the signature S must elaborate to `∃∅.{r'}` (it may mention existing abstract
  types by path, but not introduce new ones). Row definitions that introduce types are left
  for later.

### 7.2 Rules

`Γ ⊢ S ⇝ Ξ` and `Γ ⊢ M : Ξ ⇝ e` as in Layer 1. New and changed rules:

    Γ ⊢ D̄ ⇝ ∃ᾱρ̄.P.{r}    Γ ⊢ t ⇝ ρ    Γ ⊢ ρ # dom r
    ────────────────────────────────────────────────── (sig-open)
    Γ ⊢ sig D̄ ; ..t end ⇝ ∃ᾱρ̄.P.{r, ..ρ}

    Γ, ρ̄, ρ̄ # L̄ ⊢ S₁ ⇝ ∃ᾱ ρ̄'. P'. Σ    Γ, ρ̄, ρ̄ # L̄, ᾱ, ρ̄', P', X : Σ ⊢ S₂ ⇝ Ξ
    every ρ ∈ ρ̄ rooted in Σ (R-row)
    ──────────────────────────────────────────────────────────────────────── (sig-fct)
    Γ ⊢ [ρ̄ # L̄] (X : S₁) → S₂ ⇝ ∀ᾱ ρ̄ ρ̄'. (ρ̄ # L̄, P') ⇒ Σ → Ξ

The domain's `∃`-bound rows **[2b]** (from `row r # L` declarations) become `∀`-bound, as its
abstract types do in F-ing. They are rooted at their components and found by lookup.

    Γ, ρ̄, ρ̄ # L̄ ⊢ S ⇝ ∃ᾱ ρ̄'. P'. Σ    Γ, ρ̄, ρ̄ # L̄, ᾱ, ρ̄', P', X : Σ ⊢ M : Ξ ⇝ e
    every ρ ∈ ρ̄ rooted in Σ    Γ ⊢ ∀ᾱ ρ̄ ρ̄'. (ρ̄ # L̄, P') ⇒ Σ → Ξ wf
    ─────────────────────────────────────────────────────────────────────── (fun)
    Γ ⊢ fun [ρ̄ # L̄] (X : S) ⇒ M : ∀ᾱ ρ̄ ρ̄'. (ρ̄ # L̄, P') ⇒ Σ → Ξ
      ⇝ Λ ᾱ α_ρ̄ α_ρ̄'. λX : ⟦Σ⟧. e

The well-formedness premise checks that L̄ covers the labels next to ρ in the result too
(§2, condition 2). Kernel L is explicit; an incomplete L is an error, not inferred (D5).

    Γ(X₁) = ∀ᾱ ρ̄. P ⇒ Σ_dom → Ξ    Γ(X₂) = Σ    Γ ⊢ Σ ≤ ∃ᾱ ρ̄. P. Σ_dom ↑ τ̄, r̄ ⇝ f
    ─────────────────────────────────────────────────────────────────────────────── (app)
    Γ ⊢ X₁ X₂ : Ξ[τ̄/ᾱ, r̄/ρ̄]  ⇝  X₁ [τ̄, ⟦r̄⟧] (f X₂)

    Γ ⊢ S ⇝ Ξ    Γ(X) = Σ    Γ ⊢ Σ ≤ Ξ ↑ τ̄, r̄ ⇝ f    Ξ = ∃ᾱ ρ̄. P. Σ'
    ──────────────────────────────────────────────────────────── (seal)
    Γ ⊢ X :> S : Ξ  ⇝  pack ⟨τ̄, ⟦r̄⟧, f X⟩ as ⟦Ξ⟧

`f` is the coercion `coe` generates for the check of §4, step 4: `⟦Σ⟧ → ⟦Σ'[τ̄/ᾱ, r̄/ρ̄]⟧`.

    ρ fresh
    ──────────────────────────────────────── (dec-row)                            [2b]
    Γ ⊢ row r # L ⇝ ∃ρ. ρ # L. {r : [= ..ρ]}       (hoisted like `type t`)

    Γ ⊢ S ⇝ ∃∅.{r'}
    ──────────────────────────────────────── (dec-row-eq, bind-row)               [2b]
    Γ ⊢ row r = S ⇝ ∃∅.{r : [= r']}       binding term: {r = λ_ : ⟦r'⟧. {}}

    Γ ⊢ S ⇝ ∃ᾱ ρ̄. P. Σ    Σ.p = [= ..ρ], ρ ∈ ρ̄    Γ ⊢ S' ⇝ ∃∅.{r}
    Γ ⊢ r # L for ρ # L ∈ P
    ──────────────────────────────────────────────────────── (sig-where-row)      [2b]
    Γ ⊢ S where row p = S' ⇝ nf(∃ᾱ (ρ̄ ∖ ρ). (P ∖ ρ). Σ[r/ρ])

* **Binding sequences** (F-ing's `B₁; B₂`) unpack row witnesses with type witnesses:
  `Γ, ᾱ, ρ̄, P` (as F-ing does for types). They repack both, which gives generativity of abstract
  rows (C10).
* **Module row operations** (`M + M`, `M − p`, `M // M`, `M with B`) follow `layer1-spec.md`
  §7.2, with §5.1's signature operations and §6's term primitives. In each `pack`, row witnesses
  are the variables of α_ρ̄ that survive `nf`, as for types.

## 8. Properties to prove (precise statements)

Let all signatures be well-formed and closed under Γ. Numbering continues Layer 1's. **[2b]**
marks statements or parts that belong to stage 2b.

* **(W4) Lacks and substitution.**
  * The substitution lemma of §2.
  * Flat views commute with substitution: `⌊r₁[r/ρ]⌋` is `⌊r₁⌋` with ρ's tail replaced by
    `⌊r⌋`.
  * Flattening preserves well-formedness.
* **(W5) Operations on open records.**
  * Each defined operation of §5.1 returns a well-formed signature.
  * W1–W3 hold with tails, e.g. `{r} ≤ {r ∖ L}` and `{r₁ ⊎ r₂} ≤ {r₁}` with `t` on either side.
* **(S1) Subtyping metatheory with tails.**
  * Reflexive and transitive, with (fct) as decided in D8 (§3). On every family the prototype
    tests, there are no failures. Expected to hold for all signatures whose row fields are
    values, types, records or monomorphic functors; the polymorphic-functor gap of §3 is a stated
    exception.
  * Stable under substitution of types, and of rows that satisfy the lacks constraints.
  * `{r} ≤ {flat(r)} ≤ {r}`.
  * **[2b]** Row components and `∃ρ`.
* **(M2) Matching with row variables** (§4).
  * It is a function, and decidable.
  * **Sound:** if `Σ ≤ ∃ᾱρ̄.P.Σ' ↑ τ̄, r̄`, then `Γ ⊢ P[r̄/ρ̄]` and `Σ ≤ Σ'[τ̄/ᾱ, r̄/ρ̄]`.
  * **Complete for the exact-remainder rule:** if some τ̄ satisfies the check with r̄ the exact
    remainders at the first roots, and `Γ ⊢ P[r̄/ρ̄]`, then matching succeeds.
  * **Exact:** at its first root, `Σ'[r̄/ρ̄]` and Σ have the same flat label set.
  * **[2b]** Lookup at component roots.
* **(M4) Witnesses in functor subtyping (D8).** If some r̄ satisfies the premises of (fct),
  then the solved r̄ does, provided every glb it needs exists *and is greatest among the lower
  bounds that occur* (2026-12-19: the glb of §3 is not greatest in general, see the
  counterexample there; user decision: semantic proviso). (It takes the fewest labels, no
  tail unless one is required, and for each label the greatest component below its upper bounds.)
  Tested, not proved; the polymorphic-functor gap of §3 is where the proviso fails. A second
  proviso (user decision 2026-12-19): no needed upper bound mentions a variable bound inside
  the other side (such bounds are dropped; a witness avoiding the variable may exist). Lean
  small-scope check: `D8ProbeTests.lean`.
* **(M3) Functor subtyping is lacks implication.**
  `∀ρ. ρ # L ⇒ {F, ..ρ} → ∃∅.{F, ..ρ}  ≤  ∀ρ'. ρ' # L' ⇒ {F ⊎ G, ..ρ'} → ∃∅.{F ⊎ G, ..ρ'}`
  iff `L ⊆ L'` and `dom G ∩ L = ∅` (`layer2.md` Example 5).
* **(O2) Application is non-monotone** (D1, a stated property).
  * There are `Σ₁ ≤ Σ₂`, both matching a functor's domain, with `Ξ[rem(Σ₁)/ρ] ≰ Ξ[rem(Σ₂)/ρ]`
    (`layer2.md` Example 4).
  * Application is monotone when ρ occurs only positively in Ξ.
* **(J4) Join with tails and row sharing** (§5.2).
  * J1 holds: the join is below both operands.
  * J3's definedness statement extends: the join is defined exactly when the meet and the
    unification succeed and shared functor components agree.
  * J2 (glb) holds in stage 2a, and in stage 2b whenever no flexible row variable occurs at a
    negative or invariant position.
  * **[2b] Principal among sharing lower bounds** *(decided 2026-12-12)*. The glb property is
    not expected in general, for the variance reason of D1.
  * *Sharing must include absorption.* Take `x = ∃ρ. {H : {a, ..ρ}, R : [= ..ρ]}` and
    `y = {H : {a, b}}`. The join absorbs `b`:
    `z = ∃ρ'. {H : {a, b, ..ρ'}, R : [= {b, ..ρ'}]}`.
    * `w = {H : {a, b}, R : [= ∅]}` is below both operands (ρ := ∅). Its witnesses satisfy the
      meet's inclusion constraints (the tail obligations), but `w ≰ z`.
    * `z' = ∃ρ'. {H : {a, b, ..ρ'}, R : [= ..ρ']}` (no absorption) is also a lower bound, and
      `z` and `z'` are incomparable.
    * So a statement over lower bounds that merely satisfy the inclusions is false. Checked in
      `Join2bTests.lean`.
  * *Statement.* Let `(m, o)` be the meet, taken in `ks₂ ++ ks₁ ++ Γ` with its fresh rows drawn
    from above Γ.
    * An *instantiation* σ of `ks₂ ++ ks₁` and the fresh rows into Δ maps the operands' type
      variables to well-kinded types and their rows to well-kinded, well-formed rows that fit
      their lacks constraints in Δ, and Γ to itself *(well-kinded and well-formed decided
      2026-12-16: `ASub2`'s rules only ask row witnesses to fit, and a functor supertype's
      domain may then carry ill-formed fields)*.
    * σ is *sharing* if it satisfies the meet's constraints: the type equations, the component
      checks (equal normal forms), the row equations (equal flat views), and the absorption
      equations `σ(ρ) = (K ; σ(t))` (equal flat views) for every request `(ρ, K, t)`. The tail
      obligations then hold.
    * A common lower bound `w = ∃ks_w. Σ_w` is *sharing* if its witnesses for the two operands
      extend, on the fresh rows, to a sharing σ into `ks_w ++ Γ`.
    * **Definedness** *(weakened 2026-12-16, as J3 in stage 2a)*: if a sharing lower bound
      exists, the meet, the row solver and the type unification succeed, and the join is
      defined exactly when the shared functor and `[= Ξ]` components agree (equal normal forms)
      under the solution, whether the meet pairs them or the row solver does (inside shared
      rows; the solver returns its non-row component pairs and the join checks them). **Principality:** every sharing lower bound is below the join when
      it is defined.
    * *Why the exception.* Shared functor and `[= Ξ]` components emit a check but no row
      equations, so rows linked only through them stay apart in the solution:
      `x = ∃ρ₁.{H : {..ρ₁}, F : {..ρ₁} → {}}`, `y = ∃ρ₂.{G : {..ρ₂}, F : {..ρ₂} → {}}` have the
      sharing lower bound `∃ρ.{H : {..ρ}, G : {..ρ}, F : {..ρ} → {}}`, yet the join is undefined
      (`Join2bTests.lean`). Future work: unify such components structurally under binders, so
      that they feed the solver.
  * *Proof plan.* The row solver is Rémy's unification. It is complete and most general: every
    sharing σ factors through its solution. Types use Layer 1's mgu (`unifyD`). Lacks: the
    solution's rows fit their constraints whenever some instance does, and the result's
    constraints (`joinKinds`) are those every sharing σ meets.
  * *Fuel and fresh rows (step 1a, done 2026-12-12).* Fresh rows are drawn from above Γ, so no
    bound on their number is needed. The solver skips equations it has already queued or
    solved, so a run takes at most one step per pair of input rows and one per request.
    `solveRows` gives it that much fuel, and more fuel gives the same result
    (`Join2bFuel.lean`, `solveRows_fuel`).
* **(N2) Normal form with rows.**
  * `nf` is well-formed, equivalent to its input, and commutes with substitution.
  * **N1 extended:** if `S ≤ S'` and `S' ≤ S`, then `nf(S) = nf(S')`. This needs step 2 of
    §5.3.
* **(C2) Coercions.**
  * `coe` is well-typed for every subtyping with tails, including nested ones.
  * It exists for every valid subtyping (completeness).
* **(T1) Translation and substitution** (§6): `⟦Σ[τ̄/ᾱ, r̄/ρ̄]⟧ = ⟦Σ⟧[τ̄/ᾱ, ⟦r̄⟧/α_ρ̄]`.
* **(E2) Elaboration soundness.** If `Γ ⊢ M : Ξ ⇝ e`, then `⟦Γ⟧ ⊢ e : ⟦Ξ⟧`.
  * The target is System F at kind Ω, as for E1, with instantiation by arbitrary types.
  * The lacks side conditions of §5.1 are decided from Γ, so every term-level `concat` in a
    well-typed body is justified (`layer2.md` §10, item 3).
* **(I2) Representation with tails.** Every value of type `⟦∃ᾱρ̄.P.Σ⟧` is a package
  `⟨τ̄, T̄, v⟩`.
  * v has exactly the fields of Σ's representation, including `•` exactly where Σ has a tail.
  * Each tail field holds a value of its witness type.
  * When the witnesses are row translations `⟦r̄⟧` (as elaboration produces), the flat field set
    of v equals that of `Σ[r̄/ρ̄]`, recursively. No field is ever hidden in a tail that the
    static type does not account for.
  * **[2b]** With abstract rows, the same holds with "some fields behind an opaque tail".
* **(K1) Conservativity over Layer 1.** On signatures and modules with no row variables, tails
  or row components, every definition of this document coincides with Layer 1's: well-formedness,
  subtyping, matching, operations, join, `nf`, translation and elaboration. With M1.4, this
  makes Layer 2 a conservative extension of F-ing's fragment. *(2026-12-11: in Lean, Layer 1 is
  generalized into Layer 2 rather than kept alongside it, so there is one definition of each
  judgement and K1 holds by construction: Layer 1's theorems are the row-free instances of the
  general ones. See `notes.md`, "Decision: generalize Layer 1".)*
* **(K2) [2b] Stage 2b is conservative over stage 2a.** On sources without row components,
  `where row` or `∃`-bound rows, stage 2b's rules coincide with stage 2a's.

**Suggested order (Lean).**
1. The target generalisation and T1.
2. W4 and S1.
3. M2 and M3.
4. W5 and C2.
5. E2 and I2.
6. ~~K1~~: by construction, since Layer 1 is generalized (§9).
7. Then stage 2b: S1, M2, J4, N2, E2, I2 and K2 for `∃ρ`.

O2 is a counterexample, written as `#guard` tests.

## 9. Formalization status (Lean, `RowModules/`)

**Elaboration is complete for the exact rules** (2026-12-19; `CheckerExact.lean`,
`elab_complete`, no hypotheses): `checkerComplete` (the checker accepts exact subtyping,
`SubXH`, between well-kinded, well-formed signatures, rooted or not) and `matchAppComplete`.
Proof by induction on the height of a derivation in `SubXW` (`SubXH` without kinding type
witnesses, `SubXHErase.lean`): rooted levels use the lookup witnesses; unrooted ones the
generator, complete (`matchFctG2_complete`, `matchG2_complete`) and sound for exact subtyping
(`Match2GenExact.lean`), whose derivation is kind-cleaned (`SubXWKind.lean`, `SubXW.toH`) and
re-heighted (heights depend only on the type-erased skeleton, `SubXW.reheight`). Changes: the
generator's `[= Ξ]` case is mutual exact subtyping (no normal-form equations), `SubXH.sig` has no
normal-form condition, and `genSolver`'s guard kind-cleans proposed type witnesses.

**The checker does not terminate** (2026-12-19, `TermLoop.lean`; `notes.md`, "Termination").
The checker and the coercions run on fuel; soundness holds for any fuel and completeness for
enough fuel, so the fuelled checker is a semi-decision procedure: a derivable `Σ ≤ Σ'` is
accepted at some fuel, but a non-derivable one may be refuted only by running out of fuel. A
two-line loop, Rossberg's OCaml loop adapted to rows, shows this happens:
`N = ∀ρ. {p : ⟨..ρ⟩, q : {n : K}} → {}` with `K = {p : ⟨..ρ⟩, q : {..ρ}} → {}`, and
`M = K[ρ := n : N]`. Both are well-formed and closed. The `rcomp` component forces `ρ := (n : N)`,
so the contravariant domain check compares `{n : N}` with `{n : M}`, which is `N ≤ M` again.
`loop_false` proves that the exact checker reaches `N ≤ M` again three fuel units deeper, so it
answers `false` at every fuel; with the real solver it is not decided at any fuel tried.
`not_subXH` proves that `N ≤ M` has no exact derivation (rooted completeness holds for every
solver, in particular the exact rule), so it is a genuine non-subtyping that the checker cannot
refute. Non-derivability in the spec relation `Sub2`, which has transitivity, is not proved. The earlier claim that such loops need instantiation to add binders to a functor's
prefix was wrong: copying a functor that mentions the binder being instantiated suffices. Fuel
needed by *terminating* problems is also not bounded by any linear function of the depth
(copy-swap families, `TermProbe.lean`). **Small rows terminate** (`SmallRows.lean`, `SmallRowsStable.lean`): `subS` is the checker
that tries a witness only when its rows are *small*, with no binder node (functor, `[= Ξ]`, `∃`)
among their fields at any depth, as in 1ML's small types. It is sound (`subS_sound`), and its answer no longer changes from some fuel on
(`subS_stable`), so a fuel-free version halts. That holds for the exact rule and for any solver
whose proposals stabilise in fuel (`SolverStable`). The solver need not propose small rows,
since `subS` checks that itself. The checker's own solver does stabilise (`genSolver_stable`,
`SolverStable.lean`), so `subS genSolver` terminates (`subS_stable_gen`). D8 saturates once the
fuel exceeds its first argument's depth. The generator is a chain of `Option` binds, so a
successful run is unchanged by more fuel, and its output stabilises even if it loops (it is then
`none` at every fuel). It is also complete (`subS_complete`, `SmallRowsComplete.lean`, any
solver): on rooted, kinded, well-formed signatures it accepts every exact subtyping whose
functor and `∃` witnesses are small (`SubXHS`). So `subS genSolver` is sound, terminating, and
complete for exact subtyping with small witnesses on the rooted fragment.

**Medium rows terminate too** (user goal 2026-12-19: make as much as possible decidable;
`MediumRows.lean`, `MediumRowsStable.lean`, `MediumRowsComplete.lean`). A *medium* row witness
may contain functors and `[= Ξ]` components, as long as none of them binds a row variable
(`Sig2.rbn = 0`). This is exactly what the loop needs excluded: its witness holds the
row-polymorphic `N`. `subM` checks medium witnesses. It is sound (`subM_sound`), terminates with
the checker's solver (`subM_stable_gen`), and is complete for exact subtyping with medium
witnesses on the rooted fragment (`subM_complete`). The termination measure is (row-binding
nodes, binder nodes, size), compared lexicographically. Small rows are medium. `MediumTest`
shows a functor field that `subM` and `subA` accept and `subS` rejects. Only witnesses that
carry row-polymorphic functors or row-binding `[= Ξ]` are left to the fuel-bounded `subA`.

**Stratified rows terminate** (user decision 2026-12-19; `StratRows.lean`,
`StratRowsStable.lean`, `StratRowsComplete.lean`, `StratRowsTests.lean`). Every row-binding node
gets a level `lvl ks`, an arbitrary function of its binder list. Substitution never changes
binder lists, so copies keep their levels. A witness for the row binders of `ks` may carry
row-binding nodes of lower levels only. For **every** assignment, `subT lvl` is sound
(`subT_sound`). Its answer stabilises in fuel with the checker's solver (`subT_stable_gen`). It
is complete on the rooted fragment for exact subtyping whose witnesses respect the levels
(`subT_complete`). *Caveat (2026-12-19):* stabilisation gives no computable fuel bound when the
generator (unification for unrooted types) is involved. Its stabilisation is classical, and it
is not level-checked, so it may loop. With exact witnesses (any fuel-free solver), subtyping is decided by
`subTD` (`StratRowsW.lean`, `StratRowsWEq.lean`). It is a total function defined by well-founded
recursion, sound (`subTD_sound`), and complete on rooted signatures for exact subtyping with
level-respecting witnesses (`subTD_complete`). Any fuel-free solver may be plugged in, since the checker
re-checks its proposals. `stdSolver` runs the checker's solver at a fuel computed from the
problem's size, a heuristic bound with no theorem that it suffices.

**A decidable elaborator** (2026-12-23; `CoeTW.lean`, `CoeTWEq.lean`, `ElabD.lean`).
`elabMD lvl sv` has no fuel: coercions (`coeD`, `coeAD`) are defined by well-founded recursion,
application by `matchAppTW`, and modules by recursion on syntax. It is a total function, sound
for typing (`elabMD_sound`) and for the declarative rules (`elabMD_decl`). With
`lvl = List.length` and `stdSolver` it agrees with `elabM2` on all 83 checks of the test suite
(`ElabDTests.lean`). It stands beside `elabM2`, which is unchanged. Not proved: completeness of
`elabMD`.

**Complete without rootedness** (2026-12-23; `SubXWT.lean`, `HeightW.lean`,
`SubTDComplete.lean`). `subTD lvl (complSolver lvl)` accepts every exact subtyping between
kinded, well-formed signatures whose row witnesses respect the levels, rooted or not
(`subTD_complete_all`). `complSolver` runs the checker's solver at a provably sufficient fuel:
the height of an exact derivation does not depend on types, so it is computed by well-founded
recursion with row witnesses found by lookup (`hgtS`, `SubXWT.hgt`). The decision is relative
to *exact* subtyping: a problem that only the spec relation `Sub2` derives may be rejected
(D8 finds some of these).
* The measure is the multiset of levels: per-level counts from the top, then binder nodes,
  size and a tag, compared lexicographically (`LexF`, `lexF_wf`).
* `lvl = 0` gives medium rows.
* Every assignment excludes the loop, whose witness contains its own binding node.
* The annotation-free assignment `lvl ks = ks.length` already lets a one-binder row-polymorphic
  functor pass through a two-binder one (`StratTest`).
* Not covered by any assignment that depends only on binder lists: passing a functor through one
  with the same binder list. Declared levels on row binders would cover that. They need a level
  in `Kind2`, and the theorems already hold for them. The measure is (binder nodes, size): small substitutions add no binder node
(`Sig2.bn_subst`). It rejects the loop's witness at once. On 3,000 random problems it agreed
with `subA` (exact rule) on every one. The checker's real solver and the elaborator still use
`subA`; switching the language to small rows is a design option, not done.

**Lean syntax (2026-12-11).** `Syntax2.lean`, `Subst2.lean` and `Translate2.lean` define the
objects of §1 (both stages), well-formedness (§2), substitution and the translation (§6), with
T1 proved. Layer 1 embeds via `Sig.emb`. Representation: type and row variables share one
de Bruijn space; binders carry kinds `ty | row L`, so `P` is part of the binder
(`notes.md`, "Lean Layer 2 syntax").

**Law checks (`ProtoRowsLaws.lean`).** S1, W4, W5, M2, O2, J4 (stage 2a) and N2 are checked on
every signature of a small universe: 103 signatures and 137 row-polymorphic functors in three
families. All pass with (fct) as decided in D8. The counterexamples to the rule before D8, and
the stated gap of §3, are kept as tests.

**Executable prototype (stage 2b).** `ProtoRowsAbs.lean` adds abstract signatures `∃ᾱ ρ̄. P. Σ`,
row components, sealing, (ex), `nf`, `where row`, component removal and the join with row
sharing. `ProtoRowsAbsTests.lean` checks the following:
* `layer2.md` Example 6 and the C8 joins;
* every branch of the 2b code (85);
* K2 against the 2a join;
* the laws on all 51 abstract signatures of a small universe. Transitivity, N1 and J1 hold. J2
  holds when rows occur only at positive tails (J4's proviso), and fails otherwise, as
  expected. J3 holds except for functor components (Layer 1's caveat).

Functors whose results create fresh abstract rows (C10) are not covered by the prototype; the Lean elaboration handles them (see E2).

**Executable prototype (stage 2a).** `ProtoRows.lean` implements §1–§4 and `remove`/`ext` of
§5.1 with named variables, independently of the de Bruijn development. It finds type witnesses by
lookup only, has no `[= Ξ]` and no stage 2b. `ProtoRowsTests.lean` checks `layer2.md` §7,
Examples 1, 2, 4 and 5, Example 3's sealing, and the subtyping, inert-row and rooting cases of
§3, §5.3 and §2 as `#guard` tests. All pass. One correction to `layer2.md` came out of it:
`Cached` does not compose with itself directly (Example 1).

| Property | Lean | Scope |
|---|---|---|
| Target instantiation by `FTy` | `Target.lean`: `FTy.fsubst`, `FTy.fsubst_lift_inst`, `Tm.infer_tsubst` (any `FSubst`); `Representation2.lean`: `representation2` (any witnesses) | all terms |
| T1 | `Translate2.lean`: `Sig2.tr_subst` (any substitution, well-kinded Σ), `Sig2.tr_inst` | all signatures |
| W4 | `Wf2.lean`: `Sig2.WF_subst` (any kind- and lacks-respecting substitution), `Sig2.WF_inst` (the spec's form); renaming first (`Sig2.WF_rename`) | all signatures, both stages |
| S1 | `Sub2.lean`: `Sub2.refl`, `ASub2.refl`, `Sub2.subst` (substitutions respecting lacks constraints), `Sub2.trans`, `ASub2.trans`; declarative, with explicit type and row witnesses | all signatures, both stages; no WF hypotheses |
| `Sub.inj` (Layer 2) | `Sub2Inj.lean`: `Sig2.inj`, `ASig2.inj` (types agree; row images ordered by the polarity of each tail occurrence) | well-formed Σ, substitutions respecting lacks constraints |
| M2 | soundness: `Match2.lean`, `subA_sound`, `asubA_sound`, `matchApp_sound` (any fuel, any D8 solver). Completeness for the exact rule: `Match2Complete.lean`, `matchApp_complete`, `subA_complete_FO`. Exactness: `Row2.rem_exact`. **Unrooted type variables** (step 2 by unification): `Match2Gen.lean`, `matchG2` (exact rule for rows, mixed-prefix unification for types, as Layer 1's `MatchGen`), sound: `Match2GenSound.lean`, `matchG2_sound`, `matchG2_asub`; tests `Match2GenTests.lean` | soundness: all signatures, type witnesses by lookup (`subA`); `matchG2`: all signatures, no hypotheses. Used by the checker, coercions and application through `genSolver` (`Match2GenSolver.lean`: D8 when every type binder is rooted, `matchG2`/`matchFctG2` otherwise; untrusted, re-checked), and by elaboration (`Source2`; test: sealing and application against `S − t`). **Completeness for exact rows** (decided 2026-12-16, option B), `Match2GenComplete.lean`, `matchG2_complete` (if `∃ks. Σ ≤ ∃ks'. Σ'` holds with exact row witnesses at every level and well-kinded type witnesses, `SubXH`, a sub-relation of `ASub2`, then `matchG2` succeeds); all components, `[= Ξ]` included (their two sides with equal normal forms, which follows from mutual subtyping for well-formed signatures; `sig_complete`). `genSolver` guards its proposals (well-kinded, well-formed, checked decidably), so `SolverOk genSolver` holds (`Match2GenSolverOk.lean`, `genSolver_ok`). Completeness: first-order targets (no functors, `[= Ξ]`, row components) where each row variable is the tail of one record, with the computed type witnesses |
| M3 | tested: `Match2Tests.lean` (Example 5 cases) | |
| M4 | **proved on the first-order fragment** (2026-12-19): `M4Fo.lean`, `m4`; `M4Glb.lean`, `m4_greatest` (if witnesses pass (fct)'s premises, D8's solved ones do, when the row binders occur only as record tails reached through record fields, type binders are rooted, and every computed glb is greatest; ⊓/⊔ are sound on well-formed records with record domains, `glbS_sound`, `lubS_sound`). Elsewhere tested: `D8ProbeTests.lean` (small-scope brute force; found the invariant-component gap, fixed, and the glb counterexample), `Match2Tests.lean`. `Solve2.lean`, `d8Solver`, checked by the sound checker | glb of polymorphic functors, `[= Ξ]` and row components only when their normal forms are equal |
| O2 | tested: `Match2Tests.lean` (Example 4: a wider argument gives an incomparable result) | a counterexample, so tests suffice; the positive-occurrence monotonicity half is not proved |
| W5 | `Ops2.lean`: `ASig2.remove_sub`, `diff_sub`, `ext_sub`, `override_sub` (well-formed results; W1–W3 with tails); tests `Ops2Tests.lean` | `with` not yet. Removal, difference and override finish with `ASig2.close`: `∃`-binders that no longer occur are collected without reordering (`ASig2.gc`, equivalent by `ASig2.gc_eqv`), and a row that still occurs without a root is an error (C6). Well-kinded operands |
| C2 | typing: `Coerce2.lean`, `coe2_typed`, `coeA2_typed` (any target context); tests `Coerce2Tests.lean` (nesting both ways, D8 functor witnesses, sealing) | well-kinded signatures. **Completeness**: `Coerce2Complete.lean`, `coe2_complete` (`subA`/`asubA` accept ⇒ `coe2`/`coeA2` succeed, same fuel and solver) for well-kinded, well-formed signatures and a solver proposing well-kinded, well-formed rows (`SolverOk`; the exact rule `Solver.none` satisfies it, `coe2_complete_exact`; D8's `d8Solver` is unverified, but the checker's `genSolver` guards its proposals, so `coe2_complete_gen` covers the solver elaboration uses) |
| E2 | `Source2.lean`, `ElabSound2.lean`, `elabM2_sound`; tests `Source2Tests.lean` | paths, structures, row-polymorphic functors, application, sealing, module `+ − // with` (results of `−` and `//` collected by `finishM`, which coerces the term when a binder is dropped), signature operations and `with`, `include` of open signatures and structures. Signature `join` (with row sharing, `ASig2.joinB`) and `with` (normalised). **Stage 2b**: `row r # L`, `row r = S` (declarations and bindings), `S where row p = S'` (normalised), open-signature tails naming a row component by path (`..P.r`); tests: `layer2.md` Example 6 (`SERVER`: sealing, middleware, forging and reading the hidden row rejected, `where row`, join of two views). Signature `where type p = T` (normalised; tests with a row binder in front). **C10** (generative abstract rows): applying a functor whose result hides a row twice gives two distinct hidden rows, hoisted separately by the binding sequence; nothing new to prove (`elabM2_sound` covers it); tests: `Mk E` twice, `A.Register B.H` rejected Application requires the parameters the codomain uses to be determined by the domain (`appDetB`: they occur at a `val`/`type` component through records; user decision 2026-12-17, M1.3). Structures and `with` collect binders left unused by shadowing and check rooting (`finishM`/`close`), as module operations do (2026-12-17). **Declarative rules and completeness (M1.3)**: `Decl2.lean`, `Decl2Sound.lean` (`elabM2_decl`), `Decl2Complete.lean`, `CheckerRooted.lean` (`elab_complete_rooted'`, rooted fragment, no hypotheses); `ElabWF.lean` (`elab_wf`). **Conservativity over F-ing (M1.4)**: `FingRules.lean`, `FingConserv.lean` (`fingS_iff`), `FingConservM.lean` (`fingM_iff`, `elab_of_fing`), `FingSound.lean` (`elab_iff_fing`: the elaborator accepts exactly F-ing's row-free programs, with F-ing's signatures). |
| I2 | `Representation2.lean`: `representation2` (fields of Σ's representation, `•` exactly at tails, each tail a value of its witness type), `tail_row_witness` (row witnesses: the tail value has the row's fields), `elab_representation2` (with E2); for evaluation: `eval_representation2`, `elab_safe` (with target type safety, `TargetSafety.lean`: `Step.preserve`, `Tm.progress`, `type_safety`) | values of the elaborated type, and so every value an elaborated module evaluates to; [2b] opaque tails covered by the witness-type clause |
| K1 | by construction: Layer 1 is generalized into Layer 2 (`notes.md`). Meanwhile `Sig.emb_subst`, `Sig.tr_emb` | |
| J4 | J1 for stage 2a: `Join2.lean`, `ASig2.join_sub` (rigid tails per §5.2's table; type equations by Layer 1's `unify`) | stage 2a only; shared `[= Ξ]` and row components drive unification through structural equations between normal forms (`Sig2.structEqs`, Layer 1's `unifyD`), functors checked by `nf` under θ, result normalised. **J2**: `Join2Glb.lean`, `ASig2.join_glb` (anything below both operands is below the join). **J3**: `ASig2.join_defined` (a common lower bound makes the meet and the unification succeed; the join is then defined exactly when shared functor components have equal normal forms under θ). Well-kinded, well-formed signatures. **Stage 2b (row sharing)**: `Join2b.lean`, `ASig2.joinB` (flexible `∃`-rows, §5.2's tail table with fresh rows, Rémy row unification); the row solver is untrusted and its result is checked (tail obligations, component checks, lacks of every row witness), so **J1** (`ASig2.joinB_sub`) holds whatever the solver returns; without row binders `joinB` is the 2a join (`ASig2.joinB_allTy`, K2 for the join); tests `Join2bTests.lean` (the prototype's C8 joins). Used by signature `join` in `Source2`. Sharing is exact (Rémy unification of the two views; lacks violations make the join undefined), so the join does not depend on field order (tail obligations compare components by normal form). Principality (J4 2b): statement fixed (principal among sharing lower bounds, sharing including absorption); proof under way: the solver's fuel is proved sufficient (`Join2bFuel.lean`, `solveRows_fuel`; fresh rows drawn above Γ, so no bound on them is needed); the solver succeeds on any sharing σ (`Join2bRemy.lean`, `solveRows_complete`), the type equations it generates hold under σ (`Join2bTypes.lean`, `GenOk.holds`), and σ factors through the solution up to flat-sorting (`Join2bGen.lean`, `Sig2.flatSort_solution`); definedness, first part (`Join2bDefined.lean`): the meet is defined below any common lower bound (`joinB_meet_defined`), and the type unification succeeds with a θ that σ absorbs (`types_complete`); the solver's bindings are acyclic and its solution satisfies them (`Join2bAcyclic.lean`, `sol_binding`); solver soundness up to normal forms (`Join2bSound.lean`), tail obligations (`Join2bFinal.lean`) and lacks (`Join2bLacks.lean`); **`joinFlex_J4_defined`** (`Join2bSharing.lean`): for a sharing σ in the spec's sense (`LowerUnder`, `MeetSat`), the meet is defined and the join is defined exactly when the shared components agree by normal form; **`joinFlex_J4_principal`** (`Join2bFits.lean`): for such a σ, whenever the join is defined, the lower bound `∃kZ. Z` is below it (the body by `Join2bBody.lean`'s `body_below`, the witnesses' fits by `joinWit_fits`); from derivations: `Join2bBridge.lean`, **`joinFlex_J4_of_sub`** (witnesses respecting kinds and lacks constraints, `Subst2.Ok`, combined by `joinWit`, give `LowerUnder`, `LowerUnder.of_wit`) The 2b join checks that its result is well-formed (`wfB`, user decision 2026-12-17); under J4's hypotheses, with operands that root their row binders, the check always passes (`Join2bWFJ4.lean`, `joinResult_wfB`: the body is well-kinded, roots every result row it mentions, `joinBody_rootsOcc`, and is well-formed, reflected from its instance under the lower bound, `Sig2.WF_unsubst`), so **`joinFlex_J4_defined`** is "iff the shared components agree" (`joinFlex_J4_defined_wf` and `joinFlex_defined_full`, for any sharing σ, keep the conjunct). |
| N2 | `NormalForm2.lean`: `Sig2.nf`, `ASig2.nf` (flatten, collapse inert rows, collect, sort, order binders, sorted label sets, canonical renaming); tests `NormalForm2Tests.lean`. Equivalence: `NormalForm2Equiv.lean`, `Sig2.nf_eqv`, `ASig2.nf_eqv` (any context, no hypotheses). Well-formedness: `NormalForm2Wf.lean`, `Sig2.nf_wf`, `ASig2.nf_wf`, `nf_wk`. Substitution and idempotence: `NormalForm2Subst.lean`, `Sig2.nf_simple` (`nf(Σ[σ]) = (nf Σ)[σ]↓` for simple σ: variables to variables, `int` or `∅`), `Sig2.nf_nf`. **N1 extended**: `NormalForm2Canon.lean`, `Sig2.nf_canonical`, `ASig2.nf_canonical` (equivalent ⇒ equal normal forms), converse `ASig2.equiv_of_nf` | well-kinded, well-formed signatures; commutation with substitution: `Sig2.nf_tr` (any types for type variables, rows to variables or `∅`, up to flattening) and `Sig2.nf_ofTy` (type substitutions, exact) in `NormalForm2TySubst.lean`; arbitrary substitutions respecting kinds and lacks constraints: `NormalForm2RowSubst.lean`, `Sig2.nf_subst`, `ASig2.nf_subst` (`nf(Σ[σ]) = nf((nf Σ)[σ])`, by N1 extended). Used by signature `with`, `Join2` and the D8 solver. Module operations do not normalise (elaborated terms follow their field order); they collect unused binders in place (`ASig2.gc`) and coerce the term (`finishM`) |
| K2 | the join only: `ASig2.joinB_allTy` (without row binders `joinB` is the 2a join) | not stated for the other judgements |

**First tasks.**
1. **Target.** *Done 2026-12-11.* `tapp`/`pack` take `FTy` witnesses; E1, I1 and all of
   Layer 1 still build with no `sorry`.
2. **Syntax.** *Done 2026-12-11* (`Sig2`/`ASig2`/`Row2`/`Tail2`), to replace Layer 1's syntax
   as Layer 1's modules are generalized one by one; until then, an embedding of Layer 1: tails `..ρ` and `..(r)`, kinds with lacks constraints on both binders,
   row components, the flat view (`Row2.fields`, `Row2.tailVar`) and the reserved label `•`.
   Access paths are left to the term-level primitives.
3. **Examples first.** As in Layer 1, encode `layer2.md` §7, Examples 1–5, as `#guard` tests
   against the executable matcher before proving anything.
