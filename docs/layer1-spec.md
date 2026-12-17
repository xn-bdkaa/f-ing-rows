# Layer 1: precise specification

Status: specification draft (2026-12-10). This turns `layer1.md` (design and decisions L0–L5,
all decided) into rules precise enough for a prototype and for Lean. Where `layer1.md` explains
*why*, this document only states *what*. Section numbers here are independent of `layer1.md`.

## 0. Scope: the fragment

The fragment is F-ing modules (TLDI 2010) restricted to:

* **kind Ω only**: type components are first-order. Consequence: every abstract type has kind
  Ω, so invariant (R) of L1 ("rooted or kind Ω") **always holds** and needs no check;
* **a monomorphic core** with no core subtyping: `[τ] ≤ [τ']` iff `τ = τ'`. Consequence: the
  join's glb property applies (L2), and witnesses for unrooted variables are unique;
* **generative functors only**, as in TLDI F-ing;
* **F-ing's kernel restriction**: functor applications and sealing apply to module variables.

Out of scope: higher kinds, a polymorphic core, applicative functors, first-class packages, and
row variables (Layer 2). The normal form (§5) is specified anyway, since it is also used for
comparing signature components.

## 1. Semantic objects

    τ ::= α | int | τ → τ                                  core types (kind Ω)
    Σ ::= [τ] | [= τ] | [= Ξ] | {r} | ∀ᾱ. Σ → Ξ            concrete signatures
    r ::= ∅ | l : Σ, r                                     rows (finite maps; field order irrelevant)
    Ξ ::= ∃ᾱ. Σ                                            abstract signatures

**Well-formedness** `Γ ⊢ Σ wf`:
* labels in every row are distinct;
* free type variables are in scope (Γ for free variables, `∃`/`∀` binders for bound ones).

There is no rootedness condition (see §0).

**Notation.**
* `dom r` is r's label set.
* `r(l)` is a lookup.
* `r|_L` restricts r to L.
* `r ∖ L` removes the labels in L.
* `r₁ ⊎ r₂` is union, defined only when `dom r₁ ∩ dom r₂ = ∅`.
* `fv(Σ)` is the free type variables.
* `θΣ` applies a substitution, capture-avoiding (renaming binders apart).

**Label paths** `p ::= l | l.p`. Lookup is `Σ.l = r(l)` if `Σ = {r}`, and `Σ.(l.p) = (Σ.l).p`.
It is undefined otherwise.

**Rooted.** α is *rooted in Σ* if some path p has `Σ.p = [= α]`. Paths do not enter `[= Ξ]` or
functor components.

## 2. Primitive operations on records

These are the *only* record operations used by elaboration (L5). Each has a signature-level
version (on rows) and a term-level version (on Fω records, §7).

    restrict_L(r)           = r|_L                                   (L ⊆ dom r)
    concat(r₁, r₂)          = r₁ ⊎ r₂                                (dom r₁ ∩ dom r₂ = ∅)

**Path-level removal**, `remove_p`:

    remove_l({r})           = {r ∖ {l}}                              (l ∈ dom r)
    remove_{l.p}({r})       = {r ∖ {l} ⊎ (l : remove_p(r(l)))}       (l ∈ dom r, r(l) a record)
    remove_p(Σ)             undefined otherwise                       → error "no component p"

## 3. Row operations on semantic signatures

All operands are first renamed so that their `∃`-prefixes are disjoint and fresh. `nf` is §5.

    remove(∃ᾱ.Σ, p)                = nf(∃ᾱ. remove_p(Σ))
    diff(∃ᾱ₁.{r₁}, ∃ᾱ₂.{r₂})       = nf(∃ᾱ₁. {r₁ ∖ dom r₂})                         (ᾱ₂ discarded)
    ext(∃ᾱ₁.{r₁}, ∃ᾱ₂.{r₂})        = ∃ᾱ₁ᾱ₂. {r₁ ⊎ r₂}                                (needs dom r₁ ∩ dom r₂ = ∅)
    override(∃ᾱ₁.{r₁}, ∃ᾱ₂.{r₂})   = nf(∃ᾱ₁ᾱ₂. {r₁ ⊎ r₂|_{dom r₂ ∖ dom r₁}})          (left-biased)
    join(∃ᾱ₁.{r₁}, ∃ᾱ₂.{r₂})       = nf(∃(ᾱ₁ᾱ₂ ∖ dom θ). θ{meet(r₁, r₂)})            θ from §4

Each of these operations is defined only on structure signatures (`{r}` under the `∃`). Applied
to anything else, it is an error ("not a structure").

**Disconnection** (L3). For an operation with input prefix `ᾱ` and result `∃β̄.Σ`, a variable
`α ∈ ᾱ ∩ β̄` is *disconnected* if:
* α is rooted in the input component(s) being replaced, and
* α is not rooted in Σ, and
* α ∈ fv(Σ).

`override` and `with` (§6) report a **warning** for each disconnected variable. The warning
names α's former root path and the components of Σ that still mention α.

## 4. Join: meet and unification

**Meet of rows.** `meet(r₁, r₂)` has domain `dom r₁ ∪ dom r₂`. Outside the intersection, it takes
the single component present. At a common label it applies `meetΣ`, which also emits a set E of
equations:

    meetΣ([= τ₁], [= τ₂])     = [= τ₁]                 E += {τ₁ ≐ τ₂}
    meetΣ([τ₁], [τ₂])         = [τ₁]                   E += {τ₁ ≐ τ₂}
    meetΣ({r₁}, {r₂})         = {meet(r₁, r₂)}         (deep, L2)
    meetΣ([= Ξ₁], [= Ξ₂])     = [= Ξ₁]                 E += {nf(Ξ₁) ≐ nf(Ξ₂)}   (structural, below)
    meetΣ(F₁, F₂)             = F₁                     check nf(θF₁) = nf(θF₂) after solving E  (functors; see below)
    meetΣ(Σ₁, Σ₂)             = error "component l has different sorts"         otherwise

**Unification problem.**
* Flexible variables: `ᾱ₁ᾱ₂` (the operands' prefixes). Rigid: everything in Γ.
* Solve E by first-order unification (Robinson) with occurs check.
* **Structural equations** between signatures (`nf(Ξ₁) ≐ nf(Ξ₂)`): descend structurally.
  * Records must have equal label sets, and are compared label-wise.
  * Binders must have equal arity. They are aligned positionally after `nf`, and are rigid
    constants local to that position.
  * A flexible variable may not be bound to a type mentioning such a local constant (escape
    check).
* Result: θ = mgu(E). On failure, report an error naming the label path of the first failing
  equation, e.g. "`A.t` is `int` in one signature and `bool` in the other".

**Functor components are checked, not unified** (revised 2026-12-10). Shared functor
components do not emit equations. After θ = mgu(E), the join requires `nf(θF₁) = nf(θF₂)`.
Unifying through functors would break the glb property:
`S₁ = ∃α.{f : ∀.{x:[α]} → {y:[α]}}` and `S₂ = ∃β.{f : ∀.{x:[int]} → {y:[β]}}`.
Unifying through `f` forces `α = β = int`, yet `{f : ∀.{} → {y:[bool]}}` is below both and not
below that result. Shared `[= Ξ]` components can drive unification safely, because subtyping
already forces them to be equivalent.

**Properties** (all proved, §9):
* (J1) `join(S₁, S₂) ≤ S₁` and `≤ S₂`.
* (J2) Glb: if `Ξ ≤ S₁` and `Ξ ≤ S₂`, then `Ξ ≤ join(S₁, S₂)`.
* (J3, restated) If some `Ξ` is below both, the meet and the unification succeed. The join is
  then defined exactly when the shared functor components are equivalent under θ. In
  particular, a join without shared functor components is defined whenever a common lower
  bound exists. (The original J3, "fails only if no Ξ is below both", is false for functor
  components: `{f : ∀.{} → {a:[int]}}` and `{f : ∀.{} → {b:[int]}}` have the common lower bound
  `{f : ∀.{} → {a:[int], b:[int]}}`.)

## 5. Normal form

`nf(∃ᾱ.Σ)` and, recursively, `nf` of every `[= Ξ]` and functor component inside Σ:

1. **Collect garbage:** drop each `α ∈ ᾱ` with `α ∉ fv(Σ)`.
2. **Sort** every row by label (canonical representative).
3. **Order the prefix:** traverse the sorted Σ depth-first, left to right. First list variables in
   order of their first *rooted* occurrence (`[= α]`), then the remaining ones in order of first
   occurrence anywhere. A functor's `∀ᾱ` is ordered the same way: variables rooted in the
   (normalised) domain, then by first occurrence in the domain, then in the codomain. Unused
   `∀` variables are dropped too.
4. Rename bound variables canonically (e.g. de Bruijn).

**Property (N1).** If `S ≤ S'` and `S' ≤ S`, then `nf(S) = nf(S')`.

## 6. Source language

F-ing's syntax (TLDI 2010, Fig. 1, kind-Ω and monomorphic-core restrictions), extended:

    S ::= …                                      F-ing signatures
        | S + S                                  extension (disjoint)
        | S − p                                  removal at a path
        | S \\ S                                 difference (by the right operand's top-level labels)
        | S // S                                 left-biased override (independent operands)
        | S \/ S                                 join (sharing)
        | S with D                               dependent extension/override (L0)

    M ::= …                                      F-ing modules (kernel: operands are variables
                                                 where F-ing requires it)
        | M + M | M − p | M // M | M with B      module counterparts (no module join, layer1.md §2.4)

    D, B                                         F-ing declarations / bindings (unchanged)

## 7. Elaboration

Judgements as in F-ing: `Γ ⊢ S ⇝ Ξ` for signatures, and `Γ ⊢ M : Ξ ⇝ e` for modules (e an Fω
term). The term-level primitives:

    restrict_L(y)      := {l = y.l | l ∈ L}
    concat(y₁, y₂)     := {l = y₁.l | l ∈ dom₁} ∪ {l = y₂.l | l ∈ dom₂}
    remove_p(y)        := restrict at the record reached by p, rebuilding the enclosing records

### 7.1 Signatures

    Γ ⊢ S₁ ⇝ Ξ₁    Γ ⊢ S₂ ⇝ Ξ₂
    ───────────────────────────────────── (sig-op)   for op ∈ {ext, diff, override, join}
    Γ ⊢ S₁ ⊕ S₂ ⇝ op(Ξ₁, Ξ₂)                          (⊕ the corresponding syntax)

    Γ ⊢ S ⇝ Ξ
    ───────────────────────── (sig-remove)
    Γ ⊢ S − p ⇝ remove(Ξ, p)

    Γ ⊢ S ⇝ ∃ᾱ.{r}    Γ, ᾱ, X̄ : r ⊢ D ⇝ ∃β̄.{r_D}
    ──────────────────────────────────────────────────────── (sig-with)
    Γ ⊢ S with D ⇝ nf(∃ᾱβ̄. {(r ∖ dom r_D) ⊎ r_D})        + disconnection warnings

`X̄ : r` binds each component's identifier to its semantic signature, exactly as F-ing's
declaration-sequence rule does for `D₁; D₂`. This is how D refers to S's types.

### 7.2 Modules

    Γ ⊢ M₁ : ∃ᾱ₁.{r₁} ⇝ e₁    Γ ⊢ M₂ : ∃ᾱ₂.{r₂} ⇝ e₂    dom r₁ ∩ dom r₂ = ∅
    ───────────────────────────────────────────────────────────────────────── (mod-ext)
    Γ ⊢ M₁ + M₂ : ∃ᾱ₁ᾱ₂.{r₁ ⊎ r₂}
      ⇝ unpack ⟨ᾱ₁, y₁⟩ = e₁ in unpack ⟨ᾱ₂, y₂⟩ = e₂ in pack ⟨ᾱ₁ᾱ₂, concat(y₁, y₂)⟩

    Γ ⊢ M : ∃ᾱ.Σ ⇝ e    nf(∃ᾱ.remove_p(Σ)) = ∃ᾱ'.Σ'
    ──────────────────────────────────────────────────── (mod-remove)
    Γ ⊢ M − p : ∃ᾱ'.Σ'
      ⇝ unpack ⟨ᾱ, y⟩ = e in pack ⟨ᾱ', remove_p(y)⟩

    Γ ⊢ M₁ : ∃ᾱ₁.{r₁} ⇝ e₁    Γ ⊢ M₂ : ∃ᾱ₂.{r₂} ⇝ e₂    L = dom r₂ ∖ dom r₁
    nf(∃ᾱ₁ᾱ₂.{r₁ ⊎ r₂|_L}) = ∃β̄.Σ
    ──────────────────────────────────────────────────────────────────────────── (mod-override)
    Γ ⊢ M₁ // M₂ : ∃β̄.Σ
      ⇝ unpack … in pack ⟨β̄, concat(y₁, restrict_L(y₂))⟩     + disconnection warnings

    Γ ⊢ M : ∃ᾱ.{r} ⇝ e    Γ, ᾱ, X̄ : r ⊢ B : ∃β̄.{r_B} ⇝ e_B    L = dom r ∖ dom r_B
    nf(∃ᾱβ̄.{r|_L ⊎ r_B}) = ∃γ̄.Σ
    ─────────────────────────────────────────────────────────────────────────── (mod-with)
    Γ ⊢ M with B : ∃γ̄.Σ
      ⇝ unpack ⟨ᾱ, y⟩ = e in let X̄ = y.l̄ in unpack ⟨β̄, z⟩ = e_B in
        pack ⟨γ̄, concat(restrict_L(y), z)⟩                    + disconnection warnings

In each `pack ⟨γ̄, …⟩`, the witnesses are the variables that survive `nf`, in `nf`'s order;
collected variables are simply not packed.

### 7.3 Matching with unrooted variables (L1)

F-ing's matching `Γ ⊢ Σ ≤ ∃ᾱ.Σ' ↑ τ̄ ⇝ f` is extended as follows:

1. For each rooted α (lookup path p with `Σ'.p = [= α]`), take `τ_α` from `Σ.p = [= τ_α]`, as
   in F-ing.
2. For the remaining α, run the subtyping check `Σ ≤ Σ'[τ̄_rooted/α_rooted, α̂/α_unrooted]`
   **with the unrooted α̂ as unification variables**. Every step where F-ing's subtyping requires
   type equality (`[τ] ≤ [τ']`, `[= τ] ≤ [= τ']`, and inside functor and `[= Ξ]` components)
   emits an equation instead.
3. Solve the equations (first-order unification). Matching succeeds iff they are solvable. τ̄ is
   the solution.

In the fragment, the source side has no unification variables, so each equation is a
first-order *matching* problem and the solution is unique. (With a polymorphic core,
uniqueness would fail but is not needed; see `layer1.md` §1.)

## 8. Properties to prove (precise statements)

Let all signatures be well-formed and closed under Γ.

* **(W1) Well-formedness preservation.** Each defined operation of §3 returns a well-formed
  signature. `ext` is defined iff its operands' domains are disjoint. `remove` and `diff` are
  always defined on structures (with a valid p). `join` is defined iff the unification succeeds.
* **(W2) Width.** On structure signatures (all within one `∃` prefix, using the identity
  instantiation):
  * `{r} ≤ {r ∖ L}`;
  * `{r₁ ⊎ r₂} ≤ {r₁}` and `≤ {r₂}`;
  * `{override(r₁, r₂)} ≤ {r₁}`.
* **(W3) Removal under ∃.** `∃ᾱ.Σ ≤ remove(∃ᾱ.Σ, p)`.
* **(J1–J3)**, §4.
* **(M1) Matching with unrooted variables** (§7.3) is sound w.r.t. F-ing's declarative matching
  (with witnesses supplied), complete, and deterministic in the fragment.
* **(N1)**, §5.
* **(O1) Override is not below `where`.** Concretely,
  `∃α.{t : [= int], f : [α → α]}  ≰  {t : [= int], f : [int → int]}`, while the reverse holds.
* **(E1) Elaboration soundness.** If `Γ ⊢ M : Ξ ⇝ e` then `⟦Γ⟧ ⊢ e : ⟦Ξ⟧`. The target is
  Fω at kind Ω, i.e. System F with n-ary `∀`/`∃`, exact records and the core types: every
  binder of the fragment has kind Ω and functors are generative.
* **(I1) Representation.** Every value of type `⟦∃ᾱ.Σ⟧` is a package whose record has exactly
  the fields of `Σ` (recursively through substructures, in order). Record types in the target
  are exact, so this follows from E1 by canonical forms. It is needed for Layer 2.

Suggested order (Lean): W1–W3 and O1 → J1–J3 → N1 and M1 → E1 and I1.

## 9. Formalization status (Lean, `RowModules/`)

**Retired (2026-12-17).** Layer 1's Lean development has been generalized into Layer 2 (one
calculus; Layer 1 is the instance without row binders or tails) and its files deleted. What
remains of it: the row-free syntax `Syntax.lean`/`Subst.lean` (for the embedding laws
`Sig.emb_subst`, `Sig.tr_emb`), the target `Target.lean`, the translation `Translate.lean`,
and the shared cores `Unify.lean` (unifiers, `unify_spec`/`unify_complete`,
`unifyD_spec`/`unifyD_complete`) and `ElabCore.lean` (source core syntax, repacking, values).
The Layer 2 counterparts of the results below:

| Layer 1 | Layer 2 |
|---|---|
| W1–W3 | `Ops2.lean`: `ASig2.remove_sub`, `diff_sub`, `ext_sub`, `override_sub` |
| subtyping metatheory | `Sub2.lean`: `Sub2.subst`, `Sub2.trans`; `Sub2Inj.lean`: `Sig2.inj` |
| unifier | `Unify.lean` (kept) |
| nf, N1 | `NormalForm2*.lean`: `nf_eqv`, `nf_wf`, `nf_subst`, `nf_canonical` |
| J1–J3 | `Join2.lean`, `Join2Glb.lean`: `ASig2.join_sub`, `join_glb`, `join_defined` |
| M1 | `Match2GenSound.lean`, `Match2GenComplete.lean`: `matchG2_sound`, `matchG2_complete` |
| C1 | `Coerce2.lean`, `Coerce2Complete.lean`: `coe2_typed`, `coe2_complete` |
| E1 | `ElabSound2.lean`: `elabM2_sound` |
| I1 | `Representation2.lean`: `representation2` |

O1 (an example) and `Sub.witness_unique` have no Layer 2 counterpart. The table below records
the Layer 1 proofs as they stood before retirement (commit `cbbaf180dbfe` in the history).

All results below were machine-checked, with no `sorry` and only Lean's standard axioms. The
operations are executable functions on the de Bruijn syntax. `#guard` tests compare them with the
independent named-variable prototype (`Proto.lean`).

| Property | Lean | Scope |
|---|---|---|
| W1–W3 | `Layer1Facts.lean`: `ASig.remove_sub`, `diff_sub`, `ext_sub`, `override_sub`, `Sig.removePath_sub` | all well-formed signatures |
| O1 | `Layer1Facts.lean`: `O1.where_le_override`, `O1.not_override_le_where` | the spec's example |
| subtyping metatheory | `Metatheory.lean`: `Sub.subst`, `Sub.trans`, `Sub.inj` | all signatures |
| unifier | `UnifyFacts.lean`: `unify_spec`, `unify_complete`; under binders `JoinGen.lean`: `unifyD_spec`, `unifyD_complete` | first-order types |
| nf | `NormalFormGen.lean`: `ASig.nf_subst` (commutes with substitution), `ASig.nf_good` (well-formed, equivalent) | all well-formed signatures |
| N1 | `NormalFormN1.lean`: `ASig.nf_unique`; converse `ASig.equiv_of_nf` | all well-formed signatures |
| J1 (+ W1 for join) | `JoinGen.lean`: `ASig.join_sub` | all well-formed signatures |
| J2 | `JoinGen.lean`: `ASig.join_glb` | all well-formed signatures |
| J3 (restated, §4) | `JoinGen.lean`: `ASig.join_defined`, `join_defined_noFunctors` | all well-formed signatures |
| M1 | `MatchGenSound.lean`: `ASig.matchG_sound`; `MatchGenComplete.lean`: `ASig.matchG_complete` | all well-formed signatures |
| M1, unique witnesses | `Matching.lean`: `Sub.witness_unique` | first-order target (false beyond, see below) |
| coercions (C1) | `Coerce.lean`: `coe_typed` (well-typed by construction), `coeA_complete'` (exists for every valid subtyping) | all signatures; completeness for well-formed ones |
| E1 | `ElabSound.lean`: `elabM_sound`, `elab_sound` | all modules of the source language (`Source.lean`) |
| I1 | `Representation.lean`: `representation`, `elab_representation` | values of the elaborated type, any witnesses (since 2026-12-11) |

**Elaboration (§6–§7, `Target.lean` … `Representation.lean`).** The target is System F at
kind Ω with a type checker `Tm.infer`, so E1 reads `infer ⟦Γ⟧ e = some ⟦Ξ⟧`. Encoding:
`⟦[τ]⟧ = τ`, `⟦[= τ]⟧ = τ → {}`, `⟦[= Ξ]⟧ = ⟦Ξ⟧ → {}`, records in field order,
`⟦∀n.Σ → Ξ⟧ = ∀n.⟦Σ⟧ → ⟦Ξ⟧`, `⟦∃n.Σ⟧ = ∃n.⟦Σ⟧`. Notes:
* One coercion generator (`coe`, `coeA`) implements matching, sealing, functor application
  and `nf` (`nf` reorders fields and quantifiers, so it is a coercion, not a no-op).
* The witnesses for a functor's `∀` are found from the domain **and** the codomain together:
  the problem `Σ' ≤ Σ[τ̄] ∧ Ξ[τ̄] ≤ Ξ'` is encoded as one matching problem, with a functor
  field flipping the codomain's variance (`fctProbSrc`, `fctProbTgt`). The domain alone can
  leave a variable unconstrained that the codomain needs.
* E1 needs no well-formedness hypothesis. The term-level row operations check each projected
  field, and elaboration fails if a check fails. On well-formed input the checks succeed.
* Not formalized: kinding (type-variable scoping) of target types, and subject reduction of
  the target. I1 is therefore stated for values *of the elaborated type*; that evaluation
  produces such values is standard type preservation for System F.

**Matching (§7.3) for all targets** (`MatchGen.lean`). Inside a functor, subtyping
instantiates the functor's own `∀` and the codomain's `∃` with witnesses that may mention the
binders around them; the target's outer variables may not. The matcher generates first-order
equations over global variables:
* rigid constants for binders that stay abstract;
* flexible variables for witnesses, each recording the constants in its scope.

It solves the equations once, grounds leftover unknowns, and checks scopes. Witnesses are unique
only on first-order targets. For example, a variable that occurs only in a functor domain the
source does not inspect is unconstrained (`MatchGenTests`).

**Implementation choices that differ from the text above:**
* `join` keeps solved variables in the prefix (they no longer occur); `nf` collects them.
* Structural equations under binders are solved by moving bound variables to fresh rigid
  constants and rejecting solutions that mention them (escape check).
* Matching (§7.3) treats *all* target variables as unification variables. Rooted ones are
  solved by the equation `[= τ] ≤ [= α]` emits, so the lookup step is a special case.
* "Deterministic" in M1 now means the matcher is a function; the witnesses themselves are not
  unique beyond first-order targets.
