# Roadmap

Written 2026-12-11. Current state: `notes.md`. Settled and open design questions: `design.md` §8.

## Aim

Make rows first-class at the level of ML signatures, in the way types are at the level of
values. Signatures can be:

* **computed with:** an algebra of extension, removal, difference, override and join;
* **quantified over universally:** row-polymorphic functors, which pass through components they
  do not know about;
* **abstracted existentially:** abstract rows, which hide which components exist while the
  implementation still uses them.

All of this lives alongside ML's abstract types, elaborates into plain Fω as F-ing does, and
comes with machine-checked metatheory.

**Thesis.** On F-ing's semantic signatures, rows behave like types: an algebra, `∀` and `∃`. All
three elaborate into plain Fω, with soundness inherited. The enabling fact: abstract types are
hoisted, so row operations never need avoidance.

The thesis doubles as a completeness check: every mechanism F-ing has for types should have a
row counterpart that is either included, deferred or excluded for a stated reason
(`layer2.md` §11).

## Research targets

1. **Row operations on signatures with abstract types.** Semantics of `+ − \\ // \/` and
   `S with D`, and the distinction between override and `where type`. *(Done: Layer 1.)*
2. **Join as sharing.** `\/` as the semantic counterpart of SML `sharing`, and as the glb of its
   operands. *(Done for a monomorphic core at kind Ω.)*
3. **Unrooted abstract types.** Hiding a type's name while keeping it abstract, with matching
   that stays sound and complete. *(Done at kind Ω.)*
4. **Row-polymorphic functors.** Row variables in functor domains, matching with a tail
   variable, lacks constraints, elaboration into plain Fω. *(Layer 2, not started.)*
5. **Abstract rows** (`∃ρ`). The row counterpart of abstract types: a signature hides which
   components exist while the implementation still sees them. With `∀ρ`, Layer 2 has both
   quantifiers over rows, as F-ing has both over types. *(Decided, D3; after `∀ρ`.)*
6. **Representation invariant I1.** Coercive subtyping keeps a module's run-time fields exactly
   equal to its static ones. This is what makes rows sound next to width subtyping, unlike Typed
   Racket. *(Proved for Layer 1. Must be carried through Layer 2.)*
7. **Limits of the design.** How far it extends to a polymorphic core, higher kinds and
   applicative functors, and where principality or the glb property fail.

## Deliverables

* **D-Lean.** A Lean 4 formalization of Layers 1 and 2: executable operations, matcher and
  elaborator, with soundness theorems and no `sorry`.
* **D-Spec.** A precise specification: `layer1-spec.md` and a Layer 2 counterpart.
* **D-Doc.** A self-contained account of the design: motivation (the Handle pattern), the
  semantics, worked examples (weather providers, `AddLogging`, `Cached`), the theorems with their
  Lean names, and comparison with prior art.

## Milestones

### M0. Layer 1 — done

W1–W3, O1, subtyping metatheory, J1–J3, N1, M1, C1, E1, I1. See `layer1-spec.md` §9.

### M1. Close Layer 1's formal gaps

Each is self-contained and can be done before or alongside M2.

1. **Target type safety.** Small-step semantics for `Tm`, term substitution, progress and
   preservation. Removes the caveat on I1: values produced by evaluation have exactly their
   signature's fields. *(Estimated ~800 lines; `infer_tsubst`/`infer_wk` exist.)*
2. **Kinding in the target.** Check type-variable scoping in `Tm.infer`, and prove that the
   witnesses `matchG` returns are in scope (the matcher already checks this at run time).
3. **Declarative module judgement and elaboration completeness.** If the declarative rules give
   `M : Ξ`, then `elabM` succeeds. `coe_complete` is the main ingredient. *(Can be deferred.)*

### M2. Layer 2: row-polymorphic functors

The decisions are grouped by kind in `layer2.md` §9. Only tier 1 narrows the calculus. The
approach is one concrete instance (simple rows), with its generalisation points stated.

1. **Tier 1, the calculus (decided):** D1 (exact remainder; **decided** 2026-12-11, Rose-style
   constrained row variables recorded as future work, M3.5), D3 (both row quantifiers: abstract rows `∃ρ`
   alongside `∀ρ`; **decided** 2026-12-11, `∃ρ` scheduled as step 10),
   D4 (one tail per record everywhere; **decided** 2026-12-11), D7 (abstract rows named by row
   components and found by lookup, anonymous once the component is removed and found by
   remainder; **decided** 2026-12-11, option (c)). Each alternative is recorded as a point in the
   design space (`layer2.md` §9.1). With exact remainder, application is non-monotone when ρ occurs
   contravariantly in the result: a stated property.
2. **Tier 2, semantics and proof:** D6 (plain Fω with the product representation
   `{named} × α_ρ`, following F-ing; **decided** 2026-12-11: no extension of the calculus, no
   evidence, the existing `Target` suffices), and D6′ (lazy flattening vs. split/join; open,
   chosen on proof cost). This reuses `Target`,
   `Coerce` and the I1 machinery.
3. **Tier 3, surface language, is deferred:** D2 (`include`, `M with B`) and D5 (inferred lacks
   constraints). The kernel source carries lacks constraints explicitly.
4. **Semantic signatures with tails.** Syntax, substitution of rows, well-formedness with lacks
   constraints.
5. **Matching with a tail variable.** Deterministic and decidable; the exact remainder is
   sound (`layer2.md` §10, items 1–2).
6. **Subtyping with tails.** Reflexive and transitive; functor subtyping corresponds to lacks
   implication.
7. **Elaboration.** Source syntax for row-polymorphic functors; E1 and I1 extended.
8. **Conservativity.** With no row variables, every rule coincides with Layer 1.
9. **Examples.** `AddLogging`, `Cached` on the weather providers, as `#guard` tests.
10. **Abstract rows (`∃ρ`).** Row variables in the existential prefix with packed lacks
    constraints; row components and `where row` (D7); sealing; row sharing in the join;
    generative abstract rows from functors; I1 with opaque tails; `nf`/N1 extended (`layer2.md`
    §11). A conservative extension of steps 4–9. Example: the
    `SERVER` library (`layer2.md` §7, Example 6).

### M3. Widening the fragment

Each item: decide, then specify; formalize where it is cheap enough.

1. **Polymorphic core.** What becomes of J2 and of witness uniqueness. Expected: join is
   principal among sharing joins, but not the glb.
2. **Higher kinds.** Rooted-only for unrooted variables (L1, decided); row matching and join
   with κ ≠ Ω (open).
3. **First-class packages** in the source language, using `nf`.
4. **Applicative functors.** How row variables interact with purity and applicativity.
5. **Rose-style constrained row variables** (the alternative to D1). The passed-through row is
   a constrained variable chosen at the use site, with qualified types on module types. Strictly
   more general than exact remainder, at the price of constraint inference at module level.

### M4. Beyond F-ing (future work)

The 1ML port (`design.md` §9): rows for inference, `include` with open rows, small vs. large
row variables, purity, and the Handle pattern with modules as values.

## Order

M1.1 and M1.2 are short and independent. M2 is the main line: steps 1–2 (decisions) come first,
then 4–9 in order. M1.3, M3 and M2's tier 3 (surface language) follow. M4 is not planned.
