# Roadmap

Written 2026-12-11; statuses updated 2026-12-18. Current state: `notes.md`. Settled and open
design questions: `design.md` §8.

## Status and caveats (2026-12-18)

M0 and M2 are done: Layers 1 and 2 are one Lean development (about 50k lines with tests, no `sorry`,
standard axioms only); Layer 1 has been generalized into Layer 2 and retired. **M1 (core) is done,
with the gaps below: target type safety (M1.1), kinding (M1.2), elaboration completeness on the
rooted fragment (M1.3), conservativity over F-ing (M1.4).** The core scope (M0–M2) and its
deliverables (D-Lean, D-Spec, D-Doc) are complete. The results are weaker than first stated in these ways:
* completeness is proved on fragments only (exact rule: first-order linear targets; unrooted
  types: given exact row witnesses), and the unrestricted checker does **not** terminate on all inputs
  (two-line loop, `TermLoop.lean`); with levelled row kinds it is total (2026-12-23);
* D8's row-witness solver is proved best (M4) on the first-order fragment when its glbs are
  greatest, and tested elsewhere; ⊓ is not always greatest (counterexample, 2026-12-19);
  lacks implication (M3) is tested only;
* the join with row sharing is principal among sharing lower bounds, not the glb, for
  well-formed witnesses, with definedness weakened at shared functor components;
* elaboration is complete for the exact declarative rules (M1.3), rooted or not
  (`elab_complete`, no hypotheses; 2026-12-19). The 2b join checks that its result is
  well-formed; under J4's hypotheses (operands rooting their row binders) the check provably
  always passes (`joinResult_wfB`), so J4 2b definedness needs no extra conjunct;
* conservativity over F-ing (M1.4) is a theorem against F-ing's rules for the row-free core
  (generative functors; no applicative functors): F-ing's rules and ours give the same
  signatures, and the elaborator accepts exactly F-ing's programs of the fragment, with
  F-ing's signatures (`elab_iff_fing`).
The full list is in `layer2-spec.md` §9; the site's Results page leads with these caveats.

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

## Relation to F-ing

Row Modules is a **conservative extension of F-ing** (Rossberg, Russo, Dreyer; TLDI 2010,
JFP 2014): with no row operations and no row variables, every rule is F-ing's. Our claims cover
a **fragment** of F-ing (`layer1-spec.md` §0):

| F-ing feature | Row Modules | Restored in |
|---|---|---|
| Structures, projection, signatures, sealing | ✓ | |
| Higher-order generative functors | ✓ | |
| Width/depth subtyping as coercions | ✓ (basis of I1) | |
| `where type`, manifest types | ✓ | |
| Higher-kinded type constructors | kind Ω only | M3.2 |
| Polymorphic core | monomorphic | M3.1 |
| Applicative functors | — | M3.4 |
| First-class modules | — | M3.3 |
| Full source syntax (`let`, signature bindings, `include`) | kernel | M3.6 |

The fragment is a **deliberate boundary**, not a temporary gap: the core claims are stated and
proved for it, and widening it is later work (M3).

## Research targets

1. **Row operations on signatures with abstract types.** Semantics of `+ − \\ // \/` and
   `S with D`, and the distinction between override and `where type`. *(Done: Layer 1.)*
2. **Join as sharing.** `\/` as the semantic counterpart of SML `sharing`, and as the glb of its
   operands. *(Done for a monomorphic core at kind Ω; with hidden rows, principal not glb.)*
3. **Unrooted abstract types.** Hiding a type's name while keeping it abstract, with matching
   that stays sound and complete. *(Done at kind Ω; for Layer 2, complete given exact row
   witnesses, `Match2GenComplete.lean`. Unrooted rows excluded, C6.)*
4. **Row-polymorphic functors.** Row variables in functor domains, matching with a tail
   variable, lacks constraints, elaboration into plain Fω. *(Done: `Match2*`, `Coerce2*`, `Source2`, `ElabSound2`; D8 tested,
   not proved.)*
5. **Abstract rows** (`∃ρ`). The row counterpart of abstract types: a signature hides which
   components exist while the implementation still sees them. With `∀ρ`, Layer 2 has both
   quantifiers over rows, as F-ing has both over types. *(Done: row components, `where row`,
   sealing, generativity (C10), row sharing in the join, principal not glb, `Join2b*`.)*
6. **Representation invariant I1.** Coercive subtyping keeps a module's run-time fields exactly
   equal to its static ones. This is what makes rows sound next to width subtyping, unlike Typed
   Racket. *(Done for Layer 2, `Representation2.lean`; with target type safety, M1.1, for the
   values modules evaluate to, `eval_representation2`.)*
7. **Limits of the design** *(later, M3)*. How far it extends to a polymorphic core, higher kinds and
   applicative functors, and where principality or the glb property fail.

## Deliverables

* **D-Lean.** A Lean 4 formalization of Layers 1 and 2: executable operations, matcher and
  elaborator, with soundness theorems and no `sorry`. *(Done, with completeness on stated
  fragments.)*
* **D-Spec.** A precise specification: `layer1-spec.md` and `layer2-spec.md` (draft). *(Done.)*
* **D-Doc.** A self-contained account of the design: motivation (the Handle pattern), the
  semantics, worked examples (weather providers, `AddLogging`, `Cached`), the theorems with their
  Lean names, and comparison with prior art. *(Done 2026-12-18 as the site (user decision):
  since 2026-12-23: Front, Tour (its examples are checked by `ExamplesTests.lean`), Calculus,
  Results, Related; with `layer2.md`, `design.md`, `prior-art.md` as the long
  form.)*

## Milestones

**Core scope: M0–M2.** Layer 1, its formal gaps including conservativity over F-ing, and Layer 2
(`∀ρ`, then `∃ρ`), all for the fragment above. This is what the work stands on.
**Later: M3–M4.** Widening the fragment toward full F-ing, and the 1ML port. Worth doing, not
required for the core claims.

### M0. Layer 1 — done

W1–W3, O1, subtyping metatheory, J1–J3, N1, M1, C1, E1, I1. See `layer1-spec.md` §9.

### M1. Close the formal gaps *(core; done, with stated gaps; stated for Layer 2)*

Each is self-contained and can be done before or alongside M2.

**Closing the stated gaps** (user decision 2026-12-18: all four, in this order):
1. *J4 2b well-formedness conjunct.* **Done 2026-12-18** (`Join2bWFJ4.lean`,
   `joinResult_wfB`): below a sharing lower bound the join's `wfB` check always passes, so
   `joinFlex_J4_defined` is again "iff the shared components agree". About 1,000 lines.
2. *Fuel and termination.* The elaborator recurses on syntax; the checker runs on fuel.
   Recorded as open (user decision 2026-12-18) after a paper analysis, then explored
   (2026-12-19, `Archive/TermProbe.lean`): needed fuel is not bounded by any linear function of the
   depth (copy-swap families). **Resolved negatively 2026-12-19, for rows without levels** (`TermLoop.lean`,
   `loop_false`): a two-line loop, Rossberg's OCaml loop adapted to rows, on which the exact
   checker reaches the same problem again three fuel units deeper; `not_subXH`: the problem has
   no exact derivation, so the checker cannot refute a genuine non-subtyping. **Decided 2026-12-23: row kinds
   have levels** (`levels.md`, `Official.lean`, `layer2-spec.md` §9): `subtypeB` decides
   subtyping (sound for the transitive `Sub2`; complete for exact subtyping) and
   `elabModule` is a total, sound elaborator. Completeness (for exact subtyping) and conservativity
   (over the fragment of `FingRules.lean`) are proved for it (`elabModule_complete`,
   `elabModule_iff_fing`). Earlier variants are archived or at the tag `baseline-stratified`.
   Since the same day the checker also interpolates rows between their bounds (`Interp.lean`), which
   fixes the known misses.
   Open: a proof that this is complete for `Sub2` (step 2 of `levels.md`), and `Sub2`'s decidability.
3. *Unrooted completeness*. **Done 2026-12-19** (`checkerComplete`, `matchAppComplete`,
   `elab_complete`; `SubXHErase.lean`, `Match2GenExact.lean`, `SubXWKind.lean`,
   `Match2GenFctComplete.lean`, `CheckerExact.lean`). On the way: the generator's `[= Ξ]` case is
   mutual exact subtyping (no normal-form equations; `SubXH.sig` lost its unused nf condition),
   and `genSolver`'s guard kind-cleans proposed type witnesses. About 2,300 lines.
4. *D8's solver*. **Done 2026-12-19 on the first-order fragment** (user decisions: probe first,
   fix invariant components, binder bounds as a proviso, first-order fragment, semantic proviso).
   The probe (`D8ProbeTests.lean`) found the invariant-component gap (fixed: `collectS` walks
   row components and `[= Ξ]` both ways) and a counterexample to M4 as stated (⊓ of monomorphic
   functors is not greatest below polymorphic components; spec corrected). Proof: `M4Fo.lean`
   (`m4`), `M4Glb.lean` (`m4_greatest`). About 1,600 lines.

1. **Target type safety.** Small-step semantics for `Tm`, term substitution, progress and
   preservation. Removes the caveat on I1: values produced by evaluation have exactly their
   signature's fields. *(Done 2026-12-17: `TargetSafety.lean`, `Step.preserve`, `Tm.progress`,
   `type_safety`; `Representation2.lean`, `eval_representation2`, `elab_safe`. About 400 lines.)*
2. **Kinding in the target.** Check type-variable scoping in `Tm.infer`, and prove that the
   witnesses `matchG` returns are in scope (the matcher already checks this at run time).
   *(Done 2026-12-17, as a separate judgement (user decision): `TargetScope.lean` (`FTy.WS`,
   `Tm.WS`, `coe2_ws`), `UnifyFv.lean`, `OpsWK.lean`, `JoinWK.lean`, `JoinFlexWK.lean` (every
   operation and both joins keep signatures well-kinded), `ElabWK.lean` (`elab_ws`: a closed
   program's elaborated term has no free type variable). About 2,200 lines.)*
3. **Declarative module judgement and elaboration completeness.** If the declarative rules give
   `M : Ξ`, then `elabM` succeeds. `coe_complete` is the main ingredient. *(Done 2026-12-17 on
   the rooted fragment, `m1-declarative.md`: `Decl2.lean` (rules, determinacy),
   `Decl2Sound.lean` (elaborator ⇒ rules with `Sub2`), `ElabWF.lean` (WF preservation),
   `Decl2Complete.lean` + `CheckerRooted.lean` (`elab_complete_rooted'`: rooted rules ⇒ the
   elaborator returns the same Ξ). Unrooted parameters: done 2026-12-19 (`CheckerExact.lean`,
   `elab_complete`, no hypotheses). Bugs fixed on the way: shadowing kept the earlier value; unrooted binders
   left by shadowing; the reserved label `•`; solver problems mis-scoped. About 3,500 lines.)*
4. **Conservativity over F-ing.** On sources without row operations, Layer 1's rules are F-ing's
   rules, and elaboration gives F-ing's signatures and terms. This is what makes "an extension of
   F-ing" a result rather than a claim. On paper, it is a rule-by-rule check in the spec; in
   Lean, it needs F-ing's declarative rules for the fragment as a reference, shared with M1.3.
   *(Done 2026-12-18: `FingRules.lean` (F-ing's rules, row-free core, generative functors),
   `Fing.lean` (F-ing's subtyping = exact subtyping on row-free signatures), `FingChecker.lean`
   (row-free rules with polarity-aware rootedness, complete), `FingConserv.lean` /
   `FingConservM.lean` (`fingS_iff`, `fingM_iff`, `elab_of_fing`). User decisions: structures
   keep unused type binders and `where type` drops its binder without normalising, as F-ing does.
   `FingSound.lean`: `elab_iff_fing`, the elaborator accepts exactly F-ing's programs of the
   fragment, with F-ing's signatures.)*

### M2. Layer 2: row-polymorphic functors and abstract rows *(core; done)*

The decisions are grouped by kind in `layer2.md` §9. Only tier 1 narrows the calculus. The
approach is one concrete instance (simple rows), with its generalisation points stated.

1. **Tier 1, the calculus (decided):** D1 (exact remainder; **decided** 2026-12-11, Rose-style
   constrained row variables recorded as future work, M3.5), D3 (both row quantifiers: abstract rows `∃ρ`
   alongside `∀ρ`; **decided** 2026-12-11, `∃ρ` scheduled as step 10),
   D4 (one tail per record everywhere; **decided** 2026-12-11), D7 (abstract rows named by row
   components and found by lookup, anonymous once the component is removed and found by
   remainder; **decided** 2026-12-11, option (c)), D8 (row witnesses in functor subtyping: solved
   from their bounds, not fixed to the exact remainder; **decided** 2026-12-11 after the prototype
   showed the exact rule is not transitive; **extended** 2026-12-11 to (ex) and sealing). Each alternative is recorded as a point in the
   design space (`layer2.md` §9.1). With exact remainder, application is non-monotone when ρ occurs
   contravariantly in the result: a stated property.
2. **Tier 2, semantics and proof:** D6 (plain Fω with the product representation
   `{named} × α_ρ`, following F-ing; **decided** 2026-12-11: no extension of the calculus, no
   evidence; System F at kind Ω suffices, with instantiation generalised from core types to all
   types in Lean), and D6′ (**decided** 2026-12-11: lazy flattening, `layer2-spec.md` §6). This
   reuses `Target`,
   the coercions and the I1 machinery.
3. **Tier 3, surface language, is deferred:** D2 (`include`, `M with B`) and D5 (inferred lacks
   constraints). The kernel source carries lacks constraints explicitly.
4. **Semantic signatures with tails.** Syntax, substitution of rows, well-formedness with lacks
   constraints. *(Specified: `layer2-spec.md`, draft 2026-12-11; properties W4–K2 in its §8.
   First Lean task: generalise the target's instantiation to `FTy` (done). Lean syntax is
   `Sig2`/`Row2`/`ASig2`; **decided** 2026-12-11: Layer 1's Lean is *generalized* into it module by
   module, so there is one calculus and Layer 1's results become the row-free instances.
   Done: `Syntax2.lean`, `Subst2.lean`, `Translate2.lean`, `Wf2.lean`, with T1 and W4 proved.
   Normal form with rows: `NormalForm2*.lean`, proved equivalent to its input, well-formed,
   idempotent and canonical (N1 extended: equivalent signatures have equal normal forms).
   Join for stage 2a: J1–J3 proved (`Join2.lean`, `Join2Glb.lean`). Join with row sharing
   (stage 2b): J1 proved (`Join2b.lean`); sharing is exact (Rémy unification of the two views,
   2026-12-12), and principality among sharing lower bounds is proved (`Join2bFits.lean`, `joinFlex_J4_principal`: every sharing lower bound is below the join, built on the row solver's fuel is proved sufficient, `Join2bFuel.lean`; the solver succeeds on every sharing σ and its solution is most general up to flat-sorting, `Join2bRemy.lean`, `Join2bTypes.lean`, `Join2bGen.lean`; the meet and the type unification are defined below a sharing lower bound, `Join2bDefined.lean`; definedness below a sharing σ, in the weakened form decided 2026-12-16, `Join2bLacks.lean`, `joinFlex_defined_full`; the body below the join's body, `Join2bBody.lean`; the witnesses fit the result's kinds, `Join2bFits.lean`). Stated from subtyping derivations whose witnesses are well-kinded and well-formed (`Join2bBridge.lean`, `joinFlex_J4_of_sub`; decided 2026-12-16, since `ASub2`'s rules only ask witnesses to fit). Source-side abstract rows (`row r # L`, `row r = S`,
   `where row`) elaborate, with E2 extended; Example 6 runs as a test. Module operations
   collect hidden rows that no longer occur, keeping binder order, and coerce the term;
   a row left unrooted but still occurring is an error.)*
5. **Matching with a tail variable.** Deterministic and decidable; the exact remainder is
   sound (`layer2.md` §10, items 1–2).
6. **Subtyping with tails.** Reflexive and transitive; functor subtyping corresponds to lacks
   implication. *(S1 proved 2026-12-11, `Sub2.lean`: reflexive, transitive, stable under
   substitution, for the declarative relation with explicit witnesses.)*
7. **Elaboration.** Source syntax for row-polymorphic functors; E1 and I1 extended.
8. **Conservativity.** With no row variables, every rule coincides with Layer 1. Holds by
   construction: Layer 1 is generalized into Layer 2, so each Layer 1 theorem is the row-free
   instance of a general one (decided 2026-12-11). *(Layer 1's Lean retired 2026-12-17: its
   results all have Layer 2 counterparts; the row-free syntax, the target and the shared
   cores `Unify.lean` and `ElabCore.lean` remain.)*
9. **Examples.** `AddLogging`, `Cached` on the weather providers, as `#guard` tests. *(Started
   2026-12-11: `ProtoRowsTests.lean` checks Examples 1–5 on a named-variable prototype. Done
   2026-12-18 on the Lean elaborator: `ExamplesTests.lean` (Examples 1, 2, 3, 5, `AddLogging`);
   Example 6 in `Source2Tests.lean`.)*
10. **Abstract rows (`∃ρ`).** *(Prototyped and law-checked 2026-12-11, `ProtoRowsAbs.lean`.)* Row variables in the existential prefix with packed lacks
    constraints; row components and `where row` (D7); sealing; row sharing in the join;
    generative abstract rows from functors (in Lean: tested, 2026-12-17); I1 with opaque tails; `nf`/N1 extended (`layer2.md`
    §11). A conservative extension of steps 4–9. Example: the
    `SERVER` library (`layer2.md` §7, Example 6).

### M3. Widening the fragment *(later)*

Outside the core scope. Each item: decide, then specify; formalize where it is cheap enough.

1. **Polymorphic core.** What becomes of J2 and of witness uniqueness. Expected: join is
   principal among sharing joins, but not the glb.
2. **Higher kinds.** Rooted-only for unrooted variables (L1, decided); row matching and join
   with κ ≠ Ω (open).
3. **First-class packages** in the source language, using `nf`.
4. **Applicative functors.** How row variables interact with purity and applicativity.
5. **Rose-style constrained row variables** (the alternative to D1). The passed-through row is
   a constrained variable chosen at the use site, with qualified types on module types. Strictly
   more general than exact remainder, at the price of constraint inference at module level.
6. **Full source language.** Non-kernel syntax (application and sealing of arbitrary modules),
   `let`, signature bindings and `include` (of closed signatures; D2), as in F-ing; with it, the
   deferred surface decisions D2 and D5.

### M4. Beyond F-ing *(design started)*

Design note: [`1ml.md`](1ml.md). Kernel in Lean: `OneML/`; elaborated programs are proved well-typed, the checker is proved to stop, to follow the rules and to be complete for exact rests, filling in types, constructors or rests keeps subtyping, and without rests it is 1ML, pure functions included (constructors take types only). Experiment: `1ml/rows/NOTES.md`, a modified copy of the 1ML prototype.

Type inference: [`inference.md`](inference.md), paper draft [`inference-paper.md`](inference-paper.md). Rests alone do not give 1ML principal types; with five rules they do, proved in Lean (`OneML/FunctorsProof.lean`), and an algorithm computes them and always stops (`OneML/InferStops.lean`). Functors have signatures without definitions, also if they return functors (`OneML/FunctorsFree.lean`), and a signature found once, at the definition, stays right (`OneML/FunctorsOnce.lean`). The language has references, and typable programs do not go wrong (`OneML/References.lean`). A second algorithm types the body of a functor once (`OneML/InferFast.lean`). Open: a type system with signatures only, signatures with functor fields.

The 1ML port (`design.md` §9): rows for inference, `include` with open rows, small vs. large
row variables, purity, and the Handle pattern with modules as values.

## Order

Core first. M1.1 and M1.2 are short and independent. M2 is the main line: steps 1–2 (decisions,
done) come first, then 4–9, then 10. M1.3 and M1.4 share F-ing's declarative rules and go
together. Later: M3 (including the surface language, M3.6), then M4.
