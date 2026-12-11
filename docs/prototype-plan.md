# Prototype plan: an executable check of `layer2-spec.md`

Written 2026-12-11.

## Purpose

`ProtoRows.lean` is a named-variable prototype of Layer 2, independent of the de Bruijn
development. It has three jobs:

1. find spec bugs cheaply, before any proof;
2. act as a test oracle for the de Bruijn formalization later, as `Proto` did for Layer 1;
3. run every worked example of `layer2.md`.

"Solid" means three things here:
* every execution branch of the prototype is exercised by a unit test (**coverage**);
* every rule of the spec has a test that would fail if the rule were dropped or inverted
  (**rule coverage**);
* the algebraic laws of `layer2-spec.md` §8 hold on all small inputs (**exhaustive small-scope
  testing**).

Tests are `#guard`s, so `lake build` runs them. A failing test is a build error.

## Test layers

* **Examples** (`ProtoRowsTests.lean`, done). These are `layer2.md` §7 as written.
* **Branch coverage** (`ProtoRowsCoverage.lean`).
  * Each function of the prototype has a branch inventory: every pattern-match arm, every
    `if`/`unless`, and every `throw`.
  * Each branch gets a test tagged with its ID, e.g. `-- [match.rows.missing]`, asserting the
    exact result or error message.
  * The inventory is in the test file's header, so a missing tag is visible in review.
  * New code adds its branches to the inventory in the same commit.
* **Rule coverage.** Each rule of the spec, §2–§5, has a positive test and a negative test for
  each premise. The negative test drops exactly that premise. This is mostly implied by branch
  coverage, but it is checked against the spec text, not against the code, so it catches rules the
  code forgot.
* **Laws** (`ProtoRowsLaws.lean`). An enumerator generates all well-formed signatures up to a
  size bound over a small vocabulary, for example:
  * labels `a, b`;
  * base types `int, bool`;
  * one rigid type variable and one rigid row variable, with lacks sets ⊆ `{a, b}`;
  * depth ≤ 2.

  Over these, `#guard` checks the following laws, with the spec name in brackets:
  * reflexivity and transitivity of `sub` [S1];
  * flattening equivalence [S1];
  * substitution stability [S1, W4];
  * soundness of matching: if `matchSig` succeeds, then `sub src (tgt[θ, φ])` [M2];
  * exactness of the remainder [M2];
  * the matcher is a function: running it twice gives the same result [M2];
  * the operations are lower bounds: `remove`, `ext`, `diff`, `override` and `with` [W5];
  * J1 and J2-in-2a [J4];
  * `nf` is equivalent to its input and idempotent [N2];
  * N1 on all equivalent pairs [N2];
  * conservativity: on row-free inputs, results agree with Layer 1's `Proto` [K1].

  The bound is chosen so the suite runs in seconds. This is the small-scope hypothesis: most
  spec bugs show up on small counterexamples.

## Phases

### P0. Stage 2a core — done

`ProtoRows.lean` covers:
* the flat view, substitution with nesting, and lacks entailment;
* roots, well-formedness, subtyping, and matching with the exact remainder;
* application, `remove` and `ext`.

Examples 1, 2, 4 and 5 are tests.

### P1. Branch coverage of P0 — done 2026-12-11

132 branches, 134 `#guard`s in `ProtoRowsCoverage.lean`. `scripts/check-coverage.py` checks that the
inventory and the tags agree. Four findings, all fixed or recorded in the file's header.

* A branch inventory of `ProtoRows.lean` and one test per branch.
* Fix what the inventory shows to be wrong or silently lax (see the coverage file's header).

### P2. Complete stage 2a

1. **Hygiene.** *Done 2026-12-11. It found two soundness bugs in the prototype's functor
   subtyping: binders were confused with outer variables of the same name. Both are fixed and
   tested; 167 branches are now covered.*
   * Capture-avoiding substitution: rename bound type and row variables apart with a fresh-name
     supply.
   * Scope checking in `wf`: free type and row variables must be in Γ.
   * Tests for each.
2. **Generative codomains.** *Done (`applyEx`; result binders renamed apart from Γ).*
   * `apply` returns `∃β̄. Σ`.
   * Functor subtyping already handles `∃` on both sides; add tests where it matters.
3. **Unrooted types.** Layer 1's unification on value types (`layer1-spec.md` §7.3), or a stated
   decision to leave it to the de Bruijn matcher. Recommended: port the first-order unifier from
   `Proto`, since K1 needs it.
4. **`[= Ξ]` components.** Equivalence subtyping. Their paths are not roots.
5. **The rest of §5.1.** *Done, as specified. Two spec questions are recorded below.* `diff` (including the same-tail case), `override` (including the
   `t₂ # dom F₁` side condition) and `with`.
6. **Normal form (§5.3).** *Done for stage 2a. Collapsing inert rows is confirmed on the
   samples: `nf` is equivalent to its input and idempotent, and N1 holds for the
   collapse cases. A row under a functor in the domain is correctly not collapsed
   (`[n1.domneg]`).* Flatten, collapse inert rows, collect, sort, order prefixes, merge
   constraints. The polarity function is tested separately.
7. **Join in stage 2a.** *Done: Layer 1's meet and unification, plus the four 2a tail cases;
   functor components are checked, not unified (Layer 1's counterexample reproduced); J1 on the samples.* Closed records and the same rigid tail, with the lacks checks of the
   table's first four rows.
8. **Laws, stage 2a** (`ProtoRowsLaws.lean`). *Done 2026-12-11. The universe has 103
   signatures and 87 functors, and the suite runs in seconds. It found **D8**: functor
   subtyping with the exact remainder is not transitive (`layer2-spec.md` §3). With the candidate
   fix, all laws pass. Not yet checked: K1 against `Proto`; the unification and `[= Ξ]` items
   (P2.3, P2.4) are still open.* The enumerator, plus the 2a laws above.

### P3. Stage 2b: abstract rows — done 2026-12-11

`ProtoRowsAbs.lean` and `ProtoRowsAbsTests.lean`: 85 branches, Example 6, the C8 joins, K2 and
the laws on 51 abstract signatures. Not covered: functors whose results create fresh abstract
rows (C10).

Findings, written back to `layer2-spec.md` §4 and §5.2:
* D8's rule extends to (ex) and sealing. With the exact remainder, transitivity failed on 100
  triples.
* The join absorbs only the labels a row may contain, and it solves exact equations first.
  Before this, J3 failed on 528 pairs not involving functors.

The plan for P3, as written before the work:

1. **Syntax.** `∃ᾱ ρ̄. P. Σ` with packed constraints, and row components `[= r]`.
2. **Matching.**
   * Component roots before tail roots.
   * Lookup at an abstract row component, and the remainder at a partially manifest component.
   * Sealing.
3. **Subtyping.** Rule (row-comp) as equivalence; rule (ex) with row prefixes.
4. **Operations.**
   * `S − r`: the row becomes anonymous, or is collected, or is an error when it would be left
     unrooted.
   * `where row`.
   * Disconnection warnings for row components.
5. **Join with row sharing.** Every row of the §5.2 table, plus Rémy unification for row
   equations, the occurs check and the lacks checks.
6. **`nf` for `∃ρ`.** Collapse of positive-only abstract rows, and constraint merging.
7. **Examples.** `layer2.md` Example 6 (`SERVER`, `Timed`), plus the C8 examples of §11.
8. **Laws, stage 2b.**
   * Equivalence: `∃ρ.{a, ..ρ} ≡ {a}`.
   * Sealing soundness.
   * J1 with sharing, and the restricted J2 of J4.
   * N1 with abstract rows.
   * K2: on inputs without `∃ρ`, results agree with stage 2a.

### P4. Source level (optional)

A small elaborator from kernel syntax (`layer2-spec.md` §7.1) to semantic signatures, so that
examples can be written as source rather than as semantic objects. It is worth it only if the
P3 examples become hard to read.

### P5. Oracle for the formalization

When the de Bruijn `Sig` gains rows, add a converter from prototype signatures to the de Bruijn
syntax. Then run every prototype test against the formal functions and compare results, as
`ProtoTests` does for Layer 1.

## Spec questions raised by the prototype

* **`diff` with a closed left operand and an open right one.** `{a, b} \\ {b, ..σ}` with
  `σ # {a}` could soundly give `{a}`, since nothing left can be in σ. §5.1 rejects it, because
  it requires `t₂ = ∅` or `t₂ = t₁`. This is sound either way; it matters only if a real example
  needs it (`[diff.left.closed]`).
* **`override` with the same tail on both sides.** `{a, ..ρ} // {b, ..ρ}` is meaningful: both
  sides hold the same row, so the result is `{a, b, ..ρ}`. §5.1 rejects it under D4 (`[ov.two]`
  covers only different tails so far). Possibly worth allowing, as for `\/` and `\\`.

* **D8: rule (fct) is not transitive with the exact remainder.** See `layer2-spec.md` §3.
  This is the first finding that changed a calculus rule. **Decided 2026-12-11: option 1″.** The
  decision record is in `layer2.md` §9.1. Option 1 (search) and its refinement 1′ were each
  beaten by a constructed counterexample. Option 1″, which computes the witness from its bounds
  with a real glb/lub, is clean on all three functor families (`fctSearch := 3`; the laws use
  it). Its residual gap, polymorphic functor components, is a test.

## Order and exit criteria

P1 → P2.1–P2.7 → P2.8 → P3 → P5. P4 only if needed.

* **Stage 2a is solid** when:
  * every branch is tagged and tested;
  * every §2–§5 rule of stage 2a has its positive and negative tests;
  * the 2a laws pass at the chosen bound;
  * every spec change made along the way is written back to `layer2-spec.md`.
* **Stage 2b is solid** under the same criteria.

**Findings so far:**
* P0: `Cached` does not compose with itself directly (`layer2.md` Example 1, corrected).
* P1: `wf` accepted bare rows as signatures, and error messages were unclear for sort mismatches
  and non-record roots (all fixed). The lacks check is reported before the subtyping check, by
  design. Details are in the header of `ProtoRowsCoverage.lean`.
