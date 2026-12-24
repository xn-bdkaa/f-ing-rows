# Paper outline

Draft of 2026-12-23, for discussion. Names in `code` are Lean
theorems. Lengths are rough guides.

## The one-sentence version

ML signatures can have row variables, universally in functors and existentially in abstract signatures,
next to abstract types. Unrestricted, subtyping is then undecidable; giving rows levels makes checking
terminate.

**Working titles**
1. *F-ing Rows: Row Polymorphism for ML Signatures*
2. *Levelled Rows for ML Modules*
3. *Rows for Modules, and Why They Need Levels*

## Draft abstract

> A functor that adds one component to its argument loses all the components its parameter does not name.
> Row polymorphism solves this for records, but ML signatures also have abstract types, and subtyping of
> signatures instantiates quantifiers. We extend F-ing modules with rows over signature components:
> functors pass through what they do not name, and signatures can hide which components exist. Everything
> elaborates into System Fω. We show that without a further restriction subtyping is undecidable, by an
> encoding of Pierce's rowing machines, and that a stratification of rows into levels gives a checker and an elaborator that
> always terminate. The elaborator is sound, is complete for subtyping with exact row witnesses, and
> coincides with a fragment of F-ing on programs without rows. For the specification's full subtyping we
> prove completeness and coherence on a first-order fragment. The metatheory is mechanized in Lean 4.

## Contributions, and what backs them

| # | Claim | Theorem | Limits to state next to it |
|---|---|---|---|
| C1 | Row-polymorphic functors and abstract rows for ML signatures with abstract types, elaborated into Fω (System F at kind Ω) | `elabModule_typed`, `elab_representation2` | generative functors, kind Ω, monomorphic core |
| C2 | Subtyping without levels is undecidable | `RowMachine.halts_iff_spec` | expected, after Lillibridge; undecidability of rowing machines is cited |
| C3 | With levels, subtyping and elaboration are total functions | `subtypeB`, `elabModule` (Lean functions) | what is decided lies between exact subtyping and the specification |
| C4 | Soundness; completeness for exact subtyping | `subtypeB_soundW`, `subtypeB_complete`, `elabModule_declW`, `elabModule_complete` | two different relations; say so in the abstract |
| C5 | Completeness for the specification's subtyping, on a fragment | `leT_fct_complete`, `leAT_ex_complete`, `leT_trans_fct` | no binders inside the bodies, but any library of such functors (`leT_lib_complete`); types rooted |
| C6 | Conservative over F-ing | `elabModule_iff_fing` | the fragment of `FingRules.lean` only |
| C7 | Closed modules normalise; hidden types and rows cannot be observed | `elabModule_normalises`, `module_abstraction` | clients with integer results |
| C8 | The choice of rows cannot be observed | `coeT_coherent`, `coeAT_coherent` | bodies without binders and without signature or row components, types named, rows anywhere (tails only in a result that hides something); compared with any choice of rows without binders. With row components, for sealing with the exact remainder (`coeAT_coherent_exact`; covers `SERVER`) |

C1 is the centre: the language, with examples from real libraries. C2 and C3 answer the question any reader
of it will ask, whether checking is decidable. C4 to C6 make it credible, C7 and C8 say what programmers get.

**What the novelty check of 2026-12-24 changes** (`prior-art.md`, §0).
* Cite Blaudeau's thesis first. It states our problem and formalizes the nearest feature, abstract signatures.
* Say what we lack against it: one row cannot stand for modules with different abstract types.
* Answer `include functor` in the introduction. It adds *and replaces* components at the call site (tested,
  `usefulness.md`), so `Cached` alone does not convince. Lead with what it cannot do: a functor whose own result is the
  whole module, so that functors can be built on it (`Twice`), and hiding components beside named ones (`SERVER`).
* C2 and level 0 are supporting results. Lillibridge's conditions and System F<:^R (APLAS 2020) are too close for more.
* C7: only the rows are new, after Crary 2017.

**How to present levels.** As a restriction with a default nobody has to write: a row cannot contain
row-polymorphic functors when signatures are compared. That is level 0, and close to Blaudeau's "simple"
abstract signatures. Higher levels are a remark: the proofs cover them, no known program needs them.

## Sections

**1. Introduction (2.5 pp).** *Drafted 2026-12-24 in `paper-intro.md`, around middleware instead of `Cached`.* The `Cached` functor: it adds `flush` and loses `wind` and `temp` in SML and
OCaml. Including the argument again at the call site, and where that stops working: `Twice`, `SERVER`. The same with `..ρ`. The surprise: two lines of signatures on which a checker loops.
Contributions.

**2. Rows by example (3 pp).** *Drafted 2026-12-24 in `paper-examples.md`.* Functors from Core, cohttp and Base (`RealExamplesTests.lean`), `Cached`, `AddLogging`, and a server library that hides components
(`ExamplesTests.lean`). Exact remainder at application; lacks constraints; abstract rows and
`where row`; the algebra `+ − // \/` in one paragraph. When a level annotation is needed.

**3. The system (4 pp).** *Drafted 2026-12-24 in `paper-system.md`.* Semantic signatures with tails (one figure). Subtyping (one figure): the rules
for records, `⟨r⟩`, functors, `∃`. Declarative elaboration rules for application and sealing. Translation
of tails into Fω. Why coercions rebuild records, unlike Typed Racket's classes.

**4. Undecidability (4 pp).** *Drafted 2026-12-24 in `paper-undecidability.md`.* Rowing machines in half a page. The encoding: `¬A` as `A → {}`, `⟨..ρ⟩` for
opaque, `⟨x : A⟩` for transparent types; after Lillibridge. What is different here: `⟨r⟩` is compared by
subtyping both ways, so witnesses are fixed only up to equivalence. The *cost* of a derivation; costs under
substitution and transitivity; equivalence with the encoding is free (`free_equiv`). Theorem C2.

**5. Plain rows (3 pp).** *Drafted 2026-12-24 in `paper-levels.md`: one rule here, levels in Appendix A (user's decision).* Kinds of rows; the level of a signature; the two rules that check it. The
termination measure: row binders per level from the top, then binders, then size. Application does not
check levels, so `Id` applies to a module containing `Id`. What levels reject: the loop, and also harmless
programs (`encM stops`). Transitivity of the specification (`Sub2.trans`).

**6. Checking (3.5 pp).** *Drafted 2026-12-24 in `paper-checking.md`.* Exact remainder, then the largest row, then interpolation. Why neither end of the
interval is enough (`MidTest`, `LevelLimit`). The canonical interpolant without binders
(`midL_complete`). Theorem C5. An honest paragraph on polymorphic bounds: a list of cases found by
testing, 0 misses in 159,180 problems, no proof.

**7. What programs can rely on (2.5 pp).** *Drafted 2026-12-24 in `paper-guarantees.md`.* The logical relation. Normalisation and abstraction, with the
hidden field `b` that no client sees (`ReprRow.same`). Coherence.

**8. Mechanization (1 p).** Size, what is executable, what is cited rather than proved, tests as evidence.

**9. Related work (2 pp).** OCaml's abstract module types and Blaudeau's predicative restriction (closest on
levels); Hu and Lhoták on D<: (closest in method: undecidability, then decidable fragments, mechanized); F-ing and 1ML (rows named as future work); Lillibridge, Harper–Lillibridge
and Pierce; Rose and Rω; Martini; Typed Racket mixins; Ur; Tang et al. on subtyping and row
polymorphism. From `prior-art.md`.

**10. Limits and future work (1 p).** The list below.

*Figures:* semantic signatures; subtyping; a machine step as two uses of the functor rule; the interval
`A ≤ W ≤ U`; a table of what is proved where.

## What not to claim

* "Complete" without saying for which relation; "F-ing" without "a fragment of".
* That levels are *the* necessary restriction. C2 shows that some restriction is needed.
* That subtyping **with** levels is decidable: only that our checker terminates.
* That the interpolation cases are exhaustive for polymorphic signatures.
* "First" without "to our knowledge". The searches in `prior-art.md` found no ML-style signatures with
  abstract types and rows; the argument by cost should be checked against work on F<: and on
  subtyping with invariant components before it is called new.
* That levels are a new idea, or that programmers asked for them. 1ML has two, and Blaudeau suggests more.
* That the loop is new: it is known for OCaml's abstract module types.
* That this is 1ML with rows. There are no first-class modules, applicative functors or inference.

## Before writing

**One relation: done (2026-12-23).** The specification's subtyping is `SubW`: witnesses are well-kinded,
well-formed, and fit lacks constraints and levels. The checker and the elaborator are sound for it
(`subtypeB_soundW`, `elabModule_declW`), it is transitive (`SubW.trans`), and without the level check it is
the relation proved undecidable. `Sub2`, which asks less, is a proof tool.

**Usefulness: first evidence (`usefulness.md`).** Rows: real cases in Core, Base and cohttp. Levels above 0: none
in 27 projects.

**Should**
0. Decide about different abstract types under one row (`row-parameters.md`). *Decided: state the limit.*
1. *(Done 2026-12-23: `fct_coherent_ex`.)* Coherence for functors with a row parameter and an abstract result.
2. *(Done 2026-12-24: `coeT_coherent`, `coeAT_coherent`.)* That the checker's rows have no binders inside on the fragment, so that C8 is
   about `subtypeB`'s own coercions without a side condition.
3. *(Partly done 2026-12-24.)* Read in full the papers that `prior-art.md` marks *(abstract)* or *(not read)* and that §9 cites, first of
   all Tang et al., Gaster–Jones, and Pierce's paper for the exact statement we cite.

**Could**
4. A larger example, such as an OCaml or SML library rewritten with rows, to answer "is this useful?".
5. Decidability with levels. A result either way would strengthen C3; not needed for the paper.
6. Formalize Pierce's reduction from two-counter machines. A Coq development exists for F<:.

## Questions to settle

1. Length.
2. Lead with the language (title 1)? Recommended after the literature check of 2026-12-23.
3. How much of the signature algebra (join as sharing, override) belongs here? The outline gives it a
   paragraph; it could be a second paper.
4. *(Settled.)* Pierce's name is "rowing machines"; §4 calls their rows "instructions".
