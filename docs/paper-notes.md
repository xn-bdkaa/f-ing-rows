# Notes for the paper draft

For [`paper.md`](paper.md), by section: where the claims are in the Lean development, what the text simplifies, and what is not checked. The plan and the table of claims are in
[`paper-outline.md`](paper-outline.md).

## §1 Introduction

* **Checked by running:** every claim about OCaml in this text, and `Compose`, `Register` and both rejections in Lean.
  `include functor` itself was not run; we ran `include X  include F (X)`, which its RFC gives as its meaning.
* **Order of the argument.** The idiom comes first and is praised, because the reader knows it. `Cached` moves to §2.
* **§2 must repeat** that `Compose` in our calculus names its intermediate results, since functors are applied to named
  modules. The one-line version is for the reader.
* **To verify:** Wand and Rémy for rows; "neither the largest nor the smallest" against
  `MidTest` and `LevelLimit` in `D8ProbeTests.lean`; the wording "in F-ing, matching never instantiates a variable with a
  signature" against JFP 2014, §5 (Cor. 5.8, 5.9).
* **Length:** about 1,100 words with code, near the 2.5 pages planned.

## §2 Rows by example

**Where the examples are tested**

| Example | Test |
|---|---|
| `Timed`, `Compose`, `Counted`, `CARRY` | `RealExamplesTests.lean`, "The paper's running example" and below |
| `Cached` | `ExamplesTests.lean`, Example 1 |
| `SERVER`, `where row`, generativity | `Source2Tests.lean`, stage 2b |
| Library functors | `RealExamplesTests.lean` |

**Notation.** `time`, `memoise` and `count`'s body stand for effects that the core language lacks; the tests use pure stand-ins.
`Compose Timed Logged S.H` is three applications to named modules in the tests, and the result is a component.

**Open**
* `Counted` weakens the story of `Compose`. It is said here, and in one sentence at the end of §1. A row *function* (`ρ ↦ ρ + count`) would be
  needed to type it; that is not planned.
* The signature algebra (`+`, `−`, `//`) appears as it is used. `where type`, `with` and `\/` are left out.
* About 1,200 words with code; three pages were planned.

## §3 The system

**Figures and definitions**

| Here | Lean |
|---|---|
| Fig. 1, flat view, well-formedness | `Syntax2.lean`: `Sig2`, `Row2.fields`, `Row2.tailVar`, `Sig2.WF`, `Sig2.RootsAll` |
| `δ : κ̄` | `Subst2.WitSpec` (`SubW.lean`), `Tail2.FitsK` (`Wf2.lean`) |
| Fig. 2 | `SubWH`, `ASubWH`; Theorem 3.1: `SubW.trans`, `SubW.subst` |
| Fig. 3 | `DeclM`, `DeclB` with `wfRel` (`Decl2.lean`, `SubWSound.lean`); remainder: `rowWit`, `Row2.rem`; "determines": `Sig2.detVars` |
| Theorems 3.2, 3.3 | `DeclM.unique` (`Unique.lean`; before, only for exact subtyping: `DeclM.det`), `DeclM.ok` |
| The place of the remainder | `Sig2.rowRoot`, `pathMin` (`Match2.lean`) |
| Operations | `ASig2.ext`, `ASig2.override`, `ASig2.close` |
| Fig. 4 | `Sig2.tr` (`Translate2.lean`); substitution: `Sig2.tr_subst` |
| Theorem 3.4 | `elabModule_typed`, `elabModule_declW` |
| Theorem 3.5 | `representation2`; for elaborated modules `elab_representation2` |

**Simplified in the text**
* Lean has levels: kinds `row_i L`, and "level at most `i`" for "plain". The text is the case where every level is 0 (Appendix A).
* Lean uses de Bruijn indices, and one list for the variables of a binder. In (M-Fct) the order is `κ̄, ρ̄`.
* In Lean, (M-App) also asks that the signatures involved are well-kinded, which holds whenever the context is.
* Signatures of modules are abstract; a module without abstract types has `∃. Σ`, printed here as `Σ`. The elaborator's terms have the
  corresponding empty packages, left out in §3.5.
* `with`, `−`, `\\`, `where`, `\/` and the elaboration `S ⇝ Ξ` are in Appendix B.

**To decide**
* The paper says System F. F-ing and our title-page sentence say Fω. F suffices because all variables have the base kind; type
  components with parameters would need Fω.
* Length: about 1,500 words and four figures, for four planned pages.

## §4 Undecidability

Machine definitions checked against Pierce (POPL 1992), Definitions 7.1–7.5.

| Here | Lean |
|---|---|
| The loop | `TermLoop.lean` (`N`, `K`, `M`); with levels it has no exact derivation: `not_subXH` |
| Machines, one step, halting | `RRow`, `Machine`, `Halts`, `Closed` (`Undecidable.lean`) |
| Fig. 5 | `enc`, `encM`, `state`, `Lbody`, `Lrow` |
| Version with equality in (Row) | `halts_iff` |
| Cost | `CH`, `Free`, `Thin` (`UndecidableU.lean`) |
| Lemma 4.2 | `CH.subst`, `CH.trans` |
| Lemma 4.3 | `free_equiv`, with `Good` (`UndecidableEq.lean`); `good_encM`, `good_Lrow` |
| Theorem 4.4, Corollary 4.5 | `halts_iff_spec`, `decideHaltsSpec`, `encoding_wf` (`UndecidableSpec.lean`) |

* **What "undecidable" means in Lean:** `decideHaltsSpec` turns a decision procedure for subtyping into one for halting. That there is none for
  halting is Theorem 4.1, cited.
* **Run:** the loop in OCaml 5.5.2, on the version in Blaudeau's thesis (p. 45): no answer after 20 seconds.
* **The cost** in Lean is a bound on nesting, and the choice at (Abs) is not counted.
* **Checked against the source:** Pierce's Definitions 7.1–7.5, Fact 9.4 and Corollary 10.6, and his remark on universes (§12), in the
  POPL 1992 text. His proof goes through a deterministic variant of F<: with a flattened form; ours does not need one.
* **Not checked:** whether an argument by cost has been used before in this setting.
* The widths in Lean start at 1.

## §5 Plain rows, and Appendix A

| Here | Lean |
|---|---|
| Level of a signature; plain is level 0 | `Sig2.LvLe`, `KindsLt` (`Wf2.lean`) |
| The table, and annotations at callers | `RealExamplesTests.lean`, "What a row of level 0 may contain" |
| No loop | `TermLoop.piece_level`, `TermLoop.not_subXH` |
| The measure | `mvec`, `muS`, `Sig2.cn`, `Sig2.bn`, `Sig2.ssz`; the steps: `mvec_level`, `mvec_bn`, `mvec_size` |
| Theorem 5.1 | `subtypeB` is a definition; `subtypeB_complete`, `subtypeB_soundW`; the guard is in `Interp.fns` |
| Theorem 5.2 | `elabModule`, `elabModule_complete` |
| Eta-expansion for functor arguments; `W` | `RealExamplesTests.lean`, "What the comparisons of functors do, and do not" |
| The checker with exact rows only | `subTW`, `subTD` (`StratRowsW.lean`, `StratRowsWEq.lean`) |
| A halting machine is rejected | `stops_accepted` and the `#guard` after it (`Undecidable.lean`) |

* **Theorem 5.1** is for well-formed signatures.
* **Not claimed:** that exact subtyping is decidable. We have not proved that the checker with exact rows accepts *only* exact
  derivations; it is sound for Figure 2.
* **§A.3:** the first design broke 1,665 of 32,562 tested chains (`levels.md`).
* **Decided (user, 2026-12-24):** one rule in the main text, levels in the appendix.

## §6 Finding rows

| Here | Lean |
|---|---|
| The four comparisons | `RealExamplesTests.lean`, "How rows are found" |
| The three candidates, in order | `Interp.firstOk`; `wits` (exact), `complSolver` (largest), `solveF`, `solveI` (between) |
| Interpolation | `interpS`, `interpAS` (`Interp.lean`) |
| Least solution, Lemma 6.1 | `solveLeast` (`Least.lean`); `rowStep_ok`, `Stepped.thin`, `Stepped.solves`, `solveLeast_ok` (`LeastSound.lean`) |
| The size limit | `rowCap`: 1000 + 20 · size |
| "Binds nothing inside"; "named"; "only as tails" | `Sig2.Mono`; `TyRooted`; `Sig2.RowFO` |
| Theorem 6.2 | `leAT_ex_complete`, `leAT_soundW` |
| Theorem 6.3 | `leT_fct_complete`; `leT_fct_least` |
| Theorem 6.4 | `leT_iff_lib`; for sealing `leAT_iff_lib` |
| Corollary 6.5 | `leT_trans_fct`, `leAT_trans_ex`, `leT_trans_lib` |
| The canonical type | `midL`, `midL_complete` (`InterpMono.lean`) |
| Tests | `Archive/InterpBrute.lean`, `Archive/InterpChecker.lean`, `Archive/HiddenBrute.lean` |

* **"Largest promises least":** the order is subtyping of the rows as structures. A sentence with an example may be needed.
* **Levels.** In the general system there is a second reason for a row in between, already without binders: a free row variable has a level
  (`MidTest`). With plain rows it does not arise.
* On the fragment the rows that the checker finds bind nothing inside: `ex_pick`, `fct_pick` (proved 2026-12-24, used in §7).
* The tests include signatures with levels up to 2, so they cover the system of Appendix A.
* **To check:** whether interpolation between signatures is studied elsewhere under another name.

## §7 What programs can rely on

| Here | Lean |
|---|---|
| The relation; Theorem 7.1 | `FTy.V`, `FTy.E` (`LogRel.lean`), `fundamental` |
| Corollary 7.2 | `elabModule_normalises` |
| Theorem 7.3; the example | `module_abstraction`; `ReprRow.same` (`Abstraction.lean`) |
| Conversions; the relation for a row | `Conv`, `cfns_conv` (`CoherenceMono.lean`); `RowR`, `rel_both` (`CoherenceRow.lean`) |
| A choice | `Choice`, `RowsOk` |
| Theorem 7.4 | `coeAT_coherent` |
| Theorem 7.5 | `coeT_coherent`; between any two choices `choice_coherent` |
| The checker's rows bind nothing | `RowsMono.lean`; `ex_pick`, `fct_pick` (`InterpFct.lean`), `coeT_rowsOk` |
| The types of all choices are the same | `choice_types` |
| Theorem 7.6; that `SERVER` satisfies it | `coeAT_coherent_exact`; between any two choices `hides_coherent`; `ServerCoherent.lean` |
| Theorem 7.7 | `elabModule_iff_fing` (`FingOfficial.lean`), rules in `FingRules.lean` |
| Test | `Archive/Coherence.lean` |

* **Row components** (`MonoR.lean`): `rel_both` and `fct_coherent_ex` allow them for functors too, between two choices with the same types. That the
  checker's own rows qualify is proved for sealing with the exact remainder only.
* **Not covered:** *choices* whose rows bind something inside, where the signatures do not. They are possible (`{} → {}` is below a polymorphic
  functor), and the checker never makes one.
* If both signatures of a comparison are equal, the checker returns the identity. The theorems include this case.
* The example with `Timed` in §7.3 satisfies the conditions, since its bodies bind nothing. It is not a separate test.

## §8 to §10

* **Counts** (2026-12-24): 64,682 lines without the archive, of which about 2,600 are test files; 3,102 theorems; 1,003 checks (`#guard`). The parts:
  subtyping and its checker with interpolation 7,100; the join 11,400; normal forms 5,000; abstraction and coherence 4,600; F-ing 2,500; undecidability 2,200.
* **Read in full or in the relevant parts:** see `prior-art.md`. **Not read:** Shao 1999 (cited through Blaudeau), Harper and Pierce 1991 (abstract), Rossberg and
  Dreyer 2013 beyond the ICFP version, and Bi et al. 2018 (abstract and introduction).
* **"A routine extension"** for F-ing: they do it. That it is routine here is an expectation, and the text says so.

## Appendix B

| Here | Lean |
|---|---|
| Fig. 6 | `SigE2`, `DeclE2`, `ModE2`, `BindE2` (`Source2.lean`) |
| Fig. 7, sequences, tails, `where` | `elabD2`, `elabDs2`, `seqRow`, `Cx.tailIdx`, `elabS2` |
| Operations | `ASig2.ext`, `ASig2.override`, `ASig2.remove`, `ASig2.diff` (`Ops2.lean`) |
| Clean-up | `ASig2.close`; the example: `Source2Tests.lean`, "removing components" |
| Theorem B.1 | `ASig2.ext_sub`, `ASig2.override_sub`, `ASig2.remove_sub`, `ASig2.diff_sub` |
| Join | `ASig2.joinB`, `ASig2.join_glb` |
| Modules | `DeclM`, `DeclB`, `DeclBs` (`Decl2.lean`); `Sig2.atomic` |

* The concrete syntax is for the paper. Lean has abstract syntax only.
* Results of `with` and `where row` on signatures are put into normal form in Lean. No rule depends on it.

## References and the review of 2026-12-27

The paper was reviewed against the Lean files by a reader who did not know the history. Five statements were false and are corrected; no proof was wrong.

* *Stability under substitution* (3.1) and "free row variables stand for plain rows" (§5.1): only for plain rows. Applications put other rows there. The consequence, that typing is not stable under inlining, is now in §5.3, with a test.
* *"Application is not restricted and needs no search"*: true for the rows of the applied functor, not for functors inside the argument.
* *`Counted` is not a `MIDDLEWARE` "because it returns more"*: that is no reason; only the lacks constraint is.
* *The test of §6.4* was described as more than it is: two shapes, hand-written lists, and the checker itself as the judge of what is solvable. Cases where a bound itself works are sampled, 1 in 40 and 1 in 30 (`Archive/InterpBrute.lean`).
* *The exact remainder* with several roots: the place is fixed by `Sig2.rowRoot`.

New in Lean: a module has at most one signature by the full rules (`DeclM.unique`); before, the paper had a condition.

*Bibliography.* Titles, venues and pages were looked up at Crossref, except: Wand 1987, Reynolds 1983, Lillibridge 1997, Russo 1998 and Gaster and Jones 1996 (from our other lists), and the two at ECOOP (titles checked at Dagstuhl). Rossberg's OCaml version of the loop (§4.1) has no reference.

*Hidden rows of objects and records* (2026-12-29). Fisher and Mitchell (TAPOS 1998, authors' version) was read in §4.3, §4.5, §6 and §7, the rest was searched. **The hidden row with a lacks constraint is theirs, for classes** (§6.1): `Abstype p <:w P :: M with Ops is Impl in Client`, "bounded existential quantification, adapted to rows",
where `P` is an upper bound, `M` the names that `p` lacks, and the implementation gives the row `Ppriv`. Clients can use `p` in several operations, as ours use `internal`. They want "modules and a dot notation" in place of the block (§6.3, §9). They cite earlier work for type soundness; we saw no abstraction theorem in what we read. Rémy's ML-ART (TACS 1994) was read: §2, §3.1 to §3.3 and appendix B; the rest was searched. The sort `Row(L)` lists the labels that a template must not define. `Exist` binds variables whose sorts are inferred (appendix B),
so `Exist ('r) {serve : …; 'r}` seems to be allowed; this is our reading, and the paper has no such example: `object` hides the state `'R`, a whole type. No implicit coercions (abstract, conclusion).
League, Shao and Trifonov, TOPLAS 2002 (authors' version), was read in §1, §3, §4 (object types), §5 (private fields) and §6; the ICFP paper of 1999 was not, and is cited because Glew (§5.1) and the journal version refer to it. **`∃ρ` for records is theirs:** the type of a Point is `∃tail::{f :: R^{vtab,x}, m :: Type⇒R^{getx}}. µself. {vtab : {getx : self→int; tail·m self}; x : int; tail·f}`, with "the rest is hidden, abstract".
Differences: `pack` with a written witness, ordered rows, no subtyping. Private fields are hidden otherwise, by a type variable for a record of its own. What is ours: hidden rows in signatures, next to abstract types, found by matching; that clients cannot observe them; that the choice does not matter.


*Shortened* the same day, from 13,800 to 12,600 words, references included; no theorem was removed. Old §5.2 (the loop) is part of §5.1, so termination is §5.2 and the cost of the restriction §5.3. The long version is commit 27367a62.
