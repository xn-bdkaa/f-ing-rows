# Levelled row kinds

Status: **official system** (2026-12-23). Step 1 of the plan is done; step 2 is open.

## Why
Rows were first stratified by the number of binders of a functor. That relation is not transitive:
`Id1 ≤ Id2` and `Id2 ≤ C`, but not `Id1 ≤ C`. A row *variable* had no level, so a functor of low
level could be instantiated through one of high level. And the restriction was only in the checker,
not in the specification.

## Rules
* Kinds: `row_i L`, a level `i` and the lacks labels `L`.
* Level of a signature in Γ:
  - values and types: 0; records, row components and `[= Ξ]`: the maximum of their parts;
  - a row variable of kind `row_i L`: `i`;
  - a functor or `∃` binding rows: the maximum of its parts and `i + 1` for each `row_i` bound.
* A row `r` has kind `row_i L` when it lacks `L` and `level r ≤ i`. The empty row has every level.
* Subtyping instantiates `ρ : row_i L` only by rows of that kind.
* An unannotated row has level 0; an annotation raises it (user decision).
* Application does not check levels (user decision). So a functor can be applied to a module at
  which it could not be sealed.

## What is proved
| | |
|---|---|
| Substitution does not raise levels | `Sig2.LvLe_subst` |
| The specification's subtyping is transitive and stable under substitution | `Sub2.trans`, `Sub2.subst` |
| Equivalent signatures have equal normal forms, levels included | `Sig2.nf_canonical` |
| The join is below its operands; defined and principal as before | `ASig2.joinB_sub`, `joinFlex_J4_defined`, `joinFlex_J4_principal` |
| The checker is total, sound for `Sub2`, complete for exact subtyping | `subtypeB_sound`, `subtypeB_complete` |
| So is the elaborator | `elabModule_decl`, `elabModule_complete` |
| Conservative over the F-ing fragment (levels are vacuous without rows) | `elabModule_iff_fing` |
| The loop has no derivation at any level | `TermLoop.not_subXH` |

## The join
Sharing can push a component into a hidden row. With `A = ∃ρ@0. {a : int, r : ⟨..ρ⟩}` and
`B = ∃ρ. {r : ⟨b : IdSig, ..ρ⟩}` the join is undefined, because `b : IdSig` does not fit level 0. With
`ρ@1` in `A` it is defined. A result row gets the least level of the solved rows that mention it.

**The side conditions are local.** They concern one row and its image, and do not involve greatest
lower bounds. Definedness and principality needed no new hypothesis, because a sharing lower bound
already instantiates the operands' rows within their levels.

## Where levels do meet the greatest lower bounds: D8's solver
When the exact remainder does not fit, the solver proposes the *largest* row, from its upper bounds.
Levels are not monotone along subtyping, so (`LevelLimit` in `D8ProbeTests.lean`):
* the largest row may have too high a level while a smaller one works;
* the smallest row, the argument's own fields, may be too high while a larger one works.

So no single extreme is always right, and M4 has a proviso on levels. With exact and D8 witnesses
alone (`subTD`) the checker misses such pairs, and what it decides is not transitive although `Sub2`
is. The official checker therefore also *interpolates*.

## Interpolated rows (step 2, official since 2026-12-23)
Each field of the row must lie between a lower bound `a`, from the domain, and upper bounds, from the
codomain, and have a low enough level. Trying the two ends is **not** enough:
`Id@0 ≤ {a} → {a} ≤ (X : {a, G : Id@0}) → {a}`, and at level 0 only the middle one fits. So the
checker builds some `W` between the bounds, of level at most `n`. It keeps the upper bounds'
binders, or eliminates them, or keeps the lower bound's with lowered levels, naming the fields too
high for the row that every bound provides.

| | |
|---|---|
| `subtypeB` is `Interp.leT`: exact witness, then the solver's, then the interpolated one | `Interp.lean` |
| Total function, sound for `Sub2` | `leT_sound` |
| Accepts whatever the checker without interpolation accepts, so complete for exact subtyping | `leT_of_subTD`, `leT_complete` |
| Coercions along it are typed, and exist whenever it accepts | `coeT_typed`, `coeT_isSome` (`InterpCoe.lean`) |
| The elaborator with it is sound, complete for exact subtyping, and F-ing's on the row-free fragment | `Official.lean`, through `Interp.alg` (`InterpAlg.lean`) |

*Proved without binders* (records and functors with no type or row parameters and no abstract
result; `InterpMono.lean`, `InterpMonoComplete.lean`). There is one canonical interpolant `midL as bs`
for any number of bounds. If each lower bound is separated from each upper one by some signature of
level at most `n`, polymorphic or not, `midL as bs` is between them all, at level `n` (`midL_complete`).
So the checker's interpolation finds a field type whenever there is one (`interp_mono`). The checker
decides `Sub2` itself there (`leT_iff_mono`), and what it accepts is transitive (`leT_trans_mono`).

*Proved for functors with row parameters and abstract results, and for sealing* (`InterpRow.lean`,
`InterpFct.lean`). `leT_fct_complete`: the checker accepts every pair
`∀ks. Σ → ∃kx. C ≤ ∀ks'. Σ' → ∃ky. C'` of `Sub2`, whatever witnesses its derivation uses, when the four
bodies have no binders inside, everything is well-kinded and well-formed, and what matching has to find
(`ks`, `ky`) occurs, if a row, only as record tails reached through record fields, any number of times,
and, if a type, rooted. `leAT_ex_complete` is the same for `∃kx. Σ ≤ ∃ky. Σ'`. What the checker accepts
is transitive there (`leT_trans_fct`, `leAT_trans_ex`).

M4's proof does not carry over as it is: it uses that the solved row is above the given one, and an
interpolated row is not comparable to it. The two premises are proved from the bounds instead
(`dom_new`, `cod_new`).

*Abstract results needed a fix.* A demand that mentions a type hidden by the result was dropped, so
`∀ρ#p. {..ρ} → {..ρ} ≤ {p, t : [= int]} → ∃α. {t : [= α]}` was rejected although the pair with the
concrete result was accepted: transitivity failed. The first five test pools had no such functor. The
hidden types are now looked up in the argument's own fields first (`solveF`).

*Tested, not proved: polymorphic bounds.* `Archive/InterpBrute.lean` gives the checker every problem
from fixed families that some member of the family solves. Two bounds on each side: 103,372 problems, in
100,195 of which no bound itself works. The first run missed 1,414 (`notes.md`); none now. On a second
family, run only after the fixes, with three upper bounds and levels up to 2: 55,808 problems, none
missed. No broken chains among 107,336 in nine pools of whole functor problems, where `subTD` breaks
1,340 of 105,494 (`Archive/InterpChecker.lean`).

*Speed.* A candidate that repeats a refused one is skipped, and nothing is interpolated without a row
to solve for. Refusing ten nested row-free functors takes milliseconds, where the checker without
interpolation took 35 s; with a row at each level the time still grows exponentially (about 1.5 s at
depth ten, against 54 s).

*Hidden rows used inside functors* (2026-12-24; `Least.lean`, `LeastSound.lean`, `InterpHid.lean`). When a functor's
result hides rows and uses rows inside functors, the parameters and the hidden rows bound each other. They are solved for
together, by the least solution: start with empty rows, collect the bounds with the current rows in place of the unknown
ones, give each row what its upper bounds demand (`lst`), repeat. Each round is part of every solution (`Stepped.thin`),
and when nothing is added the problem is solved (`Stepped.solves`). `leT_fct_least`: the checker accepts the pair if some
solution has rows without binders inside, of total size at most `rowCap`. The cap is there because a problem without
solution can demand ever larger rows. The least solution needs no interpolation and no level check: its rows are part of
the given ones, so they fit where those do.

*Open.* A bound on the size of the least solution that would make `rowCap` unnecessary. In general, completeness for `Sub2` and transitivity of `leT`; that no answer is lost
because the measure refuses a call (totality compares measures at each call and refuses those that do
not decrease, which does happen); a
characterization of the interpolant. Two of its cases were added after misses, so the list of cases
may be incomplete.

## Next
2. *Bounds with binders*: polymorphic functors and components `[= Ξ]`, `[= r]` inside the signatures. The
   list of interpolation shapes may be incomplete there.
3. *Undecidability without levels.* **Proved** (`halts_iff_spec`, `UndecidableSpec.lean`): the
   specification's subtyping without the level condition encodes Pierce's rowing machines, whose halting is
   undecidable. So levels, or some other restriction, are needed. The encoding is Lillibridge's for translucent
   sums (thesis, 1997, §10.9), with `⟨..ρ⟩` for opaque types and `⟨x : A⟩` for transparent ones. Our rule compares
   row components by subtyping both ways, where his compares for equality; the proof for that is new here
   (`UndecidableU.lean`, `UndecidableEq.lean`).
   The relation is the specification's `SubW` without the level check (`SubW.unlevelled`).
   *Provisos.* That rowing machines are undecidable is cited, not formalized. Decidability of `Sub2` **with** levels is
   open; the official checker decides a relation between exact subtyping and `Sub2`.
4. *Properties of the language.* Elaboration is a function, so a program has one meaning.
   **Normalisation** and **abstraction** are proved (`LogRel.lean`, `Abstraction.lean`): closed modules
   evaluate to a value, and a client cannot tell apart two modules of one signature that are related
   there, whatever types and rows they hide. **Coherence**, whether the choice of row witnesses can be
   observed: it cannot, for bodies without binders, for sealing (`seal_coherent`) and for
   functors with row parameters, with a plain result (`fct_coherent`, `CoherenceRow.lean`) or an abstract one
   (`fct_coherent_ex`, `CoherenceHide.lean`). Rows may occur inside functors (2026-12-24), except in a result that hides
   something. Without binders,
   the signature passed through on the way does not matter either (`CoherenceMono.lean`). The checker's
   own coercions are covered: its rows have no binders inside, and all choices use the same types (`coeT_coherent`, `coeAT_coherent`,
   2026-12-24). Proviso: the rows compared with have no binders inside.
   Sealing with a signature that names its hidden row, like `SERVER`, is covered when the exact remainder will do
   (`coeAT_coherent_exact`, `ServerCoherent.lean`). Not covered: polymorphic functors
   inside. Tested on 476
   pairs with several rows that work, 8,128 runs, no difference (`Archive/Coherence.lean`).

## Evidence
`RowModules/Archive/LevelledRows.lean`: pools of well-formed signatures with levels 0, 1 and 2 in
covariant, contravariant and invariant positions, nested and side by side. None of 31,054 chains
breaks transitivity of `subTD`; levels by binder count broke 1,665 of 32,562. The pools
do not trigger the solver's misses.
