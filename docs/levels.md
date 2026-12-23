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

So no single extreme is always right, and M4 has a proviso on levels. The checker therefore misses
some pairs of `Sub2`, and the decided relation is not transitive although `Sub2` is.

## Next
2. *A solver complete for `Sub2`*, at least for the first-order fragment. Each field of the row must
   lie between a lower bound `a`, from the domain, and upper bounds, from the codomain, and have a
   low enough level. Trying the two ends is **not** enough: `Id@0 ≤ {a} → {a} ≤ (X : {a, G : Id@0}) → {a}`,
   and at level 0 only the middle one fits. What is needed is *interpolation*: from a derivation of
   `a ≤ b`, build some `W` between them of level at most `n`.
   Prototype: `RowModules/Archive/Interpolate.lean`, for several upper bounds at once and abstract
   results. Its answer keeps the upper bounds' binders, or eliminates them, or keeps the lower bound's
   with lowered levels, naming the fields too high for the row that every bound provides. Against
   brute force on fixed pools it solves all 36,118 solvable problems; in 9,435 neither end works.
   The last two cases were added after misses, so whether the list is complete is open.
   *In a checker:* `RowModules/Interp.lean`, `leT`, tries interpolated rows as a third candidate. It is
   a **total function**, **sound** for `Sub2` (`leT_sound`), and accepts everything `subtypeB` does
   (`leT_of_subtypeB`), so it is complete for exact subtyping (`leT_complete`). On whole functor
   problems it accepts the known misses, and it breaks none of 72,857 chains, where
   `subtypeB` breaks 212 of 72,522 (`Archive/InterpChecker.lean`). It is not the official checker.
   Totality is by comparing measures at each call and refusing calls that do not decrease. Open:
   that no call is ever refused, a characterization of the interpolant, completeness for `Sub2`, and
   coercions along `leT`, which the elaborator would need.
3. *Undecidability of `Sub2` without levels*, to justify them; decidability with them is open.
4. *Determinism, normalisation, coherence, abstraction safety.*

## Evidence
`RowModules/Archive/LevelledRows.lean`: pools of well-formed signatures with levels 0, 1 and 2 in
covariant, contravariant and invariant positions, nested and side by side. None of 31,054 chains
breaks transitivity of the official checker; levels by binder count broke 1,665 of 32,562. The pools
do not trigger the solver's misses.
