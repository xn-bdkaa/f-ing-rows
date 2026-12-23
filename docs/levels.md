# Levelled row kinds (design, step 1)

Status: **transitivity and substitution proved for the levelled relation** (`SubLevel.lean`,
2026-12-23). `Kind2` has no levels yet, and the official system is unchanged.

## Why
The official subtyping stratifies rows by the number of binders. It is not transitive: `Id1 ≤ Id2`
and `Id2 ≤ C`, but not `Id1 ≤ C`. A row *variable* has no level, so a functor of low level can be
instantiated through one of high level. Soundness and completeness are also for different
relations (`Sub2`, and exact stratified subtyping).

## Rules
* Kinds: `row_i L`, a level `i` and the lacks labels `L`.
* Level of a signature in Γ:
  - values and types: 0; records, row components and `[= Ξ]`: the maximum of their parts;
  - a row variable of kind `row_i L`: `i`;
  - a functor or `∃` binding rows: the maximum of its parts and `i + 1` for each `row_i` bound.
* A row `r` has kind `row_i L` when it lacks `L` and `level r ≤ i`. The empty row has every level.
* Subtyping instantiates `ρ : row_i L` only by rows of that kind. Nothing else changes.

## Proved (`RowModules/SubLevel.lean`)
`SubL` is `Sub2` plus the level condition on row witnesses, for any assignment `kl` of levels to
row kinds: `Sig2.LvLe_subst` (substitution does not raise levels), `SubL.subst`, `SubL.refl`,
`SubL.trans`, `SubL.sub` (contained in `Sub2`).

## Metatheory: the arguments
* *Substitution* does not raise levels: a variable of level `i` is replaced by a row of level at
  most `i`.
* *Transitivity.* Composing witnesses is a substitution, `w₁[ρ₂ := w₂]`, so its level is at most
  that of `w₁`. This is the step that fails for binder counts.
* *Termination.* Instantiating a binder of level `i` copies only binders of lower level. The
  existing measure (`StratRowsMeasure.lean`) is parametric in the level of a binder list, so it
  should apply with that level the maximum over the list's kinds.
* *F-ing conservativity.* Without rows the level condition is vacuous.
* *The loop* `N ≤ M` is rejected at every level, since the witness contains `N` itself.

## Evidence
`RowModules/Archive/LevelledRows.lean`: pools of well-formed signatures with levels 0, 1 and 2, in
covariant, contravariant and invariant positions, nested and side by side. Transitivity holds on
all 31,054 chains; the binder count fails on 1,665 of 32,562. The test suite passes with all
levels 0, apart from the tests about binder counts.

## What levels do not fix
* A functor still cannot receive itself at the same level: `Id@i ≤ (X : {F : Id@j}) → {F : Id@j}`
  exactly when `j < i`. That is predicativity. Unlike binder counts, the programmer can raise `i`.
* Completeness (step 2): the row solver relies on greatest lower bounds, which are not always
  greatest (`D8ProbeTests.lean`). The pools here did not hit such a case.

## Decisions (user, 2026-12-23)
1. An unannotated row has level 0; an annotation raises it.
2. Application does not check levels.

## Consequences for the rest of the development
Levels must enter the specification's subtyping itself; a second relation beside `Sub2` is not enough.
* *Normal form.* `Sub2` ignores levels, so it relates two functors that differ only in a binder's
  level, both ways. Their normal forms differ, because `nf` keeps kinds. `Sig2.nf_canonical` would be
  false for `Sub2`; it should hold for the levelled relation.
* *Join.* Row sharing can push a component into a hidden row whose level is too low. With
  `A = ∃ρ. {a : int, r : ⟨..ρ⟩}` and `B = ∃ρ. {r : ⟨b : IdSig, ..ρ⟩}`, `joinB` succeeds. With ρ at
  level 0 in `A`, the result is not below `A`; at level 1 it is. So the join needs a level check,
  and its definedness theorem (J4) has to account for it.
* *Application* needs the condition without levels, so it gets its own premise.

Plan: the payload of `Kind2.row` becomes a record of lacks labels and level, so existing patterns
keep their shape, and `Tail2.Fits` gets the level condition. It is used in 47 files, most heavily
in the join (`Join2bFits.lean`), the checker (`Match2.lean`) and the normal form.
