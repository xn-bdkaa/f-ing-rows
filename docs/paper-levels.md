# Section 5, first draft: levels

*2026-12-24. Follows `paper-undecidability.md`. Every accepted or rejected example is a test.*

---

## 5. Levels

The proof of §4 needs a row variable that stands for a row whose components bind row variables themselves. Levels control this.
The programmer sees one rule:

> When signatures are compared, a row variable stands for components that do not bind row variables themselves, unless it is
> annotated.

### 5.1 Definition

Every row variable has a level, a natural number, as part of its kind `row_i L`. Without an annotation it is 0. A signature has level at
most `n` if all row variables in it do:

* a row variable that is free in it has a level `≤ n`;
* a row variable that is bound in it, by `∀` or `∃`, has a level `< n`.

Values, types and type variables do not count. A row fits a variable of level `i` if its level is at most `i`. This is the condition in the
definition of `δ : κ̄` in Figure 2, which §4 left out.

Since free variables may have the level itself and bound ones must be below it, binding is what raises the level. It is the usual
rule for predicative universes: a thing that quantifies over level `i` lives above `i`.

For example, take the question whether `Timed`, whose row has level 0, is a functor from `E` to `E`, where `E` is a handler with one more
component. So that component is what `ρ` has to stand for.

| Component in `E` | level | `Timed` | with `[ρ @ 1]` |
|---|---|---|---|
| `val metrics : int` | 0 | yes | yes |
| `type t` | 0 | yes | yes |
| `functor F (X : sig type t; val v : t end) : …` | 0 | yes | yes |
| `structure S : SERVER` | 0 | yes | yes |
| `functor M : MIDDLEWARE` | 1 | no | yes |
| `signature SERVER = …` | 1 | no | yes |
| `functor M : MIDDLEWARE`, with `ρ @ 1` | 2 | no | no |

The third line says that a component may be polymorphic, as long as it is so in types. The fourth may surprise, as `SERVER` hides a row.
But a structure *of* that signature does not bind it: as always in F-ing, the quantifier has moved out, and the component refers to a
variable of level 0. Only the signature itself, as a component, still contains the `∃`.

**Annotations cost their callers nothing.** `Timed` with level 1 can be used wherever a `MIDDLEWARE` is expected, since a functor that takes any
row of level 1 takes any row of level 0. The converse fails. So a library can raise a level without breaking its users, except
those that mention the level of its functors in signatures of their own.

### 5.2 Why levels and not binders

Our first design had no levels on row variables. It ordered functors by *how many* variables they bind, and let a row contain only
functors that bind fewer than the functor it is put into. That also stops the loop, but subtyping is no longer transitive: there are
functors `F₁ ≤ F₂ ≤ F₃` with `F₁ ≰ F₃`. A functor that binds few variables can be a subtype of one that binds many, and that one
accepts components which the first refuses.

The number of binders is a property of the functor. What matters is a property of the variable: what it may stand for. With the
level in the kind of the variable, instantiation is stable under substitution, and subtyping is transitive (Theorem 3.1).

### 5.3 The loop is gone

Consider the loop of §4.1 again, with `ρ` at some level `i`:

```
N = ∀ρ @ i. ¬{p : [= ..ρ], q : {n : K(..ρ)}}
```

The component `p` forces `ρ` to be `n : N`. But `N` binds a variable of level `i`, so the row has level at least `i + 1` and does not fit. The
question is answered at once, with no, and this is so for every `i`. An annotation does not bring the loop back.

### 5.4 Termination

Take a checker that follows Figure 2 and always chooses the exact remainder. Why does it stop? In the rule (Fct), a row is substituted into
a signature, possibly in many places, so the subproblems can be larger than the problem. But what is copied has lower level than what has been
taken away.

To make this precise, consider the functors and `∃`s in the two signatures that are compared. We say that one is *at* `j` if `j` is the highest
level among the row variables it binds. Let `N_j` be the number of those at `j`, `B` the number of all functors, `∃`s and signature
components, and `|·|` the size. The measure is

```
(N_{K-1}, …, N₁, N₀,  B,  |·|)       in lexicographic order,
```

where all levels in the problem are below `K`.

* *(Fct) and (Abs), with row variables.* Let `j` be the highest level bound by the two functors. They are gone from the subproblems, so `N_j`
  decreases. The rows that are put for their variables have level at most `j`, so everything that is bound inside these rows is bound at a
  level below `j`. However often they are copied, only `N_{j-1}, …, N₀` can grow, and these come later.
* *(Fct) and (Abs), with type variables only.* Types contain no binders. No `N_j` changes, and `B` decreases.
* *(Sig).* The same: `B` decreases.
* *(Str) and (Row).* The fields are part of the record. Nothing is copied, and the size decreases.

So this checker always stops. The checker of §6 does more. When the exact remainder does not fit, it constructs other rows, and
compares signatures that are not parts of its input. There we use the measure as a guard: a recursive call is made only if its
problem is smaller, and is refused otherwise.

**Theorem 5.1.** The checker and the elaborator are total functions. The checker accepts whatever Figure 2 derives with exact
remainders, and nothing that Figure 2 does not derive.

This is a statement about our algorithm, not about the relation. Whether subtyping *with* levels, as defined in Figure 2, is decidable
is open. There are infinitely many rows to choose from, and in general
we do not know which ones suffice. On a fragment we do, and there the checker decides the relation (§6).

### 5.5 What levels cost

Levels also reject signatures that would do no harm. The encoding of a machine that halts after one step is a correct subtyping
without levels, and is rejected with them. A more likely case is the one of §2.5, a handler that carries middleware: the
comparison is harmless, and needs an annotation.

Three things make this acceptable. Levels are not checked at application, where the row is the exact remainder and there is no
search. A functor can be eta-expanded, which turns a comparison into an application. And the case seems rare: in 27 OCaml
projects we found no program that would need a level above 0. Blaudeau came to the same conclusion for OCaml's abstract
module types.

This raises the question whether levels above 0 should exist at all. A language could leave them out, and allow only rows that bind no
rows. We keep them here because the proofs are the same for all levels, and because a restriction that has a way out is easier to
defend than one that has none.

---

## Notes for authors

| Here | Lean |
|---|---|
| Level of a signature | `Sig2.LvLe`, `KindsLt` (`Wf2.lean`) |
| The table, and annotations at callers | `RealExamplesTests.lean`, "What a row of level 0 may contain" |
| Stability and transitivity | `Sig2.LvLe_subst`, `SubW.subst`, `SubW.trans` |
| No loop, for every `i` | `TermLoop.piece_level`, `TermLoop.not_subXH` |
| The measure | `mvec`, `muS`, `Sig2.cn`, `Sig2.bn`, `Sig2.ssz`; the steps: `mvec_level`, `mvec_bn`, `mvec_size` |
| Theorem 5.1 | `subtypeB`, `elabModule` are definitions; `subtypeB_complete`, `subtypeB_soundW`; the guard is in `Interp.fns` |
| The checker with exact rows only | `subTW`, `subTD` (`StratRowsW.lean`, `StratRowsWEq.lean`) |
| A halting machine is rejected | `stops_accepted` and the `#guard` after it (`Undecidable.lean`) |

* **Not claimed:** that exact subtyping is decidable. We have not proved that the checker with exact rows accepts *only* exact
  derivations; it is sound for Figure 2.
* **Theorem 5.1** is for well-formed signatures.
* **§5.2:** the first design broke 1,665 of 32,562 tested chains (`levels.md`). In the text this could be one concrete example instead.
* **§5.5:** "easier to defend" is an opinion. An alternative is to present level 0 only and move the rest to an appendix.
