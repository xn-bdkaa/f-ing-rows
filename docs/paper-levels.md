# Section 5 and Appendix A, first draft: plain rows, and levels

*2026-12-24. Follows `paper-undecidability.md`. Every accepted or rejected example is a test. The Lean development proves the
general system of Appendix A; Section 5 is the case where every level is 0.*

---

## 5. Plain rows

The proof of §4 needs a row variable that stands for a row whose components bind row variables themselves. We exclude just that:

> When signatures are compared, a row variable stands for a row in which nothing binds a row variable.

We call such rows *plain*. The rule is the condition on `δ` in Figure 2 that §4 left out.

### 5.1 What is plain

Take the question whether `Timed` is a functor from `E` to `E`, where `E` is a handler with one more component. That component is what `ρ`
has to stand for.

| Component in `E` | plain? |
|---|---|
| `val metrics : int` | yes |
| `type t` | yes |
| `functor F (X : sig type t; val v : t end) : …` | yes |
| `structure S : SERVER` | yes |
| `functor M : MIDDLEWARE` | no |
| `signature SERVER = …` | no |

The third line says that a component may be polymorphic, as long as it is so in types. The fourth may surprise, as `SERVER` hides a row.
But a structure *of* that signature does not bind it: as always in F-ing, the quantifier has moved out, and the component refers to a
variable. Row variables that occur free in a row do no harm, because they too stand for plain rows. Only the signature itself, as
a component, still contains the `∃`.

### 5.2 The loop is gone

Consider the loop of §4.1 again, `N = ∀ρ. ¬{p : [= ..ρ], q : {n : K(..ρ)}}`. The component `p` forces `ρ` to be `n : N`. But `N` binds a row
variable, so this row is not plain. The question is answered at once, with no.

### 5.3 Termination

Take a checker that follows Figure 2 and always chooses the exact remainder. Why does it stop? In the rule (Fct), a row is substituted into
a signature, possibly in many places, so the subproblems can be larger than the problem. But what is copied binds no rows.

So we count. For the two signatures that are compared, let `N` be the number of functors and `∃`s that bind a row variable, `B` the number
of all functors, `∃`s and signature components, and `|·|` the size. The measure is `(N, B, |·|)`, in lexicographic order.

* *(Fct) and (Abs), with row variables.* The two functors or `∃`s are gone from the subproblems. The rows that are put for their variables
  are plain, so however often they are copied, they add nothing to `N`. It decreases.
* *(Fct) and (Abs), with type variables only.* Types contain no binders. `N` does not change, and `B` decreases.
* *(Sig).* `N` does not grow, and `B` decreases.
* *(Str) and (Row).* The fields are part of the record. Nothing is copied, and the size decreases.

So this checker always stops. The checker of §6 does more. When the exact remainder does not fit, it constructs other rows, and
compares signatures that are not parts of its input. There we use the measure as a guard: a recursive call is made only if its
problem is smaller, and is refused otherwise.

**Theorem 5.1.** The checker and the elaborator are total functions. The checker accepts whatever Figure 2 derives with exact
remainders, and nothing that Figure 2 does not derive.

This is a statement about our algorithm, not about the relation. Whether subtyping as defined in Figure 2 is decidable is open. There
are infinitely many rows to choose from, and in general we do not know which ones suffice. On a fragment we do, and there the
checker decides the relation (§6).

### 5.4 What the restriction costs

It also rejects comparisons that would do no harm: the encoding of a machine that halts after one step, or the middleware for
handlers that carry middleware (§2.5). Three things make this acceptable. Application is not restricted: there the row is the exact
remainder, and there is no search. A functor can be eta-expanded, which turns a comparison into an application. And the case
seems rare: we found none in 27 OCaml projects. Blaudeau came to the same conclusion for OCaml's abstract module types.

The restriction can be relaxed without losing the results of this paper, by a hierarchy of levels in which plain rows are the
bottom. Appendix A describes it. We have no example that needs it.

---

## A. Levels

This appendix generalizes §5. Our proofs are for the general system.

### A.1 Definition

Every row variable has a *level*, a natural number, as part of its kind: `ρ # L @ i`. Without an annotation it is 0. A signature has level at
most `n` if

* every row variable that is free in it has a level `≤ n`, and
* every row variable that is bound in it, by `∀` or `∃`, has a level `< n`.

In Figure 2, a row for `ρ # L @ i` must have level at most `i`, instead of being plain. If all levels are 0 this is the same: no row variable has
a level below 0, so nothing in such a row can bind one.

It is the usual rule for predicative universes: a thing that quantifies over level `i` lives above `i`. In the table of §5.1, `Timed` with
`[ρ # {serve} @ 1]` accepts all six components. A handler that carries a middleware with a row of level 1 needs level 2, and so on.

**Annotations and callers.** `Timed` with level 1 can be used wherever a `MIDDLEWARE` is expected, since a functor that takes any row of
level 1 takes any row of level 0. The converse fails. So a library can raise a level without breaking its users, except those that mention the
level of its functors in signatures of their own.

### A.2 Termination

The number `N` of §5.3 becomes a vector. A functor or `∃` is *at* `j` if `j` is the highest level among the row variables it binds, and `N_j` is the
number of those at `j`. If all levels in the problem are below `K`, the measure is

```
(N_{K-1}, …, N₁, N₀,  B,  |·|)       in lexicographic order.
```

In (Fct), let `j` be the highest level bound by the two functors. They are gone from the subproblems, so `N_j` decreases. The rows that are put
for their variables have level at most `j`, so what is bound inside them is bound at a level below `j`. However often they are copied, only
`N_{j-1}, …, N₀` can grow, and these come later. The other cases are as before. The loop of §4.1 has no answer at any level: at level `i`, `N`
binds a variable of level `i`, so `n : N` has level `i + 1`.

### A.3 A restriction that does not work

One might leave row variables without levels and order the functors instead, by *how many* variables they bind: a row put into a functor may
contain only functors that bind fewer. This was our first design. It stops the loop, but subtyping is no longer transitive. A functor that binds
few variables can be a subtype of one that binds many, and that one accepts components which the first refuses. The number of binders is a
property of the functor. What matters is a property of the variable: what it may stand for.

---

## Notes for authors

| Here | Lean |
|---|---|
| Level of a signature; plain is level 0 | `Sig2.LvLe`, `KindsLt` (`Wf2.lean`) |
| The table, and annotations at callers | `RealExamplesTests.lean`, "What a row of level 0 may contain" |
| No loop | `TermLoop.piece_level`, `TermLoop.not_subXH` |
| The measure | `mvec`, `muS`, `Sig2.cn`, `Sig2.bn`, `Sig2.ssz`; the steps: `mvec_level`, `mvec_bn`, `mvec_size` |
| Theorem 5.1 | `subtypeB`, `elabModule` are definitions; `subtypeB_complete`, `subtypeB_soundW`; the guard is in `Interp.fns` |
| The checker with exact rows only | `subTW`, `subTD` (`StratRowsW.lean`, `StratRowsWEq.lean`) |
| A halting machine is rejected | `stops_accepted` and the `#guard` after it (`Undecidable.lean`) |

* **Theorem 5.1** is for well-formed signatures.
* **Not claimed:** that exact subtyping is decidable. We have not proved that the checker with exact rows accepts *only* exact
  derivations; it is sound for Figure 2.
* **§A.3:** the first design broke 1,665 of 32,562 tested chains (`levels.md`).
* **Decided (user, 2026-12-24):** one rule in the main text, levels in the appendix.
