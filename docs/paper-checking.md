# Section 6, first draft: finding rows

*2026-12-24. Follows `paper-levels.md`. The four comparisons of §6.1 are tests, including which step of the search finds each row.*

---

## 6. Finding rows

Figure 2 says which rows may be chosen, not how to find them. At application there is nothing to find: the row is the exact remainder. In
this section we compare functor signatures and seal modules, where there may be many candidates.

Types are not the difficulty. As in F-ing, a type variable is found at a component `[= α]`, where there is no choice. (If it has lost its name, it is
found by unification.)

### 6.1 Four comparisons

We compare middleware from §2 with functor signatures `(H : Σ') → Σ''`. The row `ρ` must satisfy two conditions. From the domain:
the argument `Σ'` must provide what `ρ` stands for. From the codomain: `ρ` must provide what `Σ''` asks for. We write only the components
besides `serve`.

| | Functor | argument gives | result asks for | `ρ` |
|---|---|---|---|---|
| (a) | `Timed` | `metrics : int` | `metrics : int` | `metrics : int` |
| (b) | `Counted` | `count : int, metrics : int` | `count : int, metrics : int` | `metrics : int` |
| (c) | `Timed` | `M : MIDDLEWARE` | nothing | empty |
| (d) | `Timed` | `F : MIDDLEWARE` | `F : (H : Σ_M) → HANDLER` | `F : HANDLER → HANDLER` |

Here `Σ_M` is the signature of handlers that carry a `M : MIDDLEWARE`.

**(a) The exact remainder.** The first candidate is what the argument has and the functor does not name. It is the best choice when it
fits, since it forgets nothing. By Theorem 5.1, this step alone finds every derivation that uses exact remainders throughout.

**(b), (c) The largest row.** In (b) the exact remainder has a `count`, which `ρ` must lack. The `count` in the result comes from `Counted` itself. In (c) the remainder
is `M : MIDDLEWARE`, which is not plain. But nobody asks for `M`. So the second candidate looks at the other side, and takes exactly the
components that the result asks for, each at the type at which it is asked for. If several places in the result ask for the same
component, it takes the greatest lower bound of their types. The resulting row is the *largest* one that satisfies the codomain, larger in the
sense of subtyping: it promises least. If it is given by the argument, plain, and without the labels in `L`, we are done.

**(d) A row in between.** In (d) both sides mention `F`, and both types bind a row: `MIDDLEWARE` does, and `(H : Σ_M) → HANDLER` does so in its
domain. Neither can be put into a plain row. But there is a third type between them:

```
MIDDLEWARE  ≤  (H : HANDLER) → HANDLER  ≤  (H : Σ_M) → HANDLER
```

and this one is plain. The third candidate is built by *interpolation*. For each component that the result asks for, collect the *lower bounds*,
the types at which the argument gives it, and the *upper bounds*, the types at which the result asks for it. Then look for a plain type between them.

This is where checking becomes hard. The bounds are arbitrary signatures, with polymorphic functors on both sides, and the type
between them need not look like any of them. Our interpolation is a list of constructions: keep the binders of an upper bound, or of a lower bound,
or instantiate them, and proceed inside; drop what is not plain and not asked for. Every candidate is checked in the end by the rules of
Figure 2, so a wrong one does no harm. A missing construction would mean that a valid program is rejected.

### 6.2 Bounds in both directions

So far, `ρ` was the only unknown, given by one side and asked for by the other. If the result of the functor hides a row, there are more.
If that row has a name, like `internal` in `SERVER`, it is found there, as a type is. But a name can be removed. Take a functor that returns
a server, and compare its signature with one whose result is `SERVER − internal`:

```
∃β. { H : {serve : [T], ..β}, Register : {serve : [T], ..β} → {} }
```

`H` gives a bound on `β` from one side: `β` can have only what the actual `H` has. `Register` gives a bound from the other side, because it uses
`β` in its domain: `β` must have all that the actual `Register` needs. Both bounds may mention the functor's own `ρ`, which is unknown as well,
and the bounds on `ρ` may mention `β`.

We solve for all unknown rows together, from below. Start with all of them empty. In each round, collect the bounds on every row, with the
present rows in place of the unknown ones on the other side, and give each row what its bounds demand and no more. Repeat until nothing changes.

**Lemma 6.1.** Suppose that the four bodies bind nothing inside (§6.3), and that there is a solution whose rows bind nothing inside. Then each round yields rows that are contained in
that solution. If a round changes nothing, its rows are a solution.

So the procedure finds the *least* solution, if it comes to an end. It need not: the demands can be cyclic, so that `ρ` must have a component that
contains all of `ρ`. Such a problem has no solution, but the rows may grow forever. We stop when they exceed a size that depends on
the problem. We have not proved that every solvable problem stays below it.

### 6.3 What we can prove

We say that a signature *binds nothing inside* if the functors in it have no type or row parameters and abstract nothing, and it has no
signature or row components. So `{serve : [T], ..ρ}` binds nothing inside, and a handler that carries a `MIDDLEWARE` does. In all theorems the signatures are well-formed.

**Theorem 6.2 (sealing).** Let `Σ` and `Σ'` bind nothing inside, and let each type in `κ̄'` be named by a type component of `Σ'`. Then the checker accepts
`∃κ̄. Σ ≤ ∃κ̄'. Σ'` if and only if Figure 2 derives it.

**Theorem 6.3 (functors).** Consider `∀κ̄₁. Σ₁ → ∃κ̄₂. Σ₂ ≤ ∀κ̄₁'. Σ₁' → ∃κ̄₂'. Σ₂'`, where the four bodies bind nothing inside, and each type in `κ̄₁` and `κ̄₂'`
is named by a type component of `Σ₁` and `Σ₂'`.

1. Suppose that the rows of `κ̄₂'` occur in `Σ₂'` only as tails of structures that are reached through structures, and that the same holds for the
   rows of `κ̄₁` in `Σ₂`, unless `κ̄₂` is empty.
   Then the checker accepts if and only if Figure 2 derives the comparison.
2. In general, the checker accepts if there is a solution whose rows bind nothing and are smaller than the size limit of §6.2.

In part 1 the derivation may use any plain rows, also ones with polymorphic components. This part includes (a) and (b), and it extends to
whole libraries.

**Theorem 6.4 (libraries).** Let `Σ` and `Σ'` be built from values, types, structures, and signature and row components, with functors that
satisfy the conditions of part 1 anywhere in them, and with the same conditions on what a signature component hides. Then the checker accepts `Σ ≤ Σ'` if and only if Figure 2 derives it.

`SERVER` itself, with its component `internal`, is outside of these theorems. When the exact remainder will do, as there, Theorem 5.1 applies.

**Corollary 6.5.** On these fragments, what the checker accepts is transitive: if it accepts `Σ₁ ≤ Σ₂` and `Σ₂ ≤ Σ₃`, for any `Σ₂`, it accepts `Σ₁ ≤ Σ₃`.

This matters in practice. If it failed, a module could be sealed in two steps but not in one. It is proved for sealing, for functors under part 1, and for
libraries.

**Idea of the proof.** If the bounds bind nothing inside, there is a canonical type between them. For structures it has the components that the
upper bounds name; for functors one interpolates the domains, with the roles of the bounds exchanged, and then the codomains. This works for any number
of bounds, as soon as each lower bound is below each upper one. For the hidden rows, Lemma 6.1 does the work.

### 6.4 What we cannot prove

Comparisons (c) and (d) are outside of these theorems, since their bounds are polymorphic themselves. There the checker is sound but we do
not know if it is complete. We tested it. For several families of small signatures we generated all comparisons up to a size, and found by brute
force which of them have a solution within a pool of candidate rows. The checker accepts all 159,180 solvable ones. We stress how the
list of constructions in §6.1 came about: earlier versions missed some of these comparisons, and we added what was missing. So
the tests are evidence for the present list, not independent confirmation of a theory.

We also tested transitivity: among about 107,000 chains `Σ₁ ≤ Σ₂ ≤ Σ₃` that the checker accepts step by step, there is none that it rejects in one.

We do not consider incompleteness here a practical problem. A rejected program can often be repaired by applying the functor
instead of comparing it, since application needs no search. But a complete account of interpolation between polymorphic signatures is the main
question that this paper leaves open.

---

## Notes for authors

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
