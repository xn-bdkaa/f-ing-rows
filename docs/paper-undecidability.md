# Section 4, first draft: undecidability

*2026-12-24. Follows `paper-system.md`. Machine definitions checked against Pierce (POPL 1992), Definitions 7.1–7.5.*

---

## 4. If rows may contain anything, subtyping is undecidable

In this section a row variable may stand for any row that has the right labels. Formally, we take Figure 2 and drop the
condition that rows are plain from `δ : κ̄`. We show that the resulting relation is undecidable.

This is what one should expect. Lillibridge proved it for translucent sums, a calculus of ML modules, and isolated what the proof
needs: contravariant functors, components that can be opaque or transparent, and subtyping that forgets a transparent one. Rows
have all of this, with `[= ..ρ]` for opaque and `[= r]` for transparent. We follow his encoding. What is new is the treatment of our rule (Row),
which makes the converse direction harder (§4.4), and that the proof is mechanized.

### 4.1 A loop

We write `¬Σ` for the functor signature `Σ → {}`. By contravariance, `¬Σ₁ ≤ ¬Σ₂` holds if `Σ₂ ≤ Σ₁`. Let

```
K(r) = ¬{p : [= r], q : {r}}
N    = ∀ρ. ¬{p : [= ..ρ], q : {n : K(..ρ)}}
```

Is `N ≤ K(n : N)`? By (Fct) we have to find a row for `ρ` with

```
{p : [= n : N], q : {n : N}}  ≤  {p : [= ..ρ], q : {n : K(..ρ)}}
```

The component `p` leaves no choice: `ρ` is `n : N`. What remains is `q`, and there the question is whether `N ≤ K(n : N)`, which is
where we started. A checker that follows the rules does not come back. The example is Harper and Lillibridge's, and Rossberg wrote it
in OCaml, whose type checker still loops on it.

A loop in one checker does not prove undecidability, but it shows the two tools of the proof. A component `[= ..ρ]` *stores* a row:
it forces the choice of `ρ`. And a row can contain a functor signature that uses it, and so it can hold a *program*.

### 4.2 Rowing machines

We reduce from Pierce's rowing machines, which he used for System F<:. (His rows are not ours. We call them *instructions*.) An
instruction of width `n` is

```
ι ::= αᵢ  |  halt  |  [α₁ … αₙ]⟨ι₁, …, ιₙ⟩
```

where the `αᵢ` are bound in `ι₁, …, ιₙ`. A machine is a tuple `⟨ι₁, …, ιₙ⟩` of closed instructions, the contents of its registers. The first
register is the program counter. If it is `halt`, the machine halts. If it is `[ᾱ]⟨ν₁, …, νₙ⟩`, the next state is `⟨ν₁σ, …, νₙσ⟩`, where `σ`
replaces each `αᵢ` by the present content `ιᵢ` of register `i`. So an instruction is a template for the next state.

**Theorem 4.1** (Pierce). It is undecidable whether a rowing machine halts.

Pierce encodes two-counter machines. This is the one result of the paper that we cite and have not mechanized.

### 4.3 The encoding

An instruction becomes a row with one component, `x`, or a row variable. We write `regs(r₁, …, rₙ)` for a structure that stores the rows,
`{h : [= r₁], t : {h : [= r₂], …}}`, and `ρ̄` for `ρ₁, …, ρₙ`.

```
⟦αᵢ⟧          = ..ρᵢ
⟦halt⟧        = x : ∀ρ̄. ¬{r : regs(ρ̄)}
⟦[ᾱ]⟨ν̄⟩⟧     = x : ∀ρ̄. ¬{r : regs(ρ̄), k : {x : ¬S(ν̄)}}

S(ῑ)  = {s : [= x : L̄],  r : regs(⟦ῑ⟧),  k : {⟦ι₁⟧}}
L     = ∃ρ̄, β. {s : [= ..β],  r : regs(ρ̄),  k : {x : ¬{r : regs(ρ̄), k : {..β}}}}
L̄     = ∀ρ̄, β. ¬{s : [= ..β],  r : regs(ρ̄),  k : {x : ¬{r : regs(ρ̄), k : {..β}}}}
```
*Figure 5. The encoding.* `S(ῑ)` is a state. `L̄` is the negation of `L`: the same body, with the quantifier outside the functor.

The claim is that a machine `ῑ` halts exactly if `S(ῑ) ≤ L`. Consider how a derivation can go. Matching `S(ῑ)` with `L` takes the
stored rows: `ρ̄` becomes the registers, and `β` becomes `x : L̄`. What is left is `k`, the program counter, which must satisfy

```
{⟦ι₁⟧}  ≤  {x : ¬{r : regs(⟦ῑ⟧), k : {x : L̄}}}                                (1)
```

* If `ι₁ = halt`, then by contravariance (1) asks for rows `ρ̄` with `{r : regs(⟦ῑ⟧), k : …} ≤ {r : regs(ρ̄)}`. The registers will do. The
  derivation is finished.

* If `ι₁ = [ᾱ]⟨ν̄⟩`, then (1) asks for rows `ρ̄` with

  ```
  {r : regs(⟦ῑ⟧), k : {x : L̄}}  ≤  {r : regs(ρ̄), k : {x : ¬S(ν̄)}}
  ```

  Again `ρ̄` becomes the registers, which are thereby substituted into `S(ν̄)`. This gives the encoding of the next state, `S(ν̄σ)`. What is
  left is `L̄ ≤ ¬S(ν̄σ)`, and by contravariance `S(ν̄σ) ≤ L`: the question we started with, for the next state.

The component `s` is there so that `L` can speak of its own negation. Without recursive signatures, a state has to carry it along.

So a halting run gives a derivation, with two uses of (Fct) for each step of the machine. A machine that runs forever leads the
checker around forever.

### 4.4 From derivations to runs

For undecidability we also need the converse: from *any* derivation of `S(ῑ) ≤ L`, we must recover a halting run. The argument of §4.3
is almost a proof, by induction on the derivation. In Lillibridge's calculus it is one, because there a transparent component matches
only an equal one, so the choice of `ρ̄` is forced. The same holds if we ask in (Row) that the two rows are equal, and we have
mechanized that version first.

Our rule (Row) asks for less: that each row is a subtype of the other. A row can then be stored as `⟦ῑ⟧` and taken out as something that is
merely *equivalent*. An equivalent row may bind other variables, in another number, and has its own derivations. So the subproblem
that we reach is not `S(ν̄σ) ≤ L` but `X ≤ L`, for some `X` equivalent to `S(ν̄σ)`. We can get back to `S(ν̄σ)` by transitivity. But
composing two derivations may give one that is larger than both, and the induction breaks down.

The way out is to count only what matters. The *cost* of a derivation is the number of nested uses of (Fct) in it that choose, for a
row variable, a row *with content*: one that has a field, or a variable from outside the rule. Uses that match variables with variables, or put
the empty row, are free.

**Lemma 4.2.** (i) Substitution does not increase the cost. (ii) If `Σ₁ ≤ Σ₂` has cost `c₁` and `Σ₂ ≤ Σ₃` has cost `c₂`, then `Σ₁ ≤ Σ₃` has a
derivation of cost at most `c₁ + c₂`.

**Lemma 4.3 (equivalence is free).** Let `Σ` be the encoding of a state, or `L̄`. If `Σ ≤ Σ'` and `Σ' ≤ Σ` for a well-formed `Σ'`, then both have
derivations of cost 0.

The first lemma is a routine induction. The second is the heart of the proof. The encoding has a property that makes it true: every
variable that a functor binds is stored in a component of its parameter. When two such functors are subtypes of each other, the
stored variables must be matched with each other, one to one. A variable that `Σ'` binds in addition is matched with nothing. Whatever a derivation chose for
it, the empty row does as well, and that is free.

With these, replacing `X` by `S(ν̄σ)` costs nothing. A step of the machine does cost something, since it puts the program, a row with a
field, for a variable. So the cost decreases with every step, and the induction goes through.

**Theorem 4.4.** A rowing machine `ῑ` halts if and only if `S(ῑ) ≤ L` holds without the condition that rows are plain.

**Corollary 4.5.** Without that condition, subtyping of well-formed signatures is undecidable.

### 4.5 What the proof uses, and what it does not

The encoding uses structures, row components, and functors whose result is `{}`. It contains no value and no abstract type, and all lacks
constraints in it are empty. So the problem does not come from the interaction of rows with ML's abstract types. It is there as soon
as signatures can quantify over rows and rows can contain functors that do the same.

This tells us what to restrict. F-ing modules avoid the problem because a type variable never stands for a signature. 1ML draws the line
between small and large types. Pierce, at the end of his paper on F<:, names a fragment that is "stratified into universes", where bounds live
below the types they bound. We do the same for rows, with just two layers.

---

## Notes for authors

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
