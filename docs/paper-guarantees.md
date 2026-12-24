# Section 7, first draft: what programs can rely on

*2026-12-24. Follows `paper-checking.md`.*

---

## 7. What programs can rely on

The previous sections say which programs are accepted. This one says what accepted programs do. Everything follows from one tool, a
logical relation for the target language (§7.1). It gives that closed modules evaluate to a value, that clients cannot see what a signature hides
(§7.2), and that the checker's choice of rows has no effect on the result (§7.3). Finally, programs without rows mean what they mean in F-ing
modules (§7.4).

### 7.1 The logical relation

The target is System F with records and existential types, so the relation is the usual one, after Reynolds. For each type it says which pairs of
closed values are *related*. At `int`, equal numbers. At `A → B`, functions that take related arguments to related results. At `∀α. A`, values
whose instances are related *whatever relation is chosen for `α`*. At `∃α. A`, packages for which *some* relation for `α` makes the contents
related. Two terms are related if they evaluate to related values.

**Theorem 7.1 (fundamental).** Every well-typed closed term is related to itself.

Rows need no addition. A row variable is translated to a type variable, so a relation for it is a relation between the values of the tail, the
records that hold the rest. That is why translating a tail to one field `•` pays off here: the relation can treat the hidden components as one
unknown value.

Since related terms evaluate, we get:

**Corollary 7.2.** Every closed module that the elaborator accepts evaluates to a value.

### 7.2 Hidden components cannot be observed

A *client* of a signature `Ξ` is a term of type `int` with one free variable, of type `⟦Ξ⟧`.

**Theorem 7.3 (abstraction).** Let the elaborator accept two closed modules at the same signature `Ξ`, and let their terms be related at `⟦Ξ⟧`. Then
every client evaluates to the same number with both.

For abstract types this is well known: one can replace the representation of a type if the operations respect a relation between the two. For
modules with applicative functors and sealing it was shown by Crary, in a stronger form, for all contexts. For abstract rows it says that one
can change *which components a module has*, if they are hidden. The simplest case is a signature `∃ρ # {a}. {a : [int], ..ρ}` with these
two implementations:

```
{ a = 7 }                hiding the empty row
{ a = 7, b = 3 }         hiding b : int
```

To relate them, we choose for `ρ` the relation that contains one pair, `{}` and `{b = 3}`. Clients cannot tell them apart.

A server can hence add a counter to its handlers, or remove one, without its clients noticing. The clients may still wrap the
handlers and hand them back (§2.3).

### 7.3 The checker's choice does not matter

Subtyping turns into functions that rebuild modules (§3.4), and these depend on the rows that were chosen. Take `Timed`, compared with
`(H : sig val serve : …; val metrics : int end) → HANDLER`. The row can be `metrics : int`, or empty. In the first case `Timed` gets the
`metrics` and passes it through, and it is dropped afterwards. In the second case it is dropped before. The two functions are different
terms. They should do the same.

If they did not, the meaning of a program would depend on the search of §6, and a better checker could change what programs do. The property is
called *coherence*.

It holds because a functor cannot look into its row. By Theorem 7.1, `Timed` takes related handlers to related results *for any relation on
`ρ`*. So we choose one that relates a rest that has `metrics` to the rest that lacks it. The proof has two parts. First, for signatures
that bind nothing inside, the functions for subtyping are *conversions*: they keep every component that both sides have. Second, we
choose for `ρ` the relation "both are converted from related records", which exists for any two rows that a comparison
allows. If the result hides rows as well, the same is done there.

We call types and rows for the variables of a comparison a *choice* if they satisfy the premises of (Fct) or (Abs), and the rows bind
nothing inside.

**Theorem 7.4 (coherence for sealing).** Let `∃κ̄. Σ ≤ ∃κ̄'. Σ'` satisfy the conditions of Theorem 6.2. Then the function that the checker builds and
the function for any other choice take related modules to related modules.

**Theorem 7.5 (coherence for functors).** The same holds for functors, under the conditions of Theorem 6.3, part 1.

`SERVER` names the row that it hides, by its component `row internal`, and such components are excluded in Theorem 6.2. For them we have:

**Theorem 7.6 (named rows).** Theorem 7.4 also holds if `Σ` and `Σ'` have row components, when the exact remainder satisfies (Abs).

In that case the exact remainder is what the checker takes. This covers sealing with `SERVER`. A value of a row component carries no
data, but the proof is not trivial: with one choice the value is passed on, with another it is replaced by a dummy. The two are related because
rows that are stored in a component can be converted into each other (rule (Row)).

By Theorem 7.3, no client can tell the difference.

Neither theorem has a condition on what the checker finds. This takes two further facts. The rows that the checker chooses bind nothing inside, although
other rows might be possible: each of the three candidates of §6.1 is made of pieces of the given signatures. And the types of all choices
are the same, because they are found at type components.

The conditions leave out polymorphic functors inside the signatures, signature components, and a functor whose result hides rows and either names
them or uses them inside functors, such as a functor that returns a `SERVER`. For cases inside and outside of the theorems we ran a test: for 476 comparisons with more than one possible row, we applied the functions for all of them to the same arguments. In 8,128 runs
there was no difference.

### 7.4 Programs without rows

A language extension should leave old programs alone. We wrote down the rules of F-ing modules for a fragment: paths, structures, signatures, `include`,
generative functors, sealing and `where type`, with types of the base kind and a simply typed core.

**Theorem 7.7 (conservativity).** A closed module of the fragment, without rows, is accepted by our elaborator with signature `Ξ` if and only if the
rules of F-ing give it `Ξ`.

The rules are our transcription of the paper. The theorem says nothing about higher kinds, applicative functors or first-class modules, which we
do not have.

---

## Notes for authors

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
