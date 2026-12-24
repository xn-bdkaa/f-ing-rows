# One row, several abstract types: a design note

2026-12-24. **Decided (user): option A**, state the limit; C is future work. Nothing here is implemented or proved except where a test is named.

## The gap

A row variable stands for one list of components *with its types chosen*. So a library cannot put two modules with
different private types behind one hidden row (`ExamplesTests.lean`, "One row, two abstract types"):

```
sig row udp
    module U1 : sig ..udp end          U1.state = int
    module U2 : sig ..udp end          U2.state = bool      rejected
end
```

OCaml accepts the same with `module type UDP`, `module U1 : UDP`, `module U2 : UDP` (run on 5.5.2). Blaudeau's thesis (§4.5)
explains it: each occurrence of `UDP` gets its own abstract types ("flexroots").

## Options

| | A. Keep the limit | B. Flexroots, as in the thesis | C. Rows with declared type parameters |
|---|---|---|---|
| Source | no change | no change | `row udp (t)`, used as `..udp(t)` |
| A row variable is | a row | a function from *any* tuple of types to a row | a function from `n` types to a row |
| Target | System F, as now | Fω with kind polymorphism and kind tuples | Fω with kinds `Ωⁿ → Ω` |
| What the client learns | nothing | nothing | how many private types there are |
| Matching | as now | which types to abstract must be guessed unless a row component says so | given by the declaration; needs a row component as root |
| Proofs to redo | none | all of the target's metatheory | target with type functions; matching; coherence |

**A today.** Three ways around it:
* Two rows, `..r` and `..s`. Enough for functor parameters, and more general there.
* Name the type outside the row: `type t` next to `..udp`. Enough when only the *type* differs and the hidden components do
  not mention it.
* Wrap each module in a functor without arguments. Accepted (tested), but every application makes new types.

None gives the UDP library in full: hidden components that mention a private type, two implementations, and layers
`UDP → UDP` that work on both.

**C in the example.** The type gets a name next to the row, which is what our records with tails already allow:

```
sig row udp (t)
    module U1 : sig type t; ..udp(t) end
    module U2 : sig type t; ..udp(t) end
    functor Reliable (X : sig type t; ..udp(t) end) : sig type t = X.t; ..udp(t) end
end
```

The implementation gives `row udp (t) = sig val state : t; val send : t → string → unit end`.

*Why it should fit.* Parameters are core types, so levels should not change. `udp` is found at its row component and `t` at
`type t`, so no higher-order unification is needed.

*Where it does not.* Without a row component the solution is not unique: if the remainder is `{x : int}` and `t = int`,
then `ρ(t)` may be `{x : t}` or `{x : int}`. So `∀ρ(t)` in a functor would need a component `row r (t) = ..ρ(t)` in the
argument. Plain `∀ρ` with the exact remainder stays as it is.

## How much does it matter?

`usefulness.md`: abstract module types occur in 2 of 27 projects outside tests, always for one module used once. That
needs none of this. The UDP library is the thesis's illustration, not code we found. A reader who knows the thesis will
still ask.

## Recommendation

**A for the first paper, with the limit stated and C sketched as future work.** C needs type functions in the target.
Those are needed anyway for `'a t`, which the core language lacks and a 1ML-style language must have. Doing C then costs
little extra; doing it now means redoing finished proofs for a feature without a known use. B only gains that the number
of private types is hidden, and pays with a stronger target.
