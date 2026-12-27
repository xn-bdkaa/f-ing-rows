import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "Type Inference" =>

In [1ML](https://people.mpi-sws.org/~rossberg/1ml/), modules are records and functors are functions. So a function on modules can be written
without a signature:

```
withTotal = fun x => {include x; total = x.show (x.new) + x.rate}
```

Its result should keep everything else that `x` had, abstract types included. 1ML's inference cannot
say so. It is incomplete: some programs have several types and no best one. Rossberg names row
polymorphism as the real solution, and leaves it as future work.

*Does it work?* Rows alone are not enough. With a few rules on where fields are dropped and added,
every typable program has a best type. This page is about a second language, smaller than 1ML and
separate from the calculus of the other pages.

# Why rows alone are not enough

```
h    : ({b : int} → int) → int
both = fun x => {y = h x; z = x}
```

`h` wants a function on records with a `b`. By subtyping, a function on `{}` will do. If `x` has the type
`{} → int`, then `z` can be applied to `{}`. If it has the type `{b : int} → int`, then `both` accepts
functions that need `b`. No type allows both, with or without rows: a rest says "and other
fields", and what is needed here is "`b`, or nothing".

:::more "Four more programs without a best type"
- *Adding a field that may be there already.* Is it added or replaced? This is known since Wand's
  first system of rows (Ohori, in Wand's corrigendum, 1988).
- *Names from an unknown record.* After `include x`, is `y` the outer one, or `x`'s?
- *A rest that is not all of the rest.* If it may leave a field out, a functor's result has
  several types and no best one. This is proved as well (`no_best_drop`).
- *An open type next to a hidden one* (Dreyer and Blume, 2007). A functor makes an abstract type, and
  leaves the type of a value undetermined. A caller may want the second to be the first.
:::

# The rules

- Fields are dropped only where a type is written, and there only in records and in what functions
  return.
- Adding is not replacing: `{include x; l = e}` needs an `x` without `l`, and
  `{include x without l; l = e}` needs one with it.
- `include` brings names into scope only if the type is written.
- A rest is all of the rest.
- If a rest is declared to lack a field, passing that field is an error.
- A field that holds a value has its most general type.

In our modified copy of the 1ML prototype, Rossberg's prelude, examples and tests run unchanged under
these rules. Of our own 46 small programs with rows, 33 run as they are, and 11 more after a small change,
mostly the word `without`.

# Results

The language has modules as records, abstract types, signatures with a rest, functors as values,
polymorphic `let` and references. What is marked "proved" is proved in Lean, without `sorry`.

:::claim "proved" "Every typable program has a principal type"
The proof overlays _all_ types of a program, an idea of Cousot's (1997), and shows directly, without unification, that every
instance of the overlay is a type of it. `principalTypesF`.
:::

:::claim "proved" "An algorithm finds it, and always stops"
So it is decidable whether a program has a type. The answer comes with a proof that it is right and
complete. `infer_stops`, `principal_some`, `principal_none`. Signatures may mention only abstract types that they
declare.
:::

:::claim "proved" "The type of a functor is found once"
A signature that is right where the functor is defined is right at every later call, also when
hidden types become known. So a call does not look at the body again. `right_once`.

A second algorithm uses this: `fast_some`, `fast_none`. In a chain of functors where each calls the one before
twice, the unknowns grow by four per functor, and no longer fourfold. The running time still grows about threefold
with every `let`. It is a proof of concept, not a compiler.
:::

:::claim "proved" "Typable programs do not go wrong, also with references"
`run_safe`. Only values are polymorphic, as in ML. For programs without references and marked rests, a client's typing
holds for any choice of values behind an abstract type: `safe`.
:::

:::claim "tested" "The prototype"
Our copy of the 1ML prototype has its own inference for a larger language. It is tested, not verified.
:::

:::claim "open" "The rest of 1ML"
Recursive types and sums are not covered. Type constructors such as `type t a b` are, and so are
polymorphic values in signatures, such as `id : 'a => a -> a`, and a signature can name the rest of an earlier parameter, `{...X}`. Pure functors are written with hidden type constructors (`pure_call`);
as in most ML systems, this can share types that should be different. A rest
that is marked may hold all of these; checking the definition of a functor is then still enough for all its calls: `call_ok`. Inference
always stops, also with these. An inferred type cannot
contain a functor. Rests that are not marked stand for ordinary fields only.
:::

# More

The [paper draft](https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/inference-paper.md) has the rules, the
proofs in outline, and related work. The
[notes](https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/inference.md) have the details. The Lean files are in
[OneML](https://github.com/xn-bdkaa/f-ing-rows/tree/main/OneML), and
[ExamplesPrincipal.lean](https://github.com/xn-bdkaa/f-ing-rows/blob/main/OneML/ExamplesPrincipal.lean) has small programs with their
types.
