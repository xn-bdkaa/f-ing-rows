import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "F-ing Rows" =>

In ML, a functor's result has the components its signature names. Whatever else its argument had is
gone. F-ing Rows adds row variables to ML signatures, so that a functor can keep what it does
not name.

# The problem

An example program of cohttp wraps a read-only file store, to generate index pages:

```
module Generated_index (KV : Mirage_kv.RO)
  : Mirage_kv.RO with type t = KV.t

module Store = Generated_index (Dir)
```

`Dir` can `connect`. `Store` cannot, so the program serves `Store` but has to call `Dir.connect`.

With a row variable `ρ`, the functor names what it needs and `..ρ` stands for the rest:

```
functor Generated_index [ρ # {t, get, exists, list}]
    (KV : sig type t; val get : …; val exists : …; val list : …;
              ..ρ end)
  = struct val get = …; val exists = … end // KV
```

Now `Store.connect` is there, and works with `Store.get`.

:::more "The same problem in Jane Street's Core and Base"
*Core puts the lost components back by hand.* `Identifiable.Extend` adds binary serialization to a
module of Base and returns only what its signature names. So `Core.Char` applies it to `Base.Char`
and then includes `Base.Char` once more (which also restores Base's comparison functions).
A text search finds 11 files of this form; we read four.

*Base writes a row variable by hand.* `Make_let_syntax` passes its last argument through unchanged,
and takes one more module only to name that argument's signature:

```
module Make_let_syntax
    (X : For_let_syntax)
    (Intf : sig module type S end)
    (Impl : Intf.S) : …
```

Versions of all three functors, simplified to our small core language, are tests of the Lean
elaborator. Many OCaml functors return only the new components on purpose, and that works well
without rows.
:::

# Why not include the rest by hand?

Often that is enough. `include Dir  include Generated_index (Dir)` adds or replaces components and
keeps the others, and Jane Street's `include functor` makes it shorter. It stops working in two
places.

*A functor that returns the whole module.* By hand, the caller puts the module together, at every
use. A functor that builds on other functors cannot do it, because it does not know what is missing:

```
functor Twice (L : LAYER) (K : RO) = L (L K)

Twice Generated_index Dir      (* connect is lost, whatever L does *)
```

With `..ρ` in `LAYER` and in `K`, `connect` survives both layers.

*Hiding components beside named ones.* A library may want to say "a handler has `serve`, and more
that you may not see". In OCaml, an abstract module type cannot be included next to `serve`:

```
module H : sig val serve : req → resp  include INTERNAL end
(* OCaml: This module type is not a signature *)
```

With rows it is `sig val serve : req → resp; ..internal end`: clients can wrap a handler and hand it
back, without seeing the rest.

:::more "What we ran"
The OCaml programs on OCaml 5.5.2, with `include X  include F (X)` for `include functor F`. In
OCaml, the hidden part can go in a submodule of its own, if every wrapper takes its signature as an
extra argument. The row versions are tests of the Lean elaborator.
:::

# The answer

- A functor can pass through components it does not know: `∀ρ`.
- A signature can hide _which_ components exist, while the implementation still uses them: `∃ρ`.
- ML's abstract types work as before, also inside a row.

It is an extension of F-ing modules (Rossberg, Russo, Dreyer) and elaborates to plain System Fω. To
our knowledge, no published system lets ML signatures with abstract types have row variables. (Aponte used rows
to _check_ modules in 1993; programs could not name the rest.)

# What is known about it

Machine-checked in Lean 4: accepted programs have well-typed translations, checking always
terminates, and hidden types and rows cannot be observed. One restriction makes checking
terminate: when signatures are compared, a row may not contain row-polymorphic functors, unless
annotated. Without any such restriction, subtyping is undecidable.

The main limits: the checker may reject programs that the specification allows, and the core
language is small, without polymorphic values or type constructors. This is a calculus with an
executable checker, not yet a language to write programs in. Also, one row stands for one choice of
types: two modules with different abstract types need two rows.

# Rows and type inference

Rows have a second use. In Rossberg's 1ML, where modules are records, they were suggested as the way to
make type inference complete. We tried: rows alone do not do it, but with six rules about dropping
and adding fields, every typable program has a best type, and an algorithm finds it. This is proved in Lean,
for a separate and smaller language than 1ML. See [Type inference](inference/).

# Read on

- [Tour](tour/): what rows do, in five examples.
- [Calculus](semantics/): the grammar and the rules, on one page.
- [Results](results/): what is proved, what is only tested, and what is open.
- [Type inference](inference/): modules as records, without written signatures.
- [Papers](papers/): two drafts, with the rules, the proofs in outline, and related work.
- [Related work](related/): the closest systems.
- [Source](https://github.com/xn-bdkaa/f-ing-rows): the Lean development and the design notes.
