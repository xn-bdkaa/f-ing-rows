# Is this useful? Evidence from OCaml code

2026-12-23. Question: do real functors lose components that a row would keep, and does any code need levels?
Source: 27 OCaml projects from GitHub at their current head (list below), searched with regular expressions
and then read where quoted. About 2,050 functor definitions, tests of the projects included.

## Short answer

* **Rows: yes.** There are clear cases in widely used libraries, and one place where Base passes a signature by
  hand because OCaml has no rows.
* **Levels above 0: no evidence.** Nothing found needs a row that contains row-polymorphic functors. This agrees
  with Blaudeau's experience with abstract signatures (below).

## Cases, read in the source

**Core: `Identifiable.Extend (M : Base.Identifiable.S) (B : …) : S with type t := M.t …`.** It adds binary
serialization to a module of Base. Its result has the components of `S` only, so what else `Base.Char` offers is
gone. `char.ml`, `bool.ml`, `unit.ml` and `sign.ml` therefore include `Base.Char` (`Base.Bool`, …) again beside
the application. The scan finds 11 files of this form. `Info.Extend (Base.Error)` in `error.ml` is alike. In
`char.ml` a comment gives a second reason: the second `include` puts back Base's own comparison functions over the
functor's. So this is about overriding too.

**cohttp-mirage: `Generated_index (KV : Mirage_kv.RO) : Mirage_kv.RO with type t = KV.t`** (`static_server.ml`,
an example program). It overrides `get` and `exists` and includes the rest. The argument `Dir` also has `connect`;
the result does not, so the program calls `Dir.connect` and serves `Store = Generated_index (Dir)`.

**Base: `Make_let_syntax (X : …) (Intf : sig module type S end) (Impl : Intf.S)`** (`applicative.ml`; Bonsai has
the same shape). `Intf` is there only to name the signature of `Impl`, which is passed through unchanged. That is
a row variable without named fields, written with an abstract module type.

**Irmin: `Info.Make (I : Irmin.Info.S) : sig include Irmin.Info.S with type t = I.t  val v : … end`**
(`unix/info.ml`). It replaces `v` and keeps the rest of the *named* signature. Whether an argument with more
components occurs was not checked.

The first three run on our elaborator, cut down to our core language: with a row, and as in OCaml, where the
component is missing (`RealExamplesTests.lean`).

## Counts

| | matches |
|---|---|
| Functors whose body includes a parameter | about 230 |
| Files with both `include F (X)` and `include X`, counted per pair | 406 |

These are upper bounds for interest, not losses. Most of the 406 follow an idiom, `include T  include
Comparable.Make (T)`: the functor returns only what is new and the caller puts the two together. That idiom
works well. A row would let the functor return the whole, which is a matter of taste there, and OCaml's
idiom has an advantage: it needs no lacks constraint.

## What `include functor` already does (2026-12-24)

Jane Street's compiler has `include functor F`: apply `F` to the structure so far and include the result. Its RFC reports
more than 30,000 uses there. In plain OCaml it is `include X  include F (X)`. We ran small programs on OCaml 5.5.2:

| | At the call site, without rows |
|---|---|
| Add components, keep the rest | works |
| Replace a value, a type or a submodule, keep the rest | **works**: the later `include` wins. In the other order the old component stays, without a warning |
| A functor over functors, `Twice (L) (K) = L (L (K))`, applied to a module with more components | they are lost: `Unbound value Store.connect`. The caller can include the argument again, at every use |
| Hide which components sit next to a named one: `sig val serve : …  include INTERNAL end`, `INTERNAL` abstract | rejected: "This module type is not a signature". A submodule `I : INTERNAL` works, with the signature passed by hand to every wrapper |

So rows are not needed to add or replace once. They are for functors whose *own result* is the whole module, so that it can
be built on, and for hiding components beside named ones. `Twice` with a row is in `RealExamplesTests.lean`.
Blaudeau's thesis (p. 158) names the same workarounds for lost fields and calls them not satisfactory.

## Levels

A level above 0 is needed only when two signatures are compared (sealing, or passing a functor) and a row stands
for something that contains a row-polymorphic functor. The nearest thing in OCaml is an abstract module type
instantiated by a signature that itself contains one. Outside tests, abstract module types occur in two of
the 27 projects, Base and Bonsai, always in the `Make_let_syntax` pattern, and that needs level 0.

Blaudeau reports the same for abstract signatures: levels above "simple" ones were considered, and "we have found
no example where this was useful" (*Rethinking OCaml abstract signatures*, 2023). His simple signatures correspond
to our level 0: abstract types are allowed, abstraction over signatures is not.

*Consequence.* Level 0, which is what a row without an annotation has, is enough for everything seen. Higher
levels cost the user nothing when unused, but they should not be presented as a feature people asked for.

## What this does not show

* Our core language lacks polymorphic values, type constructors (`'a t`) and applicative functors. The functors
  in Core and Base use the first two all over, so the originals cannot be written in it yet.
* Code that would exist if OCaml had rows cannot be found by searching OCaml code. That holds for levels too.
* Regular expressions miss multi-line forms and count some things twice. Jane Street's libraries weigh heavily.

## Projects

albatross f91f0a04ae, async_kernel 4d06baffae, base 49a861eb32, bonsai 3a02b5736f, core c1742bb207,
core_kernel 2fdd8588ca, core_unix 1a413eef89, digestif 0763b5e48c, dune 04986b758f, hardcaml d9da179ea1,
incremental 371fc83a75, infer 7ee03f1d08, irmin 25e1fa603b, js_of_ocaml 02e4c8c735, lwt 6c169de1b2,
miou 956ff22e91, mirage-crypto 53e8e32572, mirage-tcpip 6147c0c80c, ocaml 5717bece7a, ocaml-cohttp 7bc3b05f5c,
ocaml-conduit cb1e6cfed4, ocaml-containers 89c581be0f, ocaml-dns a51d0baf6c, ocaml-git 3bbb5741a9,
ocamlgraph e60167ec67, rocq 9d4a737ab0, saturn 50d8d9d0a9.
