# Rows in the 1ML prototype: an experiment

This directory's parent is a modified copy of <https://github.com/rossberg/1ml> (commit 028859a, Apache-2.0,
by Andreas Rossberg). Modified: `compile`, `elab`, `env`, `erase`, `fomega`, `iL`, `lambda`, `lexer`, `main`,
`parser`, `sub`, `syntax`, `types`; added: `rows/`. The design is discussed in `docs/1ml.md`.

Question: does adding row variables to 1ML's record types repair type inference where width
subtyping breaks it? Nothing here is proved. Every accepted case also passes the prototype's
own check of the generated target program (`-c`).

## Running

    rows/build.sh                      # OCaml from nix
    rows/run.sh ./1ml -c               # cases.txt: accepted or the error
    rows/values.sh ./1ml               # values.txt: computed results

Cases named `bad_*` must be rejected. To compare with the original, build it from the commit that
vendors it and pass the binary to `run.sh`.

## Design

* A record type may end in a rest, `{a : int | r}`. `r` has kind `Row\{a}`: small fields only, never `a`.
* `x.a` with `x` unknown gives `{a : 'a | 'r}`; a second selection extends `'r`.
* `include x` with `x` unknown gives `{| 'r}`. Its fields are not in scope by name.
* Subtyping solves `'r` with exactly the fields left over. Fields `'r` must not contain are dropped.
  So `{include x; a = 1}` replaces a caller's `a`, with no "may be present" flags.
* A type that mentions a declared rest is large, so `type u` cannot hide it (`bad_hide`). Otherwise the same
  module could be sealed inside a functor and refused outside, once the rest is known to be large.
  Inferred rests may still be solved with a declared one; that is needed to infer `Log`.
* A rest that is only accepted, never returned, is not generalised: width subtyping covers it.
* Target: Fomega with a rest in record types, and one operation, "drop labels, add fields". Records
  carry labels at run time.

## Rests in signatures

* `{type t; v : t; ...}`: an unknown rest, introduced by the signature as `type t` introduces a type.
* `{serve : int -> int; ...X}`: these fields and the other fields of `X`.
* `... \ w`: the rest has no `w`, needed to add `w`. A caller's own `w` is dropped.
* Such a rest may hold large types (functors, polymorphic functions) if they bind no rest themselves.
* Rests are inferred when small and annotated when large, as 1ML already does for types.

With `MW = (X : {serve : int -> int; ...}) => {serve : int -> int; ...X}`, `Compose` checks against
`MW -> MW -> MW`, and unannotated middleware checks against `MW`. A functor that adds a field is not an `MW`.

## Pure functions

1ML makes a type hidden in the result of a pure function depend on the types of the argument. Doing the same for its rest rejected
ordinary functors, put large types where only small ones belong, and crashed when the result hid a rest. So:

* a hidden type depends on the argument's types only (`pure_hide`, `pure_set`). Nothing is lost: a type that mentions a declared rest
  cannot be hidden anyway;
* a pure function cannot hide a rest in its result (`bad_purer`); it can name one, `...X`.

## What does not work

| Case | Why |
|---|---|
| `ext_large`, `ext_functor` | A polymorphic function or functor in an *inferred* rest is a large type; inferred rests hold small types. Annotate. An ML-style `fun y => y` passes, because it is instantiated and generalised again. |
| `later_use` | `{include x; flush = 1}` settles that `x`'s rest has no `flush`; a later `x.flush` fails. The other order works. |
| `lost` | Same cause: returning `x` as well silently lacks the caller's `flush`. |
| `incl_names` | `{n = ..; include x}`: `x` might replace `n`. Rejected, since dropping would make the result depend on whether `x` is annotated. |
| two unknown includes | Needs two rests in one record. |
| `bad_nested` | A functor whose signature has a rest cannot itself be part of a rest (plain rows). |
| `bad_types2` | One rest cannot stand for modules with different abstract types. |

## Rules for complete inference (`-strict`)

`docs/inference.md` proposes rules under which every program should have a most general type. `1ml -strict` applies them:

    CASES=rows/strict.txt rows/run.sh ./1ml -c -strict
    FLAGS=-strict VALUES=rows/strict-values.txt rows/values.sh ./1ml

Open types in the body of a functor (`f = id id`) become functions of the parameters and new types in scope: `open_functor` and `close_functor` in
`elab.ml`. The target checker (`fomega.ml`) now remembers substitutions into types that are not known yet; before, it forgot them.

`{include x without l; ...}` leaves out a field that `x` must have. It also works without the flag.

## Bugs found in the original

* `elab.ml`, selection from an unknown record: the field was named `l` (the path) instead of `var.it`,
  so every such selection failed.
* `fomega.ml`, `force_typ`: projections of type tuples were not normalised, so using a field of the
  result of a polymorphic function could crash (`twice inc {n = 1}` then `.n`).
* `types.ml`, `extrude_typ`: unknowns inside a solution kept access to inner scopes, so a local abstract
  type could escape (`bad_escape`); the generated program was ill-typed.
* `sub.ml`: a polymorphic function could not be checked against a functor type with abstract types:
  its instance was chosen before they were in scope.
