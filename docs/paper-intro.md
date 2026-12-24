# Introduction, first draft

*2026-12-24. For `paper-outline.md`, §1. Notes for authors are at the end. The programs are tests: the row versions in
`RealExamplesTests.lean` ("The paper's running example"), the OCaml ones were run on OCaml 5.5.2.*

---

## 1. Introduction

A functor in ML says what it needs from its argument, and accepts any module that has it. What it says is also all it
remembers. Consider middleware for a web server. A handler answers requests, and a middleware wraps a handler:

```
module type HANDLER = sig val serve : req → resp end

module Timed (H : HANDLER) = struct
  include H
  let serve r = time (fun () → H.serve r)
end
```

Suppose that our handler `My` also has a component `metrics`. `Timed (My)` does not. Inside the functor, `H` has the
signature `HANDLER`, so `include H` includes `serve` and nothing else.

OCaml programmers know what to do: include the argument again where the functor is applied.

```
module A = struct include My  include Timed (My) end
```

`A` has the new `serve` and the old `metrics`. The idiom is common enough that Jane Street's compiler has a construct for
it, `include functor`, with more than 30,000 reported uses [RFC]. It is a good idiom, and for one functor applied to one
known module we have nothing to add. But it repairs the loss from outside the functor, and that fails in two situations.

**Functors that build on functors.** Here is the composition of two middlewares:

```
module Compose (F : MIDDLEWARE) (G : MIDDLEWARE) (H : HANDLER) = F (G (H))
```

`Compose (Timed) (Logged) (My)` has no `metrics`. `Compose` cannot put it back, since it does not know that there is
anything to put back. Every caller has to, at every use, and so does every functor built on `Compose`.

**Hidden components.** Suppose that the server gives out handlers which carry some state besides `serve`, and later takes
them back, wrapped or not. Clients should not see that state, or make it up. An ML signature can hide what a *type* is. But
to hide a *component* is to forget it, and then the server cannot get it back. OCaml's abstract module types can hide a whole
signature, but then clients cannot use `serve` either. What we would like to write, a signature with `serve` and an unknown
rest, is an error: an abstract module type cannot be included in a signature.

Both problems have the same cause. ML signatures have no way to talk about *the other components*.

**Rows.** For records there is a well-known answer, row polymorphism [Wand; Rémy]: a record type may end in a variable that
stands for the remaining fields. This paper brings it to ML signatures. With rows, middleware is

```
signature MIDDLEWARE =
  [ρ # {serve}] (H : sig val serve : req → resp; ..ρ end)
              → sig val serve : req → resp; ..ρ end
```

where `..ρ` stands for whatever else the handler has, and `ρ # {serve}` says that this does not include another `serve`.
`Compose` is written as before. When it is applied to `My`, `ρ` becomes `metrics : int`, and the result has it.

A functor is *universal* in the rest of its argument. An abstract signature can be *existential* in it:

```
signature SERVER = sig
  row internal # {serve}
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end
```

`row internal` is to components what `type t` is to types. A client of `S :> SERVER` can apply `Compose Timed Logged` to
`S.H` and register the result, because `internal` has passed through both layers. It can neither read the internals nor
register a handler that lacks them.

**Why this is not just records.** Signatures differ from record types in having abstract types, and their subtyping
*instantiates* them: a signature matches `sig type t … end` if some type can be found for `t`. We build on F-ing modules
[Rossberg, Russo, Dreyer], where a signature is a record type under quantifiers and fields do not depend on each other. That
makes it easy to say what a row of components is, and abstract types keep their identity when they pass through one. The
difficulty is elsewhere. In F-ing modules, matching never instantiates a variable with a signature, and decidability relies
on that. A row variable is instantiated with components, and components can be functors, with row variables of their own.

The consequence is not surprising after Harper and Lillibridge's work on translucent sums: subtyping becomes undecidable. We
prove it for rows. The remedy also has precedents, in a remark of Pierce's
on universes for System F<:, in 1ML's small types, in Blaudeau's simple abstract signatures, and in
restricted forms of System F<: [Mackay et al.]: say what a variable may stand for. When signatures are compared, our rows may
not contain components that bind rows themselves. Applying a functor is not restricted. In 27 OCaml projects we found no
program that this rule would hurt.

What does need work is finding the rows. Often a row is just what is left of the argument once the named components are
taken away. When two *functor signatures* are compared, or a result is sealed, there may be many candidates, and sometimes
neither the largest nor the smallest of them is allowed. Then a checker has to find one in between, and it should not matter which.

**Contributions.**

* A module language with rows of components, universal in functors and existential in signatures, together with abstract
  types. It elaborates into System F (§2, §3).
* A proof that subtyping is undecidable if rows may stand for anything (§4), and a simple restriction under which our
  checker and elaborator are total functions (§5). Appendix A generalizes it to a hierarchy of levels.
* The checker is sound. It is complete when every row is what is left of the argument. When rows have to be found, we prove
  completeness for signatures that bind nothing inside, up to a size limit in one case, and test it beyond (§6).
* Hidden types and rows cannot be observed by clients, and, again for signatures that bind nothing inside, neither can the
  checker's choice of a row (§7).
* On programs without rows the system accepts exactly what a fragment of F-ing modules accepts (§7).

All results are mechanized in Lean 4, except the undecidability of Pierce's rowing machines, which we cite. The checker and the
elaborator are the functions the theorems are about, and they run all examples of this paper (§8).

**What this is not.** The language is a calculus: functors are generative, and the core language has no polymorphism, so the
libraries that motivate us cannot be written in it as they are. Rows describe an unknown rest, not an unknown change: a middleware that adds a
component has a different signature from one that does not (§2.2). One row also stands for one choice of types. Two modules with
different abstract types cannot share it, though OCaml's abstract module types allow that; we discuss an extension in §10.

---

## Notes for authors

* **Checked by running:** every claim about OCaml in this text, and `Compose`, `Register` and both rejections in Lean.
  `include functor` itself was not run; we ran `include X  include F (X)`, which its RFC gives as its meaning.
* **Order of the argument.** The idiom comes first and is praised, because the reader knows it. `Cached` moves to §2.
* **§2 must repeat** that `Compose` in our calculus names its intermediate results, since functors are applied to named
  modules. The one-line version is for the reader.
* **To verify:** Wand and Rémy for rows; "neither the largest nor the smallest" against
  `MidTest` and `LevelLimit` in `D8ProbeTests.lean`; the wording "in F-ing, matching never instantiates a variable with a
  signature" against JFP 2014, §5 (Cor. 5.8, 5.9).
* **Length:** about 1,100 words with code, near the 2.5 pages planned.
