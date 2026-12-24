# Section 2, first draft: rows by example

*2026-12-24. Follows `paper-intro.md`. Every accepted and every rejected program is a test; the table at the end says where.*

---

## 2. Rows by example

This section introduces the language through small programs. Signatures are F-ing's, with two additions: a signature may end
in a row variable, `..ρ`, and a functor may bind row variables, in square brackets before its parameter.

### 2.1 Passing the rest through

`Timed` from the introduction, with a row:

```
functor Timed [ρ # {serve}] (H : sig val serve : req → resp; ..ρ end) =
  struct val serve = fun r ⇒ time (fun () ⇒ H.serve r) end // H
```

The operator `//` is override: the result has the components of both sides, and where both have one, the left side wins. So
the result has the new `serve` and the rest of `H`, and its signature is inferred: `sig val serve : req → resp; ..ρ end`.

Rows are not written at applications. For `Timed My`, the checker matches `My` against the parameter and takes for `ρ` what
the parameter does not name: the *exact remainder*, here `metrics : int`. There is nothing to guess.

**Types pass through too.** In the next functor the named part has an abstract type, and the rest may mention it:

```
functor Cached [ρ # {data, getWeatherData, flush}]
    (X : sig type data; val getWeatherData : loc → day → data; ..ρ end) =
  (X − getWeatherData) + struct
    val getWeatherData = memoise X.getWeatherData
    val flush = …
  end

structure W :> WEATHER = …          (* data, wind and temp, each with a query *)
structure C = Cached W
```

`C` has the types `wind` and `temp`, with their queries. `C.wind` *is* `W.wind`, so values can go from one module to the
other. Nothing has to be said for that, no `with type wind = W.wind`. It follows from the representation (§3): the
abstract types of `W` are variables in the context, and `ρ` stands for components that mention them.

### 2.2 What must not be there

`ρ # {serve}` is a *lacks constraint*. It says that the rest has no second `serve`. A functor that adds a component must
exclude it as well:

```
functor Counted [ρ # {serve, count}] (H : sig val serve : req → resp; ..ρ end) =
  H + struct val count = … end

structure A = Counted My
structure B = Counted A              (* rejected: A has a count *)
structure B = Counted (A − count)    (* accepted *)
```

The operator `+` joins modules with disjoint components. With `include` in OCaml, the second `count` would silently replace the
first. Here the programmer says which one should go. (Our calculus applies functors to named modules only, so the last line
stands for two.)

Constraints are part of signatures, and this has a price. Recall that a `MIDDLEWARE` takes *any* handler, `[ρ # {serve}]`, and
returns one with the same rest. `Timed` has this signature. `Counted` does not, for two reasons: it refuses handlers with a
`count`, and it returns more than it got. So `Compose Counted Timed` is rejected, and a `Compose` for middlewares that add
components needs a signature that says what they add. Rows describe an unknown rest; they do not describe an unknown change.

### 2.3 Hiding the rest

In `SERVER`, the row is a component:

```
signature SERVER = sig
  row internal # {serve}
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end

structure Impl = struct
  row internal = sig val metrics : int; val trace : int end
  structure H = struct val serve = …; val metrics = …; val trace = … end
  functor Register (X : sig val serve : req → resp; val metrics : int; val trace : int end) = …
end

structure S :> SERVER = Impl
```

`row internal` plays the role that `type t` has for abstract types. It gives the row a name, so that signatures can refer to it,
and it tells the checker what to hide: matching finds the row there, as F-ing finds a type at `type t`. For a client of `S`:

```
structure T = Compose Timed Logged S.H
S.Register T                                        (* accepted *)
T.metrics                                           (* rejected: internal is abstract *)
S.Register (struct val serve = … end)               (* rejected: it lacks internal *)
T + struct val metrics = 0 end                      (* rejected: internal may have a metrics *)
```

The last line shows a lacks constraint protecting an abstraction. The rejection does not reveal that there *is* a
`metrics`: it would be the same if there were none.

As with types, a signature can be made transparent afterwards: `SERVER where row internal = sig val metrics : int; val trace : int
end` lets clients read both. And as with types, sealing is generative. If a functor returns a sealed server, each application
gives a new `internal`, and the handlers of one server cannot be registered with another.

### 2.4 Three functors from OCaml libraries

We searched 27 OCaml projects for functors that lose components. The following three are cut down to our core language; for
the first two, the tests also check that the component is lost without a row.

*cohttp* has an example program that turns a read-only store into one with index pages,
`Generated_index (KV : Mirage_kv.RO) : Mirage_kv.RO with type t = KV.t`. Its argument `Dir` also has a `connect`. The result does
not, so the program serves `Generated_index (Dir)` and calls `Dir.connect`. With a row, `connect` is in the result, at a type
that fits its `get`.

*Core* adds serialization to modules of Base with `Identifiable.Extend`, whose result has the components its signature names.
`Core.Char` therefore applies it to `Base.Char` and includes `Base.Char` a second time. This is the idiom of the introduction, and
it works; with a row, the functor returns the whole.

*Base* passes a module through `Make_let_syntax` unchanged. One of the functor's parameters, `Intf : sig module type S end`, is
there only to name the signature of that module. This is a row variable, written by hand.

None of the three needs more than the features shown so far.

### 2.5 When an annotation is needed

A module may contain functors, and so may a row. Take a handler that carries a middleware:

```
signature CARRY = sig
  val serve : req → resp
  functor M : MIDDLEWARE
end
```

`Timed` can be *applied* to such a module, and `M` survives. But is `Timed` a functor from `CARRY` to `CARRY`? Its row would have to
stand for `M : MIDDLEWARE`, a component whose signature binds a row itself. By default we reject this:

```
functor F (H : CARRY) : CARRY = Timed H             (* accepted *)
Timed :> (H : CARRY) → CARRY                        (* rejected *)
```

If rows could stand for such components wherever signatures are compared, checking would be undecidable (§4). An annotation on
the row, a *level*, allows it: with `[ρ # {serve} @ 1]` in `Timed`, the second line is accepted. The first line shows that
the functor can also be eta-expanded instead. We found no program in the 27 projects that needs either.

---

## Notes for authors

**Where the examples are tested**

| Example | Test |
|---|---|
| `Timed`, `Compose`, `Counted`, `CARRY` | `RealExamplesTests.lean`, "The paper's running example" and below |
| `Cached` | `ExamplesTests.lean`, Example 1 |
| `SERVER`, `where row`, generativity | `Source2Tests.lean`, stage 2b |
| Library functors | `RealExamplesTests.lean` |

**Notation.** `time`, `memoise` and `count`'s body stand for effects that the core language lacks; the tests use pure stand-ins.
`Compose Timed Logged S.H` is three applications to named modules in the tests, and the result is a component.

**Open**
* `Counted` weakens the story of `Compose`. It is said here, and in one sentence at the end of §1. A row *function* (`ρ ↦ ρ + count`) would be
  needed to type it; that is not planned.
* The signature algebra (`+`, `−`, `//`) appears as it is used. `where type`, `with` and `\/` are left out.
* About 1,200 words with code; three pages were planned.
