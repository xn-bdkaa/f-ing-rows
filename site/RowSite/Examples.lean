import VersoBlog
open Verso Genre Blog

#doc (Page) "Examples" =>

Each example below runs on the Lean elaborator. The tests elaborate the program and type-check
the resulting System Fω term against its translated signature, or check that the program is
rejected. They live in `ExamplesTests.lean` and `Source2Tests.lean`.

The core types `loc`, `day`, `unit` and `string` are base types, and the implementations are
plain functions, because the core language has no effects.

# Caching a weather provider

A weather provider has three queries, each returning an abstract type:

```
signature WEATHER = sig
  type data; val getWeatherData : loc → day → data
  type wind; val getWind        : loc → day → wind
  type temp; val getTemp        : loc → day → temp
end
  ⟹  ∃δ ω θ. { data : [= δ], getWeatherData : [loc → day → δ],
               wind : [= ω], getWind : [loc → day → ω],
               temp : [= θ], getTemp : [loc → day → θ] }
```

A cache wraps one query, adds a `flush`, and should keep everything else:

```
functor Cached [ρ # {data, getWeatherData, flush}]
    (X : sig type data; val getWeatherData : loc → day → data; ..ρ end)
  = (X − getWeatherData) + struct
      val getWeatherData = memoise X.getWeatherData
      val flush = …
    end

  Cached : ∀δ ρ. ρ # {data, getWeatherData, flush} ⇒
             { data : [= δ], getWeatherData : [loc → day → δ], ..ρ }
           → { data : [= δ], getWeatherData : [loc → day → δ], flush : [unit → unit], ..ρ }
```

Applied to a sealed provider `W :> WEATHER`, the row variable `ρ` is instantiated with the
_exact remainder_ of `W`: the fields `Cached` does not name, `wind`, `getWind`, `temp` and
`getTemp`. What the tests check:

- `C = Cached W` has all seven components of `W`, plus `flush`. With width subtyping alone,
  as in F-ing, SML or OCaml, it could only have the two that `Cached` names.
- `C.wind` _is_ `W.wind`. The abstract type passes through `ρ` unchanged, so sharing is kept
  without any `where type`.
- `C` matches `WEATHER` again, so it can be sealed or passed to another functor that expects a
  provider.
- `Cached C` is _rejected_. The remainder of `C` now contains `flush`, which `ρ` must lack.
  `Cached (C − flush)` is accepted.

# Why the lacks constraint names the result's labels too

`Cached` adds `flush`, so its row variable must lack `flush`, even though the argument signature
does not mention it. An argument that already has a `flush` component is rejected, rather than
producing a record with `flush` twice:

```
structure W' = W + struct val flush = 0 end
structure D  = Cached W'                  (* rejected: the remainder has flush *)
structure D  = Cached (W' − flush)        (* accepted *)
```

# Sealing again makes fresh types

Sealing `C` with `WEATHER` matches its concrete signature against `WEATHER`'s existential, finds
the witnesses by lookup, and packs _fresh_ abstract types. So `C'.wind` is not `W.wind`, though
`C.wind` is. This is ordinary F-ing generativity: abstract types that flow through `ρ` are ordinary
variables of the context, and no new mechanism is needed.

# Subtyping between row-polymorphic functors

```
G₁ : ∀ρ.  ρ  # {a}    ⇒ { a : [int], ..ρ }            → { a : [int], ..ρ }
G₂ : ∀ρ'. ρ' # {a, b} ⇒ { a : [int], b : [int], ..ρ' } → { a : [int], b : [int], ..ρ' }
```

`G₁` can be used where `G₂` is expected. Matching `G₂`'s domain against `G₁`'s instantiates
`ρ` with `{ b : [int], ..ρ' }`, which lacks `{a}`. The converse fails: `G₂` needs a `b` that
callers of `G₁` need not provide, and it could only come from the rigid `ρ`.

# Adding logging

The module-level version of wrapping a Handle: add a method, keep the rest.

```
functor AddLogging [ρ # {run, log}] (X : sig val run : unit → unit; ..ρ end)
  = X + struct val log = fun (s : string) ⇒ … end
```

Applied to a module with `run` and further components (a value, an abstract type, a value of that
type), the result has all of them, with their types and their sharing, plus `log`. An argument
that already logs is rejected.

# Abstract rows: handlers with hidden internals

A server library hands out request handlers that carry internals it needs back later. Clients
wrap handlers with their own middleware, but must not see, use or forge the internals:

```
signature SERVER = sig
  row internal
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end
  ⟹  ∃ρ. ρ # {serve} ⇒ { H        : { serve : [req → resp], ..ρ },
                          Register : { serve : [req → resp], ..ρ } → {} }

functor Timed [σ # {serve}] (X : sig val serve : req → resp; ..σ end)
  = X with struct val serve = fun r ⇒ time (fun () ⇒ X.serve r) end

structure T = Timed S.H        (* σ := ρ: the remainder of S.H is the abstract row *)
S.Register T                   (* accepted: T has exactly S's internals *)
```

The tests (with a pass-through middleware) check that wrapping and registering work, and that a
client cannot read the internals, add a component that might clash with them, or forge a handler
from a plain `{serve}` record. Two sealings of the same implementation give different abstract
rows, so one library's handler cannot be registered with another. `SERVER where row internal =
…` makes the row transparent again.

# Override is not `where type`

```
S                        ⟹  ∃α. { t : [= α],   f : [α → α] }
S // sig type t = int    ⟹  ∃α. { t : [= int], f : [α → α] }
S where type t = int     ⟹      { t : [= int], f : [int → int] }
```

`where type` substitutes for the abstract type, so `f` learns that its argument is an `int`.
Override replaces only the `t` field: `α` survives, disconnected from `t`. Both behaviours are
legitimate, and the tests check both.
