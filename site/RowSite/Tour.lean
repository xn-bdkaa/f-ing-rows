import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "Tour" =>

Five examples, one idea each. All run as tests of the Lean elaborator, with simple bodies
in place of `memoise` and `time`.

# Keep what you do not name

A weather provider has three queries. A cache wraps one of them, adds `flush`, and should keep
the rest:

```
functor Cached [ρ # {data, getWeatherData, flush}]
    (X : sig type data; val getWeatherData : loc → day → data; ..ρ end)
  = (X − getWeatherData) + struct
      val getWeatherData = memoise X.getWeatherData
      val flush = …
    end

structure W :> WEATHER = …      (* data, wind, temp, and a query for each *)
structure C = Cached W
```

`ρ` becomes the _exact remainder_ of `W`: the fields `Cached` does not name. So `C` has all of `W`,
plus `flush`. And `C.wind` _is_ `W.wind`: abstract types pass through the row with their identity.

# Say what must not be there

`ρ # {…}` lists labels the row must _lack_. `Cached` adds `flush`, so an argument that has one
already is rejected:

```
structure D = Cached C              (* rejected: C has flush *)
structure D = Cached (C − flush)    (* accepted *)
```

:::more "Which functor signatures are subtypes of which?"
A functor that asks for less can stand in for one that asks for more:

```
G₁ : ∀ρ.  ρ  # {a}     ⇒  { a : [int], ..ρ }
                       →  { a : [int], ..ρ }
G₂ : ∀ρ'. ρ' # {a, b}  ⇒  { a : [int], b : [int], ..ρ' }
                       →  { a : [int], b : [int], ..ρ' }
```

`G₁` can be used where `G₂` is expected: take `ρ` to be `b` with the rest `ρ'`. The converse
fails, because callers of `G₁` need not provide a `b`.
:::

# Hide which components exist

A server library hands out handlers that carry internals it needs back later. Clients may wrap a
handler, but must not see or forge the internals:

```
signature SERVER = sig
  row internal
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end

functor Timed [σ # {serve}] (X : sig val serve : req → resp; ..σ end)
  = X with struct val serve = fun r ⇒ time (fun () ⇒ X.serve r) end

structure T = Timed S.H        (* S :> SERVER *)
S.Register T                   (* accepted: T still has S's internals *)
```

`row internal` is to rows what `type t` is to types. A client cannot read the internals, add a
component that might clash with them, or register a plain `{serve}` record. Without abstract rows,
hiding a component means losing it.

# Compute with signatures

```
S₁ + S₂      both, with disjoint labels
S − l        without l
S₁ // S₂     override: S₁'s components win
S with D     add or replace components that depend on earlier ones
```

F-ing's view of signatures makes these simple. It moves abstract types into one outer
quantifier, so fields never depend on each other:

```
sig type t; val f : t → t end    ⟹  ∃α. { t : [= α], f : [α → α] }
```

Removing `t` leaves `∃α. { f : [α → α] }`: the type lost its name, and `f` still works.

:::more "Override is not where type"
```
S                         ⟹  ∃α. { t : [= α],   f : [α → α] }
(sig type t = int) // S   ⟹  ∃α. { t : [= int], f : [α → α] }
S where type t = int      ⟹      { t : [= int], f : [int → int] }
```

`where type` tells `f` that its argument is an `int`. Override replaces only the field `t`, and `α`
survives without a name. Both are useful, and they are different.
:::

:::more "Join: sharing by shape"
`S₁ \/ S₂` has the components of both. Where they share an abstract type or a hidden row, the two
become one, as with SML's `sharing`. We have not found a program that needs it.
:::

# Where a level is needed

When signatures are compared, a row may not contain row-polymorphic functors. Let `IdSig` be
`(X : sig ..ρ end) → sig ..ρ end`. Then `IdSig` is _not_ a subtype of

```
(X : sig functor F : IdSig end) → sig functor F : IdSig end
```

because `ρ` would have to contain an `IdSig`. An annotation, a _level_ of 1 on `ρ`, allows it.
Applying a functor is not restricted: the identity functor can be applied to a module that contains
the identity functor. We searched 27 OCaml projects and found nothing that needs a level.
