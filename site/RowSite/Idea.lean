import VersoBlog
open Verso Genre Blog

#doc (Page) "The Idea" =>

# Semantic signatures

F-ing gives every signature a _semantic signature_, which is an ordinary System Fω type:

```
Ξ ::= ∃α.Σ
Σ ::= [τ] | [= τ : κ] | [= Ξ] | { l : Σ, … } | ∀α.Σ → Ξ
```

Abstract types are hoisted into the outer `∃`, and each type field records its identity
transparently. The record part is a plain, non-dependent row: fields never refer to each other
by label, only to bound variables. This is the observation the whole design rests on.

# Layer 1: an algebra of signatures

The source language gains these operations on signatures:

```
S₁ + S₂      disjoint extension
S − l        remove a component
S₁ \ S₂     difference: remove S₂'s labels
S₁ // S₂     override: S₁'s components win
S₁ \/ S₂     join: union, where shared components must agree
S with D     dependent extension and override
```

Each works on the record part and concatenates or collects existential prefixes.
On modules, `+`, `−` and `//` are offered; the join exists on signatures only.
Elaboration uses just two term-level primitives, restriction and concatenation, and one
coercion generator that also implements matching, sealing and functor application.

## Join is sharing

Two signatures may give the same label to components that mention _different_ abstract types.
The join unifies the hoisted variables, which makes it the semantic counterpart of SML's
`sharing` constraints. With a monomorphic core it is the greatest lower bound of its operands.
Shared functor components are _checked_ rather than unified: unifying them would break the
greatest-lower-bound property.

## Override is not `where type`

```
S                        ⟹  ∃α. { t : [= α],   f : [α → α] }
(sig type t = int) // S  ⟹  ∃α. { t : [= int], f : [α → α] }
S where type t = int     ⟹      { t : [= int], f : [int → int] }
```

`where type` substitutes for the hoisted variable, so every use of `t` learns that it is `int`.
Override replaces only the field: `α` survives, disconnected from `t`, and a client cannot apply
`f` to an `int`. Both behaviours are legitimate, so the design offers both, and warns when an
override disconnects sharing. That the override result is not below the `where` result is proved.

## Unrooted abstract types

Removing a type component can leave its variable used but named by no field, as in
`∃α. { f : [α → α] }`. This is Mitchell and Plotkin's existential: the type's name is hidden but
it stays abstract. Matching finds such variables by first-order unification on value types. They
are allowed at kind Ω; higher-kinded variables must stay rooted.

## The representation invariant

Typed Racket allows row polymorphism on class types but forbids width subtyping on them,
because the combination is unsound: width subtyping there forgets methods statically while they
remain at run time. F-ing's subtyping is _coercive_: matching rebuilds the record with only the
target's fields. The invariant that a module's run-time fields are exactly its static fields is
stated and proved, and it is what makes rows safe next to width subtyping.

# Layer 2: row-polymorphic functors

Row variables let a functor keep the components it does not know about:

```
functor AddLogging (X : sig val run : unit → unit; ..ρ end)
  : sig val run : unit → unit; val log : string → unit; ..ρ end
```

With width subtyping alone, the result could mention only components named in the argument
signature. With `ρ`, everything else is passed through. This is the module-level version of
wrapping a Handle: add or override some methods, keep the rest.

Matching against `{ r, ..ρ }` matches the named fields as before and sets `ρ` to the exact
remainder of the source, which keeps matching deterministic. Row variables _complement_ subtyping
rather than replace it: named fields keep depth subtyping, and width subtyping remains wherever
no row variable is used.

## Abstract rows

F-ing has two quantifiers over types: `∀α` for functor parameters, chosen by the caller, and
`∃α` for abstract types, chosen and hidden by the implementer. Layer 2 has the same two over
rows. An _abstract row_ `∃ρ` hides which components exist, while the implementation still sees
them:

```
signature SERVER = sig
  row internal
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end
```

Clients can wrap `H` with row-polymorphic middleware and hand the result back to `Register`,
which gets its internal components back. They cannot read those components, add one that might
clash with them, or forge a handler. Without abstract rows, hiding a component means losing it,
because F-ing's subtyping is coercive.
