import VersoBlog
open Verso Genre Blog

#doc (Page) "Semantics" =>

This page sketches the calculus: its semantic signatures, operations, subtyping and matching,
the join, the normal form, and the elaboration into System Fω. The full rules are in
`layer2-spec.md`; the theorems, with their Lean names, are on [Results](../results/).

# Semantic signatures with rows

As in F-ing, every signature denotes a _semantic signature_ whose abstract parts are hoisted into
an outer existential. Layer 2 adds rows, which are record bodies that may end in a row variable:

```
Ξ ::= ∃κ̄. Σ                         abstract signatures
Σ ::= [τ] | [= τ] | [= Ξ]           values, type components, signature components
    | { r }                         records (structures)
    | [= r]                         row components
    | ∀κ̄. Σ → Ξ                     functors
r ::= ∅ | l : Σ, r | ..ρ            rows, optionally ending in a row variable
κ ::= type | row # L                binders: types, and rows lacking the labels L
```

A binder is either a type or a row with a _lacks constraint_ `ρ # L`, meaning that `ρ` has none of
the labels in `L`. Binders sit in one de Bruijn index space.

A signature is _well-formed_ when:

- every record has distinct labels;
- a record's tail lacks the record's own labels;
- every row binder is _rooted_, that is, it is the tail of some record or row component reached
  through records.

Rooting is what lets matching find row witnesses.

# Operations

The record part of a semantic signature has no dependencies between fields, so the row
operations act on it directly and handle the existential prefix by bookkeeping:

```
S₁ + S₂     disjoint extension; at most one operand may have a tail, which must lack the other's labels
S − p       removal of a component, at any path
S₁ \ S₂    difference: remove S₂'s labels
S₁ // S₂    override: S₁'s components win
S with D    dependent extension and override
S where type p = T     substitute for an abstract type, drop its binder
S where row p = S'     substitute for an abstract row
S₁ \/ S₂    join (signatures only)
```

After an operation, binders that no longer occur are collected, and a row binder that still
occurs must still be rooted. Structures and `with` collect only unused row binders, and keep
unused type binders as F-ing does.

# Subtyping and matching

Subtyping is F-ing's, with rows:

- **Records:** width and depth subtyping on the named fields. A tail on the right must be the
  same row variable as on the left.
- **Row components:** related both ways.
- **Functors:** contravariant in the domain, covariant in the codomain. The left functor's binders
  are instantiated with witnesses under the right functor's binders.
- **Existentials:** the right signature's binders are instantiated with witnesses under the left
  signature's binders.

Declaratively the witnesses are existential. Algorithmically, _matching_ finds them:

1. **Rows** use the _exact remainder_: the source's fields that the target does not name, plus
   the source's tail. This keeps matching deterministic and predictable (decision D1). A
   functor's row parameter keeps exactly the components it did not name.
2. **Types** are looked up at their type component. A type that is no longer named by a
   component (_unrooted_, after removing its field) is found by first-order unification on value
   types instead.
3. **Lacks constraints** are checked on the chosen witnesses. Subtyping and sealing also check
   their _levels_; application does not.

For nested functor subtyping, where the exact remainder is not transitive, an untrusted solver
proposes row witnesses from their bounds, and the checker re-checks them (decision D8).

Application also requires that every type parameter the result uses is determined by the
argument: it must occur in the domain at a value or type component reached through records.

# The join

The join `S₁ \/ S₂` is the semantic counterpart of SML's `sharing`. For records, it takes the
union of the fields and unifies the abstract types of fields the two sides share.

With abstract rows, the two operands may describe the same hidden row with different visible
fields. A Rémy-style row solver equates them: each view's row absorbs the fields that only the
other view shows, and fresh rows stand for what remains hidden. The join is _principal_ among the
lower bounds that share rows the same way, but not the greatest lower bound. For abstract rows
the greatest lower bound fails, for the same variance reason that makes application
non-monotone. The join checks that its result is well-formed; below a sharing lower bound the
check always passes.

# The normal form

`nf` puts a signature into a canonical form:

- unused binders dropped;
- binders ordered by first occurrence;
- record fields sorted;
- nested tails flattened.

On well-formed signatures, two signatures are equivalent (subtypes of each other) exactly when
their normal forms are equal. The join compares shared components by normal form.

# Elaboration into System Fω

Signatures translate to Fω types: records become record types, and a record's tail becomes a
nested record under a reserved label `•`, whose type is the row variable. A row binder becomes
an ordinary type variable.

Modules elaborate to terms of these types:

- **Structures** pack their components, with later bindings shadowing earlier ones.
- **Functors** abstract over their type and row parameters, then over the argument.
- **Application** passes the witnesses found by matching as type arguments, after coercing the
  argument to the instantiated domain.
- **Sealing** coerces and packs the abstract parts fresh.

Coercions are generated from subtyping and _rebuild_ records with exactly the target's fields.
So a module's run-time fields are exactly its static fields (the representation invariant). This
is what makes rows sound next to width subtyping, unlike Typed Racket, where the combination
is unsound.

# Declarative rules

The elaborator implements a declarative judgement `C ⊢ M : Ξ`. Its rules have the elaborator's
shape, with existential witnesses at application and subtyping premises at sealing.

- **Sound:** whatever the elaborator returns, the rules give.
- **Deterministic:** the rules give a module at most one signature.
- **Complete for a narrower subtyping:** whatever the rules give with _exact_
  subtyping, the elaborator returns. It need not return everything the rules give with the
  specification's subtyping.
- **Conservative over a fragment of F-ing:** on programs without rows, the elaborator accepts
  exactly what F-ing's rules accept, with F-ing's signatures. The fragment has generative functors
  only, type components of kind Ω and a monomorphic core.

Row variables have levels, 0 unless annotated: when signatures are compared, a row may carry a
row-binding functor only of a level below the variable that receives it. Application does not
check levels.
[Results](results/) states the limits in full.
