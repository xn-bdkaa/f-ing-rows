import VersoBlog
open Verso Genre Blog

#doc (Page) "F-ing Rows" =>

F-ing Rows makes rows first-class at the level of ML signatures, in the way types are at the
level of values. Signatures can be _computed with_: extended, restricted, overridden and joined.
They can be _quantified over universally_: functors pass through components they do not know
about. And they can be _abstracted existentially_: a signature can hide which components exist,
while the implementation still uses them.

All of this lives alongside ML's abstract types, elaborates into plain System Fω, and comes with
metatheory machine-checked in Lean 4.

# The question

In a core language, records have row types, and rows come with an algebra:
disjoint extension, removal, difference, left-biased override and join.
In Haskell's Handle pattern, an interface is a record of methods, and that algebra is how
interfaces are built from one another.

ML signatures are the module-level counterpart of record types. They differ from records in two ways:
they contain abstract type components, and later components may depend on earlier ones.
What does the row algebra mean for them? And can a functor be _row-polymorphic_, keeping
the components of its argument that it does not name?

To our knowledge, no published system combines ML-style signatures, abstract types included, with row operations or
row polymorphism.

# The approach

The design is built on F-ing modules (Rossberg, Russo and Dreyer), which elaborate ML modules into
plain System Fω. F-ing hoists every abstract type of a signature into an outer existential, so the
remaining record has no dependencies between fields:

```
sig type t; val f : t → t end   ⟹   ∃α. { t : [= α], f : [α → α] }
```

On this representation, row operations are always well-scoped. Removing `t` gives
`∃α. { f : [α → α] }`: a module whose type is hidden but whose function still works on it.
No avoidance problem arises, and the hard part of rows for modules becomes bookkeeping on
existential prefixes. Everything elaborates into plain Fω, so F-ing's soundness carries over.

# Status

Both layers are formalized in one Lean development, with no `sorry` and only the standard
axioms.

- *Layer 1* (row operations on signatures and modules) was formalized first and then generalized
  into Layer 2; each of its results is the row-free instance of a Layer 2 theorem.
- *Layer 2* (row-polymorphic functors and abstract rows) is formalized: the checker, the
  operations, the normal form, the join with row sharing and the elaborator are proved sound,
  and complete on stated fragments.
- *Declarative rules* describe what the elaborator computes. Elaboration is sound for them, and
  complete for the narrower rules with exact subtyping.
- *Conservative over a fragment of F-ing* (generative functors, type components of kind Ω, a
  monomorphic core): on programs without rows, the elaborator accepts exactly the programs
  F-ing's rules for that fragment accept, with F-ing's signatures.
- *The worked examples* run on the Lean elaborator as tests.

Subtyping and elaboration are total functions, because rows have _levels_, like predicative
universes. Without them subtyping is undecidable: it can encode a machine whose halting problem is
undecidable. The checker already loops on a two-line example, a row version of Lillibridge's loop
for translucent sums.

Four limits to keep in mind:

1. *Soundness and completeness are for different relations.* Whatever is accepted is correct for
   the specification's subtyping. Completeness is proved for a smaller relation, exact subtyping, and
   for the specification's own only on a fragment of functor signatures: elsewhere a program that
   needs more may be rejected.
2. *The specification's own subtyping is not known to be decidable.*
3. *A functor cannot receive its equals when signatures are compared.* In functor subtyping and
   sealing, a row variable can receive a row-polymorphic functor only of a lower level. A level
   annotation raises the limit. Applying a functor is not restricted.
4. *The subtyping that is decided is proved transitive only on a fragment.* No case is known where `A ≤ B` and
   `B ≤ C` are accepted and `A ≤ C` is missed: tests cover about 107,000 such chains. The
   specification's subtyping is proved transitive.

Also open: the solver for row witnesses in functor subtyping beyond
first-order uses (proved on that fragment, tested elsewhere). See [Results](results/), which lists the caveats first,
and [Roadmap](roadmap/).

# On this site

- [The idea](idea/): the operations, their semantics, and the subtle cases.
- [Semantics](semantics/): the calculus, from signatures with rows to elaboration into Fω.
- [Examples](examples/): the worked examples, each checked by the Lean elaborator.
- [Goals](goals/): aims, research targets and deliverables.
- [Results](results/): what is proved, with the Lean names of the theorems.
- [Roadmap](roadmap/): milestones and their order.
- [Related work](related/): prior work and how F-ing Rows relates to it.
