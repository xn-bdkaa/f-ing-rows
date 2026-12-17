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

No published system combines ML-style signatures, abstract types included, with row operations or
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

Both layers are formalized in one Lean development: about 30,000 lines, with no `sorry` and only
the standard axioms.

- *Layer 1* (row operations on signatures and modules) was formalized first and then generalized
  into Layer 2; each of its results is the row-free instance of a Layer 2 theorem.
- *Layer 2* (row-polymorphic functors and abstract rows) is formalized: the checker, the
  operations, the normal form, the join with row sharing and the elaborator are proved sound,
  and complete on stated fragments.

Open: type safety of the target, elaboration completeness and conservativity over F-ing as
theorems, and the solver for row witnesses in functor subtyping (tested, not proved). See
[Results](results/), which lists the caveats first, and [Roadmap](roadmap/).

# On this site

- [The idea](idea/): the operations, their semantics, and the subtle cases.
- [Goals](goals/): aims, research targets and deliverables.
- [Results](results/): what is proved, with the Lean names of the theorems.
- [Roadmap](roadmap/): milestones and their order.
- [Related work](related/): prior work and how F-ing Rows relates to it.
