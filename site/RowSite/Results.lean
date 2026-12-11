import VersoBlog
open Verso Genre Blog

#doc (Page) "Results" =>

Everything below is machine-checked in Lean 4, with no `sorry` and only Lean's standard axioms.
The operations are executable functions, and tests compare them with an independent prototype.

# The fragment

Layer 1 is formalized for F-ing modules restricted to: type components of kind Ω, a monomorphic
core language, generative functors, and F-ing's kernel restriction (functor application and
sealing apply to module variables).

# Signatures

- *Width (W1–W3).* Each operation returns a well-formed signature. Removal and difference give
  supertypes, extension gives a subtype of both parts, override is below its left operand, and
  removal under `∃` needs no avoidance.
  `ASig.remove_sub`, `ASig.diff_sub`, `ASig.ext_sub`, `ASig.override_sub`, `Sig.removePath_sub`.

- *Override is not `where type` (O1).*
  `O1.where_le_override`, `O1.not_override_le_where`.

- *Subtyping metatheory.* Stability under substitution, transitivity, and inversion.
  `Sub.subst`, `Sub.trans`, `Sub.inj`.

- *Unification.* Sound and complete, also under binders.
  `unify_spec`, `unify_complete`, `unifyD_spec`, `unifyD_complete`.

- *Join (J1–J3).* The join is below both operands, it is their greatest lower bound, and it is
  defined exactly when the shared components agree.
  `ASig.join_sub`, `ASig.join_glb`, `ASig.join_defined`.

- *Normal form (N1).* The normal form is well-formed, equivalent to its input, commutes with
  substitution, and two signatures are equivalent exactly when their normal forms are equal.
  `ASig.nf_good`, `ASig.nf_subst`, `ASig.nf_unique`, `ASig.equiv_of_nf`.

- *Matching (M1).* Matching with unrooted variables is sound and complete for all well-formed
  signatures. `ASig.matchG_sound`, `ASig.matchG_complete`.

# Elaboration

The target is System F at kind Ω with a type checker; elaborated terms are checked against the
translated signature.

- *Coercions (C1).* Every valid subtyping has a coercion, and coercions are well-typed.
  `coe_typed`, `coe_complete`.

- *Elaboration soundness (E1).* Elaborated terms have the translated signature. No
  well-formedness hypothesis is needed. `elabM_sound`, `elab_sound`.

- *Representation (I1).* Every value of an elaborated type has exactly the fields of its
  signature. `representation`, `elab_representation`.

# Lessons

- *Functor witnesses need the codomain.* When checking one functor signature against another,
  the domain alone can leave a quantified variable unconstrained that the codomain needs. Both
  are solved together as one matching problem.
- *Witnesses are not unique* beyond first-order targets: a variable that occurs only in a
  functor domain the source never inspects can be instantiated arbitrarily.
- *Normal form is a coercion.* It reorders fields and quantifiers, so at the term level it is
  not a no-op.

# Known gaps

- The target does not check type-variable scoping.
- Type preservation for the target is not proved, so the representation theorem is stated for
  values of the elaborated type.
- There is no declarative module judgement, and so no elaboration completeness.
