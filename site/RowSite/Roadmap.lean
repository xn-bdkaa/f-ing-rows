import VersoBlog
open Verso Genre Blog

#doc (Page) "Roadmap" =>

# M0. Layer 1 — done

Row operations on signatures and modules, join, normal form, matching, coercions, elaboration
soundness and the representation invariant. See [Results](results/).

# M1. Close Layer 1's formal gaps

Each item is self-contained and can be done before or alongside M2.

1. *Target type safety.* A small-step semantics for the target, term substitution, progress and
   preservation. This removes the caveat on the representation theorem: values produced by
   evaluation have exactly their signature's fields.

2. *Kinding in the target.* Check type-variable scoping, and prove that the witnesses the matcher
   returns are in scope.

3. *Declarative module judgement and elaboration completeness.* If the declarative rules give a
   module a signature, the elaborator succeeds. Can be deferred.

# M2. Layer 2: row-polymorphic functors

1. *Decide the target language.* Proposed: plain Fω, with a product representation
   `{named} × α_ρ` and split/join isomorphisms at instantiation. This reuses the existing target,
   coercions and representation proof.

2. *Decide exact remainder vs. constrained row variables.* With exact remainder, application is
   non-monotone when `ρ` occurs contravariantly in the result; the alternative, after Rose, keeps
   the passed-through part as a constrained variable resolved at the use site.

3. *Decide the remaining points.* Proposed: no `include` of open rows; no existentially bound row
   variables; several tails in results and bodies, but one per functor domain; lacks constraints
   inferred.

4. *Semantic signatures with tails.* Syntax, substitution of rows, and well-formedness with lacks
   constraints.

5. *Matching with a tail variable.* Deterministic and decidable; the exact remainder is sound.

6. *Subtyping with tails.* Reflexive and transitive; functor subtyping corresponds to lacks
   implication.

7. *Elaboration.* Source syntax for row-polymorphic functors, with elaboration soundness and the
   representation invariant extended.

8. *Conservativity.* With no row variables, every rule coincides with Layer 1.

9. *Examples.* `AddLogging`, and a caching functor over weather providers, as tests.

# M3. Widening the fragment

Each item: decide, then specify, and formalize where it is cheap enough.

1. *Polymorphic core.* What becomes of the join's greatest-lower-bound property and of witness
   uniqueness. Expected: the join is principal among sharing joins, but not the greatest lower
   bound.

2. *Higher kinds.* Higher-kinded variables stay rooted (decided); row matching and join at
   higher kinds are open.

3. *First-class packages* in the source language, using the normal form.

4. *Applicative functors.* How row variables interact with purity and applicativity.

# M4. Beyond F-ing

Porting the design to 1ML: rows for type inference, `include` with open rows, small vs. large row
variables, purity, and the Handle pattern with modules as ordinary values. Not planned yet.

# Order

M1.1 and M1.2 are short and independent. M2 is the main line: its decisions come first, then
steps 4–9 in order. M1.3 and M3 follow M2.
