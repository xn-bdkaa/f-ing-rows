import VersoBlog
open Verso Genre Blog

#doc (Page) "Roadmap" =>

F-ing Rows is a _conservative extension_ of F-ing modules: without row operations and row
variables, every rule is F-ing's. The claims cover a fragment of F-ing: first-order type
components, a monomorphic core, generative functors and a kernel syntax. The fragment is a
deliberate boundary.

_Core scope:_ M0–M2, which the work stands on. _Later:_ M3–M4, widening the fragment toward full
F-ing and porting to 1ML.

# M0. Layer 1 — done

Row operations on signatures and modules, join, normal form, matching, coercions, elaboration
soundness and the representation invariant. Since generalized into Layer 2. See
[Results](results/).

# M1. Close the formal gaps (core) — done, with stated gaps

Stated for Layer 1, and now for the generalized Layer 2. Each is self-contained.

The stated gaps are being closed, in this order: the join's well-formedness check (_done_: it
provably always passes below a sharing lower bound), termination of the checker (_resolved
negatively_ for unrestricted rows, by a two-line loop; rows with levels are decided by a total
function, see Results), completeness with
unrooted type parameters (_done_), and D8's solver (_done_ on the first-order fragment; its glb is
not always greatest, see Results).

1. *Target type safety.* A small-step semantics for the target, term substitution, progress and
   preservation. This removes the caveat on the representation theorem: values produced by
   evaluation have exactly their signature's fields. _Done._

2. *Kinding in the target.* Check type-variable scoping, and prove that the witnesses the matcher
   returns are in scope. _Done,_ as a separate scoping judgement: elaborated terms of closed
   programs mention no free type variable.

3. *Declarative module judgement and elaboration completeness.* If the declarative rules give a
   module a signature, the elaborator succeeds. _Done_, with unrooted type parameters too (an
   extension of F-ing). Four elaborator bugs were found and fixed on the way.

4. *Conservativity over F-ing.* Without row operations, the rules and the elaboration are
   F-ing's. This is what makes "an extension of F-ing" a result rather than a claim. _Done_ for
   a row-free fragment (generative functors, kind Ω, monomorphic core): the elaborator accepts
   exactly what F-ing's rules accept, with F-ing's signatures. A check against the text of the
   JFP paper found one difference, now fixed: F-ing rejects `module M = x` when `x` is not a
   module.

# M2. Layer 2: row-polymorphic functors and abstract rows (core)

The decisions are of three kinds, and only the first narrows the calculus. Layer 2 is
formalized as one concrete instance (simple rows), with its generalisation points stated.

1. *Decide the calculus.* Decided: at application, the row variable is the _exact remainder_
   of the argument. This is the ML choice: as in OCaml, row variables are solved by unification
   and subtyping is an explicit coercion. Application is then non-monotone when `ρ` occurs
   contravariantly in the result: a stated property, not a defect. Also decided: Layer 2 has
   _both_ row quantifiers, row-polymorphic functors and abstract rows, mirroring F-ing's two type
   quantifiers. Abstract rows are named by _row components_ (`row r`), the counterpart of type
   components, which give them paths, `where row` and manifest rows; removing the component
   leaves an anonymous abstract row, as removing a type component leaves an unrooted abstract
   type. Records have one row tail each, which keeps row unification principal.
   A later decision came from testing rather than design: an executable prototype checked the
   laws on every small signature, and found that functor subtyping with the exact remainder is
   not transitive. Functor subtyping now solves the row's witness from its bounds, while
   application keeps the exact remainder. The law checks for abstract rows then showed that
   sealing needs the same rule, and it was extended there.

2. *Semantics and proof.* Decided: follow F-ing and elaborate into plain Fω, without extending
   the calculus. An open record is a product `{named} × α_ρ`, where `α_ρ` is an ordinary type
   variable; row quantifiers become type quantifiers, and lacks constraints are erased, because
   no program inspects a row at run time. The existing target, coercions and representation
   proof are reused; the only change is that type application may instantiate with any type,
   since a row's witness is a record type. Also decided: substitution keeps nested tails and
   flattens them lazily, so application keeps F-ing's rule with no extra coercion.

3. *Surface language, deferred.* `include` of open rows, module-level `M with B`, and inferred
   lacks constraints. The kernel source carries lacks constraints explicitly.

4. *Semantic signatures with tails.* Specified in the Layer 2 specification (draft). Syntax, substitution of rows, and well-formedness with lacks
   constraints. In Lean, Layer 1 is generalized into Layer 2 rather than kept alongside it:
   one calculus, with Layer 1's results recovered as the row-free instances, so conservativity
   holds by construction. _Done:_ the syntax, substitution and translation are in Lean,
   and substitution is proved to preserve well-formedness when the rows fit their lacks
   constraints. Subtyping with rows is proved reflexive, transitive and stable under substitution.
   The checker for subtyping and matching, with the exact remainder first, D8's solver second and interpolated rows third,
   is proved sound: whatever it accepts is derivable, and complete for the usual functor domains.
   The operations on open records are proved to give well-formed results with the expected
   subtyping, and the coercions that subtyping elaborates to are proved well-typed in the target.
   Elaboration of the kernel (structures, row-polymorphic functors, application, sealing) is
   proved sound: every elaborated term has the translated signature, and every value of that
   type has exactly the fields of the signature, with a tail field exactly where it has a tail.
   The normal form with rows (flattening, collapsing unobservable rows, canonical binder order) is
   proved well-formed, equivalent to its input and canonical: two signatures are equivalent exactly
   when their normal forms are equal. The join of two signatures (stage 2a) is proved to be their
   greatest lower bound, and to be defined whenever a common lower bound exists, except for shared
   functor components, as in Layer 1. The join with row sharing (stage 2b), where hidden rows
   of the two operands are unified, is proved to be below both operands. Sharing is exact: the two
   views of a shared component are unified, and views that disagree do not share. A test
   showed that the earlier, laxer rule made the join depend on the order of fields. The join is
   proved principal among lower bounds that share rows as it does: every such lower bound is below
   the join, for lower bounds whose witnesses are well-formed (the subtyping rules only ask
   witnesses to fit, which can let ill-formed ones through). On the way, the row solver is proved to finish within its step budget, to succeed
   whenever the operands can share rows, and to return the most general solution; below a sharing
   substitution the join is proved defined exactly when the components it pairs agree (as in
   stage 2a, shared functor components are the exception). Abstract rows can be
   declared in source signatures and structures, and the server-library example of the design
   runs as a test. Removing components collects a hidden row that no longer occurs, while one
   that still occurs without a component to name it is an error. Type and row variables share one
   index space, so the translation keeps indices and commutes with substitution (proved).

5. *Matching with a tail variable.* Deterministic and decidable; the exact remainder is sound.
   _Done:_ sound and exact, complete for the usual functor domains, and with unrooted type
   variables solved by unification (complete given exact row witnesses). The checker runs on
   fuel and loops on some inputs without levels; with levels it is a total function.

6. *Subtyping with tails.* Reflexive and transitive; functor subtyping corresponds to lacks
   implication. _Done_ for the declarative relation; lacks implication is tested, not proved.

7. *Elaboration.* Source syntax for row-polymorphic functors, with elaboration soundness and the
   representation invariant extended. _Done;_ coercion generation is also proved complete with
   respect to the checker.

8. *Conservativity.* With no row variables, every rule coincides with Layer 1. Holds by
   construction, since Layer 1's theorems become the row-free instances of the general ones.
   _Done:_ Layer 1's separate Lean development has been retired; every one of its results
   has a Layer 2 counterpart.

9. *Examples.* `AddLogging`, and a caching functor over weather providers, as tests. _Done_
   on the prototype (all examples); the Lean checker and elaborator run Examples 2, 4, 5 and the
   server library (Example 6), but not yet the weather providers or `AddLogging`.

10. *Abstract rows.* Row variables bound by the existential prefix, with their lacks
    constraints: a signature can hide which components exist while the implementation still
    sees them. With them come row components, `where row`, and row sharing in the join. A
    conservative extension of steps 4–9. _Done,_ including generativity: each application of
    a functor whose result hides a row creates a fresh row.

# M3. Widening the fragment (later)

Outside the core scope. Each item: decide, then specify, and formalize where it is cheap enough.

1. *Polymorphic core.* What becomes of the join's greatest-lower-bound property and of witness
   uniqueness. Expected: the join is principal among sharing joins, but not the greatest lower
   bound.

2. *Higher kinds.* Higher-kinded variables stay rooted (decided); row matching and join at
   higher kinds are open.

3. *First-class packages* in the source language, using the normal form.

4. *Applicative functors.* How row variables interact with purity and applicativity.

5. *Rose-style constrained row variables.* The alternative to exact remainder: the passed-through
   row is a constrained variable chosen by whoever uses the result, with qualified types on
   module types. Strictly more general, at the price of constraint inference at module level.

6. *Full source language.* Application and sealing of arbitrary modules, `let`, signature
   bindings and `include`, as in F-ing.

# M4. Beyond F-ing (later)

Porting the design to 1ML: rows for type inference, `include` with open rows, small vs. large row
variables, purity, and the Handle pattern with modules as ordinary values. Not planned yet.

# Order

Core first. M1.1 and M1.2 are short and independent. M2 is the main line: its decisions (done),
then steps 4–9, then abstract rows. Completeness and conservativity share F-ing's declarative
rules and go together. Later: M3, then M4.
