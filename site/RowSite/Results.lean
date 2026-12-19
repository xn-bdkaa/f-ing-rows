import VersoBlog
open Verso Genre Blog

#doc (Page) "Results" =>

Everything below is machine-checked in Lean 4 (about 30,000 lines), with no `sorry` and only
Lean's standard axioms. The operations, the checker and the elaborator are executable functions,
and tests run the examples of the design on them.

There is one calculus. Layer 1 (row operations on signatures) was formalized first and then
generalized into Layer 2 (row-polymorphic functors and abstract rows); its separate development
has been retired, and each of its results is the row-free instance of a Layer 2 theorem.

# The fragment

F-ing modules restricted to: type components of kind Ω, a monomorphic core language, generative
functors, and F-ing's kernel restriction (functor application and sealing apply to module
variables). Rows: one tail per record, lacks constraints on row variables, both row quantifiers
(row-polymorphic functors `∀ρ` and abstract rows `∃ρ`), row components `row r`.

# What the results do and do not say

Read these before the list.

- *Soundness is unconditional; completeness is partial.* Whatever the checker, the join and the
  elaborator accept is correct, with no hypotheses (the laws of the row operations assume
  well-formed operands). Completeness is proved for
  stated fragments only (below), and the checker runs on fuel. It does *not* terminate on all inputs: with
  `N = ∀ρ. {p : ⟨..ρ⟩, q : {n : K}} → {}`, `K = {p : ⟨..ρ⟩, q : {..ρ}} → {}` and
  `M = K[ρ := n : N]`, checking `N ≤ M` forces `ρ := (n : N)` and its domain check is `N ≤ M`
  again (Rossberg's OCaml loop, adapted; proved in `TermLoop.lean`, which also proves that
  `N ≤ M` has no exact derivation). So the checker is a
  semi-decision procedure: derivable subtypings are accepted with enough fuel, others may only
  run out of it. Restricting witnesses to *small* rows (no functor, `[= Ξ]` or `∃` among
  their fields, as in 1ML) gives a checker that is sound and terminates, with the checker's own
  solver, and is complete for that restriction on rooted signatures. The same holds for
  *medium* rows, which may carry functors and module-type components as long as they bind no
  row variable (`MediumRows*.lean`). Further, with *stratified* rows each row-polymorphic functor
  has a level, and a witness may carry row-polymorphic functors of lower levels only. That
  checker is sound, terminating and complete on rooted signatures for every level assignment
  (`StratRows*.lean`). Only impredicative self-application, such as the loop, is excluded by
  every assignment.
- *Row witnesses in functor subtyping are proved best only on a fragment.* The exact remainder
  is not transitive for functor subtyping, so functor subtyping and sealing solve the row
  witness from its bounds (decision D8). The solver is untrusted: its proposals are re-checked.
  It is proved to find a witness whenever one exists where the solved rows occur only as record
  tails reached through record fields, provided its greatest lower bounds are greatest. They are
  not always: a polymorphic functor can lie below two monomorphic bounds but not below their
  computed ⊓, and the solver then misses a witness. Elsewhere the solver is tested by small-scope
  brute force.
- *The join with row sharing is principal, not the greatest lower bound.* For abstract rows the
  greatest lower bound fails for the same variance reason that makes application non-monotone.
  The join is proved principal among lower bounds that share rows as it does, for lower bounds
  whose witnesses are well-formed. It is defined exactly when the components it pairs agree,
  with shared functor components checked rather than unified (as in Layer 1).
- *Elaboration is complete for the exact rules.* Declarative module rules exist, and the
  elaborator returns exactly their signature, also when type parameters are unrooted (an
  extension of F-ing). The rules use exact subtyping: every row witness is the exact remainder.
- *Conservativity over F-ing is a theorem for the row-free core.* On row-free programs (generative
  functors; no applicative functors), the elaborator accepts exactly F-ing's programs, with
  F-ing's signatures.

# Signatures

- *Substitution.* Translation to the target commutes with substitution, and substitution
  preserves well-formedness when the rows fit their lacks constraints.
  `Sig2.tr_subst`, `Sig2.WF_subst`.

- *Subtyping metatheory.* The declarative relation, with explicit type and row witnesses, is
  reflexive, transitive and stable under substitution; equal instances of a signature have
  agreeing witnesses. `Sub2.refl`, `Sub2.trans`, `Sub2.subst`, `Sig2.inj`.

- *Row operations (W1–W3 with tails).* Each operation on open records returns a well-formed
  signature. Removal and difference give supertypes, extension a subtype of both parts, and
  override is below its left operand. Removing a component under `∃` needs no avoidance; a hidden
  row that no longer occurs is collected.
  `ASig2.remove_sub`, `ASig2.diff_sub`, `ASig2.ext_sub`, `ASig2.override_sub`.

- *Normal form.* Flattening nested tails, collapsing unobservable rows, and canonical field and
  binder order. The normal form is well-formed, equivalent to its input and idempotent; two
  well-formed signatures are equivalent exactly when their normal forms are equal; and it
  commutes with substitution.
  `Sig2.nf_wf`, `Sig2.nf_eqv`, `Sig2.nf_nf`, `Sig2.nf_canonical`, `Sig2.nf_subst`.

# Matching and subtyping

- *The checker is sound.* Matching takes the exact remainder of the argument as the row witness,
  then falls back on the solver; whatever it accepts is derivable.
  `subA_sound`, `asubA_sound`, `matchApp_sound`.

- *Exactness and completeness of the exact rule.* At its root, the remainder gives the argument's
  exact label set; application matching succeeds whenever the exact-remainder witnesses work, for
  the usual functor domains (first-order, each row variable the tail of one record).
  `Row2.rem_exact`, `matchApp_complete`, `subA_complete_FO`.

- *Unrooted type variables.* A type hidden without a name is found by unification under binders
  (a mixed prefix). The generator is sound, and complete whenever subtyping holds with exact row
  witnesses at every level. `matchG2_sound`, `matchG2_complete`.

- *Unification.* Sound, most general and complete, also for equations under binders.
  `unify_spec`, `unify_complete`, `unifyD_spec`, `unifyD_complete`.

# Join

- *Without abstract rows (stage 2a).* The join is below both operands, is their greatest lower
  bound, and is defined whenever a common lower bound exists, except for shared functor
  components. `ASig2.join_sub`, `ASig2.join_glb`, `ASig2.join_defined`.

- *With row sharing (stage 2b).* Hidden rows of the two operands are unified (Rémy-style, with
  lacks checks). The join is below both operands, coincides with the stage 2a join when no rows
  are hidden, and is principal among sharing lower bounds. The row solver finishes within its
  step budget and succeeds whenever the operands can share.
  `ASig2.joinB_sub`, `ASig2.joinB_allTy`, `joinFlex_J4_defined`, `joinResult_wfB`, `joinFlex_J4_principal`,
  `joinFlex_J4_of_sub`, `solveRows_fuel`, `solveRows_complete`.

# Elaboration

The target is System F at kind Ω with a type checker; an open record is a product of its named
fields and a tail whose type is the row's witness.

- *Coercions.* Coercions are well-typed, and the coercion generator succeeds whenever the checker
  accepts, with the solver elaboration uses. `coe2_typed`, `coeA2_typed`, `coe2_complete`,
  `coe2_complete_gen`.

- *Elaboration soundness.* Elaborated terms have the translated signature: structures,
  row-polymorphic functors, application, sealing, module row operations, abstract rows and
  `where row`. `elabM2_sound`.

- *Representation.* Every value of an elaborated type has exactly the fields of its signature,
  with a tail field exactly where it has a tail. `representation2`, `elab_representation2`.

- *Type safety of the target.* A call-by-value small-step semantics; a step keeps the type, and a
  closed well-typed term is a value or steps. So elaborated modules never get stuck, and the
  value a module evaluates to has exactly the fields of its signature.
  `Step.preserve`, `Tm.progress`, `type_safety`, `elab_safe`, `eval_representation2`.

- *Kinding in the target.* Scoping is a separate judgement on target types and terms. Every
  signature elaboration builds is well-kinded (all operations, both joins included), so a
  closed program elaborates to a term with no free type variable: every annotation, and every
  witness the solver contributed, is in scope. `elab_ws`, `elabS2_wk`, `ASig2.joinB_wk`,
  `coe2_ws`, `Sig2.WS_tr`.

- *Declarative rules and completeness.* Relational module rules with the elaborator's shape
  (witnesses at application, subtyping premises), a determined application (every parameter the
  codomain uses is found in the domain), and a parameter for the subtyping relation. A module has
  at most one signature; whatever the elaborator returns, the rules give with the spec's
  subtyping; whatever the exact rules give, the elaborator returns, for enough fuel. Elaborated
  signatures are well-formed. `DeclM.det`, `elabM2_decl`, `elab_complete`, `checkerComplete`,
  `matchAppComplete`, `elab_wf`.

- *Conservativity over F-ing.* F-ing's subtyping coincides with exact subtyping on row-free
  signatures; F-ing's signature rules agree with our signature elaboration; F-ing's module rules
  agree with our row-free rules (rootedness by polarity: targets' and functors' binders rooted).
  The elaborator accepts exactly F-ing's row-free programs, with F-ing's signatures.
  `FSub.exact`, `SubXH.fing`, `fingS_iff`, `fingM_iff`, `subA_fing`, `elab_iff_fing`.

- *Layer 1 as the row-free instance.* `Sig.emb_subst`, `Sig.tr_emb`.

# Lessons

- *The exact remainder is not transitive for functor subtyping.* Found by law checks on a
  prototype before any proof; functor subtyping and sealing solve the row witness from its
  bounds instead, and application keeps the exact remainder.
- *Application is non-monotone* when the row variable occurs contravariantly in the result: a
  wider argument can give an incomparable result. A stated property of the exact rule.
- *Sharing must include absorption.* A join statement over lower bounds that merely satisfy the
  meet's inclusions is false; principality holds over lower bounds that share as the join does.
- *Sharing must be exact.* A laxer rule made the join depend on the order of fields.
- *Functor witnesses need the codomain.* The domain alone can leave a quantified variable
  unconstrained that the codomain needs; both are solved together.
- *Normal form is a coercion.* It reorders fields and quantifiers, so at the term level it is
  not a no-op.

# Known gaps

- A declarative module judgement, elaboration completeness, and conservativity over F-ing.
- Decidability of subtyping (the checker loops on some inputs); the small-row checker beyond
  rooted signatures, and in the elaborator; completeness of the row solver for functor subtyping; lacks
  implication for functor subtyping (tested only).
- `with` among the proved row operations; stage 2b conservative over 2a beyond the join.
- Unrooted rows are excluded by design: a hidden row must have a component or tail to be found.
