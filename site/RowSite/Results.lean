import VersoBlog
open Verso Genre Blog

#doc (Page) "Results" =>

Everything below is machine-checked in Lean 4 (about 50,000 lines with tests and prototypes), with no `sorry` and only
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
  well-formed operands). Completeness is for a smaller subtyping relation than the
  specification's, or for a stated fragment. The next four items are the main limits.
- *Rows have levels.* The kind of a row variable says which labels it lacks and its _level_, `0`
  unless annotated. A row fits a variable of level `i` when everything in it is at level `i` or
  below: a row variable counts with its own level, and a functor or abstract signature binding a
  row of level `j` counts as `j + 1`. This is the idea of predicative universes, applied to rows.
  It is part of the specification's subtyping `Sub2`, which is transitive (`Sub2.trans`), and it
  makes the checker `subtypeB` and the elaborator `elabModule` total functions. Without levels the
  checker loops, on a row version of Lillibridge's loop for translucent sums, which Rossberg
  carried over to OCaml (`TermLoop.lean`).
- *Limit 1: soundness and completeness are for different subtypings.* `subtypeB` and
  `elabModule` are _sound_ for the specification's `Sub2`, which allows any row witness of the
  right kind. They are _complete_ only for _exact_ subtyping, where every row witness is the
  exact remainder (`subtypeB_complete`, `elabModule_complete`). So "complete" does not mean that
  every pair related by the specification is accepted; some are rejected. In the other direction,
  the elaborator may accept programs the exact rules do not derive, but never one the
  specification's rules do not.
- *Limit 2: whether the specification's own subtyping is decidable is open.* What is decided is
  the checker's relation, which lies between the two above.
- *Without levels, subtyping is undecidable.* The specification's subtyping without the level
  condition can encode row machines, whose halting problem is undecidable (Pierce): a machine
  halts exactly when one signature is a subtype of another (`RowMachine.halts_iff_spec`). So
  levels, or some other restriction, are needed. The encoding is Lillibridge's, for translucent
  sums, carried over to rows. The proof asks witnesses to be well-formed, and Pierce's theorem is
  cited, not formalized.
- *Limit 3: a functor cannot receive its equals when signatures are compared.* In functor
  subtyping and in sealing, a row variable of level `i` cannot receive a functor that itself binds
  a row of level `i`. Let `IdSig` be `(X : {..ρ}) → {..ρ}` with `ρ` at level 0. It is not a subtype
  of `(X : {F : IdSig}) → {F : IdSig}`; annotated with level 1, it is. _Applying_ a functor does
  not check levels: the identity functor can be applied to a module that contains the identity
  functor. These cases are tests (`ElabDTests.lean`).
- *Limit 4: the subtyping that is decided is proved transitive only on a fragment* (below). The
  specification's is transitive. Elsewhere the checker is tested: none of about 107,000 chains `A ≤ B ≤ C`, in fixed families of functor
  signatures, is broken. If one were, sealing in two steps could succeed where sealing in one step
  fails: a gap in completeness, not in soundness.
- *Rows are interpolated between their bounds.* When neither the exact remainder nor the largest row
  works, the checker looks for a type between the bounds on each field, of a low enough level
  (`Interp.lean`). It is proved that this loses nothing and that everything accepted is
  correct and has a well-typed coercion (`leT_of_subTD`, `leT_sound`, `coeT_typed`,
  `coeT_isSome`). It is not proved in general that a row is
  found whenever one exists. The core step is proved for bounds without binders: if any type of the
  required level lies between the bounds, the checker finds one (`midL_complete`, `interp_mono`), and
  for signatures without binders it decides the specification's subtyping (`leT_iff_mono`). For
  sealing, and for functors with row parameters and abstract results, it accepts every pair the
  specification relates, and is transitive, when the signatures inside have no binders and what
  matching has to find occurs, if a row, only as tails of records reached through record fields, and,
  if a type, as a type component (`leT_fct_complete`, `leAT_ex_complete`, `leT_trans_fct`,
  `leAT_trans_ex`). With
  polymorphic functors inside it is tested only: against brute force on two families of
  signatures, all of about 159,000 solvable problems were solved. An earlier version missed some,
  so the list of cases the checker tries is found by search, not derived.
- *Row witnesses in functor subtyping are proved best only on a fragment.* The exact remainder
  is not transitive for functor subtyping, so functor subtyping and sealing solve the row
  witness from its bounds (decision D8). The solver is untrusted: its proposals are re-checked.
  It is proved to find a witness whenever one exists where the solved rows occur only as record
  tails reached through record fields, provided its greatest lower bounds are greatest. They are
  not always: a polymorphic functor can lie below two monomorphic bounds but not below their
  computed ⊓. Nor is the largest row, which the solver proposes, always of a low enough level
  (`D8ProbeTests.lean`). Interpolation, above, handles the known cases of both. Elsewhere the solver is tested by small-scope
  brute force.
- *The join with row sharing is principal, not the greatest lower bound.* For abstract rows the
  greatest lower bound fails for the same variance reason that makes application non-monotone.
  The join is proved principal among lower bounds that share rows as it does, for lower bounds
  whose witnesses are well-formed. It is defined exactly when the components it pairs agree,
  with shared functor components checked rather than unified (as in Layer 1). Sharing can push a
  component into a hidden row, so the join also checks levels, and is undefined when a row's level
  is too low. Below a sharing lower bound this check always passes.
- *Unrooted type parameters are covered.* Completeness of elaboration does not need every type
  parameter to be named by a component (an extension of F-ing).
- *Conservativity is over a fragment of F-ing, not all of it.* The reference is our Lean
  transcription of the rules of the JFP 2014 paper (Figs. 11, 13 and 14), restricted to
  paths, structures, `include`, higher-order generative functors, sealing, nested signatures and `where type`, with type components of kind Ω and a monomorphic core.
  On closed programs of that fragment the elaborator accepts exactly what those rules accept, with
  the same signatures (`elabModule_iff_fing`). Outside it: higher kinds, applicative functors,
  first-class modules, a polymorphic core with its own subtyping. Projection and application take
  paths, not arbitrary modules. The theorem compares signatures; that the terms agree with
  F-ing's is a check on paper.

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
  witnesses at every level. `matchG2_soundX`, `matchG2_complete`.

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
- *Normalisation.* Every closed module evaluates to a value. The language has no recursion.
  `normalisation`, `elabModule_normalises`.
- *Abstraction.* A client cannot tell apart two modules of the same signature that are related
  there, when each hidden type or row may be read as any relation between its two implementations.
  For example, a field in a hidden row cannot be observed (`ReprRow.same`). By a logical relation for the
  target; clients are compared by integer results. `fundamental`, `abstraction`,
  `module_abstraction`.
- *Coherence, on a fragment.* Several rows may do for one subtyping. The choice cannot be observed:
  two coercions that hide different rows when sealing, or that instantiate a functor's row
  parameters differently, take values that behave alike to values that behave alike
  (`seal_coherent`, `fct_coherent`). This is for signatures without binders inside, rows used as
  tails of records reached through record fields, and functors with a plain result. For such
  signatures, sealing in two steps also behaves like sealing in one (`coeT_trans_coherent`).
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
  On the fragment above, the elaborator accepts exactly F-ing's programs, with F-ing's
  signatures. `elabModule_iff_fing`, `FSub.exact`, `SubXH.fing`, `fingS_iff`, `fingM_iff`,
  `subA_fing`, `elab_iff_fing`.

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

- Decidability of the specification's own subtyping (limit 2).
- A row solver that is complete for the specification, which would make the decided subtyping
  transitive (limits 1 and 4).
- Conservativity over F-ing beyond the fragment, and in Lean for terms.
- Completeness of the row solver for functor subtyping; lacks
  implication for functor subtyping (tested only).
- `with` among the proved row operations; stage 2b conservative over 2a beyond the join.
- Unrooted rows are excluded by design: a hidden row must have a component or tail to be found.
