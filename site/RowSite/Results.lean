import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "Results" =>

Each line is a claim with its status. Open it for the limits and the names of the theorems. The
Lean development has about 59,000 lines with tests, no `sorry`, and only Lean's standard axioms. The
checker and the elaborator are executable functions.

All claims are about a fragment of ML modules: generative functors, type components without
parameters, and a core language without polymorphism. Functors are applied to named modules.

# Accepted programs are correct

:::claim "proved" "What the elaborator accepts is well-typed"
The term has the translation of the module's signature as its type, and the declarative rules
derive that signature. `elabModule_typed`, `elabModule_declW`, `subtypeB_soundW`.
:::

:::claim "proved" "Modules have exactly the fields their signature says"
This holds for the values modules evaluate to, tails included. `elab_representation2`,
`eval_representation2`, `type_safety`.
:::

:::claim "proved" "Every closed module evaluates to a value"
The language has no recursion. `elabModule_normalises`.
:::

:::claim "proved" "Hidden types and rows cannot be observed"
A client cannot tell apart two modules of the same signature that are related there, whatever types
and rows they hide. Clients are compared by integer results. `module_abstraction`, `ReprRow.same`.
:::

# Checking

:::claim "proved" "Checking terminates"
Subtyping and elaboration are total functions, because rows have levels. `subtypeB`, `elabModule`.
:::

:::claim "proved" "Without levels, subtyping is undecidable"
A machine halts exactly when one signature is a subtype of another. So levels, or some other
restriction, are needed. The encoding is Lillibridge's, carried over to rows. That the machines'
halting problem is undecidable is Pierce's theorem, cited here and not formalized.
`RowMachine.halts_iff_spec`.
:::

:::claim "on a fragment" "The checker accepts all that the specification allows"
_Proved for all signatures_ when every row is the exact remainder: `subtypeB_complete`,
`elabModule_complete`.

_Proved for any rows_ for sealing and for functors with row parameters, when the signatures inside
bind nothing themselves and have no signature or row components: `leT_fct_complete`, `leAT_ex_complete`. Rows may also occur inside functors.
Where a functor's result hides something and rows occur inside functors of that result, there is a
proviso: some solution must have rows that bind nothing inside and stay below a size limit, which the
checker needs in order to stop (`leT_fct_least`). And for libraries that contain such functors, when
hidden rows are tails of records: `leT_lib_complete`, `leAT_lib_complete`.

_Tested elsewhere:_ all of about 159,000 solvable problems with polymorphic functors inside were
solved. Earlier versions missed some, so the list of cases was found by search, not derived.
:::

:::claim "on a fragment" "Subtyping is transitive"
The specification's is, always: `SubW.trans`. What the checker decides is proved transitive on the
fragment above: `leT_trans_fct`, `leAT_trans_ex`. Elsewhere, none of about 107,000 tested chains
broke. A broken one would mean a rejected program, not a wrong one.
:::

:::claim "open" "Is the specification's subtyping decidable?"
With levels, the checker decides a relation between exact subtyping and the specification's.
:::

# Behaviour

:::claim "on a fragment" "It does not matter which row the checker picks"
Several rows may do for one subtyping. The choice cannot be observed for sealing and for
functors with row parameters, with a plain or an abstract result, when the signatures inside bind
nothing themselves, have no signature or row components, and hidden types have a name:
`coeAT_coherent`, `coeT_coherent`. Rows may occur
inside functors, with one exception: when a functor's result hides something, rows in that result must
be tails of records. The checker's coercion is compared with those for all other rows that bind nothing
inside. Sealing with a signature that names its hidden row, like `SERVER`, is covered when the exact
remainder will do: `coeAT_coherent_exact`.
:::

:::claim "on a fragment" "Programs without rows are F-ing's"
The elaborator accepts exactly the programs that F-ing's rules accept, with the same signatures:
`elabModule_iff_fing`. The rules are our transcription of the 2014 paper, for paths, structures,
`include`, generative functors, sealing and `where type`. Not covered: higher kinds, applicative
functors, first-class modules, a polymorphic core.
:::

# Operations on signatures

:::claim "proved" "Extension, removal and override give well-formed signatures"
With the expected subtyping. The operands must be well-formed. `ASig2.ext_sub`, `ASig2.remove_sub`, `ASig2.diff_sub`,
`ASig2.override_sub`. For `with`, only its elaboration is covered.
:::

:::claim "proved" "Equivalent signatures have the same normal form"
`Sig2.nf_canonical`, `Sig2.nf_eqv`, `Sig2.nf_nf`.
:::

:::claim "on a fragment" "The join is the best common lower bound"
Without hidden rows it is the greatest lower bound: `ASig2.join_glb`. With hidden rows it is the best
among those that share rows the same way (`joinFlex_J4_principal`), and a greatest one need not
exist. Shared functor components must be equivalent; they are not unified.
:::
