import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "Related Work" =>

To our knowledge, no published work gives ML signatures with abstract types row variables. The
closest systems have rows without abstract types, ML modules without rows, or rows only inside the checker.

# The closest

- *Rossberg, Russo, Dreyer: F-ing Modules* (TLDI 2010, JFP 2014). Our base. ML modules as System Fω,
  with abstract types in an outer quantifier. It covers more than our fragment.

- *Aponte: [Extending Record Typing to Type Parametric Modules with Sharing](https://inria.hal.science/inria-00074768)*
  (POPL 1993). Standard ML's structures and signatures as record types with rows, so that matching
  becomes unification. Programs have no row variables, and a functor still loses what its
  signature does not name.

- *Rossberg: 1ML* (ICFP 2015, JFP 2018). Modules as ordinary values. It names row polymorphism as
  future work, to make type inference complete; [this](inference/) is what we found. It stays decidable by splitting types into small
  and large, a two-level version of our idea.

- *Harper, Lillibridge* (POPL 1994); *Lillibridge: Translucent Sums* (thesis, 1997). Matching is
  undecidable once signatures can be abstracted. Our proof carries Lillibridge's encoding of
  Pierce's rowing machines over to rows.

- *Pierce: Bounded Quantification is Undecidable* (POPL 1992). The rowing machines, for System F with
  subtyping. Its conclusion suggests types "stratified into universes", which is the idea of our
  levels.

- *Blaudeau: [Retrofitting and strengthening the ML module system](https://clement.blaudeau.net/assets/pdf/thesis.pdf)*
  (thesis, 2024). The nearest to ours. It describes the problem of lost fields, and gives types to
  OCaml's abstract module types, which are like a row variable without named fields. His
  restriction is close to our level 0. His variables can stand for modules with _different_ abstract
  types; our rows cannot. Ours allow named fields next to the variable, and come with
  machine-checked proofs.

- *Mackay and others: [Syntactically Restricting Bounded Polymorphism](https://doi.org/10.1007/978-3-030-64437-6_7)*
  (APLAS 2020). Our level 0, for System F with subtyping.

- *Hu, Lhoták: [Undecidability of D<: and Its Decidable Fragments](https://arxiv.org/abs/1908.05294)*
  (POPL 2020). The closest in method: a mechanized proof that subtyping is undecidable, then
  decidable fragments.

- *Takikawa and others: Gradual Typing for First-Class Classes* (OOPSLA 2012). Typed Racket's mixins
  are row-polymorphic, but without width subtyping: a forgotten method is still there at run
  time. Our subtyping rebuilds the record, so it is not.

- *Makholm, Wells: mixin modules* (ICFP 2005). Rows for modules, without abstract types, which they
  name as further work.

:::more "Type inference with modules or rows"
- *Dreyer, Blume: Principal Type Schemes for Modular Programs* (ESOP 2007). Functors, sealing and the value
  restriction, for modules that are not values. Our fifth problem is theirs.
- *Russo: Types for Modules* (thesis, 1998). Inference with higher-order and first-class modules. A function on
  modules names a signature. The proofs are left as future work.
- *Tofte: Principal Signatures for Higher-Order Program Modules* (JFP 1994). For written signatures, without types.
  That they must stay right when hidden names become known is his point; we show it for signatures that are inferred.
- *Wand* (LICS 1987, corrigendum 1988) and *Gaster, Jones* (1996). Adding or replacing a field: the problem, and
  the "lacks" constraints behind our second rule.
- *Cousot: Types as Abstract Interpretations* (POPL 1997). A principal type is the common generalisation of all types
  of a program. Our proof starts from this, and shows it without unification.
- *Garrigue: A Certified Implementation of ML with Structural Polymorphism and Recursive Types* (MSCS 2015).
  Machine-checked principal types for objects and variants, without modules.
- *Vivien, Rémy, Refis, Scherer: Modular Explicits* (2024). Functions on first-class modules in OCaml. The signature is
  written, and principal types are a conjecture.
:::

:::more "Limits of rows"
*Tang and others: [Structural Subtyping as Parametric Polymorphism](https://arxiv.org/abs/2304.08267)*
(OOPSLA 2023). Rows cannot replace subtyping in full. This is why we keep both.
:::

:::more "Theories of rows"
- *Morris, McKinna: Rows by Any Other Name* (POPL 2019). Rose: a general theory of rows, translated to
  System F.
- *Hubers, Morris: Generic Programming with Extensible Data Types* (ICFP 2023). Fω with such rows.
- *Gaster, Jones: Extensible Records and Variants* (1996). The source of "lacks" constraints.
- *Harper, Pierce: Symmetric Concatenation* (POPL 1991). Merging records with disjoint fields.
- *Leijen: Scoped Labels* (TFP 2005). Rows with duplicate labels.
- *Fisher, Mitchell: On the Relationship Between Classes, Objects, and Data Abstraction* (TAPOS 1998). A class as an
  abstract row: its public methods are a bound, and its kind lists methods it is sure to lack.
- *League, Shao, Trifonov: Type-Preserving Compilation of Featherweight Java* (TOPLAS 2002). Existential rows of records:
  an object's type names the members of its static class, and hides the others. We hide rows in signatures, where matching has to find them.
- *Chlipala: Ur* (PLDI 2010) and *Garrigue: Private Row Types* (APLAS 2006). Rows _inside_ ML signatures.
:::

:::more "Other module systems"
- *Crary: Modules, Abstraction, and Parametric Polymorphism* (POPL 2017). Abstraction for a larger module
  language than ours, without rows, proved in Coq.
- *OCaml's [include functor](https://github.com/ccasin/RFCs/blob/include-functor/rfcs/include_functor.md)*
  (Jane Street). The caller keeps its components and adds the functor's result.
- *Russo: Non-Dependent Types for Standard ML Modules* (PPDP 1999). The view of signatures F-ing
  builds on.
- *Harper, Mitchell: On the Type Structure of Standard ML* (TOPLAS 1993). Modules with two universes.
- *Rossberg: 1ML with Special Effects* (WadlerFest 2016). Pure and generative functors by effects.
- *Dreyer, Rossberg: MixML* (ICFP 2008). Linking as merging.
- *White, Bour, Yallop: Modular Implicits* (2014). Implicit module arguments.
- *Tan, Khan, Oliveira: Polymorphic First-Class Environments* (2026) and *Toohey, Jamalzadeh, Xie:
  Record Types Everywhere* (2026). Environments as records.
:::

More detail, and what we read in full or only in part, is in
[prior-art.md](https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/prior-art.md). The survey started
from [modules-papers](https://github.com/xn-bdkaa/modules-papers).
