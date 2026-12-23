import VersoBlog
open Verso Genre Blog

#doc (Page) "Related Work" =>

To our knowledge, no published work applies row types or row polymorphism to ML-style module
signatures with abstract type components. The closest results either have rows over records or
classes _without_ abstract types, or ML modules _without_ rows.

# The base: F-ing modules and 1ML

- *Rossberg, Russo, Dreyer. F-ing Modules.* TLDI 2010; JFP 2014.
  ML modules elaborate into plain System Fω, with abstract types hoisted into an outer existential.
  Width and depth subtyping are coercive. This is the representation on which row operations
  become well-scoped. Matching is decidable because every abstract type is named by a component,
  and because signatures abstract over types only, never over signatures; soundness of the
  generative system is mechanized in Coq. F-ing covers more than our fragment: higher kinds, applicative functors, first-class
  modules, and any core language.

- *Russo. Non-Dependent Types for Standard ML Modules.* PPDP 1999.
  Semantic structures as unordered finite maps, and generativity as existential quantification:
  the origin of the non-dependent view F-ing builds on.

- *Rossberg. 1ML: Core and Modules United.* ICFP 2015; JFP 2018.
  Modules as first-class values over the same semantic signatures. Proposes row polymorphism as
  future work, to recast width subtyping as quantification over row variables and so recover
  completeness of type inference. Porting F-ing Rows to 1ML is our future work.
  1ML stays decidable by a two-way split: in matching, an abstract type may only be instantiated by
  a _small_ type, one that contains no abstract type or functor over types. Its termination
  measure (quantifiers first, then size) is the same idea as ours, which first counts row
  binders per level. Our levels are finer than two, but apply to _rows_ only: our type variables range over
  core types, as in ML. 1ML is more expressive elsewhere: first-class modules, type constructors
  as functors, pure (applicative) functors, and type inference. It also warns that quantifying
  over rows makes types large, which is the problem our levels address.

- *Harper, Lillibridge. A Type-Theoretic Approach to Higher-Order Modules with Sharing.* POPL 1994;
  *Lillibridge. Translucent Sums.* PhD thesis, CMU, 1997; *Rossberg. Undecidability of OCaml type
  checking.* Caml mailing list, 1999.
  Matching is undecidable once signatures can be abstracted. Rossberg coded one of Lillibridge's
  examples in OCaml, whose checker then loops. Our looping example is a version with rows.

- *Harper, Mitchell. On the Type Structure of Standard ML.* TOPLAS 1993.
  XML: predicative modules with two universes, the precedent for 1ML's small and large types.

- *Rossberg. 1ML with Special Effects.* WadlerFest 2016.
  Effect polymorphism and generativity polymorphism, which row variables would interact with.

# Limits of rows

- *Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley. Structural Subtyping as Parametric
  Polymorphism.* OOPSLA 2023. [arXiv:2304.08267](https://arxiv.org/abs/2304.08267)
  For core records and variants, full structural subtyping cannot be encoded by row and presence
  polymorphism. This is why F-ing Rows keeps subtyping and adds row variables alongside it.

- *Takikawa, Strickland, Dimoulas, Tobin-Hochstadt, Felleisen. Gradual Typing for First-Class
  Classes.* OOPSLA 2012; *Takikawa et al. Towards Practical Gradual Typing.* ECOOP 2015.
  Typed Racket gives mixins row-polymorphic class types, but forbids width subtyping on them,
  because forgotten methods remain at run time. Coercive subtyping, and our representation
  invariant, avoid this.

# Rows over module-like things

- *Makholm, Wells. Type Inference, Principal Typings, and Let-Polymorphism for First-Class Mixin
  Modules.* ICFP 2005.
  Mixin modules typed by symmetric record concatenation with row variables. The authors name
  ML-style type abstraction as further work: the gap F-ing Rows addresses.

- *Harper, Pierce. A Record Calculus Based on Symmetric Concatenation.* POPL 1991.
  Merging records with disjoint fields: the ancestor of disjointness constraints for extension.

- *Gaster, Jones. A Polymorphic Type System for Extensible Records and Variants.* 1996.
  Lacks predicates, the source of the constraints on row variables in Layer 2.

- *Leijen. Extensible Records with Scoped Labels.* TFP 2005.
  Row-typed records with duplicate labels, used to encode first-class modules at the term level.

# Row theories

- *Morris, McKinna. Abstracting Extensible Data Types: Or, Rows by Any Other Name.* POPL 2019.
  Rose: row theories with containment and combination predicates, translated into System F by
  evidence passing. Layer 1 needs only its simple row theory, and Layer 2's plain-Fω target
  follows its evidence-passing approach.

- *Hubers, Morris. Generic Programming with Extensible Data Types.* ICFP 2023.
  Rω, an extension of Fω with Rose-style rows; the alternative target for Layer 2.

- *Chlipala. Ur: Statically-Typed Metaprogramming with Type-Level Record Computation.* PLDI 2010.
  Type-level records with disjointness constraints. Rows live _inside_ Ur's signatures, not as
  signatures.

- *Garrigue. Private Row Types: Abstracting the Unnamed.* APLAS 2006.
  Abstracting core-level row variables in OCaml signatures: rows inside modules, the converse
  direction.

# Other module systems

- *Dreyer, Rossberg. Mixin' Up the ML Module System.* ICFP 2008.
  MixML: linking as merge without overriding. Renaming and removal are left as future work.

- *White, Bour, Yallop. Modular Implicits.* 2014.
  Implicit module arguments resolved by width matching; with Layer 2, they could be
  row-polymorphic.

- *Tan, Khan, Oliveira. Polymorphic First-Class Environments.* 2026.
  Run-time merge of dependency-carrying environments.

- *Toohey, Jamalzadeh, Xie. Record Types Everywhere.* 2026.
  First-class environments modelled with record types, mechanised in Lean 4.

# The paper collection

The literature survey started from a curated collection of papers on ML module systems:
[modules-papers](https://github.com/xn-bdkaa/modules-papers).
