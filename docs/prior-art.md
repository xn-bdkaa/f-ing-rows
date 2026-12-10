# Prior art: rows and module systems

Searched 2026-12-10: the 42-paper `modules-papers` collection plus two rounds of web/arXiv
search. Verification is marked per entry. Entries tagged *(abstract/snippet)* are known only
from abstracts or search summaries; check them before relying on details.

**Bottom line:** no published work found applies row types or row polymorphism to ML-style
module signatures with abstract type components. The three closest leads were checked against
their full texts on 2026-12-10 (§3, §4): Rose/Rω mentions modules only in passing, Martini's
authors list ML-style type abstraction as future work, and Ur has rows *inside* signatures but
no row operations *on* signatures. The closest results either have rows over
records or classes *without* abstract types, or have ML modules *without* rows. Two results
mark the edges of the design space:

* full width subtyping cannot be encoded as row polymorphism (Tang et al.);
* row polymorphism combined with non-coercive width subtyping is unsound for extension
  (Typed Racket).

---

## 1. The F-ing / 1ML line (the base of this design)

**Rossberg, Russo, Dreyer. *F-ing Modules.* TLDI 2010; JFP 2014.** *(read in full)*
- ML modules elaborate into plain System Fω. Semantic signatures hoist every abstract type into
  an outer `∃`, so the remaining record has no inter-field dependency.
- Has width and depth subtyping (coercive: matching synthesises record-rebuilding coercions),
  `include`, and shadowing in binding sequences. **No mention of rows.**
- Relevance: this is the representation on which row operations become well-scoped. See
  `design.md` §1–2.

**Russo. *Non-Dependent Types for Standard ML Modules.* PPDP 1999; thesis 1998.** *(read in full)*
- Semantic structures are unordered finite maps, and generativity is `∃`. This is the origin of
  the non-dependent view F-ing builds on.

**Rossberg. *1ML: Core and Modules United.* ICFP 2015; JFP 2018.** *(read in full; quotes verified in the JFP text)*
- Modules are first-class values. The internal language is F-ing's semantic signatures plus a
  small/large type split.
- **Explicitly proposes row polymorphism as future work**, motivated by **type inference**.
  Width subtyping on records is what makes 1ML's inference incomplete:
  - *"The real solution of course would be to incorporate not just row inference but row
    polymorphism (Rémy, 1989), so that width subtyping on structures can be recast as
    universal and existential quantification over row variables. We leave investigating such
    an extension for future work."*
  - Future-work section: row polymorphism "could express width subtyping without compromising
    completeness of inference".
- Obstacles it names:
  1. **`include`** extends the scope with bindings determined by a structure type. If that
     type is row-polymorphic, environments Γ would have to be row-polymorphic too, or
     `include` restricted.
  2. **Small/large types:** "many current uses of subtyping on small types will require large
     types once they involve quantification of row variables."
- Relevance: the only source that suggests this direction. It frames it as an *inference*
  improvement, not as an interface algebra. Treated as future work in `design.md` §9.

**Rossberg. *1ML with Special Effects.* WadlerFest 2016.** *(read in full)*
- Effect polymorphism gives generativity polymorphism. It is a separate extension, but it shows
  1ML's purity / effect structure that row variables would interact with.

No follow-up extending 1ML or F-ing with rows was found (2015–2026).

## 2. Limits: what row polymorphism can and cannot replace

**Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley. *Structural Subtyping as Parametric Polymorphism.* OOPSLA 2023.** *(abstract)* [arXiv:2304.08267](https://arxiv.org/abs/2304.08267)
- A systematic study, for core records and variants, of when row and presence polymorphism can
  encode structural subtyping. It uses compositional translations, with type preservation and
  operational correspondence proofs.
- **Full subtyping cannot be encoded via polymorphism.** Restricted forms can, depending on
  restrictions on source and target types.
- Relevance: directly answers Rossberg's "recast width subtyping as quantification" in the core
  setting. The answer is *partially*. Design consequence: **keep** subtyping (depth on named
  fields), and use row variables only for the passed-through rest. Do not try to replace
  subtyping wholesale.

**DeYoung, Mordido, Pfenning, Das. *Parametric Subtyping for Structural Parametric Polymorphism.* 2023.** *(abstract)* [arXiv:2307.13661](https://arxiv.org/abs/2307.13661)
- A decidable fragment of structural subtyping with polymorphism and recursive type
  constructors. Background only.

## 3. Rows over module-like things (no abstract types)

**Takikawa, Strickland, Dimoulas, Tobin-Hochstadt, Felleisen. *Gradual Typing for First-Class Classes.* OOPSLA 2012** *(relevant sections read)*; **Takikawa et al. *Towards Practical Gradual Typing.* ECOOP 2015** *(relevant section read)*
- Typed Racket types **mixins** (functions from classes to classes) with **row polymorphism over
  class types**. A mixin adds methods and passes the rest through. This is the closest working
  system to "row-polymorphic functors".
- **Soundness hazard.** It allows row polymorphism on class types and width subtyping only on
  object types, because allowing both on classes is unsound. The verified reason (OOPSLA 2012
  §2): width subtyping on classes "forgets" methods *statically*, but they are still *present
  at run time*. A subclass can then define a method that already exists in the superclass,
  causing a run-time error. "Naive width subtyping for class types is unsound with respect to
  Racket's inheritance semantics."
- **Why it should not bite this design:** F-ing's subtyping is **coercive**. Matching
  synthesises a coercion that *rebuilds* the record with only the target's fields, so a
  forgotten field is really gone at run time. Disjoint extension `+` then cannot collide with a
  hidden field. This must be kept as an explicit invariant, especially for Layer 2 and for
  any optimisation that erases coercions. See `design.md` §4.5.
- Also: Typed Racket's typed *units* are experimental and have no row polymorphism (docs).

**Makholm, Wells. *Type inference, principal typings, and let-polymorphism for first-class mixin modules.* ICFP 2005; long version *Type Inference and Principal Typings for Symmetric Record Concatenation and Mixin Modules*, TR HW-MACS-TR-0030, 2005.** *(TR checked: abstract, introduction, §5 end, conclusion)*
- **Bowtie:** simple types for symmetric record concatenation, using row variables, with
  principal typings and no subtyping. Constraint solving for safe concatenation and selection is
  separated from unification. The naive system ("Casino") has NP-complete typability.
  **Martini** generalises Bowtie to mixin modules (imports, exports, symmetric linking, hiding),
  with type inference in O(n²) and let-polymorphism.
- **Verified: no type abstraction.** The authors say "further work is needed to add to Martini
  encapsulation and parameterization capabilities like those of the ML module language". Also:
  "let-polymorphism is not enough to support ML-style modules. Entire mixin modules can be
  polymorphic, but individual module components can not … ML-style modules also have features
  to address type abstraction and the diamond import problem. More work is needed to add such
  features to Martini."
- Relevance: the closest "rows for modules" result. It names **exactly this design's gap**
  (rows/concatenation plus ML-style type abstraction) as open. It is also evidence that
  concatenation-based module typing can have principal types without subtyping.

**Leijen. *Extensible records with scoped labels.* TFP 2005.** *(snippet)*
- Row-typed records; reportedly used to encode first-class modules in the MLF-based Morrow
  language. A term-level encoding, like the Handle pattern.

**Harper, Pierce. *A record calculus based on symmetric concatenation.* POPL 1991.** *(abstract)*
- Merges records with disjoint fields, using mergeability constraints and no subsumption. The
  ancestor of disjointness / lacks constraints for `+`.

**Gaster, Jones. *A polymorphic type system for extensible records and variants.* 1996.** *(not read)*
- Row polymorphism with *lacks* predicates in a qualified-types framework. Source of the
  `ρ # L` constraints used in Layer 2.

## 4. Row-type theories (core language)

**Morris, McKinna. *Abstracting Extensible Data Types: Or, Rows by Any Other Name* (Rose). POPL 2019.** *(abstract)*
**Hubers, Morris. *Generic Programming with Extensible Data Types* (Rω, an Fω extension with rows). ICFP 2023.** *(abstract)*
**Hubers, Ingle, Marmaduke, Morris. *Abstracting Extensible Recursive Functions* (Rωμ).** 2024. *(abstract)*
**(anon. snippet) *Extensible Data Types with Ad-Hoc Polymorphism.*** ACM 2025/26. *(snippet)*
- A general row theory abstracting over which row operations exist (containment and
  combination predicates, instantiated to e.g. overwriting or shadowing row theories). Rω is the
  candidate elaboration target for Layer 2.
- **Verified: modules are only mentioned in passing.** The ICFP 2023 paper (§2.2) says Rose
  "encompasses all of the above cases, as well as both simpler (e.g., unlabeled) and more
  complex (e.g. modules) cases", with no further development. Hubers's survey report *Records,
  Variants, and Row Types* says only that "records model objects and modules", and cites
  Makholm–Wells for first-class mixin modules. Neither treats signatures, abstract types or
  functors.
- Note: Rose's *overwriting* and *shadowing* row theories correspond to our `//` and to F-ing's
  binding-sequence shadowing. This is useful vocabulary if Layer 2 targets Rω.

**Chlipala. *Ur: Statically-Typed Metaprogramming with Type-Level Record Computation.* PLDI 2010; Ur/Web manual.** *(paper's module section and the manual's signature grammar checked)*
- Type-level records (kind `{κ}`) with first-class names, disjointness proofs, and maps and
  folds over rows. The most developed type-level row algebra in a real language.
- **Verified: rows live *inside* signatures, not as signatures.** Ur has an ML-inspired module
  system. Its signature language is standard (`sig … end`, `functor`, `where con`, `include`,
  `structure`, `signature`), plus a signature item `constraint c ~ c` (a record-disjointness
  constraint) and inferable type-level components. Functors such as the ORM `Table` take
  modules whose *components* are type-level records (`val cols = {A = …, B = …}`). There are no
  row operations on signatures and no row variables over signature components.
- Relevance: the nearest real system. It shows (a) disjointness constraints as signature items
  (cf. `ρ # L`), and (b) an alternative *encoding* of Layer 2: put the passed-through part in a
  row-kinded component instead of making the signature itself row-polymorphic.

**Ohori; SML#.** *(manual snippet)*
- Record polymorphism (kinded record type variables) in the **core** language of SML#. No
  interaction with SML#'s modules was found.

## 5. Rows *inside* modules (the converse direction)

**Garrigue. *Private Row Types: Abstracting the Unnamed.* APLAS 2006**; WG2.8 slides *Structural Types, Recursive Modules, and the Expression Problem.* *(abstract/slides)*
- OCaml signatures could not abstract the row variable of an object or polymorphic-variant
  type. Private row types leave it abstract. This is about abstracting core-level rows *in*
  signatures, not about signatures *being* rows. Relevant if Layer 2 rows ever appear inside
  core types.

## 6. Other module work touching records

- **Dreyer, Rossberg. *Mixin' Up the ML Module System* (MixML).** ICFP 2008. *(read in full)* Linking is merge without overriding. Renaming and removal operators are future work.
- **Tan, Khan, Oliveira. *Polymorphic First-Class Environments.*** 2026. *(read in full)* Run-time merge `+` of dependency-carrying environments. No sealing; dependent subtyping is future work.
- **Toohey, Jamalzadeh, Xie. *Record Types Everywhere.*** arXiv 2026. *(abstract)* First-class environments modelled with record types, mechanised in Lean 4.
- **White, Bour, Yallop. *Modular Implicits.*** 2014. *(read in full)* Structural (width) matching of implicit module arguments.
- **Jones. *Using Parameterized Signatures to Express Modular Structure*; *From Hindley-Milner Types to First-Class Structures*.** *(abstract)* First-class structures in a Haskell-like core, with no rows.
- **OCaml *Modular Explicits*** (Rémy et al.). *(snippet)* Core-level first-class modules require *named* signatures, the opposite of anonymous row-shaped signatures.

## 7. Gaps this design targets

(Re-checked 2026-12-10 against Rose/Rω, Hubers's survey, Makholm–Wells's TR and Ur. None covers
items 1–3. Martini's authors explicitly leave 3 open for ML-style type abstraction.)


1. Named row operations (`+ − \\ // \/`) on signatures **with abstract types**: semantics, and
   the override-vs-`where` distinction (no prior work found).
2. `\/` as sharing (unifying hoisted variables): no prior work found.
3. Row-polymorphic **functors** over ML signatures with abstract types. Typed Racket does this
   for classes without abstract types; Martini for value mixins.
4. 1ML's own future-work item (rows for inference), with its `include` and small/large
   obstacles, plus the Tang et al. limit.
