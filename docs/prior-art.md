# Prior art: rows and module systems

Searched 2026-12-10: the 42-paper [`modules-papers`](https://github.com/xn-bdkaa/modules-papers) collection plus two rounds of web/arXiv
search. Verification is marked per entry. Entries tagged *(abstract/snippet)* are known only
from abstracts or search summaries; check them before relying on details.

**Bottom line (see §0 for the check of 2026-12-24):** no published work found applies row types or row polymorphism to ML-style
module signatures with abstract type components. The three closest leads were checked against
their full texts on 2026-12-10 (§3, §4): Rose/Rω mentions modules only in passing, Martini's
authors list ML-style type abstraction as future work, and Ur has rows *inside* signatures but
no row operations *on* signatures. The closest results either have rows over
records or classes *without* abstract types, or have ML modules *without* rows. Two results
mark the edges of the design space:

* full width subtyping cannot be encoded as row polymorphism (Tang et al.);
* row polymorphism combined with non-coercive width subtyping is unsound for extension
  (Typed Racket).

For type inference (principal types with rows, abstract types and functors) see the check of 2026-12-26 in [`inference.md`](inference.md).

---

## 0. Novelty check of 2026-12-24

Read for this check: Blaudeau's thesis (§2.4, §4.5, ch. 6 and 7), Mackay et al. APLAS 2020 (§1-3), Tang et al.
(§1, 2, 7), Hu and Lhoták (§1-4, 7), Garrigue 2006 (§1, 2), Xie et al. 2020 (§1), Gaster and Jones, Crary 2017,
Mackay et al. POPL 2020, DeYoung et al., Toohey et al. (the last five: introduction and a search for our terms).
Not obtained: Shao 1999, Leijen 2005 in full, *Zippers* (POPL 2025).

**Verdict.** No paper found has row variables over ML signature components *in the language* (for rows as a means of checking modules, see Aponte 1993 below, found 2026-12-27). The gap is narrower than we wrote:
one neighbour, Blaudeau's thesis, is closer than anything listed before, and in one respect goes further than we do.

| Our claim | Closest work | What is left as ours |
|---|---|---|
| Functors keep what they do not name | Blaudeau's thesis names the problem (§6.1.1, p. 158) and has no typed solution; OCaml's `include functor` avoids it at the call site | the solution: `..ρ` next to named fields, lacks constraints, override |
| Hidden rows | for classes: Fisher and Mitchell 1998, §6.1, an abstract row with a bound and a list of absent methods; for records: League, Shao, Trifonov, TOPLAS 2002, §4, `∃ρ. {l : τ; ρ}` with lacks constraints; for signatures: abstract signatures, formalized in the thesis, §4.5 | in signatures: named fields next to the variable, rows as components, found by matching; mechanized proofs |
| Undecidable without levels | Harper and Lillibridge; Lillibridge's conditions already cover our case | a mechanized proof for rows; not a surprise |
| Level 0 | Pierce 1992, §12 (a remark); thesis (§2.4.3: "simple" signatures); Mackay et al. APLAS 2020 (System F<:^R) | that it works for rows, with proofs |
| Levels above 0 | Pierce 1992, §12: "types are stratified into universes"; thesis, p. 112: "level 1 of predicative instantiation", level 2 "not justified" | proofs only |
| Abstraction for modules | Crary, POPL 2017: more general, and in Coq | hidden rows; coherence of the choice of row |
| Least solution for hidden rows, with a completeness proof | nothing found | ours, on the fragment stated |

**Blaudeau. *Retrofitting and strengthening the ML module system.* Thesis, Université Paris Cité, defended 11 December
2024** ([PDF](https://clement.blaudeau.net/assets/pdf/thesis.pdf); post-defense version of May 2026).
* *Our motivation, in print* (p. 158): with `include Y` in a functor, "F can be used only to extend it beyond the field
  of S, other extra-fields are lost". He calls this "not satisfactory" and "a missing construct for open-flat
  composition". The workarounds are a temporary module, or `include functor`.
* *Abstract signatures* (§2.4, §4.5): `module type T` as a universal in functors and an existential in signatures, with
  a UDP library whose interface is hidden, much like our `SERVER`. Typed in Mω by an extension of Fω with kind
  polymorphism. Only "simple" signatures may instantiate one. Decidability is argued in a sentence, not proved;
  nothing is mechanized. No fields next to the variable, no lacks constraints.
* *What it does and we do not.* Every occurrence of an abstract signature has its own abstract types ("flexroots",
  after Shao 1999). So `module X1 : T  module X2 : T` accepts modules with different types `t`. **Our row stands for one
  fixed list of components, with its types already chosen**: such an argument is rejected, and a row with an undefined
  `type t` cannot be written (`ExamplesTests.lean`, "One row, two abstract types"). Two rows, or wrapping the module in
  a functor without arguments, get around it. We stay in plain Fω in return. Options: `row-parameters.md`.
* He lists mechanization and a semantic proof of abstraction as future work (ch. 7).

**Mackay, Potanin, Aldrich, Groves. *Syntactically Restricting Bounded Polymorphism for Decidable Subtyping.* APLAS
2020.** Splits the types of F<: in two: "restricted" ones contain no bounded quantifier, and bounds may be compared
contravariantly only between those. This is our level 0 for F<:. Must be cited with levels. Their POPL 2020 paper does the
same for Wyvern (path-dependent types, first-class modules), with proofs in Coq; the restriction there is
material/shape separation (Greenman et al. 2014).

**Pierce. *Bounded Quantification is Undecidable.* POPL 1992** *(§7-10 and 12 read)*. The machines are called *rowing* machines (we
wrote "row machines" until 2026-12-24). Halting is undecidable for them: Fact 9.4 and Corollary 10.6. Among "useful fragments"
that are "easily shown to be decidable", §12 lists "a predicative fragment where types are stratified into universes and the
bound of a quantified type lives in a lower universe than the quantified type itself". That is the idea of our levels, for F<:.

**`include functor`** ([RFC](https://github.com/ccasin/RFCs/blob/include-functor/rfcs/include_functor.md), in Jane Street's
compiler). `include functor F` applies `F` to the structure written so far and includes the result. The RFC reports more
than 30,000 uses at Jane Street. It shows that adding to a module by functor is common, and it is the strongest
objection to rows: the caller keeps everything without them, also when components are replaced. It does not help a
functor whose own result must be the whole module (functors over functors), nor hiding components beside named ones.
Tested on OCaml: `usefulness.md`.

**Crary. *Modules, Abstraction, and Parametric Polymorphism.* POPL 2017.** Logical equivalence for a module calculus with
applicative functors and sealing coincides with contextual equivalence. All in Coq. Our abstraction theorem is weaker
(closed clients with integer results); only the rows are new.

**Xie, Oliveira, Bi, Schrijvers. *Row and Bounded Polymorphism via Disjoint Polymorphism.* ECOOP 2020.** Rows encoded by
disjoint intersection types. Records only: no modules, no existentials.

**White. *Girard's paradox in OCaml modules*** ([code](https://github.com/lpw25/girards-paradox)). Unrestricted abstract
module types also type a program of the absurd type.

**Aponte. *Extending Record Typing to Type Parametric Modules with Sharing.* POPL 1993; INRIA report RR-1905** *(report: introduction, §1, §6.2 to §7 and the
type rules read, 2026-12-27)*. Missed until now, and must be cited. She represents Standard ML's structures and signatures by Rémy's extensible record types, with row
variables, and turns matching and sharing into unification. Principal signatures follow. The rows are a means of checking. A signature written by the user has no row
variable, and the type of a functor's result does not depend on what matching drops: the lost components stay lost. Value and type components are left
out. So "rows for ML modules" as such is hers; row variables in signatures, for keeping and hiding the rest, next to abstract types, are not.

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

No follow-up extending 1ML or F-ing with rows was found (2015–2026; searched again 2026-12-23).

### Positioning, checked against the papers' text (2026-12-23)

**F-ing (JFP 2014).**
* Our reference rules (`FingRules.lean`) cover Figs. 11, 13 and 14 for kind Ω, a monomorphic core
  and generative functors. Not covered: higher kinds, core subtyping, `M.X` for arbitrary M,
  first-class modules (§6), applicative functors (§7), sharing of values and modules.
* One difference was found and fixed: B-MOD requires "Σ not atomic", so `module M = x` with `x` a
  value is rejected. TLDI 2010 lacks the condition. Our earlier figure numbers did not match the
  JFP text.
* Remaining differences are of presentation and are listed in `FingRules.lean`.
* Decidability there: matching targets are explicit (every abstract type rooted, Lemma 5.3), and
  substitution of types cannot change the structure of a signature (Cor. 5.8, 5.9). F-ing calls
  the ban on abstracting over signatures "the real essence of the core/module language
  stratification". Row variables break exactly this property, since a row can carry signatures.
* F-ing's soundness is mechanized in Coq (§10). Being machine-checked is not what sets us apart;
  the paper reports no mechanized decidability or completeness.

**1ML (ICFP 2015; JFP 2018).**
* Two universes, small and large, after Harper and Mitchell's XML. Only small types can instantiate
  `type` in matching. Large ones need an explicit wrap (§5.1), which subtyping does not enter.
* The termination measure is lexicographic: quantifiers, then size (§4.3, Lemma 4.4). Our measure
  for small rows was the same argument; the stratified one counts row binders per level first.
* Levels here (`levels.md`) are finer than two but are for rows only. Type variables range over core types. So
  this is not a universe hierarchy for types and not a generalization of 1ML.
* 1ML has first-class modules, higher-order functions as functors, pure (applicative) and impure
  (generative) arrows, and inference (incomplete). We have none of the first, third or fourth;
  our functors are higher-order but generative and second-class.

**Undecidability.** Lillibridge's thesis (CMU-CS-97-122, 1997, §10.6-10.9, *read*) proves subtyping of
translucent sums undecidable, by Pierce's rowing machines (*Bounded quantification is undecidable*), and
isolates what is needed: contravariance, opaque types, transparent types, and forgetting from one to the
other. `Undecidable.lean` follows it.

**OCaml's abstract module types.** Blaudeau, *Rethinking OCaml abstract signatures* (Gallium blog, 1 December 2023,
*read*). `module type T` as a parameter is close to a row variable without named fields. The post recalls that
unrestricted instantiation makes the type checker loop, proposes that only *simple* signatures (abstract types
allowed, abstract module types not) may instantiate one, and mentions universe-like levels above that: "we have
found no example where this was useful". Our level 0 is close to his restriction. New here: named fields next to
the variable, lacks constraints, rows as a component, and proofs. Not yet read in full: Blaudeau, Rémy, Radanne,
*Fulfilling OCaml Modules with Transparency* (OOPSLA 2024) and *Avoiding Signature Avoidance in ML Modules with
Zippers* (POPL 2025).

**Undecidable subtyping, then decidable fragments.** Hu and Lhoták, *Undecidability of D<: and Its Decidable
Fragments* (POPL 2020, [arXiv:1908.05294](https://arxiv.org/abs/1908.05294); introduction and conclusion *read*).
Mechanized in Agda and Coq, by reduction from F<:⁻, with algorithms sound and complete for two fragments.

**The loop.** Harper and Lillibridge (POPL 1994), Lillibridge's thesis (1997); Rossberg coded one of
the thesis's examples in OCaml (Caml list, 12 July 1999). `TermLoop.lean` is the row version.

## 2. Limits: what row polymorphism can and cannot replace

**Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley. *Structural Subtyping as Parametric Polymorphism.* OOPSLA 2023.** *(§1, 2 and 7 read; proofs not checked)* [arXiv:2304.08267](https://arxiv.org/abs/2304.08267)
- A systematic study, for core records and variants, of when row and presence polymorphism can
  encode structural subtyping. It uses compositional translations, with type preservation and
  operational correspondence proofs.
- **Full subtyping cannot be encoded via polymorphism.** Restricted forms can, depending on
  restrictions on source and target types.
- More exactly (Fig. 1, §4.5, §6): row polymorphism alone has no type-only encoding of record *width* subtyping; with
  rank-1 types and inference, even full subtyping can be encoded, on restricted types. So inference is what makes
  Rossberg's idea work, and 1ML with rows remains plausible.
- Relevance: directly answers Rossberg's "recast width subtyping as quantification" in the core
  setting. The answer is *partially*. Design consequence: **keep** subtyping (depth on named
  fields), and use row variables only for the passed-through rest. Do not try to replace
  subtyping wholesale.

**DeYoung, Mordido, Pfenning, Das. *Parametric Subtyping for Structural Parametric Polymorphism.* 2023.** *(introduction)* [arXiv:2307.13661](https://arxiv.org/abs/2307.13661)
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

**Gaster, Jones. *A polymorphic type system for extensible records and variants.* 1996.** *(skimmed; `r \ l`, "r lacks l", checked)*
- Row polymorphism with *lacks* predicates in a qualified-types framework. Source of the
  `ρ # L` constraints used in Layer 2.

## 4. Row-type theories (core language)

**Morris, McKinna. *Abstracting Extensible Data Types: Or, Rows by Any Other Name* (Rose). POPL 2019 (PACMPL 3, Article 12).** *(read: §1–4 in full, §5–7; proofs not checked)*

*What it is.*
- A Hindley–Milner language with **qualified types** (Jones). It is **not** an Fω calculus;
  that is Rω, below.
- Records `Πζ` and variants `Σζ` are built from rows ζ. All row structure is expressed by two
  predicates:
  - **containment** `ζ₁ ≲ ζ₂`, which types projection `prj : Πζ₂ → Πζ₁` and injection `inj`;
  - **combination** `ζ₁ ⊙ ζ₂ ∼ ζ₃`, which types concatenation `⋆ : Πζ₁ → Πζ₂ → Πζ₃` and
    branching `▽`.

  Labels are singleton records `ℓ ◃ M`.
- **Row theories** (Def. 1) are triples ⟨R, ∼, ⇒⟩ of syntactic rows, an equivalence, and an
  entailment for the two predicates. Models are **partial monoids** (Def. 2). Rose is
  parameterised by the theory:
  - **simple rows:** unique labels, disjoint combination, partial union of maps;
  - **scoped rows** (Leijen/Koka): duplicates shadow, combination is non-commutative, with
    left/right containment;
  - **unlabeled rows**;
  - **trivial rows:** plain products and coproducts, used as the semantic target.
- Note: "overwriting" is *not* a separate theory in the paper. **Update/override is derived in
  simple rows** as `(x ◃ v) ⋆ prj r`. The caller picks which sub-row `prj` keeps, so the same
  term types both extension and update (§2.2).

*Semantics and metatheory.*
- A typing-directed translation into **F⊗⊕**: System F with n-ary products and sums, and no
  labels or row machinery in the target.
- **Predicates are interpreted by evidence**: containment evidence is the projection/injection
  function, and combination evidence is the concatenation/branching function. Qualified types
  `ψ ⇒ ρ` become functions taking that evidence (dictionary passing).
- Simple and scoped rows reach F⊗⊕ via **row-theory translations** into trivial rows (Def. 16,
  Thm 17, Prop. 18). The translations insert mediating permutation terms.
- **Principality** (Thm 11), **soundness of the translation** (Thm 12) and **coherence** for
  coherent terms (Thm 15).

*Modules.* The only treatment is in related work, and it is about Makholm–Wells:
- "Martini can be captured by Rose, by observing that its module types (that is, its pairs of
  rows) themselves form a partial monoid";
- "a practical instantiation of Rose might use simple rows to capture extensible data types,
  while using Martini like rows to capture module structure".

There are no abstract types and no functors.

*What it gives this design.*
1. **Layer 1 needs only the simple row theory and two primitives**, `prj` (containment) and `⋆`
   (disjoint combination):
   - `S − l` and `S₁ \\ S₂` are `prj`;
   - `S₁ + S₂` is `⋆`;
   - `S₁ // S₂` is `S₁ ⋆ prj S₂`, Rose's update encoding;
   - `S₁ \/ S₂` is `S₁ ⋆ prj S₂` plus an agreement (unification) condition on shared labels.
2. **Option (b) of `design.md` §4.3 is validated.** Rose shows row polymorphism can be
   compiled *away* into plain System F by passing evidence (projection and concatenation
   functions), with principality and coherence. So Layer 2 can target **plain Fω**, F-ing's own
   target, by evidence passing, instead of requiring Rω. The likely shape:
   - a row-polymorphic functor `∀ρ. named ⊙ ρ ∼ ζ ⇒ Πζ → …` becomes type-polymorphic over the
     record type;
   - it takes the concatenation and projection evidence as extra arguments.

   *(This is my reading of the generic translation. The paper's evidence families are indexed
   by ground row instantiations, and the treatment of row-variable types in Fig. 8 was not fully
   legible in the text extraction, so check against the PDF.)*
3. **Lacks constraints become definedness of `⊙`.** `ρ # L` is the satisfiability of
   `(named) ⊙ ρ ∼ ζ` in the simple theory. The two formulations are interchangeable. Gaster–Jones
   give lacks a concrete offset evidence; Rose subsumes it.
4. **Input to decision D1** (`layer2.md` §9). Rose does *not* fix the projected sub-row to an
   "exact remainder". `prj`'s result row is a type variable chosen by the context (the caller),
   and principal types are kept as qualified types. This is an alternative to our
   exact-remainder rule: keep the passed-through part as a constrained variable resolved at the
   use site. It may dissolve the variance trap of `layer2.md` §4.2, but it needs a module-level
   analogue of qualified-type inference.

**Hubers, Morris. *Generic Programming with Extensible Data Types; Or, Making Ad Hoc Extensible Data Types Less Ad Hoc* (Rω). ICFP 2023.** *(§2 read)*
- Rω extends **Fω** with row types in Rose's style. Adds predicates and type-level maps over
  rows for generic programming (e.g. functoriality constraints on remainders).
- The "modules" mention is in §2.2: Rose "encompasses all of the above cases, as well as both
  simpler (e.g., unlabeled) and more complex (e.g. modules) cases". It is not developed. §2.2
  also names *overwriting* and *shadowing* as alternative row theories.
- Relevance: option (a) for Layer 2 (an Fω-with-rows target), if evidence-passing into plain Fω
  (point 2 above) turns out insufficient.

**Hubers, Ingle, Marmaduke, Morris. *Abstracting Extensible Recursive Functions* (Rωμ).** 2024. *(abstract)*
**(anon. snippet) *Extensible Data Types with Ad-Hoc Polymorphism.*** ACM 2025/26. *(snippet)*
- Follow-ups: recursive types and functions over extensible data; rows plus type classes.

**Hubers. *Records, Variants, and Row Types* (survey report).** *(introduction checked)*
- Says only that "records model objects and modules", citing Makholm–Wells. No module
  treatment.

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

**Garrigue. *Private Row Types: Abstracting the Unnamed.* APLAS 2006**; WG2.8 slides *Structural Types, Recursive Modules, and the Expression Problem.* *(§1-2 read)*
- OCaml signatures could not abstract the row variable of an object or polymorphic-variant
  type. Private row types leave it abstract. This is about abstracting core-level rows *in*
  signatures, not about signatures *being* rows. Relevant if Layer 2 rows ever appear inside
  core types.

## 6. Other module work touching records

- **Dreyer, Rossberg. *Mixin' Up the ML Module System* (MixML).** ICFP 2008. *(read in full)* Linking is merge without overriding. Renaming and removal operators are future work.
- **Tan, Khan, Oliveira. *Polymorphic First-Class Environments.*** 2026. *(read in full)* Run-time merge `+` of dependency-carrying environments. No sealing; dependent subtyping is future work.
- **Toohey, Jamalzadeh, Xie. *Record Types Everywhere.*** [arXiv:2610.27519](https://arxiv.org/abs/2610.27519), 2026. *(skimmed: no abstract types; type components are its future work)* First-class environments modelled with record types, mechanised in Lean 4.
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
