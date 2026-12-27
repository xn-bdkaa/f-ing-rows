# Sections 8 to 10, first draft: mechanization, related work, limits

*2026-12-24. Follows `paper-guarantees.md`.*

---

## 8. Mechanization

All results of this paper are mechanized in Lean 4, with one exception: that the halting of rowing machines is undecidable (Theorem 4.1), which is
Pierce's. The development does not use Mathlib or other libraries. It has about 65,000 lines with some 3,100 theorems, no `sorry`, and
uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). It contains more than the paper: normal
forms for signatures, and a join of signatures that shares hidden rows.

**What is verified is what runs.** The checker and the elaborator are Lean functions, and the theorems are about these functions, not about a
model of them. They terminate, so Lean accepts them as definitions and can evaluate them. The examples of this paper are evaluated
when the development is built: about a thousand checks of the form "this program is accepted" and "this one is rejected". A mistake in an
example breaks the build. The input is an abstract syntax tree; there is no parser.

**What is trusted.** Besides Lean, a reader has to trust the definitions: well-formedness, subtyping (Figure 2), the rules for modules
(Figure 3), and typing and evaluation of System F. For conservativity over F-ing one also has to trust our transcription of its rules, and for
undecidability the definition of rowing machines.

**The role of tests.** Brute-force search for counterexamples was part of the work, not an afterthought. It showed that our first
restriction on rows is not transitive (Appendix A.3), that neither the smallest nor the largest row suffices (§6.1), and that the interpolation
missed cases that we had taken for complete. Several of the theorems in §6 were attempted only after the tests had stopped finding
errors. In the other direction, a proof attempt found an error that the tests had not: programs with hidden rows of a shape
that was not in the pool. We conclude that both are needed.

## 9. Related work

**Abstract module types in OCaml.** The feature closest to ours is OCaml's `module type T` as a parameter or as an abstract component. In his thesis,
Blaudeau [2024] explains it as quantification over signatures, elaborates it into an extension of System Fω, and argues that only *simple* signatures,
without abstract module types inside, should instantiate it. This is a restriction like our plain rows. He also describes the
problem of functors that lose components. There are three differences. A row variable can stand next to named fields, with a lacks constraint; an
abstract module type cannot. Our proofs, of termination in particular, are complete and mechanized. In the other direction, his variables are more
general: every occurrence of an abstract module type has its own abstract types, following the *flexroots* of Shao [1999]. Our row stands for
one choice of types. We come back to this in §10.

**F-ing modules and 1ML.** We build on the representation of signatures by Russo, and by Rossberg, Russo and Dreyer [2014]. They ban abstraction over
signatures, which gives them decidability, and prove soundness in Coq. 1ML [Rossberg 2018] makes modules first-class and splits types
into small and large, where only small ones can be put for a type variable. He names row polymorphism as future work, as a means to
make type inference complete. We have rows, but neither first-class modules nor inference. Tang et al. [2023] show how far rows can replace
subtyping for plain records: not in general, but on restricted types with inference. This suggests that Rossberg's plan can work, and that
subtyping should not be given up for it.

**Undecidable subtyping.** That subtyping with signature variables is undecidable goes back to Harper and Lillibridge [1994] and to Lillibridge's thesis
[1997], who encodes Pierce's rowing machines [1992]. Our proof follows his. Pierce already lists a remedy: types "stratified into universes". Mackay et
al. [APLAS 2020] make a closely related restriction for System F<:, in which only types without bounded quantifiers are compared
contravariantly as bounds, and prove it decidable. Their POPL 2020 paper treats Wyvern, a language with path-dependent types and first-class modules, with proofs in Coq.
Hu and Lhoták [2020] are closest in method: a mechanized proof that subtyping of D<: is undecidable, and decidable fragments with sound and
complete algorithms. We differ from the last two in that we do not prove decidability of the restricted relation, only that our checker terminates,
and that it decides the relation on a fragment.

**Rows for module-like things.** Makholm and Wells [2005] type mixin modules with row variables and infer principal types. They have no abstract types, and
name ML-style abstraction as future work. In Typed Racket, mixins are polymorphic in the methods that they do not name [Takikawa et al. 2012].
There, classes have no width subtyping (§3.4). Ur [Chlipala 2010] has rows of types as *components* of ML signatures, and constraints that rows are
disjoint, but no variables for the rest of a signature. OCaml's private row types [Garrigue 2006] abstract the row of an object or
variant type in a signature, which again is a row inside a component.

**Theories of rows.** Lacks constraints are from Harper and Pierce [1991] and Gaster and Jones [1996]. Rose [Morris and McKinna 2019] is a general theory
of rows, with a translation into System F with products and sums that passes functions for projection and concatenation. We need less, since our functors never
compute with a row: a tail is one value. Hubers and Morris [2023] extend System Fω with rows. In calculi with disjoint
intersection types, rows can be encoded [Xie et al. 2020]; these calculi have no existential types.

**Mixins and linking.** MixML [Dreyer and Rossberg 2008; Rossberg and Dreyer 2013] merges modules with holes, recursively. The merge is between known signatures.
`include functor` in Jane Street's OCaml applies a functor to the structure written so far and keeps both (§1). Ramsey, Fisher and Govereau [2005] have a
rich language of operations on signatures: adding, removing and replacing components, and combining two signatures. They act on known
signatures.

**Abstraction and coherence.** Crary [2017] proves an abstraction theorem for a module calculus with applicative functors, sealing and singleton kinds, and that
his logical relation coincides with contextual equivalence. All is mechanized. Ours is simpler, for a smaller language; what we add is that
rows can be hidden and that their choice has no effect. Coherence by a logical relation has been shown, also in Coq, for calculi with
disjoint intersection types [Bi et al. 2018], where the ambiguity comes from merging values.

**Rows for checking modules.** Aponte [1993] represents the structures and signatures of Standard ML by Rémy's extensible record types, and turns signature
matching and sharing into unification. Her rows are a means of checking: programs cannot name the rest of a structure, and a functor's result does
not keep it.

*To our knowledge, no other system lets programs name the remaining components of ML signatures with abstract types.*

## 10. Limits and future work

**The core language.** It has functions, integers and base types. Without polymorphic values and type constructors, the functors of §2.4 cannot be written as
they are. Type components with parameters need System Fω as the target. In F-ing modules this is a routine extension. We
expect the same here, but matching then solves for type functions, and our completeness proofs would have to be redone.

**Applicative functors.** Ours are generative. With applicative functors, a hidden row in a result would have to be a function of the parameter, as abstract types are.

**One row, several types.** A row stands for components whose types are chosen. So a library cannot put two implementations with different private types
behind one hidden row, as abstract module types allow. A possible extension declares which types vary: `row udp (t)`, used as `sig type t; ..udp(t) end`.
A row variable would then stand for a function from types to rows. This again needs type functions in the target, but not the polymorphism over kinds
of Blaudeau's encoding.

**Unknown changes.** A row describes an unknown rest. The signature of `Compose` takes middleware that keeps the rest, not one that adds to it
(§2.2). To say "adds something unknown", one would need functions from rows to rows.

**Checking.** Three questions are open. Is subtyping with plain rows decidable? Is our interpolation complete for polymorphic signatures (§6.4)? And can the
size limit for hidden rows be shown to be large enough, or be removed (§6.2)?

**Coherence.** It is not proved for signatures that contain polymorphic functors, for signature components, or for a functor whose result hides a row and names it.

**Inference and first-class modules.** Rows were proposed for 1ML to make inference complete. A language with first-class modules, in the style of 1ML,
where functions on modules are inferred to be polymorphic in the components that they do not use, would test that idea. We
see this paper as the ground for it.

---

## Notes for authors

* **Counts** (2026-12-24): 64,682 lines without the archive, of which about 2,600 are test files; 3,102 theorems; 1,003 checks (`#guard`). The parts:
  subtyping and its checker with interpolation 7,100; the join 11,400; normal forms 5,000; abstraction and coherence 4,600; F-ing 2,500; undecidability 2,200.
* **Read in full or in the relevant parts:** see `prior-art.md`. **Not read:** Shao 1999 (cited through Blaudeau), Harper and Pierce 1991 (abstract), Rossberg and
  Dreyer 2013 beyond the ICFP version, and Bi et al. 2018 (abstract and introduction).
* **"A routine extension"** for F-ing: they do it. That it is routine here is an expectation, and the text says so.
