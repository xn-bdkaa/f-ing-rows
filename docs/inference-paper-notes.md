# Notes on the inference draft

For [`inference-paper.md`](inference-paper.md): what has been checked, and how.

* **Programs:** all in `1ml/rows/paper.txt`, run with `-strict -c`. `withTotal` is `intro_1`. Program 3 is `p3`, `p3_order` (with the rules), `bad_p3_old` (the other meaning, which only the version without the rules gives).
* **Rule names** differ from `inference.md`: E here is F there; E there was dropped.
* **Theorem 1** is for the language of `OneML/`, where fields can be dropped at every application, not for the language of §4.
* **The original prototype** (commit 96d694b, built and run 2026-12-27) rejects `withTotal`: by its published rules a type with fixed fields exists, but selection from an unknown record fails in it because of a bug
  (`rows/NOTES.md`), and an included unknown record is `{}` (`elab.ml`, `InclB`).
* **Before others read it, check:** (a) *done 2026-12-27:* 1ML's published rules type `withTotal`, with fixed fields. By the rules of the 2016 draft of the journal version (Figures 7, 8, 12): `fun x` stands for `fun (x : _)`, and T-INFER guesses the small type
  `σ = {new : α; show : α →I int; rate : int}`. B-INCL gives the bindings `new`, `show`, `rate` from E-VAR; B-VAR gives `total : int` by E-DOT and E-APP; B-SEQ joins them, as the labels differ. E-FUN gives the pure expression a type `σ →I {…; total : int}`, and E-GEN generalises `α`. At `withTotal Account`, E-INST takes `Account`'s abstract type for `α`,
  and `Account ≤ σ` by S-STR and S-EMPTY, which forget `t` and all fields not in `σ`. By hand, not in Lean;
  (b) references: bibliographic data checked 2026-12-27 (Crossref, publishers' pages, the reports themselves). Not confirmed: the last page of Reynolds 1970b;
  (c) read at the source: Gelain et al. (all); Tofte (§1 to §3, §5, §6.3, §7); Wand's corrigendum (his announcement of 1988 on the types list, which has the example); the section on implicit references in GEDANKEN (report of 1969); quotations from Russo (in the edition of 2003), Dreyer and Blume, Vivien et al., Rossberg (draft of 2016 of the journal version); Tang et al. (§1, §2, §5.4, §6, §7, version 2 on arXiv; proofs not checked; the theorem numbers are the same in the published version); Cousot 1997 (§11 to §13, §17); Simon 2014 (abstract, introduction, §3 to §4 in part); Aponte 1993 (the report RR-1905: introduction, §1, §6.2 to §7, appendices B and C); O'Brien et al., version 3 (abstract, §1, §2.4, §2.5, §7);
  Cerna and Kutsia's survey of anti-unification (§5, applications: type *errors*, not type inference).
  Only abstract, introduction, or a search in the text: Garrigue (an earlier version of the 2015 paper), Gaster and Jones, MLstruct, FreezeML, O'Brien et al. Not read again, or known from others: MLsub, Makholm and Wells, Harper and Pierce and Rémy 1989 (from Gaster and Jones), Camarão and Figueiredo (from Gelain et al.), Wright, Wright and Felleisen, Ahmed et al. (from memory);
  (d) that Theorem 5 has no counterpart in Tofte is our reading of the sections named; his Lemmas 6.13 and 6.14 are the closest; (e) Hindley's proof beyond §3;
  (f) the sentence on what a method like §5 needs in general is an expectation.
* **Counts** (2026-12-27): 104,000 programs is from the last long run of `inference/search.py`; 21,000 lines (`Principal*`, `Functors*`, `References`, `Unify`, `Answers`, `Infer*`, `ExamplesPrincipal`, `Pure`, `Rests`) include the version with named functors that the final one builds on; the algorithm is `OneML/Unify.lean`, `Answers.lean`, `Infer*.lean`.
* **Cost in §5.5** (measured 2026-12-27): checked in `OneML/ExamplesPrincipal.lean`, except 1130 and the entry 18 (measured by runs). Running time with signatures, two calls: 5, 13, 36 ms at depths 4, 5, 6; the reason given for the growth is from the definition of environments, not from a profile.
* **What a reviewer will ask first:** what is missing from 1ML (§8), then a type system with signatures only (§5.3), then running time (§5.5).

## On `inference-paper-review.md` (2026-12-27)

Done, or answered:
* *N4, anti-unification.* The survey does not mention type inference, contrary to the review. But the claim was wrong for another reason: **Cousot 1997** defines the principal type as the generalisation of all monotypes, and Simon 2014 does so with rows. Corrected in the abstract, §1, §5.1 and §9. What is left as ours: the proof without unifiers, and the language.
* *N7, omnidirectional inference, version 3.* It is about overloaded labels of *nominal* records, and calls row polymorphism robust and orthogonal. No change to rule C, but it is discussed as an alternative (§3).
* *N1, theorem numbers:* the same in the published version.
* *N2, N5, N6:* no earlier work found. For N5 also by title in the publications of Dreyer (102) and Blume (56) at Crossref: no follow-up to the 2007 paper. For N2 one search on "exact rows", without a useful result. One paragraph on the scope of the search instead of three footnotes (end of §9). New from the citing papers: **Aponte 1993**, modules typed with rows (§9).
* *Weaknesses 1, 2, 3, 5, 7:* edited as proposed. 7: only one of the two lines is marked as an error, in the section on incompleteness of `paper.1ml`; the one in `test.1ml` is only commented out.
* *Leijen 2005:* cited (§3). Known from its abstract and from others.

## Second draft (2026-12-27)

The language is larger: type constructors, polymorphic fields, marked rests, pure functors as a derived form. The draft before this is in the history (commit 4e2dff19).

* **Numbers.** Old Theorem 5 is A.1, old 6 is A.2, old 7 is 5; Theorem 6 is new (`call_ok`); old 8, 9, 10 are 7, 8, 9. Old §5.4 is §5.5. Remarks further up on the review use the old numbers.
* **Rule F** is called G in `inference-parity.md`. `inst` is `low` in Lean, `val l = v` is `extP`. Neither rule F nor program 6 is a theorem: the evidence is the examples at the end of `OneML/Rests.lean`, the prototype (`bad_p4mono`, `A_mono_ann` in `1ml/rows/parity.txt`) and `inference/parity.py`.
* **Program 4** is a theorem since 2026-12-27 (`no_best_drop`, `one_rest`), for `F` with a written result signature, where `f` is a small function. *Best* means there: a type with unknowns whose instances are exactly the possible types.
* **Conditions that were not needed before:** Theorem 4 for calls and Theorem 8 are without marked rests; Theorem 5 and A.1 are without hidden constructors in scope, and false otherwise; A.2 is without all the new features (`ExpF.FO`).
* **Constructors with several parameters** (2026-12-27): in Lean, the arguments `a₀ … aₘ` are coded as `a₀ → … → aₘ`, and the kind of a constructor says how many there are (`Kind.con m`, `Ty.Shape`). How many a program gives is read off the written type (`WTy.Shape`), so a name for a function type is one argument.
* **§5.2, constructors:** the condition is `Uni` (`OneML/PrincipalFill.lean`), required in `Over.tc`. The reason given is a summary of the proof, not a lemma.
* **Pure functors are not a contribution.** Read at the source: Shao 1999 (§1, §2, §6 of the conference version), F-ing modules (§7.1, §8, §11), the first page of Leroy 1995. Biswas and Russo's use of higher kinds are described as in F-ing modules. Shao says of both that their checking needs higher-order matching; see the next point.
* **The claim of §4.3, checked against Russo, Dreyer and Blume, and Miller (2026-12-27).** Read: Russo's thesis §5.6 (matching), §5.8 (on Biswas), §8.2, §8.3.4.2, §8.5; Dreyer and Blume §1, §2, §5; Miller §1 and §5. Biswas could not be obtained; Russo §5.8 says that his own matching algorithm is "a slightly optimised version" of Biswas's.
  (1) Higher-order matching there finds *hidden types* of functor signatures; its equations are Miller's patterns, decidable and with one solution. It is not about types that inference leaves open. (2) Russo's inference is first-order, with a prefix of quantifiers. Rule C-10 generalises every binding, so open types do not arise. (3) Dreyer and Blume do not need higher-order unification either, in their final system. The draft made it look as if they did; corrected in §1 and §4.3.
  (4) `α = λβ. u` is Miller's raising. What remains as ours: with a new choice at every call this is all that is needed, so the type within System Fω works.
* **Not measured:** what the second algorithm does for marked rests (§5.5).

## Third draft (2026-12-27), after a second review

The review was made by reading the paper against the Lean files, without knowing the history. What changed:

* **Program 4.** The first version of `no_best_drop` asked for a type whose instances are *exactly* the possible types. That fails also for `(fun (X : {...}) => X) {a = 1; b = 2}`, where dropping does no harm, so it did not show the problem. Now it is about uses, as Theorem 1 is; *best type* is defined once, at the start of §2. `best_id` and `drop_uses` show that the notion separates the cases.
* **Numbers.** Proposition 2 is new, the old Theorem 2 is 3, the old Lemma 3 has no number. The others are as before. Old §4.4 is in §5.4, old §4.5 is Appendix B.
* **Names for new types.** The formal language wants an expression that makes types bound to a name (`Step`: `a.WF K` for fields and arguments, `OneML/Functors.lean`). The paper did not say so, and printed program 5 without the name.
* **`...X` and large fields.** Large fields that a signature does not name are ignored, also before `...X` (`SigF.lows`, `WTy.Ends`). The paper said that nothing is dropped.
* **Program 6** needs a marked rest, and in Lean `r.f` takes `{}`, so the examples in `OneML/Rests.lean` are not evidence for the argument in the text. The paper now says so.
* **`inferFast`** is not proved to answer always; `principalFast` falls back to `principal`.
* **New in §9, and how it was read:** Ohori 1995 and Chlipala 2010 (Ur) from the full texts, in parts; Morris and McKinna 2019 (Rose) from its abstract and from §2 of Hubers and Morris 2023, since the full text could not be fetched; Damas and Milner 1982 from its bibliographic record. Rose should be read before the paper is final: whether containment can say "contains the rest of `X`" is a guess.
* **How we searched for earlier work** (moved from §9). We looked on 26 and 27 December 2026, by web searches and in the
lists of citing papers at Semantic Scholar, by title, for Dreyer and Blume [2007], both papers on 1ML, Tofte [1994] and Cousot [1997]; and in the lists of publications by Dreyer and by Blume at Crossref. Such lists are incomplete.
* **Cut** (same day): from 12,500 words to 10,700, references included. No theorem or condition was removed. Shortened: explanations of proofs in §5.3 to §5.5, the table of unknowns in §5.5, §6, §7 and §9. The long version is commit 13263c8b.
