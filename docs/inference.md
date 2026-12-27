# Can rows make inference for 1ML complete?

*The paper draft is [`inference-paper.md`](inference-paper.md). This file is the working log, with more detail.*

Started 2026-12-26. Status (2026-12-27): with rests alone, no: counterexamples. With five rules about dropping, adding and including fields (and a sixth for polymorphic fields, [`inference-parity.md`](inference-parity.md)), every typable
program has a principal type, also with functors as values, and does not go wrong: **proved** in Lean (`principalTypesF`, `OneML/FunctorsProof.lean`; `safe`,
`OneML/FunctorsSafe.lean`), also with references (`run_safe`, `OneML/References.lean`). An algorithm that computes the principal type and always stops is **proved** as well (`OneML/InferStops.lean`), so typing is decidable. The rules cost little in the 1ML prototype.

## The question
Rossberg's inference for 1ML is sound and incomplete. The paper (JFP, §7.2) names four causes: width subtyping, the scope of abstract types, the
effect of functions, and, if rows are added, `include`. For the first it says that "the real solution" is row polymorphism, left as future work.
OneML has rests. Does every program that can be typed without annotations then have a most general type?

**No. Rests alone do not suffice.** Below are five programs with two typings each and no best one. Both typings are accepted by the checker of
`OneML/` (`OneML/ExamplesInfer.lean`). Inference has to pick one, so it rejects programs that have a type, or gives them a meaning that depends on
the order of the code.

## Five programs without a best type

| | Program | The two typings | Prototype picks |
|---|---|---|---|
| 1 | `both = fun x => {y = h x; z = x}`, with `h : ({b : int} -> int) -> int` | `x` takes `{}`, or takes `{b : int}` | the second |
| 2 | `fun x => {new = {include x; flush = 1}; old = x}` | `x` has a `flush` that is replaced, or has none | none; a caller's `flush` is lost from `old` |
| 3 | `y = 1; g = fun x => {include x; z = y}` | `y` is the outer one, or `x`'s | the outer one; `x`'s, if `x.y` occurs earlier |
| 4 | `F {a = 1; b = 2}` with `F : (X : {...}) -> {f : {...X} -> int; g : {...X}}` | the rest is `{a, b}`, or `{a}` | the first (exact) |
| 5 | `G (x : int) = {M = … :> {type t; v : t}; f = id id}`, with an impure `id` | `f : M.t -> M.t`, or `f : int -> int`, … | whatever can be named outside `G` |

* **1 is proved** for every type of `x`, with type variables and rests that each use fills in as it likes: `no_best_type` (`OneML/Inference.lean`).
  A rest says "and other fields". What is needed is "`b`, or nothing".
* **4 is proved** as well: `no_best_drop` (`OneML/Rests.lean`). With an exact rest there is one type (`one_rest`).
* **3 is the worst:** no program fails; the same text means different things.
* **5 is not about rows.** Dreyer and Blume (2007) found it in ML, and the paper repeats it. With pure functions fewer programs are affected: if
  `id` is pure, `f` is generalised.
* The effect of functions does no harm, as the paper says: small functions are impure.

What does work, and has not been done before as far as we know: *inferred rests carry abstract types*. With
`F (X : {type t; v : t}) = {w = X.v}`, the function `g = fun x => {r = F x; o = x}` needs no annotation. It can be applied to a sealed module, and
its result keeps the module's other components and the link to its abstract type.

## A language that avoids them (proposal)

| | Rule | Removes |
|---|---|---|
| A | Fields are dropped only where a type is written, and there only in records and in what functions return, never in what they take | 1 |
| B | Adding a field and replacing one are different: `{include x; l = e}` needs an `x` without `l`; `{include x without l; l = e}` needs one with `l` | 2 |
| C | `include` brings names into scope only if the type is stated, not found by inference | 3 |
| D | Rests are exact (as now) | 4 |
| E | *Dropped, see below.* Was: a functor that makes abstract types must have a fully determined result | 5 |
| F | A field that a rest must not contain is an error, not dropped silently | see below |

The second half of A and rule F came out of preparing the search:

* `fun x => {a = (x : {b : int} -> int); b = x}` has the problem of program 1 although the type is written.
* Let `C : (X : {a : int; ... \ b}) -> {a : int; b : int; ...X}`. If `C` drops a `b` silently, then `fun x => {a = C x; b = x}` does not tell
  whether `x` had one.

### Rule E is not needed
Program 5 fails in 1ML because the open type `α` of `f` is chosen before the call makes the type `β`:

    G : ∀α. int → ∃β. {M : {t : [= β], v : β}, f : α → α}

The paper calls this "more rigid" than what Dreyer and Blume propose, "which is not expressible in System Fω". But `α` may depend on the types to come:

    G : ∀α : Ω → Ω. int → ∃β. {M : {t : [= β], v : β}, f : α β → α β}

This is a type of System Fω. `C.f C.M.v` uses `α = λβ. β`, a call that needs `int` uses `α = λβ. int`.

**The type is not our idea.** Dreyer and Blume mention it (§1.2): "the parameter α should really be a Skolem function, and f's type should be α(t) → α(t).
This observation is not very encouraging, though, since it only seems to lead us back to the need for higher-order unification." They turn to
another construct, types that exist before they are defined, which leaves System Fω.

**It does not need higher-order unification.** That it is so for calls that choose `α` again is our observation; we have not found it elsewhere (searched 2026-12-26). The step from `u` to `λβ. u` itself is Miller's *raising* (1992, Theorem 5.1). It follows from combining it with
their own first idea, that every call of a functor chooses its open types again. Then `α` is used at one place only, `α β` with the new
`β`, and inference does not have to guess functions on types: the unknown is generalised together with the parameters and new types that are in scope where it arises, and each call replaces it by a
fresh ordinary unknown `u`, which may mention `β`. When `u` is solved, `α = λβ. u`. In the rules this is one line: each call may use another type of the body.

So program 5 has a best type, more programs are accepted, and no rule has a premise "has no other type". Of Dreyer and Blume's examples this
covers (c), and (b) works as before; it does not cover an unknown that arises *before* an abstract type that it should mention (their (d)).
The theorem below includes this; `dreyerBlume_ty` proves that the program has a type. **The prototype does it** (`1ml -strict`), and its checker for the
System Fω output accepts the results: (a), (b), (c), and variations (`rows/strict.txt`). The line of `paper.1ml` marked "error" for this reason now
passes, and so does the one in `test.1ml`. Limits: a functor with several parameters, called with one at a time, still chooses too early (`lim_curried`), and
so does a functor that is not bound to a name or a field.

**Theorem** (below). With A, B, C, D and F, every program that has a type without further annotations has a most general one. Abstract types, functors and
rests are included.

## What the rules cost
The prototype has them behind a flag: `1ml -strict`, with `include x without l`. Without the flag it behaves as before. Rule E is gone.

| Programs | With the rules |
|---|---|
| Rossberg's prelude (249 lines), `talk.1ml`, `russo.1ml`, `paper.1ml`, `test.1ml` | all unchanged |
| Our 46 cases that should pass (`rows/cases.txt`), 41 of which did | 33 as they are: 32 of the 41, and `incl_names`, which failed before |
| The 9 lost, and 2 that never worked (`later_use`, `lost`) | all 11 pass when rewritten (`rows/strict.txt`): 10 with `without`, one with an annotation |

Nearly all of the cost is the word `without` where a field is replaced. Unannotated middleware still works:
`Log : MW = fun X => {include X without serve; serve = fun r => r + X.serve r}`.

* Real loss: selecting from an unannotated `x` (`fun x => x.v`) no longer accepts a module that also has a functor, since inferred rests hold small
  types only. Before, a rest that is not returned was dropped.
* Branches and repeated uses of an unknown function need records with equal fields, or an annotation. No existing program needed one.
* Rule C, which is not in the model, was tried here only: all three variants of program 3 now mean the same.
* These programs come from the author of 1ML and from us. The cost for programs by others is unknown.

Mixed cases are decided so in the prototype, and are not in the model: "written" means "not found by inference", so the declared type of a function
with a name counts; contravariant dropping stays allowed between functors, whose types are never inferred.

## Search for more counterexamples
`inference/search.py` (run it with `inference/run.sh`, which limits its memory) has two implementations of the language of `OneML/Principal.lean`: one
finds all types of a program by brute force over a finite set of parameter types, the other infers one scheme. A type that is not an instance of
the scheme is a counterexample. Programs contain sealing, functors with rests and abstract types, and written paths `x.t`.

* **No counterexample** in about 104,000 typable random programs, of about 1.4 million generated (2026-12-26). About 5,800 of them call a functor.
* **It notices mistakes.** With one deliberate mistake in the rules or in the inference (`--wrong`), it finds counterexamples within 90 seconds,
  for all five mistakes. One of them is 1ML's treatment of program 5; it is found by programs made for this purpose (`--focus`), not by random ones.
* Soundness is tested as well, for programs without functors and without functions together with `let`.
* Two bugs in the inference were found in this way. An earlier model, with rule E, is in the history.

Not in the model (the first is in the theorem): functors as parameters or fields, abstract types and rests in nested signatures, recursive types, sums. Rule C is not a typing rule:
it says that names are resolved before typing, as the numbered variables of the model assume. Programs with too many types are skipped. A finite
set of types can hide counterexamples, so a clean run is evidence and no proof.

## The theorem
> **`principalTypes`.** Under rules A to D and F: if a program has a type, then there is one scheme whose instances are exactly the types of the program.

`OneML/Principal.lean` has the rules and the statement. All types there are ground, a name bound to a value stands for all types of the value, and typing is
defined by recursion on the expression, without schemes or unknowns. The proof (about 1,700 lines, only the standard axioms) is in `PrincipalMerge`,
`PrincipalFill` and `PrincipalProof`.

### How the proof works
There is no unification in it. Take *all* typings of a program and overlay them: keep what is the same in all, and put an unknown where they differ
(anti-unification; Plotkin 1970, Reynolds 1970). The result is the scheme. Every typing is an instance of it by construction. To show: every instance is a typing.
That follows from one statement, by one induction on the expression (`merges`):

> Take any family of typings of `e`, and any valid answer for the places where they differ. Then the overlay is a typing of `e`.

An answer is valid if it keeps what the members have in common: the kind, the scope, and the labels *of the program* that they all lack.

* *Rules B, D and F* are used for labels: if all members lack `l`, so does the overlay, and adding, removing and leaving out fields commute with overlaying.
* *Rule A* is used where a type is matched against a written one: what a function takes must be equal, so it can be overlaid.
* *Functors* (`merge_subst`): the overlay of the results of calls must be the result of one call. The answer `u` for the results has to come from an answer
  for the body, which may mention the parameters and new types: it is `λβ. u`, the same choice as in "Rule E is not needed".

The scheme can be read off the overlay because it asks finitely many questions (`finite_questions`).

**Corrected 2026-12-27:** the idea is known. Cousot (*Types as abstract interpretations*, POPL 1997, §12 and §13) defines the principal type as the least general generalisation of all monotypes and proves it exact, with unifiers; Simon (PLDI 2014) does this with rows. Ours is a direct proof, without unifiers, for a larger language. Hindley [1969] goes through Robinson's unification, the dual notion. The survey of
anti-unification by Cerna and Kutsia [2023] does not mention types of programs as an application. The nearest use found: Gelain, Vasconcellos, Camarão, Ribeiro [2015] compute types of overloaded symbols by anti-unification of their definitions' types (search summary only).

### Functors as values
`principalTypesF` (`OneML/Functors.lean`, `FunctorsOver`, `FunctorsProof`; about 1,400 more lines) says the same for a language where functors are values: fields
of modules, parameters and results of functors, also with several parameters. Signatures may have functor fields `l : (X : S) -> T`. `higher_ty` is an example: a
functor in a module, passed to a functor and called there.

* *What a functor stands for:* its definition, that is signature, body and environment. A call types the body again. So its open types may differ
  from call to call, as for named functors before, and the overlay has little to do: the members of a family have the same functors.
* *A functor type* `(X : S) -> T` is the functor whose body is "some module of signature `T`" (`any`).
* *Typing* is the least relation closed under the rules, no longer defined by recursion on the program.

### Functors have principal signatures
A functor stands for its definition, and a call types the body again. `principal_signature` and `call_signature` (`OneML/FunctorsSig.lean`, `FunctorsSubst.lean`; about 1,450
lines) show that a signature can take the place of the definition:

> A functor definition that has a type has one signature `∀α. S → ∃β. T`, where the open types `α` depend on the parameters and on `β`, such that in **every later scope** a call checked
> against the signature has exactly the results of a call that types the body again.

* The signature is the overlay of all types of the body, taken where the functor is defined.
* That it stays right later is the difficult part, since a later call may use abstract types that did not exist. Given a type of the body in the later scope, replace the new abstract types in *all possible
  ways* by older types. Each result is a type of the body in the old scope (`typing_subst`), so an instance of the signature. Their overlay is the type we started from (`over_decode`), and an overlay of instances is
  an instance (`over_fillIn`).

**Functors that return functors** (`OneML/FunctorsStable.lean`, `FunctorsFree.lean`; about 1,200 lines). The environment of an inner functor changes with each call of the outer one, so its signature has to stay right when hidden types become known.

* `stable_signature`: one signature is right under *every replacement* of the types in scope. The overlay is over all pairs of a replacement by closed types and a type of the body. (Overlaying with one fresh type for each difference is not enough: it forgets which of the new types an open type may mention.)
* `free_signature`: everything that a program stands for has a description without programs in it (`DenS`, `Rep`), if its functors can be called (`Live`). `program_signature`: this is so for programs whose signatures have no functor fields.
* `right_once` (`OneML/FunctorsOnce.lean`, about 360 lines): *any* signature that is right where the functor is defined is right in every later scope and under every replacement. So a body can be typed once. The core is `scheme_le`, a fact about schemes only: an inclusion of instances in one scope
  holds in all scopes. The delicate part is scopes of open types; it is shown with an instance that mentions a constant that the other scheme's open type may not mention.
* `Rep.call`: calls by such a signature give what typing the body again gives, described in the same way. `Rep.subst`: descriptions stay right under replacements.

What is still missing:

* Signatures with functor fields. A functor type `(X : S) -> T` where `T` mentions a type that does not exist cannot be called, and may become callable when a rest becomes known. `Live` excludes this; which programs have it is not settled.
* A type system that uses descriptions throughout, with a proof that it accepts the same programs. The rules use a functor only by calling it.

### The algorithm
`principal` computes the scheme or says that there is none (`principal_some`, `principal_none`); `typable` decides typing. About 4,800 lines: `OneML/Unify.lean` (equations), `Answers.lean`, `InferTools`, `InferMatch`, `InferSelf`, `InferCall`,
`Infer` (the rules), `InferSteps`, `InferStops`. `OneML/ExamplesPrincipal.lean` runs it on small programs at build time.

* *Certified steps.* A step returns its answer with the proof that it describes all solutions (`Ans`); steps are composed by one lemma (`Ans.combine`).
* *A functor call* (`callA`): `focus` solves it apart from unknowns it does not mention; `rescope` turns unknowns that may mention the parameters into unknowns that may not. This is `α = λβ. u`.
* *It stops* (`infer_stops`), also with functors as values. We expected to need normalization. But a body is inferred with its abstract parameter, never with an argument, so the steps depend only on the skeleton of the environment, and an induction on the program is enough (`stops`), with "good" functors (`Fine`).
  Matching two abstract modules stops since both signatures get smaller (`self_match`).
* *Condition:* signatures mention only abstract types that they declare (`ExpF.Deep`). Programs with names always do.
* *Cost:* exponential in the depth of functors that call functors, since bodies are inferred again at every use and call. In a chain with one call per body the number of unknowns is 8, 22, 52, 114 for depths 1 to 4; with two calls 14, 66, 278, 1130.
  The running time grows faster (substitutions are functions). It is meant for the proof; see below for one that avoids the repetition.

### Typing a body once
`inferFast` (`OneML/InferCache.lean`, `InferFast.lean`, about 770 lines) is `infer` with a list of signatures. At `let x = e in e'` it makes one for `e`, if `e` is a value, and one for each functor in the result; before it looks at an expression, it looks for a signature that fits.
* A signature (`Cached`) carries its proof (`right_once`). A value is treated as a functor with a parameter that is not used (`value_body`).
* Unknowns that are open at the definition become constants of the signature's scope; what they are at a call is found by matching the environments (`guess`), and checked. A wrong guess costs time only.
* `fast_some`, `fast_none`: right and complete, like `infer`. `principalFast` always answers: if `inferFast` gives up, it asks `principal`. Not proved: that it does not give up, and that signatures are always found.
* Unknowns for a chain of functors with two calls each, depths 1, 2, 3, 6: 6, 10, 14, 26 instead of 14, 66, 278, and too many to run. A first version kept all unknowns of the body in the signature and gained time but no unknowns.
* Time still grows about threefold with each `let`: a name carries its environment (`Den.poly`, `Den.fct`), and copies are not shared. At depth 6: 36 ms.

### Safety
`safe`: a program with a type does not go wrong when it runs, that is, it never calls something that is not a function and never takes a field that is not there.
`safe_int`: if it has type `int` and ends, it gives an integer. Programs run without types (`eval`); sealing and dropping fields do nothing at run time.

The proof (`OneML/FunctorsSafe.lean`, about 900 lines) gives every type a set of values as its meaning. An abstract type may mean *any* set, and a rest any condition on
the other fields. A module that matches a signature is in the meaning of the signature, for the meaning that its own types have; this is where a functor type
`(X : S) -> T`, defined as "some module of signature `T`", is justified: what is known about a functor passed as an argument is exactly that its calls give modules of `T`.

* This proof covers programs without references; the next section covers all.
* The runs are of untyped programs. That programs have a translation to System Fω is shown by the prototype for its examples only.

### References
`ref e` makes a cell and gives the record of the functions that read and write it, `{get : {} -> a; set : a -> {}}`. So `!r` is `r.get {}` and `r := e` is `r.set e`.

* *Inference needs nothing new.* The type of a reference is a record type, so there is no new type and no new equation. The rule for `ref` is like the one for a function without a parameter. `let` already gave many types to values only, and `ref e` is not a value. All
  results above were extended by one easy case each: principal types, the algorithm, that it stops, signatures.
* *Safety needed a new proof* (`run_safe`, `run_int`, `OneML/References.lean`, about 750 lines). Programs run with a store. Sets of values as meanings of types would need meanings that depend on the store, whose cells have types again. We avoid this: sealing does nothing
  at run time, so for the values of a run each abstract type is replaced by the type behind it, and values are typed without abstract types. The type of a cell is then an ordinary closed type. The step that needs work is a functor seen through a signature.
  It uses that typing is stable under replacing abstract types (`typing_subst`).
* *What this proof does not give:* that a client cannot depend on a hidden type. The first proof gives that, for programs without references.
* *Open types of functors* (program 5) are safe although the functor may make cells: a call runs the body again, and makes a new cell. `ExamplesPrincipal.lean` has Dreyer and Blume's program with a cell. It also has the usual unsafe program (`unsafe₁`): it goes wrong when run, and has no type, but each use of the cell alone has one.
* *Recursion* is possible through a cell (`knot`).
* *Limits:* a cell holds small types only, so no functors. Cells cannot be compared. Any record of two such functions counts as a reference.

### What it does not say
* *The prototype* (`1ml/`) has its own inference, for a larger language; it is tested, not verified.
* *A smaller language than 1ML.* The parameter of a functor is a module, not another functor directly (wrap it in a module). An unannotated parameter cannot be, or
  contain, a functor (as in 1ML). Abstract types of a signature are declared at its top,
  not in nested signatures. Type constructors are covered (`type t a b`, as hidden fields of signatures; see [`inference-parity.md`](inference-parity.md)).
  Polymorphic values in signatures (`id : 'a => a -> a`) are covered. A rest holds small types, unless it is marked: then it
  may also hold polymorphic values, type constructors and functors (`call_ok`, `OneML/FunctorsLarge.lean`).
  Pure functors are written with hidden type constructors (`OneML/Pure.lean`). A signature can name the rest of an earlier parameter, `{...X}` (`OneML/Rests.lean`). No recursive types or sums.
* *Rule C* is assumed: names are resolved before typing.

## Literature check (2026-12-26)
Question: is the claim, or a stronger one, published? **Not found.** The parts are known; the combination is not.

| Work | What it has | What it lacks |
|---|---|---|
| Russo, thesis 1998, ch. 8 *(ch. 8 read in part)* | inference for ML with higher-order and first-class modules, scopes by mixed prefixes. Soundness and completeness are *stated*, "whose verification is left to future work"; for first-class modules, "we conjecture that [...] every typable expression has a principal type" | proofs; rows. Modules are packed and opened with a signature, so a function on modules always names one |
| Dreyer, Blume, ESOP 2007 *(read in part)* | sound and complete inference for functors, sealing and the value restriction ("verified manually") | rows; first-class modules; sealing uses a construct outside System Fω |
| Rossberg, 1ML, 2015/2018 | records as modules; inference sound, terminating, incomplete; rows suggested | completeness |
| Makholm, Wells, ICFP 2005 *(read in part)* | principal typings for first-class mixin modules, with row variables | type components: "more work is needed to add such features" |
| Vivien, Rémy, Refis, Scherer, 2024 *(read in part)* | functions on first-class modules in OCaml; principality "just a conjecture for the moment" | proofs; rows; the signature is always written |
| Garrigue, 2010/2014 *(abstract)* | inference for ML with structural polymorphism (objects, variants), sound and principal, in Coq | modules, abstract types |
| Shields, Peyton Jones, 2002; Eisenberg et al., 2021 *(skimmed)* | first-class modules or existentials with inference, for Haskell | rows |
| O'Brien, Rémy, Scherer, *Omnidirectional type inference for ML*, 2025 *(introduction)* | principal types for fragile features, by delaying decisions | modules, existentials. A possible alternative to rules B and C |

Added 2026-12-27:

| Work | What it has | What it lacks |
|---|---|---|
| Tofte, 1994 *(main sections read)* | principal signatures with higher-order functors, stable under replacing names in the context (by definition and design); elaboration is stable too | types, functor calls; signatures are written. No counterpart of `right_once` found |
| Gelain et al., 2015 *(read)*; Camarão, Figueiredo, 1999 *(not read)* | anti-unification of the types of definitions or branches | a proof of principality; the family is finite and given |
| Wand, 1987, corrigendum 1988 *(announcement read)* | program 2: adding or replacing a field, no principal type (found by Ohori) | – |
| Gaster, Jones, 1996 *(read in part)* | lacks constraints, sound and complete inference: rule B in substance | modules, abstract types |

| Cousot, 1997 *(§11 to §13 read)*; Simon, 2014 *(read in part)* | principal type = generalisation of all monotypes; for records with rows (Simon) | modules, abstract types; a proof without unifiers |
| Aponte, 1993 *(main parts of the report read)* | Standard ML's structures typed with Rémy's rows; principal signatures by unification | types and values in structures; rows in the language: what a signature does not name is lost |

**What we may claim**, as far as we found: the first principal types result for a language where modules are ordinary records, a function on modules needs no
signature, and hidden types travel through inferred rests. Also: a proof, machine-checked, of a kind of statement that Russo and Vivien et al.
leave as conjectures (for our language, not theirs).

**What we may not claim.**
* That program 5 can be solved, or the type with `α : Ω → Ω`: both are in Dreyer and Blume. What is left: it works by first-order unification, within System Fω.
* Machine-checked principality for rows as such (Garrigue), or inference with extensible records (Wand, Rémy, Gaster and Jones).
* That a principal type is the generalisation of all types (Cousot). Typing modules with rows as such (Aponte).
* Program 2 (Wand, Ohori), and that signatures must be stable under replacement (Tofte).
* That rows are not enough, as a phenomenon (Tang et al., Theorems 5.4 and 6.2: with inference, rows do replace record subtyping if no record type is to the left of two arrows; program 1 has one there). Ours is the instance for inference and for 1ML's suggestion.

**Objection to expect:** "this is Hindley-Milner with rows, plus one constant type constructor for type fields". For the fragment without signatures it is.
The answer is in signatures with abstract types and rests, and functors that make new types; the theorem includes them.

Not obtained: Russo, *First-class structures for Standard ML* (2000). Not searched: theses after 2020, other than Blaudeau's.

## Next
1. A type system with signatures only, for whole programs. It would not accept exactly the same programs: a functor stands for its definition now, so a type that only its *definition* uses must be in scope wherever the functor is. Example: a functor from an inner `let`, called by another functor that is taken out of a module. A system with
   signatures would accept this (by inspection, not proved).
2. Signatures with functor fields.
3. Running time of `inferFast`: environments are copied with every name; share them.

4. The features of 1ML that are missing: [`inference-parity.md`](inference-parity.md). Polymorphic fields need a sixth rule; type constructors do not. Both are proved in Lean, also with rests that hold such fields. Pure functors need nothing new: they are functors next to a hidden type constructor (`OneML/Pure.lean`).

## Related
* Rémy: presence variables, which express "`b`, or nothing", at the price of larger types. An alternative to A.
* Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley, OOPSLA 2023: full structural subtyping cannot be encoded by row or presence
  polymorphism; some restricted forms can. Program 1 is an instance of the same phenomenon, for inference.
* Leijen 2005: scoped labels, which would allow adding a field without knowing whether it is there. An alternative to B.
