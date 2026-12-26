# Can rows make inference for 1ML complete?

Started 2026-12-26. Status: counterexamples found; a language that avoids them is proposed. It survives a search by
machine on a small model and costs little in the 1ML prototype. Not proved.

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
| E | A functor that makes abstract types must have a fully determined result: in its context the body has exactly one type | 5 |
| F | A field that a rest must not contain is an error, not dropped silently | see below |

The second half of A and rule F came out of preparing the search:

* `fun x => {a = (x : {b : int} -> int); b = x}` has the problem of program 1 although the type is written.
* Let `C : (X : {a : int; ... \ b}) -> {a : int; b : int; ...X}`. If `C` drops a `b` silently, then `fun x => {a = C x; b = x}` does not tell
  whether `x` had one.

**Conjecture.** With A to F, every expression that has a type without further annotations has a most general one, and inference finds it. Abstract
types, functors and rests are included.

## What the rules cost
The prototype has them behind a flag: `1ml -strict`, with `include x without l`. Without the flag it behaves as before.

| Programs | With the rules |
|---|---|
| Rossberg's prelude (249 lines), `talk.1ml`, `russo.1ml` | unchanged |
| `paper.1ml` | two annotations, both in the paper's own examples of missing principal types; one line that needs two types for `f` is lost |
| `test.1ml` | one annotation, in a test of undetermined types |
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
`inference/search.py` (run it with `inference/run.sh`, which limits its memory) has two implementations of a small model: one finds all types of a
program by brute force over a finite set of parameter types, the other infers one type scheme. A type that is not an instance of the scheme is a
counterexample.

* **All rules on: no counterexample** in about 50,000 typable random programs, of about 3.7 million generated (2026-12-26). About 19,000 have a rest
  in their type; about 17,500 others use a hidden type.
* **The search finds what it should.** With rule A, B, D or F off, it finds counterexamples within seconds. For E it recognises program 5
  (`--known`), but never found such a program by itself; the evidence for E is weaker.
* It also tests soundness, for programs without `let` and functors called twice. This found a bug in the model's inference, now fixed; the numbers
  are from after the fix.

Not in the model: rule C (`include` always takes names from outside), functors as parameters of functors, sealing by the program itself (hidden types
come from a fixed module), recursive types, sums. Programs with too many typings are skipped (`skipped` in the output): about 10 to
12 of every 100 generated in the general runs. A
finite set of types can hide counterexamples, so a clean run is evidence and no proof.

## The statement to prove
One expression language, as in 1ML: records are modules, `{type t = int; v = 3}` is a record with a type field. An unannotated parameter has a small
type: base types, functions, records with an optional rest, type fields. A written signature may add abstract types and a rest.

> **Claim.** Under rules A to F, if `Γ ⊢ e : τ` for some `τ`, then inference succeeds on `e` with a scheme `σ`, and the types of `e` are exactly the
> instances of `σ`. So typing is decidable, and every typable `e` has a principal type.

Points where the proof may fail:

1. *Rule E is a negative premise* ("no other type"). Dreyer and Blume doubt that such a rule is well-founded once modules are first-class.
   It should be, by recursion on the untyped term; FreezeML handles its principality premise in this way.
2. *E and the algorithm must agree:* the rule speaks about all types of the body, the algorithm about leftover unknowns. Needed: an unknown always
   has at least two instances, also an unknown rest.
3. *Matching an inferred type against a signature* solves types, rests and abstract types at once, in the presence of unknowns.
4. *Scopes:* unknowns made outside a functor must not be solved with its abstract types. Russo's quantifier prefixes, or levels.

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
| O'Brien, Rémy, Scherer, *Omnidirectional type inference*, 2026 *(introduction)* | principal types for fragile features, by delaying decisions | modules, existentials. A possible alternative to rules B and C |

**What we may claim, if it is proved:** the first principal types result for a language where modules are ordinary records, a function on modules needs no
signature, and hidden types travel through inferred rests. Also: a proof, machine-checked, of a kind of statement that Russo and Vivien et al.
leave as conjectures (for our language, not theirs).

**What we may not claim.**
* Rule E. It is a weaker form of what SML/NJ does; Dreyer and Blume (§1.3) write it as "a unique type in the case that it is not a syntactic
  value" and argue against it, because it asks for annotations. Their own solution accepts more programs. We keep E to stay within System Fω.
* Machine-checked principality for rows as such (Garrigue), or inference with extensible records (Wand, Rémy, Gaster and Jones).
* That rows are not enough, as a phenomenon (Tang et al.). Ours is the instance for inference and for 1ML's suggestion.

**Objection to expect:** "this is Hindley-Milner with rows, plus one constant type constructor for type fields". For the fragment without signatures it is.
The answer has to come from points 1 to 3 above, so the theorem must include signatures with abstract types and rests, and functors that make
new types.

Not obtained: Russo, *First-class structures for Standard ML* (2000). Not searched: theses after 2020, other than Blaudeau's.

## Next
1. State the rules in Lean on the small language, with E by recursion on the term.
2. Bring the search model in line with that statement: rule C, functors as parameters, sealing by the program. Run it again.
3. Prove it: first without signatures (known, to set up the machinery), then matching, then functors that make new types.

## Related
* Rémy: presence variables, which express "`b`, or nothing", at the price of larger types. An alternative to A.
* Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley, OOPSLA 2023: full structural subtyping cannot be encoded by row or presence
  polymorphism; some restricted forms can. Program 1 is an instance of the same phenomenon, for inference.
* Leijen 2005: scoped labels, which would allow adding a field without knowing whether it is there. An alternative to B.
