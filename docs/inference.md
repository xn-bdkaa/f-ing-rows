# Can rows make inference for 1ML complete?

Started 2026-12-26. Status: counterexamples found; a language that avoids them is proposed and survives a search by
machine on a small model; not proved.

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
| B | Adding a field and replacing one are different: `l = e` needs a rest without `l`; `override l = e` needs `l` | 2 |
| C | `include` brings names into scope only if the type is written | 3 |
| D | Rests are exact (as now) | 4 |
| E | A functor that makes abstract types must have a fully determined result: in its context the body has exactly one type | 5 |
| F | A field that a rest must not contain is an error, not dropped silently | see below |

The second half of A and rule F came out of preparing the search:

* `fun x => {a = (x : {b : int} -> int); b = x}` has the problem of program 1 although the type is written.
* Let `C : (X : {a : int; ... \ b}) -> {a : int; b : int; ...X}`. If `C` drops a `b` silently, then `fun x => {a = C x; b = x}` does not tell
  whether `x` had one.

**Conjecture.** With A to F, every expression that has a type without further annotations has a most general one, and inference finds it. Abstract
types, functors and rests are included.

Open: are A and F bearable in practice?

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

## Next
1. Put A to F into the prototype; run its programs, to see what the rules cost.
2. Add functors as parameters and sealing to the model.
3. If the conjecture survives: state it precisely, check the literature for that statement, then prove it.

## Related
* Rémy: presence variables, which express "`b`, or nothing", at the price of larger types. An alternative to A.
* Tang, Hillerström, McKinna, Steuwer, Dardha, Fu, Lindley, OOPSLA 2023: full structural subtyping cannot be encoded by row or presence
  polymorphism; some restricted forms can. Program 1 is an instance of the same phenomenon, for inference. Read in full before claiming 1 as new.
* Dreyer and Blume, ESOP 2007: principal types for ML with functors.
* Leijen 2005: scoped labels, which would allow adding a field without knowing whether it is there. An alternative to B.
