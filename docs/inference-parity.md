# Can inference cover all of 1ML?

*2026-12-27. Status of the proofs: at the end. Question: the theorem of [`inference-paper.md`](inference-paper.md) is for a smaller language than 1ML. Does it survive the missing features, or do they need more rules?
What is proved is in the last section; the rest is not. Tools: programs for the prototype (`1ml/rows/parity.txt`), and a brute-force search on a small model (`inference/parity.py`).*

## Answer so far

| Feature | Does the theorem survive? | Evidence |
|---|---|---|
| Polymorphic values in signatures | **Not without a new rule**, G below | a counterexample; with rule G proved in Lean, also for rests that hold them (last section) |
| Type constructors, abstract or not | **yes**, no new rule | proved in Lean, with any number of parameters (last section) |
| Pure functors | **yes**, no new rule | written with hidden type constructors, `OneML/Pure.lean` (last section) |
| Purity of functions | seems so, if a rest keeps purity as it is | programs; the prototype does it differently (below) |
| Sums, recursive types | expected | not looked at |
| Abstract types in nested signatures | expected | not looked at |

## Program 6: a polymorphic field in a rest

```
F (X : {...}) = {f = fun (Y : {...X}) => 1; g = X}
r = F {id = fun x => x}
```

What is the rest of `X`? If it is `{id : 'a => a -> a}`, then `r.g.id` can be used at all types, and `r.f` accepts only modules with a polymorphic `id`. If it is `{id : int -> int}`, then `r.f {id = fun x => x + 1}` is fine, and `r.g.id true` is not.
Both are types of the argument. Neither is better. This is program 4 again: the rest is used as a result and as the type of a parameter.

The prototype takes the polymorphic one, and rejects `r.f {id = fun x => x + 1}` (`bad_p4mono`), although the program has a type: with the annotation `{id : int -> int}` on the argument it is accepted (`A_mono_ann`).

In Lean (`OneML/Rests.lean`) the program says whether the field is polymorphic, so there are two programs. The algorithm finds that each allows a use that the other forbids. Program 4 is a theorem there (`no_best_drop`: if a call may drop fields of the argument, no type with unknowns allows both uses, `r.g.b` and `r.f {a = 1}`).

**Rule G (proposal).** *A field that holds a value has its most general type.* An instance is chosen when the field is selected, or when the module is given to a function whose parameter has no signature. This is like `let`, where a name for a value is polymorphic,
and like rule D: what a field is does not depend on what it is used for. The prototype behaves in this way already.

## The search

`parity.py` has functions, records, `let`, and functors with a name, whose signatures have polymorphic fields, abstract type constructors, and rests that hold every field left over. It has no sealing, no functors as values, and no inference. It finds all types of a program by brute force, over a finite set of parameter types. If there is
a best type, the types are closed under overlays (Lemma 3 of the paper). So the program overlays all types, puts something else where they differ, and asks whether that is a type again.

| Rule | Typable programs | Without a best type |
|---|---|---|
| G (`--rule poly`) | about 40,000, two thirds with a functor call | 0 |
| G, and unannotated functions take type constructors (`--con`) | about 16,000 | 0 |
| no rule G: a field has the general type or an instance (`--rule free`) | about 2,000 | 219, all use a rest as a parameter type |
| G, but a rest may leave a field out: a deliberate mistake (`--rule loose`) | about 1,100 | 422 |

(2026-12-27. Runs with the final model; about 1 % of the programs are skipped, as they have too many types; without rule G, 12 %. One alarm with rule G was false: it needed a parameter type outside the finite set, which has been added since.)
The search finds program 6 by itself, within seconds.

*What it cannot see:* types outside the finite set (some alarms were false for this reason, and were checked by hand while the tool was made); fields whose general type needs a row variable, or has few instances, are skipped; polymorphism that needs an abstract type made by a functor.

## Two limits that matter in practice

**Unannotated functions do not take real modules.** The opening example of the paper, `withTotal`, is rejected in the prototype if the module has a type constructor, or a functor (`lim_wtcon`, `lim_wtabs`, `lim_E_fct`): a rest found by inference may hold small types only, and in 1ML a type constructor is a function. A module with
`type t a` is what most ML modules look like.
For type constructors this seems to be avoidable: a constructor has exactly one type, so there is no choice to make. The search with `--con`, where unannotated functions take modules with constructors, found no counterexample. This would go beyond 1ML.
The search has no written types that apply a constructor of such a parameter, and these must stay forbidden: `fun x => fun (y : x.t int) => y` has no best type if `x` needs no annotation. For `t a = a` it is `int -> int`, for `t a = bool` it is `bool -> bool`, and no single type has both as
instances. So an applied constructor in a written type must come from a written signature. For functors in fields the same argument might work; not tried.

**Polymorphism is lost in impure calls.** An unannotated function gets an instance of a polymorphic field. If the call is pure, its result is generalised again (`wt_impl2`); if not, the field has one type afterwards (`bad_D_lost`). With a signature that has a rest, polymorphic fields go through (`fu_poly`). This is a loss, not an ambiguity.

## Purity

A function literal is pure, and a small function type is impure. If a rest is all of the rest (D), then the field `inc = fun x => x + 1` is pure in the rest. The prototype makes it impure (`lim_Buse`), which is a type the argument does not have by itself. One type is chosen in every case, so this is
a question of which programs are accepted, but the prototype does not follow the rule here.

## What a proof would need

*Written before the proofs. For what was done, see the last section.*

1. *Polymorphic fields.* A field that holds a value stands for the value, as names bound by `let` do now (`Den.poly`). Every place that asks for a small type may take an instance. Signatures get polymorphic fields; matching one means having the type for a new constant. Rests have to hold such fields, and so do functors' rests in general, which they do not now.
   This last part is the larger one.
2. *Type constructors.* Constants of kind `type -> type`, applied to types; replacing such a constant needs computing with types. Overlays go through application of a constant, which is injective.
3. *Pure functors.* After 2, hidden types that depend on the parameters. The main change is in what a functor stands for, and in purity as part of typing.

Order: 1 and 2 are independent. 3 needs 2.

## Status in Lean

**Type constructors (done).** Programs can define constructors, `type t a = {x : a}`; signatures can hide them, `type t a`; written types can apply them, `t int`, `X.t int`, `t (t a)`. This is in all files of `OneML/` for inference: overlays, principal types, safety (also with a store), the solver,
the algorithm that always stops, and the fast version. The theorems have the same statements as before, except the two below. No new rule was needed, as the search suggested. Programs: `OneML/ExamplesPrincipal.lean`, section "Type constructors".

What is left out:

* The parameters of constructors are small types. No constructors that take constructors.
* A signature can only hide a constructor. It cannot say what it is (`type t a = {x : a}` in a signature).
* As in 1ML, a function without a signature does not take a module with a constructor, and an undeclared rest does not hold one. The search says this could be allowed (above); it is not proved.

**Several parameters (done, 2026-12-27).** `type t a b`, hidden or not, with all theorems as before: best types, both safety theorems, the solver, inference that stops, signatures, the fast version. In Lean the arguments are coded as one type, `a₀ → … → aₘ`; the kind of the constructor says how many there are.
Overlays, scopes and the solver treat function types already, so only the rules for constructors changed. How many arguments a program gives is read off the *written* type: a name for a function type is one argument. Programs: "Several parameters" in `OneML/ExamplesPrincipal.lean`.

Points that came up:

* *Overlays.* The bodies of two constructors can be overlaid if the parameter is in the same places (`Uni`). Then applying and overlaying commute (`merge_inst`).
* *Signatures in later scopes* (`principal_signature`) hold with hidden constructors. The proof replaces later constants by all types and reads the type back. This works if the replacements use all their parameters: from `b[a] = b[a']` follows `a = a'`.
* *Signatures under replacement* (`stable_signature`, `right_once`) do **not** hold with hidden constructors, and are now stated for scopes without them. If a body needs `t 'a = t int`, then `'a` is `int` as long as `t` is hidden. If a call of an outer functor makes `t` a constructor that ignores its parameter,
  `type t a = bool`, then `'a` can be anything, and the inner functor has more types than its signature says. Best types still exist, since a call types the body again; only the short cut is lost. `inferFast` does not take it in such scopes.
* *A constructor is known once its module is known.* So a constructor is never an unknown for the solver, and unification stays first-order. This is what makes constructors harmless for inference.

**Polymorphic fields with rule G (done).** `{include e; val l = v}` makes a field that stands for the value `v`. The value is typed again at each use, as for names bound by `let`. Signatures may ask for `l : 'a₁ … 'aₙ => t`; a module matches if its field has type `t` for new constants `'aᵢ`.
Where a small type is needed, `low e` takes an instance of each polymorphic field. A signature with a small field `l : int -> int` takes an instance by itself. Principal types, safety (also with a store), the algorithm and its termination are proved with these.
Programs: `OneML/ExamplesPrincipal.lean`, section "Polymorphic fields". With type constructors this gives abstract types as ML programs use them: `{type t a; mk : 'a => a -> t a; un : 'a => t a -> a}`.

How the core language is meant to be used: `l = v` in a program is `val l = v` if `v` is a value (rule G), and `low` is put in the body of a function, its argument, and `ref`. In Lean both are written.

What is left out:

* The type of a polymorphic field in a signature is a small type, and a type field inside a polymorphic field cannot be reached by a path.
* The theorems on signatures of whole programs in later scopes (`program_signature`) are for programs without polymorphic fields in signatures.

**Rests with large fields (done).** A rest may be marked, `{...; ... large \ ls}` (`SigF.large`). It then holds every field that is left over: also polymorphic values, type constructors and functors. The opening example works for a real module: `withTotal` as a functor with such a rest takes a module with
`id`, `type u a` and a functor, and all three can be used afterwards. Programs: `OneML/ExamplesPrincipal.lean`, section "Rests with large fields".

*The rule.* The body of the functor is checked for a parameter whose large fields are not known (`Den.tail false`): they cannot be used, and the module does not count as small. A call types the body again, now with the large fields that the argument has. This fits the rest of the language, where a call types the body again anyway
(program 5).

* **The definition is enough** (`call_ok`, `OneML/FunctorsLarge.lean`): if the definition has a type and the argument matches, the call has a type, also in later scopes (`call_ok_later`). So an error in the body is found where the functor is defined, and never at a call. This needed the condition that new labels are only labels that the rest was not said to lack; it is what `\ ls` is for.
* Principal types, safety with a store (`run_safe`), and the answers of the algorithm (`infer_some`, `infer_none`) hold with large rests. No new typing rule was needed besides G.
* **Inference always stops**, also with large rests (`stops`, `principal`, `typable`). A call checks the body again for the large fields of the argument, so for a new environment each time, and the old proof did not cover that. It holds for the same reason as `call_ok`: if the body has a type when the
  tail is not known, then the algorithm does the same steps whatever the tail is (`stop_typing`, by induction on the typing).

What is not proved, or left out:

* *Meanings of types* (`safe`) and signatures found once (`call_signature`) are for programs without large rests. For all programs there is `run_safe`.
* `...X` in a signature (next section) stands for the *small* fields of the rest of `X`. For a marked rest, the large fields are not asked for: with a polymorphic `id`, the `f` of program 6 takes `{}` in Lean, and a module with a polymorphic `id` in the prototype.
* A module with a large rest is not small, so a function without a signature does not take it. If the rest is known, `low e` makes it small.
* Sealing with a large rest hides the large fields: they can be passed on, but not used.

**The rest of an earlier parameter (done, 2026-12-27).** `{w : int; ...X}` has the field `w` and the fields of `X` that the signature of `X` does not name (`WTy.same x ls`: the fields of name `x` without `ls`). `X` must be declared with `... \ w`.

* *No small field may be dropped* when a module is matched against it (`WTy.Ends`). Large fields that are not named are ignored, as elsewhere. Inside `F (X : {... \ a})`, a function that took `{...X}` and also `{a : int; ...X}` would give `fun y => f y` no best type. The prototype did this already.
* All theorems hold with it: principal types, safety (`safe`, `run_safe`), `call_ok`, signatures, and the algorithm, which always stops. For `safe`, the meaning of a row now also says what the row means without some of its fields (`dropS`).

**Pure functors (done, as a derived form).** The abstract types of the result of a pure functor are functions of the types of the argument. Signatures can hide such functions: they are type constructors. So

    f : (X : {type t; v : t}) => {type u; w : u; get : u -> X.t}

is written as

    type f.u a;   f : (X : {type t; v : t}) -> {u : [= f.u X.t]; w : f.u X.t; get : f.u X.t -> X.t}

(`pureSig`, `pureSeal` in `OneML/Pure.lean`). With several types in the argument, `f.u` has several parameters: a map functor over `{type key; type value}` is an example there. Nothing was added to the language, so all theorems hold: best types, safety, inference that stops.

* `pure_call`, `pure_same`: a call makes no new types, and in its result `u` is `f.u τ₀ … τₘ`, where the `τᵢ` are the types in the argument. Two calls with the same `τᵢ` have the same `u`.
* The programs of `parity.txt` for pure functors give the expected answers, as far as they can be written: shared types, different types for different arguments, the hidden type found by inference, pure functors as parameters, and open types next to them.

*Purity is not tracked.* This is type-safe, but not more. In 1ML a functor can only get a pure type if its body has no effects, since a body with effects could give another type each time. Here the types are fixed when the program is checked: whoever seals the functor says what `f.u` is, as a function of `X.t`, and the types of the
body must agree. A functor that makes cells can have a pure signature too. Each call makes its own cells, but their types are the same abstract type (`mkCell`). This is safe (`run_safe`). But it can break what a functor relies on: names made from a counter have the same type for two counters, and sets ordered by `<` and by `>` have the same type. Rossberg, Russo and Dreyer (*F-ing modules*, JFP 2014, §8) explain this,
and track effects and the identity of values to avoid it. Here, whoever wants different types must seal inside the body.

*The design is not new.* Hidden types as functions of the argument's types are due to Biswas (1995) and Russo (1998); getting a pure functor by sealing a transparent one is Shao's design (1999), as described in *F-ing modules*, §11. New is only that inference is not disturbed.

What is left out:

* The type `f.u` must be written by the programmer; 1ML finds it from the body.
* A hidden constructor in the result of a pure functor (`type t a` that also depends on `X`) could be written with one more parameter; not done.
