# Can inference cover all of 1ML?

*2026-12-27. Question: the theorem of [`inference-paper.md`](inference-paper.md) is for a smaller language than 1ML. Does it survive the missing features, or do they need more rules?
Nothing here is proved. Tools: programs for the prototype (`1ml/rows/parity.txt`), and a brute-force search on a small model (`inference/parity.py`).*

## Answer so far

| Feature | Does the theorem survive? | Evidence |
|---|---|---|
| Polymorphic values in signatures | **Not without a new rule**, G below | a counterexample; with rule G, none in the search |
| Type constructors, abstract or not | seems so, no new rule | search; programs |
| Pure functors | seems so | a dozen programs only, not in the model |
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

The present Lean model does not have the problem. It has no polymorphic fields, so the field has one type that is not known yet, as for `id id`.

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
For type constructors this seems to be avoidable: a constructor has exactly one type, so there is no choice to make. The search with `--con`, where unannotated functions take modules with constructors, found no counterexample. This would go beyond 1ML. For functors in fields the same argument might work; not tried.

**Polymorphism is lost in impure calls.** An unannotated function gets an instance of a polymorphic field. If the call is pure, its result is generalised again (`wt_impl2`); if not, the field has one type afterwards (`bad_D_lost`). With a signature that has a rest, polymorphic fields go through (`fu_poly`). This is a loss, not an ambiguity.

## Purity

A function literal is pure, and a small function type is impure. If a rest is all of the rest (D), then the field `inc = fun x => x + 1` is pure in the rest. The prototype makes it impure (`lim_Buse`), which is a type the argument does not have by itself. One type is chosen in every case, so this is
a question of which programs are accepted, but the prototype does not follow the rule here.

## What a proof would need

1. *Polymorphic fields.* A field that holds a value stands for the value, as names bound by `let` do now (`Den.poly`). Every place that asks for a small type may take an instance. Signatures get polymorphic fields; matching one means having the type for a new constant. Rests have to hold such fields, and so do functors' rests in general, which they do not now.
   This last part is the larger one.
2. *Type constructors.* Constants of kind `type -> type`, applied to types; replacing such a constant needs computing with types. Overlays go through application of a constant, which is injective.
3. *Pure functors.* After 2, hidden types that depend on the parameters. The main change is in what a functor stands for, and in purity as part of typing.

Order: 1 and 2 are independent. 3 needs 2.
