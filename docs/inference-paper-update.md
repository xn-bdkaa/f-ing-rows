# Proposed changes to the inference draft

*2026-12-27. For [`inference-paper.md`](inference-paper.md), which is not changed. Since the draft was written, the Lean language has got type constructors, polymorphic fields and rests that hold everything, and pure functors can be expressed. The theorems still hold, some with
new conditions. Below: what changes in each section, with new text ready to paste. The last part lists decisions and open points. Evidence: [`inference-parity.md`](inference-parity.md).*

## Overview

| Section | Change | Kind |
|---|---|---|
| Abstract, §1 | larger language, one more contribution | small edits |
| §2 | program 6: a polymorphic field in a rest | new |
| §3 | rule F: a field that holds a value has its most general type | new |
| §4.1 | grammar | replaced |
| §4.2 | polymorphic fields, constructors | two paragraphs |
| §4.4 | rests that hold everything | new section |
| §4.5 | pure functors as a derived form | new section |
| §5.2 | constructors, polymorphic fields | two points |
| §5.3 | **new conditions** on Theorems 4 to 7 | corrections |
| §5.4 | checking the definition is enough | new section, new theorem |
| §5.5 (was §5.4) | why inference stops: the old argument no longer covers everything | paragraph replaced |
| §6 | **new condition** on Theorem 9 | correction |
| §7 | size of the mechanization | numbers |
| §8 | limits | replaced |
| §9 | applicative functors | new paragraph |

Theorem numbers: the new theorem is number 8. Old 8, 9, 10 become 9, 10, 11. The text below uses the new numbers.

## Abstract

Replace "under which every typable program has a principal type, also with abstract types, signatures with an unknown rest, and functors that make new types" by:

> under which every typable program has a principal type, also with abstract types and type constructors, polymorphic fields, signatures with an unknown rest, and functors that make new types

After "and stays right when hidden types become known." add:

> The rest of a functor's parameter may hold anything, also polymorphic values and functors, and checking the definition is then enough for all calls.

The sentence on signatures needs its condition. Replace "In the same way, every functor gets a principal signature" by "In the same way, a functor gets a principal signature, if its rests hold small types only".

## §1 Introduction

In **What we do not claim**, replace the second and third sentence ("It has modules as records, … or sums (§8).") by:

> It has modules as records, abstract types and type constructors, polymorphic fields, rests, functors as values, polymorphic `let` and references. It has no recursive types and no sums, and its constructors have one parameter (§8).

In the same paragraph, the last sentence should say what this means for the opening example:

> And parameters of functors still have written signatures: what is inferred is the types of ordinary functions, also when they are applied to modules. A rest that inference finds holds small types only. So `withTotal` as above takes the bank account, but not a module with a functor or a type constructor. For these the parameter needs an annotation, `(X : {... large \ total})`, and then everything comes out again (§4.4).

**Contributions**, new item after the one on principal signatures:

> * Rests that may hold everything a module can have, with a proof that a functor with such a rest needs to be checked only where it is defined (§5.4).

"Five small programs … two of them are known" becomes "Six small programs … two of them are known".

## §2 Program 6

Add at the end. The title becomes "Six programs without a best type".

> **6. A polymorphic field in a rest.** Take `F` from program 4, and apply it to a module with a polymorphic function:
>
> ```
> F (X : {...}) = {f = fun (Y : {...X}) => 1; g = X}
> r = F {id = fun x => x}
> ```
>
> If the rest is `{id : 'a => a -> a}`, then `r.g.id` can be used at all types, but `r.f` accepts only modules with a polymorphic `id`. If the rest is `{id : int -> int}`, then `r.f {id = fun x => x + 1}` is fine, and `r.g.id true` is not. Both are types of the argument, and none is better.

*Evidence:* the argument above, by hand; the prototype (`bad_p4mono`, `A_mono_ann` in `1ml/rows/parity.txt`); and `inference/parity.py`, which finds this program by itself. **Not a theorem:** in the formal language a signature cannot mention the rest of an earlier parameter, so the program cannot be written there. The same holds for program 4.

## §3 Rule F

New row of the table, and a paragraph after the one on rule C. (In the notes this rule is called G.)

> | **F** | A field that holds a value has its most general type. An instance is taken where the field is used, or where a small type is needed. | 6 |

> *Rule F* is for fields what `let` is for names: a field that holds a value is polymorphic. Like rule D it says that what is in a rest does not depend on what the rest is used for. In the formal language the program says which fields are polymorphic, `val l = v`, and where an instance of a whole module is taken. So there this rule is a matter of how programs are translated, as rule C is.

*Evidence:* with the rule, a search over about 40,000 typable programs of a small model found none without a best type; without it, 219 of about 2,000. This could go to §7, **Testing**.

## §4.1 Grammar

> ```
> e ::= x | n | fun x => e | e e | {} | {include e; l = e} | {include e; val l = v} | include e without l | e.l | type T | type a => T | inst e
>     | let x = e in e | fun (X : S) => e | e :> S
> T ::= int | bool | a | T -> T | {l : T; …} | type T | x.l…l | x.l…l T
> S ::= {type t; …; type t a; …; l : T; …; l : 'a … => T; …; l : (X : S) -> S; …; ... \ ls}        the rest may be marked: ... large \ ls
> τ ::= int | bool | a | c τ | τ → τ | [= τ] | {ρ}        ρ ::= · | r | l : τ, ρ
> ```
>
> `a`, `c` and `r` are constants for abstract types, abstract type constructors and abstract rests in scope. `inst e` takes an instance of every polymorphic field of `e`. We leave it out in examples, where it goes with every place that needs a small type.

`inst` is `low` in Lean.

## §4.2 Two paragraphs, after `let`

> **Polymorphic fields.** `val l = v` works like `let`: the field stands for the value, and each use finds a type of the value again. A module matches a signature with `l : 'a => T` if its field has the type `T` for a new constant `'a`. A signature with an ordinary field `l : int → int` takes an instance.
>
> **Type constructors** are fields too. They can be defined, `type t a = {x : a}`, hidden by a signature, `type t a`, and applied. A constructor is always known once its module is known, so it is never something to be guessed: no unknown stands for a constructor, and unification stays first-order. For the same reason an unannotated function cannot take a module with a constructor, as in 1ML.
>
> Together they give abstract types as ML programs use them: `{type t a; mk : 'a => a → t a; un : 'a => t a → a}`.

## §4.4 Rests that hold everything (new)

> A rest `...` holds small types, as the ones found by inference do. A *marked* rest, `... large`, holds every field that is left over: also polymorphic values, type constructors and functors. With
>
> ```
> withTotal = fun (X : {... large \ total}) => {include X; total = 1}
> ```
>
> all of these can be used after the call `A = withTotal M`, as in `A.id 1`, `A.f A` and `A.t int`.
>
> The body is checked for a parameter with some large fields that are not known. They can be passed on, but not used, and the module does not count as small. In a call these fields *are* known, and the call finds a type of the body for them, just as it finds the open types again (§4.3). So a call says exactly what comes out.
> Does this mean that a mistake in a functor shows only when somebody calls it? It does not (§5.4).

## §4.5 Pure functors (new)

> A pure functor `F : (X : S) ⇒ S′` gives the same abstract types when it is called twice with the same types. In 1ML these have a type of their own, in which the hidden types are functions of the types of the argument. This idea is due to Biswas [1995], and with hidden types to Russo [1998]. Since signatures can hide type constructors, we can write such types. For
>
> ```
> F : (X : {type t; v : t}) ⇒ {type u; w : u; get : u → X.t}
> ```
>
> we write
>
> ```
> type F.u a;    F : (X : {type t; v : t}) → {u : [= F.u X.t]; w : F.u X.t; get : F.u X.t → X.t}
> ```
>
> Nothing has to be added to the language, and all theorems for constructors apply. A call makes no new types, and the `u` of its result is `F.u τ`, where `τ` is the `t` of its argument (`pure_call`, `pure_same`).
>
> This is the design of Shao [1999], where a functor becomes pure when a transparent functor is sealed. It has the limits of that design. Whoever seals has to say what `F.u` is, where 1ML finds it from the body. A body that makes new types itself cannot be sealed in this way. And types are shared even if they should not be. Two calls of a functor that makes fresh names from
> a counter have different counters, but the same type of names; and sets ordered by `<` and by `>` have the same type. Programs do not go wrong, but a client can break what the functor relies on. Rossberg et al. [2014, §8] explain this, and avoid it by tracking effects and the identity of values. We track neither. Whoever wants different types seals inside the body, and gets new types at every call.

*Correction.* The notes said that purity "need not be tracked", as if that were an advantage. It is safe in the sense of Theorem 11 only. The notes are corrected.

## §5.2 Two more points

> * **Constructors.** Two applications of the same constant `c` are overlaid by overlaying the arguments, since `c a = c b` only if `a = b`. When constants are replaced by constructors that are known, this needs a condition: the parameter is in the same places in all of them. It holds, since all members take the constructor from the same place in the program, so their versions differ only in types that do not mention the parameter.
> * **Polymorphic fields** stand for the same value in all members of the family, with overlaid environments. So the induction hypothesis for the value is all that is needed.

*Evidence:* the condition is `Uni` (`OneML/PrincipalFill.lean`), required for constructors in `Over.tc`; that it is kept is part of `typing_merges`. The reason given is a summary of that proof, not a lemma of its own.

## §5.3 New conditions

These are corrections. With the larger language the theorems are false or not proved as they stand.

* **Theorem 4.** `principal_signature` holds for all functors, where for a marked rest it is about the body with unknown large fields. `call_signature` is for functors **without a marked rest**: with one, a call types the body for the fields of its argument, which gives more than the signature says.
* **Theorems 5 and 7.** Add: "**if there are no hidden type constructors in scope**". Without this they are false:

> The condition is needed. Suppose that the body is typable only if `t α = t int`. While `t` is hidden, `α` must be `int`. If `t` turns out to be the constructor `type t a = bool`, then `α` can be anything, and the functor has more types than its signature says. Best types are not affected, since a call types the body again; only the short cut is lost.

* **Theorem 6.** For whole programs the condition becomes: the signatures in the program have no functor fields, no type constructors, no polymorphic fields and no marked rests, and the program itself defines no constructors and no polymorphic fields (`program_signature`, `ExpF.FO`).
* **After Theorem 7.** "So the body of a functor need not be typed again at calls" gets the addition "where these conditions hold".

## §5.4 Checking the definition is enough (new)

> A functor with a marked rest is checked where it is defined, without knowing what the rest holds. A call types the body again, with the large fields of its argument. Can this fail?
>
> > **Theorem 8** (`call_ok`, `call_ok_later`). If a functor definition has a type, then in every later scope, every call has a type whose argument matches the signature.
>
> So a mistake in a body is found at the definition, and a caller has to look only at the signature. This is what one expects from a polymorphic function and not from a macro. Here it needs a proof, since the rules do type the body again.
>
> The proof is by induction over the typing of the body, for all ways to fill the unknown rests at once. A type `d` of the body becomes a type `d′` in which some unknown rests are fields, and `d′` is related to `d` in the same way as the argument is to the parameter. Two things have to be right. The unknown fields must really be unusable: selecting one, or taking an instance of the module, has no type
> in the definition. And no new field may have a label that the body adds. That is what `\ total` is for: without it, the definition of `withTotal` has no type.

## §5.5 Why inference stops

The paragraph **Stopping** says that the steps do not depend on the argument. With marked rests this is no longer true. Replace its end, after "with a good result.", by:

> For matching a functor against a functor type, both signatures get smaller.
>
> For a marked rest this is not enough. A call infers the body with the large fields of its argument, so for a new skeleton each time, and "good" cannot be defined by looking at one of them. What helps is the idea of Theorem 8: the definition was checked without knowing the fields, so what the body does cannot depend on them. By induction over the typing, *if `e` has a type where rests are unknown, then inference stops for `e` whatever
> the rests are* (`stop_typing`). If the definition has no type, there is no call to consider.

And earlier in the paragraph: "The body is always inferred with its *abstract* parameter, never with the argument" becomes "Without marked rests, the body is always inferred with its *abstract* parameter, never with the argument".

In **Typing a body once**, add: "The second algorithm does not use signatures where a hidden constructor is in scope, for the reason given in §5.3." What it does for marked rests has not been measured: the signature made at the definition has an unknown rest, so we expect that calls infer the body again.

## §6 Safety

* **Theorem 10** (was 9; `safe`, `safe_int`): add "and **without marked rests**".
* **Theorem 11** (was 10; `run_safe`, `run_int`) holds for the whole language, with constructors, polymorphic fields and marked rests. Say so: "This theorem has no conditions; it is the one that covers the whole language."

## §7 Size

> The definitions and proofs for §4 to §6 are about 19,400 lines of Lean 4, of which 7,200 are for the algorithms, without a library of mathematics.

(Counted 2026-12-27: `Principal*`, `Functors*`, `References`, `Unify`, `Answers`, `Infer*`, `Pure`.)

## §8 Limits

Replace the third item, and add the fourth:

> * **A smaller language than 1ML.** There are no recursive types and no sums. Type constructors have one parameter, which is a small type, and a signature can hide a constructor but not say what it is. A pure functor can therefore depend on one type of its argument, so a map with types for keys and for values is out of reach, and its hidden types are written by the programmer (§4.5). A signature cannot refer to the rest of an earlier parameter. A cell cannot hold a functor.
>   A functor's parameter is a module. Abstract types are declared at the top of a signature, not in its submodules.
> * **Large fields need an annotation.** An unannotated function does not take a module with a functor or a type constructor, and gets one instance of each polymorphic field. For constructors this may be avoidable, since a constructor has just one type and leaves nothing to choose; we have tested this, but not proved it.

## §9 Related work

New paragraph, after **Inference with modules**:

> **Applicative functors.** Leroy [1995] lets a functor give equal types for equal arguments. Biswas [1995] expresses this by type variables of higher kind, and Russo [1998] uses them for hidden types as well. Shao [1999] obtains such functors by sealing transparent ones, as we do (§4.5). Rossberg et al. [2014] identify "applicative" with "pure" and show what sharing types can break; 1ML follows them. None of this is about inference. What we add is only that such
> functors do not disturb it.

References to add:

* S. K. Biswas. *Higher-order functors with transparent signatures.* POPL 1995, 154–163.
* X. Leroy. *Applicative functors and fully transparent higher-order modules.* POPL 1995, 142–153.
* A. Rossberg, C. Russo, D. Dreyer. *F-ing modules.* Journal of Functional Programming 24(5), 2014, 529–607.
* Z. Shao. *Transparent modules with fully syntactic signatures.* ICFP 1999, 220–232.

Read at the source: F-ing modules, §7.1, §8 and the section on related work; the first page of Leroy. **Biswas, Russo and Shao are described here as F-ing modules describes them.** Shao should be read before this is submitted anywhere, since §4.5 says that our form is Shao's.

## Decisions

1. **The name of the marked rest.** `... large` is taken from 1ML's word for types with quantifiers. An alternative is to mark the *small* rest, since the marked one is what a programmer mostly wants.
2. **How much on pure functors.** §4.5 is a known design in a new setting. It answers the question "what about pure functors?", but it is not a contribution, and could be half as long.
3. **Is this still one paper?** The draft has become longer by about two pages. §5.3 now has the most conditions and the least use for a reader; Theorems 5 and 6 could move to an appendix.
