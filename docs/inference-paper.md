# Principal types for modules as records: a draft

*Third draft, 2026-12-27. Work in progress. The programs are tests: `1ml/rows/paper.txt`. Notes on what has been checked, and how: [`inference-paper-notes.md`](inference-paper-notes.md).*

## Abstract

In 1ML, modules are records, functors are functions, and one language replaces the two layers of ML. Type inference for it is sound but incomplete: some
programs have several types and no best one. The main cause named by its author is that fields of a record may be dropped silently, and the suggested remedy is row
polymorphism, where a function on records says "and other fields". We ask whether the remedy works. Alone it does not: a small function has two types, and no
type with rows covers both. We give six rules on where fields may be dropped, added, replaced and included, and on what a rest and a field stand for. Under them every typable
program has a principal type, in a formal language with abstract types and type constructors, polymorphic fields, signatures with an unknown rest, functors that make new types, and references. The proof overlays all typings of a program, and shows directly, without unification, that every instance of the overlay is a typing.
An algorithm with first-order unification computes the principal type and always stops, so typing is decidable. Typable programs do not go wrong. In our rules a functor stands for its definition, and calls type it again; we show when a signature, found once, can take its place. The theorems are mechanized in Lean 4.
A prototype, a modification of Rossberg's, runs his prelude and examples unchanged under these rules.

## 1. Introduction

ML has two languages: a core of functions and data, whose types are inferred, and modules on top, whose types are written. Rossberg's 1ML [2015, 2018] makes them one. A structure is a
record, a functor is a function, and a type is a field like any other. Then a function on modules needs no signature:

```
withTotal = fun x => {include x; total = x.show (x.new) + x.rate}
```

It takes any module with `new`, `show` and `rate`, and returns it with one more field. Applied to a bank account with an abstract type `t`, the result should still have that `t`, and everything else that the account had.

**The problem.** In 1ML, it does not. Inference has to choose a type for `x`, and the best that the rules allow is a record with the fields that are used, such as `{new : α; show : α → int; rate : int}`. The account is accepted, since a record with more fields can be used where fewer are expected; but the other fields are gone from the result.
For the same reason, inference is incomplete. A function that uses `x.rate` can be typed with `x : {rate : int}`, or `x : {rate : int; new : α}`, and so on. These types are good for different callers, and none is best. A program can then be rejected although it has a type, because inference chose another one.
Rossberg names the remedy:

> The real solution of course would be to incorporate not just row inference but row polymorphism (Rémy, 1989), so that width subtyping on structures can be recast as universal
> and existential quantification over row variables. We leave investigating such an extension for future work. [Rossberg 2018, §7.2]

This paper investigates it. With rows, `withTotal` has the type

```
{new : α; show : α → int; rate : int; ...ρ} → {new : α; show : α → int; rate : int; total : int; ...ρ}
```

where the *rest* `ρ` stands for all other fields. The account keeps them, and its abstract type goes through `α` and `ρ`.

**Rows alone are not enough.** Consider

```
h    : ({b : int} -> int) -> int
both = fun x => {y = h x; z = x}
```

`h` wants a function on records with a field `b`. By subtyping, a function that needs no field will do as well. If `x` has the type `{} → int`, the field `z` of the result can be applied to `{}`. If `x` has the type `{b : int} → int`, then `both` can be applied to a function that uses `b`. No type allows both, with or without rows
(Theorem 1): a rest says "and other fields", and what is needed here is "`b`, or nothing". The trouble is that a field is dropped *silently*, at a place where nobody wrote a type.

**So the language has to change as well.** We propose six rules (§3). The main one is that fields are dropped only where a type is written. The others say that adding a field is not replacing one, where names come from, that a rest is all of the rest, and that a field with a value has its most general type. Functors still accept modules with more fields than they ask for. With rows and these rules, in a formal language that is smaller than 1ML,

> every program that has a type has a best one, and an algorithm finds it.

What does this cost? Rossberg's own files run unchanged under the rules, in a modified copy of his prototype. Of our programs with rows, some have to say `without` where they replace a field (§7).

**What we do not claim.** The theorem is for a smaller language than 1ML. It has modules as records, abstract types and type constructors, polymorphic fields, rests, functors as values, polymorphic `let` and references. It has no recursive types, no sums, no conditionals, no recursion except through references, and no operations on numbers (§8). So `withTotal`, with its `+`, is a program for the prototype. The prototype has most of these, and we
have tested its inference, but not proved anything about it. And parameters of functors still have written signatures: what is inferred is the types of ordinary functions, also when they are applied to modules. A rest that inference finds holds small types only. So `withTotal` as above takes the bank account, but not a module with a functor or a type constructor.
For these the parameter needs an annotation, `(X : {... large \ total})`, and then everything comes out again (§5.4).

**Contributions**

* Six small programs that show what can go wrong in a language with rows and subtyping; two of them are known. For two we prove that there is no best type (§2).
* A language with modules as records, and rules under which every typable program has a **principal type** (§3, §4).
* A direct proof of this, by *overlaying* all typings of a program (§5). That a principal type is the generalisation of all types is known [Cousot 1997]. What we add is an induction that shows that typings are closed under overlays, without unification, for
  rows, abstract types and functors at once.
* For a problem of Dreyer and Blume [2007], a functor that hides a type and leaves another open: the simpler of the two types that they consider, which is a type of System Fω, is enough for functors that may choose again at every call, with first-order unification (§4.3). Their system, which is outside System Fω, accepts more.
* Conditions under which a functor's definition can be replaced by a signature, found once (§5.3): its rest is not marked as `large`, and, for signatures that stay right when hidden types become known, no hidden type constructor is in scope.
* Rests that may hold everything a module can have, with a proof that a functor with such a rest needs to be checked only where it is defined (§5.4).
* An algorithm that computes the principal type, or tells that there is none, and always stops (§5.5), and a proof that typable programs do not go wrong (§6).

The theorems are mechanized in Lean 4, and the algorithm of §5.5 runs there.

## 2. Six programs

We write `{a : int; ...}` for a record type with an unknown rest, and `...X` for the rest of the parameter `X`. All programs are for a language in which fields can be dropped at any use of a
record, as in 1ML, and which has rests.

A type with unknowns is a **best type** of a program if all its instances are types of the program, and every use that some type of the program allows is allowed by one of its instances. A value of type `τ` can be used where `τ′` is expected if `τ` is below `τ′` in the subtype order: records may lose fields, and functions may take more and return less.

| | Program | | What we have |
|---|---|---|---|
| 1 | a function on records, as an argument | new | no best type: Theorem 1 |
| 2 | adding a field that may be there | known | argued |
| 3 | names from an unknown record | new | two meanings, not two types; excluded by assumption |
| 4 | a rest that is not all of the rest | new | no best type: Proposition 2 |
| 5 | an open type next to a hidden one | known | has a best type with another type for the functor (§4.3) |
| 6 | a polymorphic field in a rest | new | argued, found by search, and checked in the prototype |

"New" means that we have not found it elsewhere. For programs 1 and 4 we have theorems about types, matching and subtyping, for the types that the text gives. They do not mention expressions.

**1. A function on records, as an argument.** This is `both` above.

> **Theorem 1** (`no_best_type`). In the language of this section, where fields can be dropped at every use, let `σ` be a small type, with type variables and rests, such that `h x` is typable for `x : σ → int`. Then there are no two instances of `σ → int` such that one
> can be applied to `{}` and the other can be the type of a function that needs `b`.

The reason is short. Since `σ → int` fits `{b : int} → int`, the record `{b : int}` fits `σ`, so `σ` is a closed record type: a rest would have to be part of `{b : int}`, for all its
instances. If `σ` has the field `b`, then so do all its instances, and `{}` does not fit. If it has not, no instance has it.

How far rows can stand in for subtyping has been studied by Tang et al. [2023], for simply typed calculi. If no record type is to the left of two arrows, then uses of record subtyping can be erased, and inference with rows makes up for them (their Theorem 6.2). In the type of `h`, `{b : int}` is to the left of two arrows, so
our program is just beyond this limit. Without the limit, no translation that changes only the types of a program replaces record subtyping by row and presence polymorphism (their Theorem 5.4). Their question is what can be encoded; ours is whether there is a best type, in a language that keeps subtyping.

In Lean, the theorem is about the types of a larger language, that of 1ML with rests (`OneML/Inference.lean`), and says that three subtypings cannot hold together. It is about the language *before* the rules of §3. Rule A removes the problem, not the theorem: under it, `h x` accepts only functions on `{b : int}`, and `both` has a best type.

**2. Adding a field that may be there already.**

```
f = fun x => {new = {include x; flush = 1}; old = x}
```

Does `x` have a `flush`, which is replaced? A caller with `flush` wants it back from `old`. A caller without it wants to be accepted. A rest is known to have a certain label, or known to lack it.
This is an old problem: it is how Wand's system for records [1987] lost its principal types, as Ohori noticed. His counterexample [Wand 1988] is a function that adds a field `a` both to its argument and to `{}`, and passes both to the same function.

**3. Names from an unknown record.**

```
y = 1
g = fun x => {include x; z = y}
```

Is `y` the outer one, or a field of `x`? Here nothing fails: `g` has two types because it has two meanings. In a straightforward implementation, ours at first, it depends on
whether something earlier in the program has revealed that `x` has a `y`. Rossberg expected `include` to be a difficulty for rows.
This program is of another kind than the others. In our formal language names are resolved before typing, so it is excluded by assumption, and not by a theorem.

**4. A rest that is not all of the rest.** Let `F (X : {...}) = {f = fun (Y : {...X}) => 1; g = X}`, and let `r = F {a = 1; b = 2}`. If the rest is `{a; b}`, then `r.g.b` is fine, but
`r.f` needs both fields. If it is only `{a}`, then `r.f {a = 1}` is fine, but `b` is lost from `r.g`.

> **Proposition 2** (`no_best_drop`). Let `F : (X : {...}) → {f : {...X} → int; g : {...X}}`, and suppose that a call may drop fields of the argument. Let all instances of `σ` be types of `r`. Then there are no two instances of `σ` such that one can be used at `{g : {b : int}}`, and the other at `{f : {a : int} → int}`.

Each of the two uses is allowed by a type of `r` (`drop_uses`). If all instances of `σ` are types of `r`, then they all have the same labels in the rest, since an unknown at its end could stand for anything. That `f` takes the rest is what makes the harm: `(fun (X : {...}) => X) {a = 1; b = 2}` has a best type also with dropping (`best_id`).
If nothing is dropped, `r` has one type (`one_rest`).

**5. An open type next to a hidden one** [Dreyer and Blume 2007]. This one is not about rows. Let `id` be a function that is not known to be pure.

```
G (x : int) = {M = {type t = int; v = x} :> {type t; v : t}; f = id id}
C = G 3
w = C.f (C.M.v)
```

`f` has a type `α → α` that is not generalised, because of the value restriction [Wright 1995]. The last line needs `α` to be the abstract type that `G 3` makes. In 1ML, `G` has the type

```
G : ∀α. int → ∃β. {M : {t : [= β]; v : β}; f : α → α}
```

and `α` has to be chosen before `β` exists. The last line is rejected, and the 1ML paper lists it as a known source of incompleteness.

As in all our programs, an expression that makes new types may be a field or an argument here. The formal language wants it bound to a name first: `let m = … :> … in {M = m; f = id id}` (§4.1).

**6. A polymorphic field in a rest.** Take `F` from program 4, but let its rest hold polymorphic fields as well, and let `r = F {id = fun x => x}`. If the rest is `{id : 'a => a → a}`, then `r.g.id` can be used at all types, but `r.f` accepts only modules with a polymorphic `id`. If the rest is `{id : int → int}`, then
`r.f {id = fun x => x + 1}` is fine, and `r.g.id true` is not. Both are types of the argument, and none is better.

This is an argument, not a theorem. The prototype takes the first type. It rejects the call with `x + 1`, and accepts it if the argument is annotated with the second type. The search of §7 finds the program by itself, in a small model.
Our formal language is different in two ways. There the program says whether a field is polymorphic (§4.1), so there are two programs, and each has a principal type. And `...X` asks for the ordinary fields of a rest only (§4.2), so that with the polymorphic `id`, `r.f` takes `{}`.

## 3. The rules

| | Rule | Because of |
|---|---|---|
| **A** | Fields are dropped only where a type is written, and there only in records and in what functions return, not in what they take. | 1 |
| **B** | Adding is not replacing. `{include x; l = e}` needs an `x` without `l`. `{include x without l; l = e}` needs one with it. | 2 |
| **C** | `include` brings names into scope only if the type is stated, not if it was found by inference. | 3 |
| **D** | A rest is all of the rest. | 4 |
| **E** | If a rest is declared to lack a field, passing that field is an error. | 2, for functors |
| **F** | A field that holds a value has its most general type. An instance is taken where the field is used, or where a small type is needed. | 6 |

Program 5 needs no rule, but another type for `G` (§4.3).

*Rule A* is the important one. 1ML distinguishes *small* types, which inference may guess, from *large* ones with quantifiers, which must be written. Under rule A, small types are compared by equality, and
signatures by matching. So `r.b` still works for any record with a `b`, through rows. A functor still accepts a module with more than it asks for. But `h x` does not turn a
function on `{b : int}` into something else. The second half of the rule is necessary: `fun x => {a = (x : {b : int} -> int); b = x}` is program 1 with a written type.

*Rule C* says that names are resolved before types are known. In the formal language, names are resolved, so this rule is an assumption of our theorem and not a part of it.

*Rule F* is for fields what `let` is for names: a field that holds a value is polymorphic. Like rule D, it says that what is in a rest does not depend on what the rest is used for. In the formal language, the program says which fields are polymorphic, and where an instance of a module is taken (§4.1). So this rule, too, is about how programs are translated.

**Other ways.** Each rule could be replaced by a stronger type system or a cleverer inference.

* *For A:* types that say "`b`, or nothing", with variables for the presence of a field [Rémy 1989], might type program 1, if the type of `h` has them too. Types become larger, and rows with presence still do not replace all of subtyping [Tang et al. 2023]. With unions and intersections, subtyping can be kept [Dolan and Mycroft 2017; Parreaux and Chau 2022]. We do not
  know how that would go with abstract types and signature matching.
* *For B and D:* constraints on rows can say more than a rest can. In Rose [Morris and McKinna 2019], a type can say that one row is contained in another, or is the combination of two others, and the authors claim principal types. "Contains the rest of `X`" might be said in this way. The constraints become part of the types, and we do not know how they would go with abstract types and signature matching.
* *For B:* with scoped labels [Leijen 2005], a field can always be added, and a record may have the same label twice, the older one hidden. For modules we would not want this: a hidden type component could be the only name of an abstract type.
* *For C:* inference could wait until the type of `x` is known. Omnidirectional inference [O'Brien et al. 2025] does so for overloaded labels of nominal records. It would have to be extended to names that come into scope.

We chose rules that a programmer can check by looking at the program, and that keep inference first-order.

What the rules exclude can be written differently. If two branches of a conditional return records with different fields, a type has to be written. If a function on `{}` is to be
passed where one on `{b : int}` is expected, it has to be wrapped.

## 4. The language

### 4.1 Expressions and types

```
e ::= x | n | true | fun x => e | e e | {} | {include e; l = e} | {include e; val l = v} | include e without l | e.l
    | type T | type a … => T | inst e | let x = e in e | fun (X : S) => e | e :> S | ref e
T ::= int | bool | a | T -> T | {l : T; …} | type T | x.l…l | x.l…l T …
S ::= {type t; …; type t a …; …; l : T; …; l : 'a … => T; …; l : (X : S) -> S; …; R}
R ::= (nothing) | ... \ ls | ... large \ ls | ...x \\ ls
```

In a rest `...`, `\ ls` says which other labels it lacks. A rest may be marked, `... large \ ls` (§5.4). `...x \\ ls` stands for the ordinary fields of the module `x` without `ls`; if the signature of `x` names `ls`, these are the fields of its rest, and we write `...x`. It can also end a record type `T`. `ref e` is explained in §6. `val l = v` makes a polymorphic field, and `inst e` takes an instance of every polymorphic field of `e`. We leave both out in examples: a field with a value is polymorphic (rule F), and `inst` goes with every place that needs a small type.
An unannotated parameter has a small type:

```
τ ::= int | bool | a | c τ … | τ → τ | [= τ] | {ρ}        ρ ::= · | r | l : τ, ρ
```

`a`, `c` and `r` are constants for abstract types, abstract type constructors and abstract rests in scope. `[= τ]` is the type of a type field. Records are modules: `{type t = int; v = 3}` has the type `{t : [= int]; v : int}`, and can be an argument of
an unannotated function.

Abstract types come from two places. In `fun (X : S) => e`, the abstract types and the rest of `S` are new constants in the body. And `e :> S` *makes* new abstract types, and
hides what they are.

An expression that makes new types has to be bound to a name, unless it is the result of a functor, of a `let`, or of the program. So `{M = e; l = e′}` stands for `let m = e in {M = m; l = e′}` if `e` makes types, and in the same way for arguments and for `e.l`. We leave these names out in examples.

The formal language has no conditionals, no recursion but through references, no operations on numbers, and one number only. They would be constants with fixed types, or, for conditionals, an equation between two types; we have not added them.

### 4.2 Typing without schemes

A principal type is usually a scheme: a type with variables. Our rules have none. All types are ground; `fun x => x` has infinitely many types, `int → int` among them. A judgement

```
K; Γ ⊢ e : ns ▹ d
```

says that `e` makes the abstract types `ns` and has type `d`, with the constants `K` in scope. The usual rule for `let` binds a name to a scheme. Ours binds it to the expression, and says that a name for a value has every type of the value:

```
K; Γ ⊢ v : · ▹ d′      K; Γ, x = (v, Γ) ⊢ e : ns ▹ d            x = (v, Γ′) ∈ Γ      K; Γ′ ⊢ v : · ▹ d
─────────────────────────────────────────────                 ──────────────────────────────────────
         K; Γ ⊢ let x = v in e : ns ▹ d                                    K; Γ ⊢ x : · ▹ d
```

For ML this is the well-known reading of `let` as a copy. It makes the statement of our theorem strong: *what a name can be used for* is not limited by the choice of a scheme in the rules. If something else than
a value is bound, the name has one type. There is one exception, for types: a path `x.t` or a rest `...x` in a written type means the type `d′` that was chosen at the `let`. So the environment keeps `d′` as well, and all written types that mention `x` agree.

**Polymorphic fields** work in the same way. The field stands for the value, and each use finds a type of the value again. A module matches a signature with `l : 'a => T` if its field has the type `T` for a new constant `'a`. If the signature has an ordinary field `l : int → int`, an instance is taken. The same is done if the field falls into a rest that is not marked, since such a rest holds small types.

**Type constructors** are fields too. They can be defined, `type t a = {x : a}`, hidden by a signature, `type t a`, and applied. A constructor is known as soon as its module is, so it is never something to be guessed: no unknown stands for a constructor, and unification stays first-order. For the same reason, an unannotated function cannot take a module with a
constructor, as in 1ML. Together, the two give abstract types as ML programs use them: `{type t a b; mk : 'a 'b => a → b → t a b; fst : 'a 'b => t a b → a}`.

**Matching** `K; Γ ⊢ d ≤ S ⇝ θ` is where rules A, D and E are. It compares a module with a signature, and finds the types `θ` for the abstract ones:

* Each abstract type `t` of `S` is given by the field `t` of the module.
* Each field `l : T` of `S` is there, with a type that fits `T`. A record fits if it has the fields. `τ₁ → τ₂` fits `T₁ → T₂` if `τ₁` *is* `T₁` and `τ₂` fits `T₂`. Elsewhere "fits" means "is".
* If `S` has a rest, it stands for exactly the fields not named in `S`, and they must not include a label that it is declared to lack.
* If `S` or a record type in it ends in `...x`, the ordinary fields of the module are exactly those named and those of the rest of `x`. None is dropped, for the reason of rule D, and for another one. Let `X` be a parameter of the functor that we are in, and `f` a function that takes `{...X}`. If `f` also took modules with more ordinary fields, then `fun y => f y` would have a type for every row that contains the rest of `X`. A row has only one rest, so none of our types says this.
* Fields that are not ordinary, that is, polymorphic values, constructors and functors, are ignored if `S` does not name them and has no marked rest. So they may be dropped also before `...x`. This does no harm to `fun y => f y`, since the type of `y` has ordinary fields only, but it means that `{...X}` does not ask for the large fields of `X`.

### 4.3 Functors

A functor may be stored in a module, returned, and passed inside a module to another functor. What is its type? The types that it leaves open must not be chosen too early. In our rules a functor *stands for its
definition*, and a call finds a type of the body again:

```
F stands for fun (X : S) => e, in Γ₀       K; Γ ⊢ d ≤ S ⇝ θ       K, S; Γ₀, X : S ⊢ e : ns ▹ d′
───────────────────────────────────────────────────────────────────────────────────────
                         K; Γ ⊢ F d : ns ▹ d′[θ]
```

(`K, S` adds constants for the abstract types and the rest of `S`.) So program 5 is typable. The body of `G` has the type `{M : …; f : β → β}`, where `β` is the type that the body makes, and also
the type `{M : …; f : int → int}`; every call chooses.

**It is a type of System Fω.** The open type is a function of the hidden one:

```
G : ∀α : Ω → Ω. int → ∃β. {M : {t : [= β]; v : β}; f : α β → α β}
```

Dreyer and Blume considered this type, and turned to a type system outside System Fω instead: "This observation is not very encouraging, though, since it only seems to lead us back to the need for higher-order
unification" [2007, §1.2]. (Their own system does not need higher-order unification either.) If one `α` had to serve several calls, this would be right: they give the example `α(int) = int` and `α(bool) = bool`, where `α` must be the identity. But if every call chooses `α` again, which is their own first idea, then a call needs `α β` only for *its* `β`, a new constant. Such equations are harmless. Inference can use an ordinary unknown `u`
instead of `α β`, where `u` may mention `β`, and when `u` is known, `α` is `λβ. u`. That the two problems have the same solutions is known: going from `u` to `α` is *raising* [Miller 1992, Theorem 5.1]. What we add is that calls that choose again never need more than this, so that the type above, with ordinary quantifiers, is enough. Our prototype does this for functors with one parameter, and its checker for the System Fω output accepts the result. For a functor with several parameters, called with one at a time, the prototype still chooses too early; the algorithm of §5.5 does not. The same choice, `λβ. u`, will appear in the proof.

One of their examples is still rejected: an open type that arises *before* the abstract type that it should mention. Standard ML rejects it too; their system accepts it.

**A functor type** `(X : S) → S′` as a field of a signature stands for a functor whose body is some module of signature `S′`, about which nothing else is known. In the formal rules there is an extra expression for "some module of signature `S′`", which programs do not contain. All theorems cover it, so functor types need no further rules. A functor *matches*
`(X : S) → S′` if it can be called with a parameter of signature `S`, and the result matches `S′`.

Typing the body at every call is a way to say which programs are typable, not a way to check them. In §5.3 we show that a signature of the form `∀α. S → ∃β. T` can take the place of the definition.

## 5. Every typable program has a principal type

A *scheme* is a type with unknowns. Each unknown has a kind, type or rest; a scope, the abstract types that it may mention; and, for a rest, labels that it lacks. An instance fills in the unknowns accordingly.

> **Theorem 3** (`principalTypesF`). If a program has a type, then there is a scheme whose instances are exactly the types of the program.

*What this says about functors.* The "types" `d` of §4.2 are what an expression stands for. For a result made of ordinary fields and type constructors, `d` is a type, and Theorem 3 is what one expects. A functor, however, stands for its definition with its environment, and a polymorphic field for its value. For these, the scheme contains the definition, and what is general about it are the types in its environment.
So for `fun (X : S) => e` alone, Theorem 3 says little. What it says is about the program that calls it: the types that the functor leaves open are found at each call, and the result has a best type. When a functor also has a principal *signature*, without its definition, is the subject of §5.3.

The usual proof goes through an algorithm. One shows that unification finds a most general solution, and that inference by unification finds a most general type. For our language that is a long way: unification of rows under constraints,
scopes for unknowns, matching with several kinds of unknowns at once, open types of functors. Theorem 3 only says that a scheme *exists*, and there is a direct way to it.

### 5.1 The overlay

That a principal type can be seen as a generalisation of *all* types of a program is an observation of Cousot [1997]: his principal type is, by definition, the least general generalisation of the set of its monotypes, and what has to be shown is that nothing is lost.

So take all typings of the program at once. They form a family `(dᵢ)`, possibly infinite. Now *overlay* them: where all members agree, keep what they have in common, and where they differ, put an unknown. Unknowns are the same if the
members differ in the same way.

```
int → {a : int; b : bool} → int
int → {a : bool; b : bool; c : int} → bool        ⟹        int → {a : α; b : bool; ...ρ} → α
```

Here `α` stands for the family `(int, bool)`, and `ρ` for `(·, c : int)`. This is *anti-unification*, or least general generalisation [Plotkin 1970; Reynolds 1970b].

By construction, every member is an instance of the overlay: fill in each unknown with what the member has there. What remains is the other direction, that every instance is a typing of the program. We show it for all families at
once.

An *answer* `φ` maps families of types to types: it says what to put where the members differ. It is *valid* if it keeps what the members share. If all are types with constants from some scope, the answer is one too; and if all are rows that lack
a label *of the program*, so is the answer. Write `φ⟨dᵢ⟩` for the overlay with the answers filled in.

> **Lemma** (`typing_merges`). If `K; Γᵢ ⊢ e : nsᵢ ▹ dᵢ` for all `i`, then all `nsᵢ` are equal to some `ns`, and `K; φ⟨Γᵢ⟩ ⊢ e : ns ▹ φ⟨dᵢ⟩` for every valid `φ`.

Theorem 3 follows. An instance of the overlay of all typings of `e` is `φ⟨dᵢ⟩` for some valid `φ`, so it is a typing. The scheme is finite, since an overlay asks only finitely many questions.

### 5.2 The proof

The proof of the lemma is by induction over the typing rules, for whole families of typings. Most cases are immediate, because an overlay goes through type constructors. If `eᵢ : aᵢ → bᵢ` and `e′ᵢ : aᵢ`, then the overlays are `φ⟨aᵢ⟩ → φ⟨bᵢ⟩` and
`φ⟨aᵢ⟩`, and the application is typed. There is nothing to solve. The rules of §3 are used in these places:

* **Rows.** Overlays of rows are taken label by label, and only for labels of the program. `φ⟨l : aᵢ, ρᵢ⟩` is `l : φ⟨aᵢ⟩, φ⟨ρᵢ⟩` if no `ρᵢ` has an `l`. When a field is added, rule B says that this is so, and
  that the overlay lacks `l` as well.
* **Matching.** A type that must *be* a written type can be overlaid, a type that must be *below* one cannot; program 1 is the counterexample. This is rule A. The rest of a module is a function of the module by rule D, and the overlay of the rests is the rest of the overlay.
* **Scopes.** If a function body makes abstract types that its type does not mention, the overlay must not mention them either. A valid answer respects this.
* **Functors.** Let the members be calls of a functor, `dᵢ = d′ᵢ[θᵢ]`, where `d′ᵢ` are types of the body. We need one type `d′` of the body such that `φ⟨dᵢ⟩ = d′[φ⟨θᵢ⟩]`. By induction we may overlay the `d′ᵢ` with any answer, but that
  answer is about types that mention the parameters and the new types `β`, while `φ` is about types where they have been filled in. The answer for the body is: *whatever `φ` gives for the filled-in types*, `u = φ⟨tᵢ[θᵢ]⟩`, read as a type
  in the scope of the body. It is `λβ. u` again. That this answer is valid, and that filling in the parameters gives back `φ⟨dᵢ⟩`, is the main lemma (`merge_subst`).
* **Constructors.** For a constant `c`, `c a = c b` only if `a = b`, so applications of `c` are overlaid by overlaying the arguments, one by one. If a call replaces `c` by constructors that are known, all of them must have their parameters in the same places. This is so, since all members take the constructor from the same place in the program, and differ only in types that do not mention the parameters.
* **Polymorphic fields.** The field stands for the same value in all members, only the environments differ. So the induction hypothesis for the value is all that is needed.

The induction needs no case for unknowns, substitutions or their composition, since there are none in the rules. We think that this way of proving it may be of use elsewhere. It applies when types are first-order terms with a well-behaved theory of equality, and when the typing rules use *equality* between guessed types, not an
order. What it does not give is an algorithm; that is §5.5.

### 5.3 Principal signatures

Types of a body depend on what is in scope at the call. If `C = G 3` and `D = G 4`, the second call may use the abstract type made by the first. A signature is found once, where the functor is defined. Is it right for all later calls?

> **Theorem 4** (`principal_signature`, `call_signature`). A functor definition that has a type, and whose signature has no marked rest, has a signature `∀α. S → ∃β. T`, where `α` may depend on the parameters and on `β`, such that in every later scope, a call checked against the
> signature has exactly the results of a call that types the body again.

If the body returns functors or modules with polymorphic fields, then `T` contains *their* definitions, in the sense of §4.3. Signatures without any definition inside exist for a smaller language: Theorem A.2.

The signature is the overlay of all types of the body in the scope of the definition. One direction, that the signature gives only types of the body, is the lemma again, in the later scope. For the other, let `d` be a type of the body in a later scope, with
abstract types `γ` that are new since the definition. We have to show that `d` is an instance of the overlay, which was made without knowing `γ`. Consider *all* ways `t` to replace the `γ` by types of the old scope. Typing is stable under
such replacements, so every `d[t]` is a type of the body in the old scope, and an instance of the signature. The family `(d[t])` over all `t` has an overlay, and it is `d` itself, with the family `(t(γ))` answered by `γ`. An overlay of instances is an instance. So `d` is one. With a marked rest, such a signature exists for the body as it is checked at the definition; but a call types the body for the fields of its argument, and gives more.

**Once is enough.** Types that are hidden in the scope of a functor may become known later: if the functor is inside another one, a call of the outer one replaces its parameters. So a signature has to stay right not only when types are added to the scope, but also when types in scope are *replaced*. Appendix A shows that such signatures exist, also for functors that return functors.
An algorithm, though, finds a signature by typing the body in one scope, where the functor is defined, and knows only that it is right there. Must it be checked again?

> **Theorem 5** (`right_once`). If a signature is right for a functor in the scope of its definition, and no hidden type constructor is in this scope, then the signature is right in every later scope and under every replacement of the hidden types in scope.

Here a signature is *right* if it describes the body with its abstract parameter, as it is checked at the definition. If the rest is not marked, it then describes the calls (Theorem 4). With a marked rest it does not, as calls give more.

This is a fact about schemes, not about typing (`scheme_le`): *if every instance of a scheme `A` is an instance of a scheme `B` in one scope, then so in every scope and under every replacement.* Applied in both directions to the given signature and the one of Theorem A.1, it gives Theorem 5.
To prove it, look at an instance of `A` that has new constants for the open types. The overlay of its closed instances shows that it is an instance of `B`, for some choice of the open types of `B`, and this choice can be moved to other scopes. One thing has to be checked: an open type of `B` may mention only so many of the types that
a call makes, and in the choice it must not get an open type of `A` that may mention more. If it did, an instance of `A` where that open type does mention more would not be an instance of `B`.

The condition on constructors is needed. Suppose that the body is typable only if `t α = t int`. While `t` is hidden, `α` must be `int`. If `t` turns out to be the constructor `type t a = bool`, then `α` can be anything, and the functor has more types than its signature says. Best types are not affected, since a call types the body again; only the short cut is lost.

Where these conditions hold, the body of a functor need not be typed again at calls; §5.5 has an algorithm that makes use of this. What is missing is a type system whose rules use descriptions only. It would, we expect, accept slightly more programs than ours. A functor stands for its definition here, so we reject a module that contains a functor
whose *definition* uses a type that is no longer in scope, even if its signature does not mention that type.

### 5.4 Rests that hold everything

A rest `...` holds small types, like the rests that inference finds. A *marked* rest, `... large`, holds every field that is left over: also polymorphic values, type constructors and functors. With

```
withTotal = fun (X : {... large \ total}) => {include X; total = 1}
```

all of these can be used after the call `A = withTotal M`, as in `A.id 1`, `A.f A` and `A.t int`.

The body is checked for a parameter with large fields that are not known. They can be passed on, but not used, and the module does not count as small. In a call these fields *are* known, and the call finds a type of the body for them, just as it chooses the open types again (§4.3). So a call says exactly what comes out.
Does a mistake in such a functor then show only when somebody calls it? It does not.

> **Theorem 6** (`call_ok`, `call_ok_later`). If a functor definition has a type, then in every later scope, every call whose argument matches the signature has a type.

So a mistake in a body is found at the definition, and a caller has to look only at the signature. This is what one expects from a polymorphic function, and not from a macro. Here it needs a proof, since the rules do type the body again.

The proof is by induction over the typing of the body, for all ways to fill the unknown rests at once. A type `d` of the body becomes a type `d′` in which some unknown rests are fields, and `d′` is related to `d` in the same way as the argument is to the parameter. Two things have to be right. The unknown fields must really be unusable: selecting one, or taking an instance of the module, has no type
in the definition. And no new field may have a label that the body adds. That is what `\ total` is for: without it, the definition of `withTotal` has no type.

### 5.5 Computing it

> **Theorem 7** (`infer_stops`, `principal_some`, `principal_none`, `typable`). There is an algorithm that stops for every program. If the program has a type, the result is a scheme whose instances are exactly its types; if not, the algorithm says so. So it is decidable whether a program has a type.

The condition is that a signature mentions only abstract types that it declares, which holds for every program written with names.

The algorithm is the usual kind: it walks through the program, makes unknowns, and solves equations between them. The equations are first-order, between types with rests, where an unknown has a scope and a rest has labels that it lacks. Four points are specific.

* **Names bound to values** are not generalized. As in the rules, the value is inferred again at every use, with new unknowns.
* **Calls.** For a call of a functor with a parameter `X : S`, infer the type of the body with the abstract parameter, whose abstract types are constants. An unknown `u` in the result may mention these constants and the new types `β`. Then the constants are replaced by what the
  argument gives, and `u` becomes an unknown `u′` that may mention `β` and what the caller may mention. Nothing is lost: every type `t′` for `u′` comes from a type for `u`, namely `t′` itself. This is `α = λβ. u` once more, and it is why first-order unification is enough.
* **Stopping.** Inferring the body again at every call could go on forever, and in a language where functors are functions one expects to need a normalization argument. Here, a small one is enough. Without marked rests, the body is always inferred with its *abstract* parameter, never with the argument, so which steps
  are taken does not depend on types, nor on arguments. It depends on the *skeleton* of what the names stand for: which are functors, and with which definitions. Call a functor *good* if inferring its body stops, with a good result. Then, by induction, every expression stops in a good environment, with a good result.
  For matching a functor against a functor type, both signatures get smaller.
* **Stopping, with marked rests.** Here a call infers the body with the large fields of its argument, so for a new skeleton each time, and "good" cannot be defined by looking at one of them. What helps is the idea of Theorem 6: the definition was checked without knowing the fields, so what the body does cannot depend on them. By induction over the typing, *if `e` has a type where rests are unknown, then inference stops for `e`
  whatever the rests are* (`stop_typing`).

In the formalization, every step of the algorithm returns its result together with a proof that it describes *all* solutions. The steps are composed by one lemma, so that correctness is not a separate proof about a finished program. The first version gives up after a number of rounds, and is right whenever it answers; that it answers after
some number of rounds is proved afterwards.

**Typing a body once.** Bodies are inferred again at every use and every call, so the cost is exponential in the depth of functors that call functors. Theorem 5 says that this is often not needed. A second algorithm makes signatures at `let x = e in e'`, and copies their unknowns at a use or a call, if it has one that fits. A signature comes with a proof that it is right, and whether it fits is checked,
so the answers are right and complete again (`fast_some`, `fast_none`). Two things are not proved: that a signature is always found (if not, the body is inferred as before, for instance where a hidden constructor is in scope), and that this algorithm always answers. If it gives up, which we have not seen, the first one can be used (`principalFast`).

The table shows the number of unknowns made for a chain of functors, where each calls the one before twice.

| depth | 1 | 2 | 3 | 4 | 6 |
|---|---|---|---|---|---|
| bodies inferred at every call | 14 | 66 | 278 | 1130 | not run |
| with signatures | 6 | 10 | 14 | 18 | 26 |

The same happens for functors that make types, functors in modules, and functors that use a variable whose type is not known yet. We have no bound on the running time; typability is complete for exponential time already for ML's `let` [Mairson 1990]. The table counts unknowns, not time, and neither algorithm is meant for a compiler: environments are copied, and in `let x = e in e'`, `e` is inferred about twice.

## 6. Typable programs do not go wrong

Programs run without types. Sealing does nothing at run time, and a dropped field is still there. A run goes wrong if it calls something that is not a function, or takes a field that is not there.

> **Theorem 8** (`safe`, `safe_int`). A typable program without references and marked rests does not go wrong. If it has type `int` and ends, the result is an integer.

The proof gives every type a set of values. A record type is the set of records that have at least its fields, so that dropping a field needs no work. An *abstract type may be any set*, and a *rest any condition* on the fields that it
does not lack. For a functor type `(X : S) → S′`: for every choice for the abstract types of `S`, and every module of that kind, a call gives a module of signature `S′` for some choice for its abstract types. This justifies the reading of
functor types in §4.3.

Since the sets for abstract types are arbitrary, this shows more than safety: nothing that a client can type depends on what a hidden type is. We have not worked out a full abstraction theorem.

**References.** The expression `ref e` makes a cell, and its value is the record of the two functions that use it (Reynolds' GEDANKEN [1970a] makes references from two such functions), of type `{get : {} → a; set : a → {}}`. This is an ordinary record type, so inference has no new types and no new equations, and Theorems 3 to 7 hold for the language with `ref`. `let` gives
several types only to values, and `ref e` is not one. The restriction is needed. In

```
r = ref (fun x => x)
r.set (fun x => (x.a; x))
y = r.get {} 1
```

each use of `r` has a type if `r` is replaced by its definition, but the program goes wrong. By our rules it has no type.

> **Theorem 9** (`run_safe`, `run_int`). A typable program, run with a store, does not go wrong. If it has type `int` and ends, the result is an integer.

This theorem has no conditions; it is the one that covers the whole formal language. Sets of values are not enough for this theorem: they would have to depend on the types of the cells, which are sets of values again. The usual way out is to index them by steps [Ahmed et al. 2009]. There is a simpler one here, since sealing does nothing at run time. During a run, each abstract type
can be replaced by the type behind it. Then values are typed by ordinary rules without abstract types, in the style of Wright and Felleisen [1994], a cell has a closed type, and the proof is an induction on the number of steps. It rests on a lemma that is of use elsewhere too (Appendix A): a typing stays one if abstract types are replaced by others.
The price is that this proof says nothing about what clients can find out about hidden types; the proof of Theorem 8 does.

Program 5 stays safe if `f` is a reference. Each call may choose the open types again, because it runs the body again and makes a new cell.

## 7. Prototype

We modified Rossberg's prototype of 1ML [2015], which translates to System Fω and can check the result. We added rows to its inference, rests to its signatures, and the rules of §3 behind a flag.

**Cost.** Rossberg's prelude, the examples from his paper, his tests, and two further files run *unchanged* under the rules. Two of these files contain a line that is commented out, one of them marked as an error, in the section on incompleteness; both are of the kind of program 5,
and both are accepted by our version. We also have 46 small programs with rows that should be accepted.

| | before the rules | with the rules |
|---|---|---|
| accepted as they stand | 41 | 33 |
| accepted after a change | | 11 |
| not accepted | 5 | 2 |

Of the 11 changes, ten add the word `without`, and one an annotation. Two of the 11 programs had failed before the rules.

This is the cost for programs by the author of 1ML and by us. For programs by others we do not know it. The real loss we have seen is that an unannotated `fun x => x.v` is no longer applicable to a module that also contains a functor, since a rest found by inference
is small.

**Testing.** Before proving Theorem 3, we looked for counterexamples. One program finds the types of small random programs by brute force, following the formal rules. Another infers a scheme. In about 104,000 typable programs, none had a type that was not an
instance of its scheme. Only about 5,800 of these programs call a functor, and functors were not yet values in these rules. For rule F there is a second search, in a small model with polymorphic fields, constructors and rests that hold every field: with the rule, none of about 40,000 typable programs was without a best type; without it, 219 of about 2,000 were, program 6 among them. (About 1 % of the programs with the rule, and 12 % without it, had too many types and were skipped. There was one alarm with the rule. It was false: it needed a type that was missing in the finite set of types that the search tries.) To see what such a test is worth, we put in five mistakes, one at a time. Four were noticed at once by random programs or after a small change to how programs are generated, and one, the early choice
of open types in program 5, only by programs generated for that purpose. Two real mistakes in our inference were found in this way, and one in the formal rules by typing an example in Lean.

**Mechanization.** The Lean 4 development is about 21,000 lines, of which 7,500 are for the algorithms, without a library of mathematics. This includes examples and a first version of the language, with named functors only, that the final one builds on. It uses Lean's standard axioms.

## 8. Limits

* **The prototype is not the algorithm of §5.5.** Its inference has been tested, not verified, and its language is larger than the formal one. The verified algorithms are slow (§5.5).
* **Signatures instead of definitions** are proved for calls and used by the second algorithm, but not made into a type system for whole programs. They need the conditions of Theorems 4 and 5: no marked rests, and no hidden constructors in scope.
* **A smaller language than 1ML.** There are no recursive types and no sums, no conditionals, no recursion but through references, and no operations on numbers. The parameters of type constructors are small types, not constructors, and a signature can hide a constructor but not say what it is. The hidden types of a pure functor are written by the programmer, and depend on small types of the argument. `...X` stands for the ordinary fields only (§4.2).
  A cell cannot hold a functor. A functor's parameter is a module. Abstract types are declared at the top of a signature, not in its submodules.
* **Large fields need an annotation.** An unannotated function does not take a module with a functor or a type constructor, and gets one instance of each polymorphic field. For constructors this may be avoidable, since a constructor has just one type and leaves nothing to choose; we have tested this, but not proved it.
* **The best type of a functor** contains its definition (§5). §5.3 gives signatures instead, under conditions; signatures without any definition inside are proved for a smaller language only (Theorem A.2).
* **Program 5 with several parameters** is accepted by the formal rules, but not yet by the prototype (§4.3).
* **Rule C** is assumed, since names in the formal language are resolved.

## 9. Related work

**Inference with modules.** Russo's thesis [1998, ch. 8] has an algorithm for ML with higher-order and first-class modules, which keeps track of scopes by quantifier prefixes, in "a first-order variant of Miller's more general algorithm" [1992]. Unknowns with scopes are used in the same way here (§5.5). Every binding is generalised there, also if it is not a value, so a functor never leaves a type open and program 5 does not arise. Soundness and completeness are stated, and their
"verification is left to future work"; for first-class modules he conjectures "that every typable expression has a principal type". Modules are packed and unpacked with a signature, so that a function on modules always names one. Dreyer and Blume
[2007] have a sound and complete algorithm for functors, sealing and the value restriction, checked by hand; modules are second-class, and there are no rows. Vivien et al. [2024] add functions on first-class modules to OCaml. The signature is written, and principality is
"just a conjecture for the moment". Makholm and Wells [2005] infer principal typings for first-class mixin modules with row variables. They have no type components, and say that more work is needed to add them.

The first to type modules with rows was Aponte [1993]. She represents the structures of Standard ML by Rémy's extensible record types, turns signature matching and sharing into unification, and obtains principal signatures. Parameters of functors have written signatures, and what a signature does not name is lost at a call; types and values inside structures are left out. The rows
are a means for checking there. Here they are in the language, and stand for the rest of a module.

**Applicative functors.** Leroy [1995] lets a functor give equal types for equal arguments. Biswas [1995] expresses the dependency by type variables of higher kind, and Russo [1998] uses them for hidden types as well. Shao [1999] obtains such functors by sealing with a transparent signature, as we do (Appendix B). Rossberg et al. [2014] take "applicative" to mean "pure", and show what the sharing of types can break;
1ML follows them. Matching has to find such type functions, but only from equations of a simple form, which Russo shows to be Miller's patterns, with at most one solution. In our version there is nothing to find, since the programmer writes the function. What we add is only that such functors do not disturb inference.

**Inference with rows and subtyping.** Principal types for a language with `let` are due to Damas and Milner [1982]. Rows are due to Wand [1987]. In his system adding a field may also replace one, and principal types fail (program 2). Rémy [1989] regains them by saying of every label whether it is present. Harper and Pierce [1991] have predicates on rows, without inference; from these Gaster and Jones [1996] make
"lacks" constraints, with inference that is sound and complete and finds principal types. Our kinds of rests, and rule B, are theirs in substance. Ohori [1995] does without rows: a type variable has a kind that says which fields its record must have. His inference finds principal typings, and is proved sound and complete. Records cannot be extended there, so program 2 does not arise. Morris and McKinna [2019] give a general theory of rows, where concatenation and containment are predicates on rows, and claim principal types; Hubers and Morris [2023] extend it to generic programming, with explicit types. Neither has modules with abstract types.
Garrigue [2010, 2015] proves principality for ML with structural polymorphism in Coq; there are no
modules. Rémy's presence variables can say "`b`, or nothing", and might do without a part of rule A, though not all of it: with rows, they do not replace full record subtyping either [Tang et al. 2023]. Types also become larger. MLsub [Dolan and Mycroft 2017] and MLstruct [Parreaux and Chau 2022] keep subtyping and have principal types, by adding unions and intersections (and, in MLstruct, negations). They have no abstract
types or functors. Tang et al. [2023] show how far rows and presence can replace subtyping (§2).

Ur [Chlipala 2010] has rows and an ML-style module system in one language, with functors over modules that contain rows. Rows are type-level data there, and programs compute with them. Type inference is undecidable and heuristic, and the paper names a small program that its implementation cannot type; the case for it is empirical.

**Keeping principality.** FreezeML [Emrich et al. 2020] and the omnidirectional inference of O'Brien, Rémy and Scherer [2025] recover principal types for first-class polymorphism and overloading. The latter delays decisions until enough is known. Its records are nominal; of row polymorphism it says that it "does not threaten principality". Waiting in this way might replace our rule C (§3).

**Principal types as generalisations.** Cousot [1997] derives type systems as abstractions of a semantics. In his account, Hindley's principal type of a program is by definition the least general generalisation of the set of its monotypes, and it is principal because the abstraction is exact: the set of its instances is the set we started from. This is the view that §5 starts from.
His proof of exactness, for a language of functions, integers and recursion, goes by rewriting to a formula with most general unifiers, which is then the algorithm. Simon [2014] uses the same view for records with rows, where it gives an inference that is optimal in a precise sense, again with unifiers. Neither has modules or abstract types. Ours proves exactness without unifiers, as a closure property of the typing rules, for a language where the generalisation also has to
respect kinds of rows and scopes of abstract types; and the algorithm is a separate matter (§5.5).

Hindley's own proof [1969] rests on Robinson's unification: the principal type of an application is found from the most general common *instance* of two types, the dual notion. Generalisation is also used to *compute* types. In System CT [Camarão and Figueiredo 1999], as described by Gelain et al. [2015], the principal type of an overloaded symbol
is defined as the least general generalisation of the types of its definitions. Gelain et al. treat the branches of a function on GADTs in this way, and say that the result need not be principal. There, the family is a finite set of types that are already inferred.

**Principal signatures.** Tofte [1994] proves that signature expressions have principal signatures, in a language with higher-order functors that follows Standard ML. The signatures are written, not found; there are no types and no functor calls, and the question is which structures a signature forces to be shared. But one difficulty is the same as in Appendix A. Functor
signatures occur inside signatures, where the context is not fully known yet. So he asks of a principal signature that it covers all elaborations *also when names of the context have been replaced* (his Definition 8), and proves that elaboration is stable under such replacements (his Theorem 5.1), as we do for typing. He remarks that principality is not preserved in this way in
Standard ML, and designs his rules so that it is. Our Theorem A.1 is the counterpart for signatures of functor *bodies*, with open types that may depend on hidden ones. Theorem 5 has no counterpart there, as far as we see: it says that for our schemes the stronger demand follows from the weaker one.

*Three of our claims rest on not having found earlier work*: that the simpler type for the problem of Dreyer and Blume is enough (§4.3), Theorem 5, and the combination of rows, abstract types and functors as values in Theorem 3. How we searched is written down with the artifact.

## 10. Conclusion

Rows are the right remedy for 1ML's inference, but they need help: a language that has them must say when a field is dropped, whether a field is added or replaced, where names come from, what a rest holds and what it may not, and how general a field is. With that, modules can be records, functions on them need
no signatures, abstract types pass through, and every typable program has a best type.

## Appendix A. Signatures when hidden types become known

A functor inside another one is defined in an environment that changes with every call of the outer one, since types that were hidden or open become known. So its signature has to stay right when types in scope are replaced. In what follows, "right" is meant in the sense of Theorem 4, for the body as it is checked at the definition.

> **Theorem A.1** (`stable_signature`). If no hidden type constructor is in scope, a functor definition that has a type has a signature `σ` such that for every replacement `r` of the hidden types in scope by other types, `r(σ)` is right for the definition in the environment `r(Γ)`, in the sense of Theorem 4.

The need for this is known from higher-order functors in Standard ML: Tofte [1994] builds it into his definition of a principal signature (§9).

The proof overlays more. Its family consists of all pairs `(r, d)`, where `r` replaces the hidden types in scope by closed types, and `d` is a type of the body in `r(Γ)`. Where the members of the family have `r(γ)`, for a hidden type `γ`, the overlay has `γ`. All other differences are open types, and since the family has all replacements in it,
what they may mention is computed for all of them at once. A later scope is the special case where nothing is replaced.

With this, a signature can describe the inner functors by signatures too. Let a *description* be what an expression stands for, where every functor is given by a signature `∀α. S → ∃β. T` with a description `T`: there is no program in it.

> **Theorem A.2** (`program_signature`, `Rep.call`, `Rep.subst`). Everything that a program stands for has a description, if the program has no constructors and no polymorphic fields, and its signatures have none of these, no functor fields and no marked rests. The types of the body of a functor, for a call in any later scope, are described by the instances of `T`, and every instance describes one. Descriptions stay right under replacements.

So functors may return functors, and be fields of modules, and calls of all of them need signatures only. Functor fields in signatures are not the real obstacle (`free_signature`). What the proof needs is that every functor inside can be called at all, also after replacements, and that no constructors and no marked rests are involved. A functor type `(X : S) → S′` cannot be called if a type that `S′` mentions does not exist.

## Appendix B. Pure functors

A pure functor `F : (X : S) ⇒ S′` gives the same abstract types when it is called twice with the same types. Pure functors are part of 1ML, so the question is whether they disturb inference. They do not: since signatures can hide type constructors, we can write the type of such a functor without anything new. For `Map : (X : {type key; type value; …}) ⇒ {type map; …}` we write

```
type Map.map a b;    Map : (X : {type key; type value; …}) → {map : type (Map.map X.key X.value); …}
```

A call makes no new types, and the `map` of its result is `Map.map τ τ′`, where `τ` and `τ′` are the `key` and the `value` of its argument (`pure_call`, `pure_same`). This is a known design: Shao [1999, §2.4] obtains such functors by sealing with a transparent signature. With him matching finds what `F.u` is, as in 1ML; here the programmer writes it.

The types that are shared may be too many. Sets ordered by `<` and by `>` get the same type, and so do the fresh names of two different counters. Programs do not go wrong, but a client can break what the functor relies on. Rossberg et al. [2014, §8] avoid this by tracking effects and the identity of values, which we do not. Whoever wants different types seals inside the
body, and gets new types at every call.

## References

* A. Ahmed, D. Dreyer, A. Rossberg. *State-dependent representation independence.* POPL 2009, 340–353.
* M. V. Aponte. *Extending record typing to type parametric modules with sharing.* POPL 1993, 465–478.
* S. K. Biswas. *Higher-order functors with transparent signatures.* POPL 1995, 154–163.
* C. Camarão, L. Figueiredo. *Type inference for overloading without restrictions, declarations or annotations.* FLOPS 1999, LNCS 1722, 37–52.
* A. Chlipala. *Ur: statically-typed metaprogramming with type-level record computation.* PLDI 2010, 122–133.
* P. Cousot. *Types as abstract interpretations.* POPL 1997, 316–331.
* S. Dolan, A. Mycroft. *Polymorphism, subtyping, and type inference in MLsub.* POPL 2017, 60–72.
* L. Damas, R. Milner. *Principal type-schemes for functional programs.* POPL 1982, 207–212.
* D. Dreyer, M. Blume. *Principal type schemes for modular programs.* ESOP 2007, LNCS 4421, 441–457.
* F. Emrich, S. Lindley, J. Stolarek, J. Cheney, J. Coates. *FreezeML: complete and easy type inference for first-class polymorphism.* PLDI 2020, 423–437.
* J. Garrigue. *A certified implementation of ML with structural polymorphism.* APLAS 2010, LNCS 6461, 360–375.
* J. Garrigue. *A certified implementation of ML with structural polymorphism and recursive types.* Mathematical Structures in Computer Science 25(4), 2015, 867–891.
* B. Gaster, M. Jones. *A polymorphic type system for extensible records and variants.* Technical report NOTTCS-TR-96-3, University of Nottingham, 1996.
* A. Gelain, C. Vasconcellos, C. Camarão, R. Ribeiro. *Type inference for GADTs and anti-unification.* SBLP 2015, LNCS 9325, 16–30.
* R. Harper, B. Pierce. *A record calculus based on symmetric concatenation.* POPL 1991, 131–142.
* R. Hindley. *The principal type-scheme of an object in combinatory logic.* Transactions of the AMS 146, 1969, 29–60.
* A. Hubers, J. G. Morris. *Generic programming with extensible data types; or, making ad hoc extensible data types less ad hoc.* Proc. ACM Program. Lang. 7 (ICFP), 2023.
* D. Leijen. *Extensible records with scoped labels.* Trends in Functional Programming, 2005.
* X. Leroy. *Applicative functors and fully transparent higher-order modules.* POPL 1995, 142–153.
* H. Mairson. *Deciding ML typability is complete for deterministic exponential time.* POPL 1990, 382–401.
* H. Makholm, J. Wells. *Type inference, principal typings, and let-polymorphism for first-class mixin modules.* ICFP 2005, 156–167.
* D. Miller. *Unification under a mixed prefix.* Journal of Symbolic Computation 14, 1992, 321–358.
* J. G. Morris, J. McKinna. *Abstracting extensible data types: or, rows by any other name.* Proc. ACM Program. Lang. 3 (POPL), 2019, article 12.
* A. O'Brien, D. Rémy, G. Scherer. *Omnidirectional type inference for ML: principality any way.* arXiv 2511.10343, 2025 (version 3, 2026).
* A. Ohori. *A polymorphic record calculus and its compilation.* ACM Transactions on Programming Languages and Systems 17(6), 1995, 844–895.
* L. Parreaux, C. Y. Chau. *MLstruct: principal type inference in a Boolean algebra of structural types.* Proc. ACM Program. Lang. 6 (OOPSLA2), 2022, article 141.
* G. Plotkin. *A note on inductive generalization.* Machine Intelligence 5, 1970, 153–163.
* D. Rémy. *Type checking records and variants in a natural extension of ML.* POPL 1989, 77–88.
* J. Reynolds. *GEDANKEN – a simple typeless language based on the principle of completeness and the reference concept.* Communications of the ACM 13(5), 1970, 308–319. [1970a]
* J. Reynolds. *Transformational systems and the algebraic structure of atomic formulas.* Machine Intelligence 5, 1970, 135 ff. [1970b]
* A. Rossberg. *1ML – core and modules united (F-ing first-class modules).* ICFP 2015, 35–47.
* A. Rossberg. *1ML – core and modules united.* Journal of Functional Programming 28, e22, 2018.
* A. Rossberg, C. Russo, D. Dreyer. *F-ing modules.* Journal of Functional Programming 24(5), 2014, 529–607.
* C. Russo. *Types for modules.* PhD thesis, University of Edinburgh, 1998 (ECS-LFCS-98-389). Also: Electronic Notes in Theoretical Computer Science 60, 2003.
* Z. Shao. *Transparent modules with fully syntactic signatures.* ICFP 1999, 220–232.
* A. Simon. *Optimal inference of fields in row-polymorphic records.* PLDI 2014, 100–111.
* W. Tang, D. Hillerström, J. McKinna, M. Steuwer, O. Dardha, R. Fu, S. Lindley. *Structural subtyping as parametric polymorphism.* Proc. ACM Program. Lang. 7 (OOPSLA2), 2023, article 260.
* M. Tofte. *Principal signatures for higher-order program modules.* Journal of Functional Programming 4(3), 1994, 285–335.
* S. Vivien, D. Rémy, T. Refis, G. Scherer. *On the design and implementation of modular explicits.* OCaml workshop, 2024.
* M. Wand. *Complete type inference for simple objects.* LICS 1987, 37–44.
* M. Wand. *Corrigendum: complete type inference for simple objects.* LICS 1988, 132.
* A. Wright. *Simple imperative polymorphism.* LISP and Symbolic Computation 8(4), 1995, 343–355.
* A. Wright, M. Felleisen. *A syntactic approach to type soundness.* Information and Computation 115(1), 1994, 38–94.
