# 1ML with rows: design note

Status: design settled 2026-12-25; the kernel is written in Lean (`OneML/`, build with `lake build OneML`) and accepts or rejects the
examples of this note as intended. **All five theorems below are proved.** An experiment in the 1ML prototype came first
(`1ml/rows/NOTES.md`).

## Why 1ML
In 1ML, modules are ordinary values and signatures are ordinary types. A handle is then just a record, and one row
mechanism serves records and modules. The 1ML paper names row polymorphism as future work, to repair inference where
width subtyping breaks it, and warns about two things: `include` of an unknown structure, and rows making types large.

We keep 1ML's design and its split between small and large types, and add *rests*.

## Rests

| Written | Meaning |
|---|---|
| `{type t; v : t; ...}` | these fields and an unknown rest; the signature introduces it, as `type t` introduces a type |
| `{serve : int -> int; ...X}` | these fields and the other fields of `X` |
| `{v : int; ... \ w}` | the rest has no `w` |

```
type MW = (X : {serve : int -> int; ...}) => {serve : int -> int; ...X};
Compose : MW -> MW -> MW = fun (F : MW) (G : MW) => fun (X : {serve : int -> int; ...}) => F (G X);
Log : MW = fun X => {include X; serve = fun r => r + X.serve r};
```

The prototype checks all three. `Log`'s parameter needs no annotation: its type is inferred, then compared with `MW`.

## Semantic types
As in 1ML, with a rest `r` in records and row variables `ρ` next to type variables `α`:

    Ξ ::= ∃ᾱ ρ̄. Σ
    Σ ::= α | int | bool | [= Ξ] | {l : Σ, …, r} | ∀ᾱ ρ̄. Σ → Ξ
    r ::= · | ρ
    σ ::= α | int | bool | [= σ] | {l : σ, …} | σ → σ          (small)

* `ρ` has a kind `Row \ L`: it never contains the labels `L`. `{l : Σ, …, ρ}` needs every `l` in `L`.
* The signature `{D; ...}` elaborates to `∃ᾱ ρ. {…, ρ}`, so as a parameter it gives `∀ᾱ ρ`.

## Four rules

**1. Matching a rest.** Comparing `{l : Σ, …, r'}` with a signature ending in `ρ` picks for `ρ` exactly the fields that are
left over. Fields that `ρ` must not contain are dropped, as width subtyping does.

**2. Rests are plain.** No field left over may itself bind a row variable. Functors and polymorphic functions are allowed;
a functor whose own signature has a rest is not. This is the one rule for rows in our calculus, where subtyping without
a restriction is undecidable.

**3. A type that mentions a declared rest is large.** So `type u` cannot hide it. The reason is stability. Take

    F (X : {v : int; ...}) = {type u = {v : int; ...X}}

If that `u` counted as small, sealing with `{type u}` would succeed inside `F` and fail on `F M` once `M` has a
polymorphic component. Filling in a row must not break a check that already succeeded. This answers the paper's second warning: nothing
that was small becomes large, but types built from a rest are not small.

**4. `include` of something with a rest.** Its known fields come into scope and the rest is only carried along.

| Program | Result |
|---|---|
| `{include X; l = e}` | allowed if the rest has no `l` |
| `{l = e; include X}` | rejected if `X` has a rest: it might replace `l` |
| `{include X; include Y}` | rejected if both have a rest: a record has at most one |

This is the third option of `design.md` §9 (keep the named part in scope).

## Decidability
Checking always stops; the checker in Lean has no step limit (`OneML/Weight.lean`). 1ML orders types by a pair: the number of
quantifiers, then the size. Replacing a type variable by a small type adds no quantifiers. With rests, a triple is enough, ordered
lexicographically and summed over the two types compared:

    ⟨row quantifiers, all quantifiers, size⟩

* Choosing a row removes a row quantifier. The chosen fields may add other quantifiers and size, but no row quantifiers (rule 2).
* Choosing a type removes a quantifier. The chosen type is small, so it adds only size.
* Every other step looks inside a type.

Without rule 2 the first point fails, and so does checking: `OneML/Examples.lean` has a pair, after Lillibridge, whose check asks the
same question again.

## Inference
Not part of the first kernel. What the prototype shows:

* Selection and `include` on an unknown record introduce an unknown rest, which generalises at `let`.
* Inferred rests hold small types and declared ones may hold large types, as 1ML already does for types.
* Of 42 programs that should be accepted, 37 are; all 9 that should be rejected are. We chose the programs to exercise rows, so this
  measures coverage of the idea and not everyday code. The original accepts 1 of the first 29, or 9 with a one-word bug fixed.
* Dropping makes inference depend on order: `{include x; flush = 1}` settles that `x` has no `flush`, and a later `x.flush` fails.
  So rows do not make inference complete here. A constraint "`r` without `flush`" might; that is open.
* An inferred rest may be solved with a declared one. This is how `Log` is inferred, and it needs its own argument, because
  inferred rests are otherwise small.

## The kernel to formalise first

| In | Out, for later |
|---|---|
| modules as values, functors as functions | type inference and implicit functions |
| `type T`, `{…}`, `include`, sealing `:>` | pure functions `=>`, so applicative functors and type constructors |
| rests: `...`, `...X`, `... \ L` | `wrap` and recursion |
| generative functions, `∃` in results | rows with levels above 0, join, interpolated rows |

    T ::= E | int | bool | type | {D} | {D; ... \ L} | {D; ...X \ L} | (X : T) -> T | (= type T) | (= E : T)
    D ::= l : T | include T | D; D | ε
    E ::= x | k | true | false | if x then E else E : T | type T | {B} | E.l | fun (x : T) => E | x x | x :> T
    B ::= l = E | include E | B; B | ε

Without type constructors in the kernel the target stays System F, and paths are plain variables.

Theorems wanted, in order:

1. Elaborated programs are well-typed in System F. *Proved:* `elab_typed`, and with System F's safety `Exp.safe`: an accepted program
   never gets stuck.
2. Subtyping terminates. *Proved:* `sub` is defined by recursion on the triple above.
3. The checker is sound for the declarative rules, and complete when each rest is exactly what is left over. *Proved:* `sub_sound`, `elab_sound`,
   `sub_complete`. *Exact* is defined without mentioning the checker (`Exact`): wherever a variable occurs, its choice is what the other type has there.
   Without rests every choice is exact, so there the checker and the rules agree (`sub_complete_restFree`), if the type on the right is explicit: each
   abstract type it binds is one of its `type` components. Every type written in a program is, so without rests the elaborator accepts whatever the rules allow
   (`elabE_complete`).
4. Checks survive filling in types and rows. *Proved* for subtyping in the rules: `Sub.subst`. Rule 3 exists for this: the proof needs that a small type
   mentions no declared rest. It is not a statement about the checker, which always takes exactly the fields left over and may choose differently once
   more is known.
5. On programs without rests, the system agrees with 1ML without its pure functions. *Proved* against 1ML's rules, transcribed from the figures of the
   paper (`OneML/ML1.lean` lists what is left out). `ml_accepted`: whatever 1ML accepts, we accept, with the same type up to the order of fields.
   `agrees_ml`: on simple programs we accept exactly what 1ML does.

## What we already have
The theorems hold for our module calculus, not for this kernel. Its values have core types `τ`, separate from signatures; here the two are one syntax.

| Need | In Lean today | What changes |
|---|---|---|
| Records with rests, lacks, normal forms | `Row2`, `Sig2.nf_canonical` | fields may be plain values, functions included |
| Soundness of elaboration for the rules | `elabModule_decl` | functions and conditionals are ordinary expressions |
| Checker total, sound, accepts every exact derivation | `subtypeB_sound`, `subtypeB_complete` | small records can be chosen for a type variable |
| Undecidable without a restriction | `UndecidableSpec.lean` | carries over as the reason for rule 2; not restated |
| Agreement without rows | `elabModule_iff_fing` | compare with 1ML instead of F-ing |
| Coherence on a fragment | `coeT_coherent`, `coeAT_coherent_exact` | later |

The largest change is that type variables now stand for small *records and functions* with subtyping inside, where today they stand
for core types compared by equality.

## The Lean kernel today

| File | What |
|---|---|
| `OneML/Syntax.lean` | semantic types, substitution, small and plain types, translation to System F |
| `OneML/Weight.lean` | the three counters, and why each step of the checker lowers them (theorem 2) |
| `OneML/Checker.lean` | subtyping, returning the coercion |
| `OneML/Source.lean` | programs, and elaboration to types and System F terms |
| `OneML/Kinding.lean` | every variable is used at its kind; then filling in variables commutes with the translation (`STy.tr_subst`) |
| `OneML/CoerceTyped.lean` | the checker's coercions are well-typed (`sub_typed`) |
| `OneML/ElabTyped.lean` | theorem 1 |
| `OneML/Rules.lean` | the declarative rules; `misses_AC` |
| `OneML/WellFormed.lean`, `OneML/ElabWF.lean` | well-formed types and valid choices; elaboration produces only well-formed types |
| `OneML/CheckerSound.lean` | theorem 3 |
| `OneML/Look.lean`, `OneML/Exact.lean` | types equal up to field order; exact choices, and completeness for them |
| `OneML/RestFree.lean` | without rests, the checker misses nothing |
| `OneML/ElabComplete.lean` | without rests, the elaborator accepts whatever the rules allow |
| `OneML/ML1.lean`, `OneML/ML1Agree.lean` | 1ML's rules, and theorem 5 |
| `OneML/Stable.lean` | reflexivity (`Sub.refl`) and theorem 4 |
| `OneML/Notation.lean`, `OneML/Examples.lean` | concrete syntax, and the examples as build-time checks |

The examples also run System F's type checker on every generated term, which theorem 1 now makes redundant.

Two choices made while writing it:

* System F's terms, types and safety proof are imported from `RowModules`. The types of the source language are new, because values and modules share them.
* Booleans are Church-encoded, so choosing between modules needs nothing new in System F.

## Where we differ from 1ML
Besides rests, and leaving pure functions out: an expression used as a type must be pure in 1ML, with no call and no hidden type. Here it may be any
expression, if no hidden type escapes. So we accept more.

`(= E)` follows 1ML: `E` must state its type, as in `(= E : T)` or `(= type T)`. An earlier version allowed any `E`, and that let in the only
programs without rests on which the checker fell short of the rules. Now `elabE_complete` holds for every program without rests.

## Next: pure functions and type constructors (in progress)
Pure functions `=>` give type constructors, `type list a`, and applicative functors, where applying `Set` twice to the same types gives the same
`set`. In 1ML the hidden types of a pure function are chosen once, outside it, and depend on the argument's types:

    (X : {type t; v : t}) => {type u; w : u}    ⇝    ∃β. ∀α. {t : [= α], v : α} → {u : [= β α], w : β α}

**With a rest in the argument, `β` depends on `α` and not on the rest.** Types that mention a declared rest are large and cannot be hidden
(rule 3), so what `β` stands for never needs the rest. If `β` took the rest as an argument, large types could enter through it and the
argument for decidability would fail. For the same reason a pure function cannot *hide* a rest in its result, but it can name one, `...X`.

The prototype does this (`pure_*` in `1ml/rows/cases.txt`). `Set` applied to two modules that agree on `t` and differ in other components gives one
`set` type, and each result keeps its module's other components.

What changes in the kernel:

| | |
|---|---|
| Kinds | type variables get arities: `β` takes `n` types |
| Semantic types | `β σ₁ … σₙ` next to `α`; pure and impure arrows |
| Target | System F with first-order constructors, instead of System F |
| Purity | tracked for expressions, as in 1ML; types only from pure ones |
| Matching | a constructor is found as `λᾱ. σ`, under the pure functions around it |

**First-order constructors** *(decided 2026-12-25)*. A constructor takes types, not other constructors. `list a`, `map k v`, and functors over a parameter `m : type => type` are all
possible. Not possible: a *pure* functor that takes a constructor and hides a type, such as a monad transformer; it can still be written as an
impure functor. This keeps filling in a constructor a single step, where full higher kinds would need repeated normalisation in every proof.

### State
A new version of the kernel is being built in `OneML/C/`, next to the current one, and will replace it once the five theorems hold for it too.

| Step | State |
|---|---|
| Target: System F with first-order constructors, and its safety (`OneML/FwTypes.lean`, `OneML/FwTerms.lean`) | proved |
| Semantic types with constructors and pure functions; their substitution theory (`C/Syntax.lean`, `C/SubstLemmas.lean`) | proved |
| Checker and elaborator (`C/Checker.lean`, `C/Source.lean`) | written; terminate by construction; tested (`C/Examples.lean`, `C/ExamplesOld.lean`) |
| 1. Elaborated programs are well-typed and never get stuck (`C/Kinding.lean`, `C/CoerceTyped.lean`, `C/ElabTyped.lean`) | proved (`elab_typed`, `Exp.safe`) |
| 2. The checker always stops, and never cuts off a well-formed problem (`C/Budget.lean`) | proved |
| 3a. What the checker accepts, the rules allow (`C/Rules.lean`, `C/CheckerSound.lean`) | proved (`sub_sound`, `elab_sound`) |
| 3b. The checker accepts what the rules allow, for exact rests (`C/Exact.lean`), and signatures declare hidden types before use (`C/Declared.lean`) | proved (`sub_complete`, `elabT_sig`) |
| 4. Filling in keeps subtyping, and elaboration gives well-formed types (`C/WellFormed.lean`, `C/Stable.lean`, `C/ElabWF.lean`) | proved (`Sub.subst`, `elabE_fine`) |
| 3c. Without rests, the elaborator accepts exactly the programs the rules allow (`C/RestFree.lean`, `C/ElabComplete.lean`) | proved (`elabE_iff`) |
| 5. Without rests, it agrees with 1ML, pure functions included (`C/ML1.lean`, `C/ML1Agree.lean`) | proved (`ml_accepted`, `agrees_ml`) |

How it works:

* **A constructor is applied when it is filled in**, so types hold nothing left to compute and are compared by plain equality.
* **Finding a constructor.** To match `{list : ∀α. [= α] ⇒ [= σ]}` with `∃β. {list : ∀α. [= α] ⇒ [= β α]}`, the checker enters both functions and
  answers `β := λα. σ`. `σ` may mention the types those functions take, and nothing else they bind. That one test enforces both limits: no dependence on
  a rest, and none on a constructor parameter.
* **In order of declaration.** Hidden types are found one after the other, each with the earlier ones filled in.
* **Canonical form.** What is found is stored flat with its fields sorted, so `box {a, b}` and `box {b, a}` are one type.
* **Termination.** A step that fills in choices compares the weight of its new problem with the old one and goes on only if it is smaller. The weight
  is row binders, all binders, size, in this order, and the hidden types still to be found count as binders: filling one in may copy its arguments and
  make the signature much larger, but leaves one less to find. On well-kinded types every such comparison succeeds, so the checker satisfies its
  equations without them (`find_pfn`, `choices_ty`, `choices_row`, `sub_fn`, `sub_pfn`, `sub_pfn_fn`, `subA_ex`).
* **One context.** A signature is moved under the other side's binders before the two are matched. The proof found this missing, and the budget too
  small when a large hidden type was filled in; both made the checker reject valid programs (now in `C/Examples.lean`).
* **Safety does not depend on the search.** Every choice is verified before it is used (`Wits.ok`), and the proof of theorem 1 uses only that.
* **Repacking.** A package whose hidden constructor is `β` is repacked with `λᾱ. β ᾱ`. The two are different terms, so the translation is proved to
  respect filling in only up to applying a variable to its arguments (`Rel`).
* **Hidden types that nothing names.** With `P : {type t; w : t}` made inside, `fun (x : {}) => … P.w` has a result type `∃α. α`: no component says what
  `α` is, so it cannot be read off. Such a function can still be a field of a rest, and is then compared with itself. So when both sides are the same
  type up to the order of fields, each hidden type stands for itself. Without this, a module with such a field could not be passed to a functor with a
  rest. (The first kernel still has this gap.)
* **What completeness assumes** (`SubX`): each rest is exactly the fields left over; and a small type stands opposite a small type. `{l : int; ...}`
  and `{l : int}` are subtypes of each other when the rest is empty, but only the second can be hidden.
* **Agreement with 1ML.** `C/ML1.lean` transcribes the paper's figures, T-PFun, S-Fun, E-Fun and E-App with their effects included, and lists what is
  left out. For every program without rests we give the same types and the same purity. One difference is a parameter of the rules: in 1ML a type
  hidden by a pure functor may depend on constructors the functor takes, here only on its plain types. So `(M : {type m a}) => {type t}` gives the
  same `t` for all `M` with the same plain types. Where such functors take plain types only, or hide nothing, the rules are the paper's.
* **Purity** follows 1ML, and so does the rule that an expression used as a type must be pure.

## Decisions (2026-12-25)

1. **Rows found by checking: exact remainder only**, in this first checker. The rules allow any valid row, so better choices can be added later without
   changing them. The cost is pairs the checker misses:

       type A = (X : {...}) -> (Y : {...X}) -> int
       type B = (X : {a : int}) -> (Y : {a : int}) -> int
       type C = (X : {a : int; b : int}) -> (Y : {a : int}) -> int

   `A` can be used as `B` and `B` as `C`, but not `A` as `C`: the checker takes `{a, b}` for the rest, and `{a}` was needed.
   Going through `B` works. The checker of `RowModules` accepts all three. `sub_complete` says when nothing is missed: if taking everything left over
   works at every place where the rest occurs.
2. **A caller's field that the rest must not contain is dropped**, as width subtyping does.
3. **A separate library, `OneML`.** It may import `RowModules`, never the reverse, so the existing theorems do not depend on it.
4. **`(= E)` must state its type**, as in 1ML.
