# 1ML with rows: design note

Status: proposal, 2026-12-25. An experiment in the 1ML prototype supports it (`1ml/rows/NOTES.md`).
**Nothing in this note is proved** except where the last section names a Lean theorem.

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
    Σ ::= α | bool | [= Ξ] | {l : Σ, …, r} | ∀ᾱ ρ̄. Σ → Ξ
    r ::= · | ρ
    σ ::= α | bool | [= σ] | {l : σ, …} | σ → σ          (small)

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

## Decidability: the expected argument
1ML orders types by a pair: the number of quantifiers, then the size. Replacing a type variable by a small type adds no quantifiers.
With rests, use a triple ordered lexicographically:

    ⟨row quantifiers, type quantifiers, size⟩

* Choosing a row removes a row quantifier. The chosen fields may add type quantifiers and size, but no row quantifiers (rule 2).
* Choosing a type removes a type quantifier. The chosen type is small, so it adds only size.

As in 1ML, components `[= Ξ]` count double, because they are compared in both directions. This is a sketch to be proved.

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

    T ::= E | bool | type | {D} | {D; ... \ L} | {D; ...X \ L} | (X : T) -> T | (= E)
    D ::= l : T | include T | D; D | ε
    E ::= x | true | false | if x then E else E : T | type T | {B} | E.l | fun (x : T) => E | x x | x :> T
    B ::= l = E | include E | B; B | ε

Without type constructors in the kernel the target stays System F, and paths are plain variables.

Theorems wanted, in order:

1. Elaborated programs are well-typed in System F.
2. Subtyping terminates.
3. The checker is sound for the declarative rules, and complete when each rest is exactly what is left over.
4. Checks survive filling in types and rows. Rule 3 exists for this.
5. On programs without rests, the system agrees with 1ML without its pure functions.

## What we already have
The theorems hold for our module calculus, not for this kernel. Its values have core types `τ`, separate from signatures; here the two are one syntax.

| Need | In Lean today | What changes |
|---|---|---|
| Records with rests, lacks, normal forms | `Row2`, `Sig2.nf_canonical` | fields may be plain values, functions included |
| Soundness of elaboration | `elabModule_decl` | functions and conditionals are ordinary expressions |
| Checker total, sound, accepts every exact derivation | `subtypeB_sound`, `subtypeB_complete` | small records can be chosen for a type variable |
| Undecidable without a restriction | `UndecidableSpec.lean` | carries over as the reason for rule 2; not restated |
| Agreement without rows | `elabModule_iff_fing` | compare with 1ML instead of F-ing |
| Coherence on a fragment | `coeT_coherent`, `coeAT_coherent_exact` | later |

The largest change is that type variables now stand for small *records and functions* with subtyping inside, where today they stand
for core types compared by equality.

## Decisions needed

1. **Rows found by checking.** Recommended: exact remainder only. It covers every accepted program in the experiment and is simple to prove. The
   cost is that subtyping is not transitive in some cases, which our calculus fixes with larger and interpolated rows.
2. **A caller's field that the rest must not contain.** Recommended: drop it, as width subtyping does. The alternative is an
   error, which is less surprising but rejects re-applying a functor that adds a field.
3. **New Lean development or a change to `RowModules`.** Recommended: new, in its own library, borrowing definitions and proof structure. The
   existing theorems then stay as they are.
