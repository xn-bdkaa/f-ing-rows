# F-ing Rows: a draft

*Second draft, 2026-12-27. Work in progress. Where each claim is in the Lean development, and what is not checked: [`paper-notes.md`](paper-notes.md).*

## Abstract

A functor that extends its argument returns only what its signature names; what else the argument had is lost. Programmers repair this by
including the argument again. When functors are built on functors, every caller has to do it at every use, and it does not help when a signature should say that there is more without
saying what. Row variables solve such problems for records. We add them to ML signatures, next to abstract types: a functor can be polymorphic in the
components it does not name, and a signature can hide which components there are.

The language elaborates into System F. If rows may stand for anything, subtyping is undecidable. We therefore require that a row found by comparing signatures contains no
components that bind rows themselves, and give a checker and an elaborator that always terminate. They are sound, and on programs that use only the constructs of a fragment of F-ing modules, they accept what F-ing modules
accept. When functor signatures are compared, rows have to be found; we show that our search is complete for signatures that bind nothing inside, up to a
size limit in one case. Hidden components cannot be observed by clients, and neither can the checker's choice of rows, under similar conditions. All of this is mechanized in Lean 4, and the
checker that we verify is the one that runs our examples.

## 1. Introduction

A functor in ML says what it needs from its argument, and accepts any module that has it. What it says is also all it
remembers. Consider middleware for a web server. A handler answers requests, and a middleware wraps a handler:

```
module type HANDLER = sig val serve : req → resp end

module Timed (H : HANDLER) = struct
  include H
  let serve r = time (fun () → H.serve r)
end
```

Suppose that our handler `My` also has a component `metrics`. `Timed (My)` does not. Inside the functor, `H` has the
signature `HANDLER`, so `include H` includes `serve` and nothing else.

OCaml programmers know what to do: include the argument again where the functor is applied.

```
module A = struct include My  include Timed (My) end
```

`A` has the new `serve` and the old `metrics`. The idiom is common enough that Jane Street's compiler has a construct for
it, `include functor`, with more than 30,000 reported uses [RFC]. It is a good idiom, and for one functor applied to one
known module we have nothing to add. But it repairs the loss from outside the functor, and that has two limits.

**Functors that build on functors.** Here is the composition of two middlewares:

```
module Compose (F : MIDDLEWARE) (G : MIDDLEWARE) (H : HANDLER) = F (G (H))
```

`Compose (Timed) (Logged) (My)` has no `metrics`. `Compose` cannot put it back, since it does not know that there is
anything to put back. Every caller has to, at every use.

**Hidden components.** Suppose that the server gives out handlers which carry some state besides `serve`, and later takes
them back, wrapped or not. Clients should not see that state, or make it up. An ML signature can hide what a *type* is. But
to hide a *component* is to forget it, and then the server cannot get it back. OCaml's abstract module types can hide a whole
signature, but then clients cannot use `serve` either. What we would like to write, a signature with `serve` and an unknown
rest, is an error: an abstract module type cannot be included in a signature. The hidden part can be put into a substructure, but then every
wrapper has to pass it on by hand.

Both problems have the same cause. ML signatures have no way to talk about *the other components*.

**Rows.** For records there is a well-known answer, row polymorphism [Wand 1987; Rémy 1989]: a record type may end in a variable that
stands for the remaining fields. This paper brings it to ML signatures. With rows, middleware is

```
signature MIDDLEWARE =
  [ρ # {serve}] (H : sig val serve : req → resp; ..ρ end)
              → sig val serve : req → resp; ..ρ end
```

where `..ρ` stands for whatever else the handler has, and `ρ # {serve}` says that this does not include another `serve`.
`Compose` is written as before. When it is applied to `My`, `ρ` becomes `metrics : int`, and the result has it.

A functor is *universal* in the rest of its argument. An abstract signature can be *existential* in it:

```
signature SERVER = sig
  row internal # {serve}
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end
```

`row internal` is to components what `type t` is to types. A client of `S :> SERVER` can apply `Compose Timed Logged` to
`S.H` and register the result, because `internal` has passed through both layers. It can neither read the internals nor
register a handler that lacks them.

**Why this is not just records.** Signatures differ from record types in having abstract types, and their subtyping
*instantiates* them: a signature matches `sig type t … end` if some type can be found for `t`. We build on F-ing modules
[Rossberg et al. 2014], where a signature is a record type under quantifiers and fields do not depend on each other. That
makes it easy to say what a row of components is, and abstract types keep their identity when they pass through one. The
difficulty is elsewhere. In F-ing modules, matching never instantiates a variable with a signature, and decidability relies
on that. A row variable is instantiated with components, and components can be functors, with row variables of their own.

The consequence is not surprising after Harper and Lillibridge's work on translucent sums: subtyping becomes undecidable. We
prove it for rows. The remedy also has precedents, in a remark of Pierce's
on universes for System F<:, in 1ML's small types, in Blaudeau's simple abstract signatures, and in
restricted forms of System F<: [Mackay et al. 2020a]: say what a variable may stand for. When signatures are compared, our rows may
not contain components that bind rows themselves. When a functor is applied, its own rows are not restricted. We expect that programmers will not notice the rule (§5.4).

What does need work is finding the rows. Often a row is just what is left of the argument once the named components are
taken away. When two *functor signatures* are compared, or a result is sealed, there may be many candidates, and sometimes
neither the largest nor the smallest of them is allowed. Then a checker has to find one in between, and it should not matter which.

**Contributions.**

* A module language with rows of components, universal in functors and existential in signatures, together with abstract
  types. It elaborates into System F (§2, §3).
* A proof that subtyping is undecidable if rows may stand for anything (§4), and a simple restriction under which our
  checker and elaborator are total functions (§5). Appendix A generalizes it to a hierarchy of levels.
* The checker is sound. It is complete when every row is what is left of the argument. When rows have to be found, we prove
  completeness for signatures that bind nothing inside, up to a size limit in one case, and test it beyond (§6).
* Clients cannot tell two modules apart whose hidden types and rows are related, as in Reynolds' abstraction theorem. For signatures that bind nothing inside, they cannot observe the
  checker's choice of a row either (§7).
* On programs that use only the constructs of a fragment of F-ing modules, the system accepts exactly what F-ing modules accept, with the same signatures (§7).

All results are mechanized in Lean 4, except the undecidability of Pierce's rowing machines, which we cite. The checker and the
elaborator are the functions the theorems are about, and they run all examples of this paper (§8).

**What this is not.** The language is a calculus: functors are generative, and the core language has no polymorphism, so the
libraries that motivate us cannot be written in it as they are. Rows describe an unknown rest, not an unknown change: if a middleware adds a component, `Compose` forgets it (§2.2). One row also stands for one choice of types. Two modules with
different abstract types cannot share it, though OCaml's abstract module types allow that; we discuss an extension in §10.

## 2. Rows by example

This section introduces the language through small programs. Signatures are F-ing's, with two additions: a signature may end
in a row variable, `..ρ`, and a functor may bind row variables, in square brackets before its parameter.

### 2.1 Passing the rest through

`Timed` from the introduction, with a row:

```
functor Timed [ρ # {serve}] (H : sig val serve : req → resp; ..ρ end) =
  struct val serve = fun r ⇒ time (fun () ⇒ H.serve r) end // H
```

The operator `//` is override: the result has the components of both sides, and where both have one, the left side wins. So
the result has the new `serve` and the rest of `H`, and its signature is inferred: `sig val serve : req → resp; ..ρ end`.

Rows are not written at applications. For `Timed My`, the checker matches `My` against the parameter and takes for `ρ` what
the parameter does not name: the *exact remainder*, here `metrics : int`. There is nothing to guess.

**Types pass through too.** In the next functor the named part has an abstract type, and the rest may mention it:

```
functor Cached [ρ # {data, getWeatherData, flush}]
    (X : sig type data; val getWeatherData : loc → day → data; ..ρ end) =
  (X − getWeatherData) + struct
    val getWeatherData = memoise X.getWeatherData
    val flush = …
  end

structure W :> WEATHER = …          (* data, wind and temp, each with a query *)
structure C = Cached W
```

`C` has the types `wind` and `temp`, with their queries. `C.wind` *is* `W.wind`, so values can go from one module to the
other. Nothing has to be said for that, no `with type wind = W.wind`. It follows from the representation (§3): the
abstract types of `W` are variables in the context, and `ρ` stands for components that mention them.

### 2.2 What must not be there

`ρ # {serve}` is a *lacks constraint*. It says that the rest has no second `serve`. A functor that adds a component must
exclude it as well:

```
functor Counted [ρ # {serve, count}] (H : sig val serve : req → resp; ..ρ end) =
  H + struct val count = … end

structure A = Counted My
structure B = Counted A              (* rejected: A has a count *)
structure B = Counted (A − count)    (* accepted *)
```

The operator `+` joins modules with disjoint components. With `include` in OCaml, the second `count` would silently replace the
first. Here the programmer says which one should go. (Our calculus applies functors to named modules only, so the last line
stands for two.)

Constraints are part of signatures, and this has a price. Recall that a `MIDDLEWARE` takes *any* handler, `[ρ # {serve}]`. `Timed` has this signature. `Counted` does not, since it refuses handlers with a
`count`. That it returns more than it got is no obstacle: it can be used as

```
[ρ # {serve, count}] (H : sig val serve : req → resp; ..ρ end) → sig val serve : req → resp; ..ρ end
```

and a `Compose` for such middleware takes `Counted`. The result still has the `metrics` of its argument, but the new `count` is forgotten, since the signature does not mention it. Rows describe an unknown rest; they do not describe an unknown change.

### 2.3 Hiding the rest

In `SERVER`, the row is a component:

```
signature SERVER = sig
  row internal # {serve}
  structure H : sig val serve : req → resp; ..internal end
  functor Register (X : sig val serve : req → resp; ..internal end) : sig end
end

structure Impl = struct
  row internal = sig val metrics : int; val trace : int end
  structure H = struct val serve = …; val metrics = …; val trace = … end
  functor Register (X : sig val serve : req → resp; val metrics : int; val trace : int end) = …
end

structure S :> SERVER = Impl
```

`row internal` plays the role that `type t` has for abstract types. It gives the row a name, so that signatures can refer to it,
and it tells the checker what to hide: matching finds the row there, as F-ing finds a type at `type t`. For a client of `S`:

```
structure T = Compose Timed Logged S.H
S.Register T                                        (* accepted *)
T.metrics                                           (* rejected: internal is abstract *)
S.Register (struct val serve = … end)               (* rejected: it lacks internal *)
T + struct val metrics = 0 end                      (* rejected: internal may have a metrics *)
```

The last line shows a lacks constraint protecting an abstraction. The rejection does not reveal that there *is* a
`metrics`: it would be the same if there were none.

As with types, a signature can be made transparent afterwards: `SERVER where row internal = sig val metrics : int; val trace : int
end` lets clients read both. And as with types, sealing is generative. If a functor returns a sealed server, each application
gives a new `internal`, and the handlers of one server cannot be registered with another.

### 2.4 Three functors from OCaml libraries

We searched 27 OCaml projects, by regular expressions, for functors that lose components. The following three are cut down to our core language; for
the first two, the tests also check that the component is lost without a row.

*cohttp* has an example program that turns a read-only store into one with index pages,
`Generated_index (KV : Mirage_kv.RO) : Mirage_kv.RO with type t = KV.t`. Its argument `Dir` also has a `connect`. The result does
not, so the program serves `Generated_index (Dir)` and calls `Dir.connect`. With a row, `connect` is in the result, at a type
that fits its `get`.

*Core* adds serialization to modules of Base with `Identifiable.Extend`, whose result has the components its signature names.
`Core.Char` therefore applies it to `Base.Char` and includes `Base.Char` a second time. This is the idiom of the introduction, and
it works; with a row, the functor returns the whole. (`Core.Char` has a second reason, which a row does not replace: the later `include` puts Base's comparison functions back over the functor's.)

*Base* passes a module through `Make_let_syntax` unchanged. One of the functor's parameters, `Intf : sig module type S end`, is
there only to name the signature of that module. This is a row variable, written by hand.

None of the three needs more than the features shown so far.

### 2.5 What a row may not contain

A module may contain functors, and so may a row. Take a handler that carries a middleware:

```
signature CARRY = sig
  val serve : req → resp
  functor M : MIDDLEWARE
end
```

`Timed` can be *applied* to such a module, and `M` survives. But is `Timed` a functor from `CARRY` to `CARRY`? Its row would have to
stand for `M : MIDDLEWARE`, a component whose signature binds a row itself. This we reject:

```
functor F (H : CARRY) : CARRY = Timed H             (* accepted *)
Timed :> (H : CARRY) → CARRY                        (* rejected *)
```

If rows could stand for such components wherever signatures are compared, checking would be undecidable (§4). The first line
shows a way around: instead of comparing the functor, apply it.

## 3. The system

As in F-ing modules, the signatures that programmers write are elaborated to *semantic signatures*, and all rules are stated
on those. We present the semantic signatures (§3.1), subtyping (§3.2), the rules for modules (§3.3) and the translation to
System F (§3.4). Checking is the subject of §6: the rules here say which rows are allowed, not how to find them.

### 3.1 Semantic signatures

```
Core types            τ ::= α | int | b | τ → τ
Abstract signatures   Ξ ::= ∃κ̄. Σ
Signatures            Σ ::= [τ]                        value
                          | [= τ] | [= Ξ] | [= r]      type, signature and row component
                          | {r}                        structure
                          | ∀κ̄. Σ → Ξ                  functor
Rows                  r ::= ∅ | l : Σ, r | ..ρ | ..(r)
Kinds                 κ ::= α : type | ρ # L           L a finite set of labels
Contexts              Γ ::= · | Γ, κ
```
*Figure 1. Semantic signatures.*

Without rows this is F-ing's representation at the base kind. An abstract type is a variable bound by an outer `∃`, or by `∀` for a
functor parameter. A component `type t` is a field `t : [= α]`. Fields refer to variables and not to each other, so they can be
added, removed and passed around freely. This is what makes a *row* of them a sensible thing to abstract over.

There are three additions. A row may end in a variable, `..ρ`. A row may be a component, `[= r]`. And the kind of a row
variable is its lacks constraint: `ρ # L` stands for rows without the labels `L`.

**Nested tails.** Replacing `ρ` by a row `r` in `l : Σ, ..ρ` gives `l : Σ, ..(r)`. We keep the nesting, because the translation
follows it (§3.4), but no rule can observe it. Rules look at a row through its *flat view*, the list of all its fields together
with its final tail:

```
fields(∅) = fields(..ρ) = ε    fields(l : Σ, r) = (l : Σ), fields(r)    fields(..(r)) = fields(r)
tail(∅) = ∅    tail(..ρ) = ρ    tail(l : Σ, r) = tail(..(r)) = tail(r)
```

**Well-formedness.** `Γ ⊢ r # L` holds if no label of `fields(r)` is in `L`, and the variable `tail(r)`, if there is one, is declared in
`Γ` to lack at least `L`. A signature is well-formed if in all its rows

* the labels are distinct, and the tail variable lacks them; and
* every row variable bound by `∀κ̄. Σ → Ξ` or `∃κ̄. Σ` is *rooted* in `Σ`: it is the tail of a structure or of a row component
  that can be reached in `Σ` through structures.

Rootedness is F-ing's condition for abstract types, carried over to rows. It says where matching will find the row. We do not
require it of types, since removing a component may leave a type without a name: `∃α. {f : [α → α]}`.

From now on, all signatures and contexts are well-formed.

### 3.2 Subtyping

```
                                        for each (l : Σ₂) in fields(r₂) there is
                                        (l : Σ₁) in fields(r₁) with Γ ⊢ Σ₁ ≤ Σ₂
(Refl) ─────────────      (Str)         tail(r₂) = ∅  or  tail(r₂) = tail(r₁)
        Γ ⊢ Σ ≤ Σ                ───────────────────────────────────────────────
                                               Γ ⊢ {r₁} ≤ {r₂}

        Γ ⊢ Ξ₁ ≤ Ξ₂    Γ ⊢ Ξ₂ ≤ Ξ₁             Γ ⊢ {r₁} ≤ {r₂}    Γ ⊢ {r₂} ≤ {r₁}
(Sig)  ────────────────────────────    (Row)  ────────────────────────────────────
           Γ ⊢ [= Ξ₁] ≤ [= Ξ₂]                       Γ ⊢ [= r₁] ≤ [= r₂]

        Γ, κ̄' ⊢ δ : κ̄     Γ, κ̄' ⊢ Σ' ≤ δΣ     Γ, κ̄' ⊢ δΞ ≤ Ξ'
(Fct)  ─────────────────────────────────────────────────────────
                 Γ ⊢ (∀κ̄. Σ → Ξ) ≤ (∀κ̄'. Σ' → Ξ')

        Γ, κ̄ ⊢ δ : κ̄'     Γ, κ̄ ⊢ Σ ≤ δΣ'
(Abs)  ───────────────────────────────────
             Γ ⊢ (∃κ̄. Σ) ≤ (∃κ̄'. Σ')
```
*Figure 2. Subtyping.* `δ : κ̄` means that `δ` maps each `α` to a type over `Γ`, and each `ρ # L` to a well-formed, *plain* row `r` over
`Γ` with `Γ ⊢ r # L`. A row is plain if nothing in it binds a row variable, neither a functor nor an `∃`.

The word *plain* is our restriction on rows, and the subject of §4 and §5. Two rules deserve a comment here. In (Str), a tail can be forgotten, like a field, but it cannot be invented: if the larger signature
ends in `ρ`, so must the smaller one. Fields of `r₁` that `r₂` does not mention are dropped, whether `r₂` has a tail or not. So
`{a, b, ..ρ} ≤ {a, ..ρ}`: the signature on the right does not say that `ρ` is *all* the rest. It says that the module has `a` and
what `ρ` stands for.

(Fct) and (Abs) choose a substitution `δ`. For types, the choice is usually forced by a component `[= α]`. For rows it often is
not. To compare a functor with `∀ρ. {..ρ} → {..ρ}` on the left, any row between the given domain and codomain will do. §6 is about
finding one, and §7 shows that it does not matter which one is found.

**Theorem 3.1.** Subtyping is transitive, and stable under substitutions of types and of *plain* rows that satisfy the lacks constraints.

It is not stable if a row that is not plain is substituted. §5.4 says what this means for programs.

### 3.3 Modules

Figure 3 has the rules in which rows play a part. The others are F-ing's, for structures, paths, `include` and signature
bindings. Appendix B has the full language.

```
        Γ, ρ̄ ⊢ S ⇝ ∃κ̄. Σ      Γ, ρ̄, κ̄, X : Σ ⊢ M : Ξ      κ̄, ρ̄ rooted in Σ (rows only)
(M-Fct) ────────────────────────────────────────────────────────────────────────────
               Γ ⊢ functor [ρ̄ # L̄] (X : S) ⇒ M  :  ∀κ̄ρ̄. Σ → Ξ

        Γ(p₁) = ∀κ̄. Σ → Ξ     Γ(p₂) = Σ₂     Γ ⊢ Σ₂ ≤ δΣ
        δ(α) is a type;   δ(ρ) = rem_ρ(Σ₂, Σ)  and  Γ ⊢ δ(ρ) # L,  for ρ # L
        Ξ mentions only types of κ̄ that Σ determines
(M-App) ────────────────────────────────────────────────────────
                         Γ ⊢ p₁ p₂ : δΞ

         Γ ⊢ M : Ξ     Γ ⊢ S ⇝ Ξ'     Γ ⊢ Ξ ≤ Ξ'
(M-Seal) ────────────────────────────────────────
                    Γ ⊢ M :> S : Ξ'

        Γ ⊢ M₁ : Ξ₁    Γ ⊢ M₂ : Ξ₂    Ξ₁ ∗ Ξ₂ = Ξ                Γ ⊢ S ⇝ {r}
(M-Op)  ─────────────────────────────────────────    (B-Row)  ──────────────────────────
         Γ ⊢ M₁ ∗ M₂ : Ξ        for ∗ in {+, //}               Γ ⊢ row l = S : {l : [= r]}
```
*Figure 3. Rules for modules (selection).*

**Application** uses the *exact remainder*. Let `ρ` be rooted in the parameter `Σ` at a record `{r}`, and let `{r₂}` be the record at the
same place in the argument `Σ₂`. Then `rem_ρ(Σ₂, Σ)` consists of the fields of `r₂` that `r` does not name, and of `r₂`'s tail; if `r₂`
lacks a label of `r`, it is undefined. If `ρ` is rooted at several places, the rule fixes one: a row component, if there is one, and else the place whose path comes first in alphabetical order. The premise `Σ₂ ≤ δΣ` checks the
others. So for a parameter `sig structure a : sig ..ρ end; structure b : sig ..ρ end end`, the argument may have more in `b` than in `a`, but not the other way round. Application never chooses.
The rule does not ask that the remainder is plain. That is why `Timed` can be applied to a handler that carries
middleware (§2.5).

The last premise is about types. A type is *determined* by `Σ` if it occurs there in a value or type component that is reached
through structures. If the result mentioned another type, different choices would give different results, and we reject the
application.

**Theorem 3.2.** A module has at most one signature.

Rows and types may be chosen in the premise `Γ ⊢ Ξ ≤ Ξ'` of sealing, and inside `Σ₂ ≤ δΣ`, but the resulting signature does not depend on the choice.

**Sealing** is where rows are chosen freely. The module's signature must be below `Ξ'`, for some choice of rows, and the result is
`Ξ'` itself, in which they are bound by `∃` and no longer visible.

**Operations.** `Ξ₁ + Ξ₂` and `Ξ₁ // Ξ₂` first put the two quantifiers together, renaming as needed, and then combine the two rows
of fields. For `+` the labels must be disjoint. For `//` the fields of `Ξ₁` win. *At most one of the two rows may have a tail*, and that
tail must lack the labels that come from the other side. With two unknown rests we could not exclude a clash. For `//` this
asks more than it may seem: in `struct val serve = … end // H`, the tail `ρ` of `H` must lack `serve`, which it does because `H` has a
`serve` itself. After `//`, variables that no longer occur are
dropped from the quantifier, and the row variables that stay must still be rooted; otherwise the operation is undefined.

**Theorem 3.3.** If `Γ ⊢ M : Ξ`, then `Ξ` is well-formed.

### 3.4 Translation to System F

The target is System F with existential types and records. Record types in it are *exact*: a value of type `{a : T}` has the field
`a` and no other. There is no subtyping in the target, and there are no rows.

```
⟦[τ]⟧    = τ                     ⟦∀κ̄. Σ → Ξ⟧ = ∀κ̄. ⟦Σ⟧ → ⟦Ξ⟧        ⟦∅⟧        = {}
⟦[= τ]⟧  = τ → {}                ⟦∃κ̄. Σ⟧     = ∃κ̄. ⟦Σ⟧             ⟦l : Σ, r⟧ = {l : ⟦Σ⟧, ⟦r⟧}
⟦[= Ξ]⟧  = ⟦Ξ⟧ → {}              ⟦{r}⟧       = ⟦r⟧                 ⟦..ρ⟧      = {• : ρ}
⟦[= r]⟧  = ⟦r⟧ → {}                                                 ⟦..(r)⟧    = {• : ⟦r⟧}
```
*Figure 4. Translation of signatures.* `•` is a label that programs cannot use.

A row variable becomes an ordinary type variable, and the tail a field that holds the rest of the module as one value. Lacks
constraints disappear. The tail is why we kept rows nested: replacing `ρ` by `r` in a signature is replacing the type variable
`ρ` by `⟦r⟧` in its translation. So applying a functor needs no conversion of its result.

**Subtyping rebuilds modules.** Each derivation of `Σ₁ ≤ Σ₂` gives a function `⟦Σ₁⟧ → ⟦Σ₂⟧`. At structures, it builds a new record with
exactly the fields that `Σ₂` asks for, nested as `Σ₂` nests them. A field that is dropped is not merely invisible; it is gone. This
matters for soundness. In Typed Racket, mixins are typed with rows, but classes have no width subtyping, because a forgotten method
would still be there at run time and could clash with one that is added later [Takikawa et al. 2012]. Here a clash is impossible,
and rows and width subtyping can live together.

**Theorem 3.4 (elaboration).** If the elaborator accepts a closed module `M` with signature `Ξ` and term `e`, then `e : ⟦Ξ⟧` in System F, and
`Γ ⊢ M : Ξ` is derivable by the rules above.

**Theorem 3.5 (representation).** A closed value of type `⟦∃κ̄. Σ⟧` is a package whose record has exactly the fields of `Σ`, in
substructures too, and at each tail a value of the type that was chosen for it.

We state 3.4 for the elaborator because that is the function we have verified. The other direction, that it accepts what the
rules derive, holds with limits (Theorem 5.2, and §6).

### 3.5 An example

For `Timed` from §2.1, write `T` for `req → resp`. Its signature is

```
∀ρ # {serve}. {serve : [T], ..ρ} → {serve : [T], ..ρ}
```

and it is translated to

```
Λρ. λH : {serve : T, • : ρ}.  {serve = λr. time (λ_. H.serve r),  • = H.•}
```

For `My : {serve : [T], metrics : [int]}`, the exact remainder is `metrics : [int]`. The argument is first converted to the parameter's
nesting:

```
Timed [{metrics : int}] {serve = My.serve, • = {metrics = My.metrics}}
```

The result has the signature `{serve : [T], ..(metrics : [int])}`. Its flat view is that of `{serve : [T], metrics : [int]}`, and
`(Timed My).metrics` is translated to a projection through `•`. `SERVER` from §2.3 becomes

```
∃ρ # {serve}. { internal : [= ..ρ],
                H        : {serve : [T], ..ρ},
                Register : {serve : [T], ..ρ} → {} }
```

and the client's middleware is applied with `{• : ρ}`, the record that holds the hidden rest, whatever it is.

## 4. If rows may contain anything, subtyping is undecidable

In this section a row variable may stand for any row that has the right labels. Formally, we take Figure 2 and drop the
condition that rows are plain from `δ : κ̄`. We show that the resulting relation is undecidable.

This is what one should expect. Lillibridge proved it for translucent sums, a calculus of ML modules, and isolated what the proof
needs: contravariant functors, components that can be opaque or transparent, and subtyping that forgets a transparent one. Rows
have all of this, with `[= ..ρ]` for opaque and `[= r]` for transparent. We follow his encoding. What is new is the treatment of our rule (Row),
which makes the converse direction harder (§4.4), and that the proof is mechanized.

### 4.1 A loop

We write `¬Σ` for the functor signature `Σ → {}`. By contravariance, `¬Σ₁ ≤ ¬Σ₂` holds if `Σ₂ ≤ Σ₁`. Let

```
K(r) = ¬{p : [= r], q : {r}}
N    = ∀ρ. ¬{p : [= ..ρ], q : {n : K(..ρ)}}
```

Is `N ≤ K(n : N)`? By (Fct) we have to find a row for `ρ` with

```
{p : [= n : N], q : {n : N}}  ≤  {p : [= ..ρ], q : {n : K(..ρ)}}
```

The component `p` leaves no choice: `ρ` is `n : N`. What remains is `q`, and there the question is whether `N ≤ K(n : N)`, which is
where we started. A checker that follows the rules does not come back. The example is Harper and Lillibridge's, and Rossberg wrote it
in OCaml, whose type checker still loops on it.

A loop in one checker does not prove undecidability, but it shows the two tools of the proof. A component `[= ..ρ]` *stores* a row:
it forces the choice of `ρ`. And a row can contain a functor signature that uses it, and so it can hold a *program*.

### 4.2 Rowing machines

We reduce from Pierce's rowing machines, which he used for System F<:. (His rows are not ours. We call them *instructions*.) An
instruction of width `n` is

```
ι ::= αᵢ  |  halt  |  [α₁ … αₙ]⟨ι₁, …, ιₙ⟩
```

where the `αᵢ` are bound in `ι₁, …, ιₙ`. A machine is a tuple `⟨ι₁, …, ιₙ⟩` of closed instructions, the contents of its registers. The first
register is the program counter. If it is `halt`, the machine halts. If it is `[ᾱ]⟨ν₁, …, νₙ⟩`, the next state is `⟨ν₁σ, …, νₙσ⟩`, where `σ`
replaces each `αᵢ` by the present content `ιᵢ` of register `i`. So an instruction is a template for the next state.

**Theorem 4.1** (Pierce). It is undecidable whether a rowing machine halts.

Pierce encodes two-counter machines. This is the one result of the paper that we cite and have not mechanized.

### 4.3 The encoding

An instruction becomes a row with one component, `x`, or a row variable. We write `regs(r₁, …, rₙ)` for a structure that stores the rows,
`{h : [= r₁], t : {h : [= r₂], …}}`, and `ρ̄` for `ρ₁, …, ρₙ`.

```
⟦αᵢ⟧          = ..ρᵢ
⟦halt⟧        = x : ∀ρ̄. ¬{r : regs(ρ̄)}
⟦[ᾱ]⟨ν̄⟩⟧     = x : ∀ρ̄. ¬{r : regs(ρ̄), k : {x : ¬S(ν̄)}}

S(ῑ)  = {s : [= x : L̄],  r : regs(⟦ῑ⟧),  k : {⟦ι₁⟧}}
L     = ∃ρ̄, β. {s : [= ..β],  r : regs(ρ̄),  k : {x : ¬{r : regs(ρ̄), k : {..β}}}}
L̄     = ∀ρ̄, β. ¬{s : [= ..β],  r : regs(ρ̄),  k : {x : ¬{r : regs(ρ̄), k : {..β}}}}
```
*Figure 5. The encoding.* `S(ῑ)` is a state. `L̄` is the negation of `L`: the same body, with the quantifier outside the functor.

The claim is that a machine `ῑ` halts exactly if `S(ῑ) ≤ L`. Consider how a derivation can go. Matching `S(ῑ)` with `L` takes the
stored rows: `ρ̄` becomes the registers, and `β` becomes `x : L̄`. What is left is `k`, the program counter, which must satisfy

```
{⟦ι₁⟧}  ≤  {x : ¬{r : regs(⟦ῑ⟧), k : {x : L̄}}}                                (1)
```

* If `ι₁ = halt`, then by contravariance (1) asks for rows `ρ̄` with `{r : regs(⟦ῑ⟧), k : …} ≤ {r : regs(ρ̄)}`. The registers will do. The
  derivation is finished.

* If `ι₁ = [ᾱ]⟨ν̄⟩`, then (1) asks for rows `ρ̄` with

  ```
  {r : regs(⟦ῑ⟧), k : {x : L̄}}  ≤  {r : regs(ρ̄), k : {x : ¬S(ν̄)}}
  ```

  Again `ρ̄` becomes the registers, which are thereby substituted into `S(ν̄)`. This gives the encoding of the next state, `S(ν̄σ)`. What is
  left is `L̄ ≤ ¬S(ν̄σ)`, and by contravariance `S(ν̄σ) ≤ L`: the question we started with, for the next state.

The component `s` is there so that `L` can speak of its own negation. Without recursive signatures, a state has to carry it along.

So a halting run gives a derivation, with two uses of (Fct) for each step of the machine. A machine that runs forever leads the
checker around forever.

### 4.4 From derivations to runs

For undecidability we also need the converse: from *any* derivation of `S(ῑ) ≤ L`, we must recover a halting run. The argument of §4.3
is almost a proof, by induction on the derivation. In Lillibridge's calculus it is one, because there a transparent component matches
only an equal one, so the choice of `ρ̄` is forced. The same holds if we ask in (Row) that the two rows are equal, and we have
mechanized that version first.

Our rule (Row) asks for less: that each row is a subtype of the other. A row can then be stored as `⟦ῑ⟧` and taken out as something that is
merely *equivalent*. An equivalent row may bind other variables, in another number, and has its own derivations. So the subproblem
that we reach is not `S(ν̄σ) ≤ L` but `X ≤ L`, for some `X` equivalent to `S(ν̄σ)`. We can get back to `S(ν̄σ)` by transitivity. But
composing two derivations may give one that is larger than both, and the induction breaks down.

The way out is to count only what matters. The *cost* of a derivation is the number of nested uses of (Fct) in it that choose, for a
row variable, a row *with content*: one that has a field, or a variable from outside the rule. Uses that match variables with variables, or put
the empty row, are free. Choices at (Abs) are not counted.

**Lemma 4.2.** (i) Substitution does not increase the cost. (ii) If `Σ₁ ≤ Σ₂` has cost `c₁` and `Σ₂ ≤ Σ₃` has cost `c₂`, then `Σ₁ ≤ Σ₃` has a
derivation of cost at most `c₁ + c₂`.

**Lemma 4.3 (equivalence is free).** Let `Σ` be the encoding of a state, or `L̄`. If `Σ ≤ Σ'` and `Σ' ≤ Σ` for a well-formed `Σ'`, then both have
derivations of cost 0.

The first lemma is a routine induction. The second is the heart of the proof. The encoding has a property that makes it true: every
variable that a functor binds is stored in a component of its parameter. When two such functors are subtypes of each other, the
stored variables must be matched with each other, one to one. A variable that `Σ'` binds in addition is matched with nothing. Whatever a derivation chose for
it, the empty row does as well, and that is free.

With these, replacing `X` by `S(ν̄σ)` costs nothing. A step of the machine does cost something, since it puts the program, a row with a
field, for a variable. So the cost decreases with every step, and the induction goes through.

**Theorem 4.4.** A rowing machine `ῑ` halts if and only if `S(ῑ) ≤ L` holds without the condition that rows are plain.

**Corollary 4.5.** Without that condition, subtyping of well-formed signatures is undecidable.

### 4.5 What the proof uses, and what it does not

The encoding uses structures, row components, and functors whose result is `{}`. It contains no value and no abstract type, and all lacks
constraints in it are empty. So the problem does not come from the interaction of rows with ML's abstract types. It is there as soon
as signatures can quantify over rows and rows can contain functors that do the same.

This tells us what to restrict: what a row variable may stand for.

## 5. Plain rows

The proof of §4 needs a row variable that stands for a row whose components bind row variables themselves. We exclude just that:

> When signatures are compared, a row variable stands for a row in which nothing binds a row variable.

We call such rows *plain*. The rule is the condition on `δ` in Figure 2 that §4 left out.

### 5.1 What is plain

Take the question whether `Timed` is a functor from `E` to `E`, where `E` is a handler with one more component. That component is what `ρ`
has to stand for.

| Component in `E` | plain? |
|---|---|
| `val metrics : int` | yes |
| `type t` | yes |
| `functor F (X : sig type t; val v : t end) : …` | yes |
| `structure S : SERVER` | yes |
| `functor M : MIDDLEWARE` | no |
| `signature SERVER = …` | no |

The third line says that a component may be polymorphic, as long as it is so in types. The fourth may surprise, as `SERVER` hides a row.
But a structure *of* that signature does not bind it: as always in F-ing, the quantifier has moved out, and the component refers to a
variable. A row variable that is free in a row counts as plain. Only the signature itself, as
a component, still contains the `∃`.

### 5.2 The loop is gone

Consider the loop of §4.1 again, `N = ∀ρ. ¬{p : [= ..ρ], q : {n : K(..ρ)}}`. The component `p` forces `ρ` to be `n : N`. But `N` binds a row
variable, so this row is not plain. The question is answered at once, with no.

### 5.3 Termination

Take a checker that follows Figure 2 and always chooses the exact remainder. Why does it stop? In the rule (Fct), a row is substituted into
a signature, possibly in many places, so the subproblems can be larger than the problem. But what is copied binds no rows.

So we count. For the two signatures that are compared, let `Q` be the number of functors and `∃`s that bind a row variable, `B` the number
of all functors, `∃`s and signature components, and `|·|` the size. The measure is `(Q, B, |·|)`, in lexicographic order.

* *(Fct) and (Abs), with row variables.* The two functors or `∃`s are gone from the subproblems. The rows that are put for their variables
  are plain, so however often they are copied, they add nothing to `Q`. It decreases.
* *(Fct) and (Abs), with type variables only.* Types contain no binders. `Q` does not change, and `B` decreases.
* *(Sig).* `Q` does not grow, and `B` decreases.
* *(Str) and (Row).* The fields are part of the record. Nothing is copied, and the size decreases.

So this checker always stops. The checker of §6 does more. When the exact remainder does not fit, it constructs other rows, and
compares signatures that are not parts of its input. There we use the measure as a guard: a recursive call is made only if its
problem is smaller, and is refused otherwise.

**Theorem 5.1.** The checker is a total function. It accepts whatever Figure 2 derives with exact
remainders, and nothing that Figure 2 does not derive.

**Theorem 5.2.** The elaborator is a total function. If the rules of §3.3 give a closed module a signature, with exact remainders in all comparisons, then the elaborator accepts it with this signature.

These are statements about our algorithms, not about the relation. Whether subtyping as defined in Figure 2 is decidable is open. There
are infinitely many rows to choose from, and in general we do not know which ones suffice. On a fragment we do, and there the
checker decides the relation (§6).

### 5.4 What the restriction costs

It also rejects comparisons that would do no harm: the encoding of a machine that halts after one step, or the middleware for
handlers that carry middleware (§2.5). Such a comparison can be avoided by eta-expansion, `functor (H : CARRY) ⇒ Timed H`, because the rows of a functor that is *applied* are exact remainders, which need not be plain. But the functors *inside* the argument are compared as in sealing. So a functor with a parameter
`F : (H : CARRY) → CARRY` cannot be applied to `Timed`, only to its eta-expansion.

The difference between applying and comparing has a price. *Typing is not stable under inlining of functors.* Let

```
functor W [ρ # {serve}] (X : sig val serve : req → resp; ..ρ end) = struct
  structure L = Timed :> (H : sig val serve : req → resp; ..ρ end) → sig val serve : req → resp; ..ρ end
end
```

In the body, `ρ` is a variable and counts as plain, so `Timed` can be sealed. If `W` is applied to a handler that carries middleware, the result has `L : (H : CARRY) → CARRY`, which is the signature that `Timed` was refused. This is sound: an application instantiates the translated body and does not check it again.

How often does the restriction matter? OCaml has no rows, so we can only look at what is closest. In the 27 projects, abstract module types occur outside of tests in two, always in the pattern of `Make_let_syntax` (§2.4), and none of them
would need a row that is not plain. Blaudeau reports the same experience with OCaml's abstract module types.

The restriction can be relaxed without losing the results of this paper, by a hierarchy of levels in which plain rows are the
bottom. Appendix A describes it.

## 6. Finding rows

Figure 2 says which rows may be chosen, not how to find them. For the rows of a functor that is applied, there is nothing to find: they are exact remainders. In
this section we compare functor signatures and seal modules, where there may be many candidates.

We order rows by subtyping, as structures: `r ≤ r'` if `{r} ≤ {r'}`. A *larger* row promises less: `metrics : int` is below the empty row.

Types are not the difficulty. As in F-ing, a type variable is found at a component `[= α]`, where there is no choice. (If it has lost its name, it is
found by unification.)

### 6.1 Four comparisons

We compare middleware from §2 with functor signatures `(H : Σ') → Σ''`. The row `ρ` must satisfy two conditions. From the domain:
the argument `Σ'` must provide what `ρ` stands for. From the codomain: `ρ` must provide what `Σ''` asks for. We write only the components
besides `serve`.

| | Functor | argument gives | result asks for | `ρ` |
|---|---|---|---|---|
| (a) | `Timed` | `metrics : int` | `metrics : int` | `metrics : int` |
| (b) | `Counted` | `count : int, metrics : int` | `count : int, metrics : int` | `metrics : int` |
| (c) | `Timed` | `M : MIDDLEWARE` | nothing | empty |
| (d) | `Timed` | `F : MIDDLEWARE` | `F : (H : Σ_M) → HANDLER` | `F : HANDLER → HANDLER` |

Here `Σ_M` is the signature of handlers that carry a `M : MIDDLEWARE`.

**(a) The exact remainder.** The first candidate is what the argument has and the functor does not name. It is the best choice when it
fits, since it forgets nothing. By Theorem 5.1, this step alone finds every derivation that uses exact remainders throughout.

**(b), (c) The largest row.** In (b) the exact remainder has a `count`, which `ρ` must lack. The `count` in the result comes from `Counted` itself. In (c) the remainder
is `M : MIDDLEWARE`, which is not plain. But nobody asks for `M`. So the second candidate looks at the other side, and takes exactly the
components that the result asks for, each at the type at which it is asked for. If several places in the result ask for the same
component, it takes the greatest lower bound of their types. The resulting row is the *largest* one that satisfies the codomain. If it is given by the argument, plain, and without the labels in `L`, we are done.

**(d) A row in between.** In (d) both sides mention `F`. The exact remainder would be `F : MIDDLEWARE`, and the largest row `F : (H : Σ_M) → HANDLER`. Both types bind a row, the second in its
domain, so neither row is plain. But there is a third type between them:

```
MIDDLEWARE  ≤  (H : HANDLER) → HANDLER  ≤  (H : Σ_M) → HANDLER
```

and this one is plain. The third candidate is built by *interpolation*. For each component that the result asks for, collect the *lower bounds*,
the types at which the argument gives it, and the *upper bounds*, the types at which the result asks for it. Then look for a plain type between them.

This is where checking becomes hard. The bounds are arbitrary signatures, with polymorphic functors on both sides, and the type
between them need not look like any of them. Our interpolation is a list of constructions: keep the binders of an upper bound, or of a lower bound,
or instantiate them, and proceed inside; drop what is not plain and not asked for. Every candidate is checked in the end by the rules of
Figure 2, so a wrong one does no harm. A missing construction would mean that a valid program is rejected.

### 6.2 Bounds in both directions

So far, `ρ` was the only unknown, given by one side and asked for by the other. If the result of the functor hides a row, there are more.
If that row has a name, like `internal` in `SERVER`, it is found there, as a type is. But a name can be removed. Take a functor that returns
a server, and compare its signature with one whose result is `SERVER − internal`:

```
∃β. { H : {serve : [T], ..β}, Register : {serve : [T], ..β} → {} }
```

`H` gives a bound on `β` from one side: `β` can have only what the actual `H` has. `Register` gives a bound from the other side, because it uses
`β` in its domain: `β` must have all that the actual `Register` needs. Both bounds may mention the functor's own `ρ`, which is unknown as well,
and the bounds on `ρ` may mention `β`.

We solve for all unknown rows together, and add only what is demanded. Start with all of them empty. In each round, collect the bounds on every row, with the
present rows in place of the unknown ones on the other side, and give each row what its bounds demand and no more. Repeat until nothing changes.

**Lemma 6.1.** Suppose that the four bodies bind nothing inside (§6.3), and that there is a solution whose rows bind nothing inside. Then each round yields rows that are contained in
that solution. If a round changes nothing, its rows are a solution.

So the procedure finds the solution with the *least content* (the largest in the order of §6), if it comes to an end. It need not: the demands can be cyclic, so that `ρ` must have a component that
contains all of `ρ`. Such a problem has no solution, but the rows may grow forever. We stop when they exceed a size that depends on
the problem. We have not proved that every solvable problem stays below it.

### 6.3 What we can prove

We say that a signature *binds nothing inside* if the functors in it have no type or row parameters and abstract nothing, and it has no
signature or row components. So `{serve : [T], ..ρ}` binds nothing inside, and a handler that carries a `MIDDLEWARE` does. In all theorems the signatures are well-formed.

**Theorem 6.2 (sealing).** Let `Σ` and `Σ'` bind nothing inside, and let each type in `κ̄'` be named by a type component of `Σ'`. Then the checker accepts
`∃κ̄. Σ ≤ ∃κ̄'. Σ'` if and only if Figure 2 derives it.

**Theorem 6.3 (functors).** Consider `∀κ̄₁. Σ₁ → ∃κ̄₂. Σ₂ ≤ ∀κ̄₁'. Σ₁' → ∃κ̄₂'. Σ₂'`, where the four bodies bind nothing inside, and each type in `κ̄₁` and `κ̄₂'`
is named by a type component of `Σ₁` and `Σ₂'`.

1. Suppose that the rows of `κ̄₂'` occur in `Σ₂'` only as tails of structures that are reached through structures, and that the same holds for the
   rows of `κ̄₁` in `Σ₂`, unless `κ̄₂` is empty.
   Then the checker accepts if and only if Figure 2 derives the comparison.
2. In general, the checker accepts if there is a solution whose rows bind nothing and are smaller than the size limit of §6.2.

In part 1 the derivation may use any plain rows, also ones with polymorphic components. It extends to signatures with many functors.

**Theorem 6.4 (many functors).** Let `Σ` and `Σ'` be built from values, types, structures, and signature and row components, with functors that
satisfy the conditions of part 1 anywhere in them, and with the same conditions on what a signature component hides. Then the checker accepts `Σ ≤ Σ'` if and only if Figure 2 derives it.

What do these theorems cover?

| Comparison | |
|---|---|
| (a), (b) of §6.1; signatures with functors like `Timed`, `Counted` and `Cached` | Theorems 6.3, 6.4 |
| Sealing with `SERVER`, which names its row | not covered; Theorem 5.1, since the exact remainder will do |
| A functor that returns a server without the name `internal` | Theorem 6.3, part 2 |
| (c), (d); functors that take or return a `MIDDLEWARE`, such as `Compose`; a component `signature SERVER = …` | not covered, except by Theorem 5.1 |

**Corollary 6.5.** On these fragments, what the checker accepts is transitive: if it accepts `Σ₁ ≤ Σ₂` and `Σ₂ ≤ Σ₃`, for any `Σ₂`, it accepts `Σ₁ ≤ Σ₃`.

This matters in practice. If it failed, a module could be sealed in two steps but not in one. It is proved for sealing, for functors under part 1, and for the signatures of Theorem 6.4.

**Idea of the proof.** If the bounds bind nothing inside, there is a canonical type between them. For structures it has the components that the
upper bounds name; for functors one interpolates the domains, with the roles of the bounds exchanged, and then the codomains. This works for any number
of bounds, as soon as each lower bound is below each upper one. For the hidden rows, Lemma 6.1 does the work.

### 6.4 What we cannot prove

Comparisons (c) and (d) are outside of these theorems, since their bounds are polymorphic themselves. There the checker is sound but we do
not know if it is complete. We tested it on two shapes of functor signatures, where a row has one component `F` with several lower and upper bounds. The bounds are taken from lists of small signatures that we wrote for this purpose, also with levels up to 2 (Appendix A). A problem counts as solvable if
a signature of the list lies between the bounds *according to the checker*; so if the checker wrongly rejected that comparison too, the test would not notice. Of 159,180 solvable problems, among them 152,407 where none of the bounds is itself a solution, the checker rejects none. (Of the others we took only a sample.) Earlier versions missed some, and we extended the
list of constructions in §6.1 accordingly. So the tests are evidence for the present list, not independent confirmation of a theory.

We also tested transitivity: among about 107,000 chains `Σ₁ ≤ Σ₂ ≤ Σ₃` that the checker accepts step by step, there is none that it rejects in one.

A rejected comparison can often be avoided by eta-expansion (§5.4). But a complete account of interpolation between polymorphic signatures is the main
question that this paper leaves open.

## 7. What programs can rely on

The previous sections say which programs are accepted. This one says what accepted programs do. Everything follows from one tool, a
logical relation for the target language (§7.1). It gives that closed modules evaluate to a value, that clients cannot tell apart modules whose hidden parts are related
(§7.2), and that the checker's choice of rows has no effect on the result (§7.3). Finally, programs of F-ing modules keep their signatures (§7.4).

### 7.1 The logical relation

The target is System F with records and existential types, so the relation is the usual one, after Reynolds [1983]. For each type it says which pairs of
closed values are *related*. At `int`, equal numbers. At `A → B`, functions that take related arguments to related results. At `∀α. A`, values
whose instances are related *whatever relation is chosen for `α`*. At `∃α. A`, packages for which *some* relation for `α` makes the contents
related. Two terms are related if they evaluate to related values.

**Theorem 7.1 (fundamental).** Every well-typed closed term is related to itself.

Rows need no addition. A row variable is translated to a type variable, so a relation for it is a relation between the values of the tail, the
records that hold the rest. That is why translating a tail to one field `•` pays off here: the relation can treat the hidden components as one
unknown value.

Since related terms evaluate, we get:

**Corollary 7.2.** Every closed module that the elaborator accepts evaluates to a value.

### 7.2 Hidden components cannot be observed

A *client* of a signature `Ξ` is a term of type `int` with one free variable, of type `⟦Ξ⟧`.

**Theorem 7.3 (abstraction).** Let the elaborator accept two closed modules at the same signature `Ξ`, and let their terms be related at `⟦Ξ⟧`. Then
every client evaluates to the same number with both.

For abstract types this is well known: one can replace the representation of a type if the operations respect a relation between the two. For
modules with applicative functors and sealing it was shown by Crary, in a stronger form, for all contexts. For abstract rows it says that one
can change *which components a module has*, if they are hidden. The simplest case is a signature `∃ρ # {a}. {a : [int], ..ρ}` with these
two implementations:

```
{ a = 7 }                hiding the empty row
{ a = 7, b = 3 }         hiding b : int
```

To relate them, we choose for `ρ` the relation that contains one pair, `{}` and `{b = 3}`. Clients cannot tell them apart.

In the same way, a server can add a counter to its handlers, or remove one, without its clients noticing, provided that its own functions respect the change: `Register` has to do the same with related handlers. We have proved this only for the small example.

### 7.3 The checker's choice does not matter

Subtyping turns into functions that rebuild modules (§3.4), and these depend on the rows that were chosen. Take `Timed`, compared with
`(H : sig val serve : …; val metrics : int end) → HANDLER`. The row can be `metrics : int`, or empty. In the first case `Timed` gets the
`metrics` and passes it through, and it is dropped afterwards. In the second case it is dropped before. The two functions are different
terms. They should do the same.

If they did not, the meaning of a program would depend on the search of §6, and a better checker could change what programs do. The property is
called *coherence*.

It holds because a functor cannot look into its row. By Theorem 7.1, `Timed` takes related handlers to related results *for any relation on
`ρ`*. So we choose one that relates a rest that has `metrics` to the rest that lacks it. The proof has two parts. First, for signatures
that bind nothing inside, the functions for subtyping are *conversions*: they keep every component that both sides have. Second, we
choose for `ρ` the relation "both are converted from related records", which exists for any two rows that a comparison
allows. If the result hides rows as well, the same is done there.

We call types and rows for the variables of a comparison a *choice* if they satisfy the premises of (Fct) or (Abs), and the rows bind
nothing inside.

For such a choice, the function is the one of §3.4, where the components are compared as the checker does it.

**Theorem 7.4 (coherence for sealing).** Let `∃κ̄. Σ ≤ ∃κ̄'. Σ'` satisfy the conditions of Theorem 6.2. Then the function that the checker builds and
the function for any other choice take related modules to related modules.

**Theorem 7.5 (coherence for functors).** The same holds for functors, under the conditions of Theorem 6.3, part 1.

`SERVER` names the row that it hides, by its component `row internal`, and such components are excluded in Theorem 6.2. For them we have:

**Theorem 7.6 (named rows).** Theorem 7.4 also holds if `Σ` and `Σ'` have row components, when the exact remainder satisfies (Abs).

In that case the exact remainder is what the checker takes. This covers sealing with `SERVER`. A value of a row component carries no
data, but the proof is not trivial: with one choice the value is passed on, with another it is replaced by a dummy. The two are related because
rows that are stored in a component can be converted into each other (rule (Row)).

So no client can tell the difference: Theorem 7.3 rests on a statement about any two related closed terms of the target language, not only those that come from the elaborator.

Neither theorem has a condition on what the checker finds. This takes two further facts. The rows that the checker chooses bind nothing inside, although
other rows might be possible: each of the three candidates of §6.1 is made of pieces of the given signatures. And the types of all choices
are the same, because they are found at type components.

The conditions leave out polymorphic functors inside the signatures, signature components, and a functor whose result hides rows and either names
them or uses them inside functors, such as a functor that returns a `SERVER`. For cases inside and outside of the theorems we ran a test: for 476 comparisons with more than one possible row, we applied the functions for all of them to the same arguments. In 8,128 runs
there was no difference.

### 7.4 Programs of F-ing modules

A language extension should leave old programs alone. We wrote down the rules of F-ing modules for a fragment: paths, structures, signatures, `include`,
generative functors, sealing and `where type`, with types of the base kind and a simply typed core. The operations of Appendix B.3, which F-ing modules do not have, are not in the fragment.

**Theorem 7.7 (conservativity).** A closed module of the fragment is accepted by our elaborator with signature `Ξ` if and only if the
rules of F-ing give it `Ξ`.

The rules are our transcription of the paper, and use the same functions as our elaborator for paths, core terms and `where type`. The theorem says nothing about higher kinds, applicative functors or first-class modules, which we
do not have.

## 8. Mechanization

All results of this paper are mechanized in Lean 4, with one exception: that the halting of rowing machines is undecidable (Theorem 4.1), which is
Pierce's. The development does not use Mathlib or other libraries. It has about 65,000 lines, no `sorry`, and
uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). About 20,000 of the lines are for things that this paper only mentions, or that came before: a join
of signatures that shares hidden rows, normal forms, and prototypes.

**What is verified is what runs.** The checker and the elaborator are Lean functions, and the theorems are about these functions, not about a
model of them. They terminate, so Lean accepts them as definitions and can evaluate them. The examples of this paper are evaluated
when the development is built, among about a thousand checks. A mistake in an
example breaks the build. The programs in the tests name intermediate modules, and have simple bodies in place of effects such as `time`. The input is an abstract syntax tree; there is no parser.

**What is trusted.** Besides Lean, a reader has to trust the definitions: well-formedness, subtyping (Figure 2), the rules for modules
(Figure 3), and typing and evaluation of System F. For conservativity over F-ing one also has to trust our transcription of its rules, and for
undecidability the definition of rowing machines.

**The role of tests.** Brute-force search for counterexamples was part of the work, not an afterthought. It showed that our first
restriction on rows is not transitive (Appendix A.3), that neither the smallest nor the largest row suffices (§6.1), and that the interpolation
missed cases that we had taken for complete. Several of the theorems in §6 were attempted only after the tests had stopped finding
errors. In the other direction, a proof attempt found an error that the tests had not: programs with hidden rows of a shape
that was not in the pool. We conclude that both are needed.

## 9. Related work

**Abstract module types in OCaml.** The feature closest to ours is OCaml's `module type T` as a parameter or as an abstract component. In his thesis,
Blaudeau [2024] (see also Blaudeau et al. [2024]) explains it as quantification over signatures, elaborates it into an extension of System Fω, and argues that only *simple* signatures,
without abstract module types inside, should instantiate it. This is a restriction like our plain rows. He also describes the
problem of functors that lose components. There are three differences. A row variable can stand next to named fields, with a lacks constraint; an
abstract module type cannot. Our proofs, of termination in particular, are complete and mechanized. In the other direction, his variables are more
general: every occurrence of an abstract module type has its own abstract types, following the *flexroots* of Shao [1999]. Our row stands for
one choice of types. We come back to this in §10.

**F-ing modules and 1ML.** We build on the representation of signatures by Russo [1998], and by Rossberg, Russo and Dreyer [2014]. They ban abstraction over
signatures, which gives them decidability, and prove soundness in Coq. 1ML [Rossberg 2018] makes modules first-class and splits types
into small and large, where only small ones can be put for a type variable. He names row polymorphism as future work, as a means to
make type inference complete. We have rows, but neither first-class modules nor inference. Tang et al. [2023] show how far rows can replace
subtyping for plain records: not in general, but on restricted types with inference. This suggests that Rossberg's plan can work, and that
subtyping should not be given up for it.

**Undecidable subtyping.** That subtyping with signature variables is undecidable goes back to Harper and Lillibridge [1994] and to Lillibridge's thesis
[1997], who encodes Pierce's rowing machines [1992]. Our proof follows his. Pierce already lists a remedy: types "stratified into universes". Mackay et
al. [2020a] make a closely related restriction for System F<:, in which only types without bounded quantifiers are compared
contravariantly as bounds, and prove it decidable. Their other paper [2020b] treats Wyvern, a language with path-dependent types and first-class modules, with proofs in Coq.
Hu and Lhoták [2020] are closest in method: a mechanized proof that subtyping of D<: is undecidable, and decidable fragments with sound and
complete algorithms. We differ from the last two in that we do not prove decidability of the restricted relation, only that our checker terminates,
and that it decides the relation on a fragment.

**Rows for module-like things.** Makholm and Wells [2005] type mixin modules with row variables and infer principal types. They have no abstract types, and
name ML-style abstraction as future work. In Typed Racket, mixins are polymorphic in the methods that they do not name [Takikawa et al. 2012].
There, classes have no width subtyping (§3.4). Ur [Chlipala 2010] has rows of types as *components* of ML signatures, and constraints that rows are
disjoint, but no variables for the rest of a signature. OCaml's private row types [Garrigue 2006] abstract the row of an object or
variant type in a signature, which again is a row inside a component.

**Hidden methods.** Fisher and Mitchell [1998] describe classes by objects and data abstraction. An abstract type can come with a list of methods that are guaranteed not to be present, which is what `row internal # L` says about components. Their setting is an object calculus, without modules or functors.

**Theories of rows.** Row variables are due to Wand [1987] and Rémy [1989]. Lacks constraints are from Harper and Pierce [1991] and Gaster and Jones [1996]. Rose [Morris and McKinna 2019] is a general theory
of rows, with a translation into System F with products and sums that passes functions for projection and concatenation. We need less, since our functors never
compute with a row: a tail is one value. Hubers and Morris [2023] extend System Fω with rows. In calculi with disjoint
intersection types, rows can be encoded [Xie et al. 2020]. ML signatures with abstract types have not been studied there, as far as we know.

**Mixins and linking.** MixML [Dreyer and Rossberg 2008; Rossberg and Dreyer 2013] merges modules with holes, recursively. The merge is between known signatures.
`include functor` in Jane Street's OCaml applies a functor to the structure written so far and keeps both (§1). Ramsey, Fisher and Govereau [2005] have a
rich language of operations on signatures: adding, removing and replacing components, and combining two signatures. They act on known
signatures.

**Abstraction and coherence.** Crary [2017] proves an abstraction theorem for a module calculus with applicative functors, sealing and singleton kinds, and that
his logical relation coincides with contextual equivalence. All is mechanized. Ours is simpler, for a smaller language; what we add is that
rows can be hidden and that their choice has no effect. Coherence by a logical relation has been shown, also in Coq, for calculi with
disjoint intersection types [Bi et al. 2018], where the ambiguity comes from merging values.

**Rows for checking modules.** Aponte [1993] represents the structures and signatures of Standard ML by Rémy's extensible record types, and turns signature
matching and sharing into unification. Her rows are a means of checking: programs cannot name the rest of a structure, and a functor's result does
not keep it.

*To our knowledge, no other system lets programs name the remaining components of ML signatures with abstract types.*

## 10. Limits and future work

**The core language.** It has functions, integers and base types. Without polymorphic values and type constructors, the functors of §2.4 cannot be written as
they are. Type components with parameters need System Fω as the target. In F-ing modules this is a routine extension. We
expect the same here, but matching then solves for type functions, and our completeness proofs would have to be redone.

**Applicative functors.** Ours are generative. With applicative functors, a hidden row in a result would have to be a function of the parameter, as abstract types are.

**One row, several types.** A row stands for components whose types are chosen. So a library cannot put two implementations with different private types
behind one hidden row, as abstract module types allow. A possible extension declares which types vary: `row udp (t)`, used as `sig type t; ..udp(t) end`.
A row variable would then stand for a function from types to rows. This again needs type functions in the target, but not the polymorphism over kinds
of Blaudeau's encoding.

**Unknown changes.** A row describes an unknown rest. The signature of `Compose` takes middleware that keeps the rest, not one that adds to it
(§2.2). To say "adds something unknown", one would need functions from rows to rows.

**Applying and comparing** treat rows differently, so typing is not stable under inlining (§5.4). Levels move this limit but do not remove it.

**Checking.** Three questions are open. Is subtyping with plain rows decidable? Is our interpolation complete for polymorphic signatures (§6.4)? And can the
size limit for hidden rows be shown to be large enough, or be removed (§6.2)?

**Inference and first-class modules.** Rows were proposed for 1ML to make inference complete. This paper has written signatures only, and modules are not first-class.

## Appendix A. Levels

This appendix generalizes §5. Our proofs are for the general system.

### A.1 Definition

Every row variable has a *level*, a natural number, as part of its kind: `ρ # L @ i`. Without an annotation it is 0. A signature has level at
most `n` if

* every row variable that is free in it has a level `≤ n`, and
* every row variable that is bound in it, by `∀` or `∃`, has a level `< n`.

In Figure 2, a row for `ρ # L @ i` must have level at most `i`, instead of being plain. If all levels are 0 this is the same: no row variable has
a level below 0, so nothing in such a row can bind one.

It is the usual rule for predicative universes: a thing that quantifies over level `i` lives above `i`. In the table of §5.1, `Timed` with
`[ρ # {serve} @ 1]` accepts all six components. A handler that carries a middleware with a row of level 1 needs level 2, and so on.

**Annotations and callers.** `Timed` with level 1 can be used wherever a `MIDDLEWARE` is expected, since a functor that takes any row of
level 1 takes any row of level 0. The converse fails. So a library can raise a level without breaking its users, except those that mention the
level of its functors in signatures of their own.

### A.2 Termination

The number `Q` of §5.3 becomes a vector. A functor or `∃` is *at* `j` if `j` is the highest level among the row variables it binds, and `Q_j` is the
number of those at `j`. If all levels in the problem are below `K`, the measure is

```
(Q_{K-1}, …, Q₁, Q₀,  B,  |·|)       in lexicographic order.
```

In (Fct), let `j` be the highest level bound by the two functors. They are gone from the subproblems, so `Q_j` decreases. The rows that are put
for their variables have level at most `j`, so what is bound inside them is bound at a level below `j`. However often they are copied, only
`Q_{j-1}, …, Q₀` can grow, and these come later. The other cases are as before. The loop of §4.1 has no answer at any level: at level `i`, `N`
binds a variable of level `i`, so `n : N` has level `i + 1`.

### A.3 A restriction that does not work

One might leave row variables without levels and order the functors instead, by *how many* variables they bind. This was our first design. It stops the loop, but subtyping is no longer transitive: a functor that binds
few variables can be a subtype of one that binds many, which accepts components that the first refuses.

## Appendix B. The full language

### B.1 Syntax

```
Paths          p ::= x | p.l
Core types     T ::= p | int | b | T → T
Core terms     e ::= p | n | fun (x : T) ⇒ e | e e

Signatures     S ::= p | sig D̄ end | sig D̄; ..t end          t: a row variable, or a path to a row component
                   | [ρ # L, …] (X : S) → S
                   | S + S | S − p | S \\ S | S // S | S \/ S
                   | S with D̄ | S where type p = T | S where row p = S
Declarations   D ::= val l : T | type l | type l = T | structure l : S | signature l = S
                   | row l # L | row l = S | include S

Modules        M ::= p | struct B̄ end | functor [ρ # L, …] (X : S) ⇒ M | p p | M :> S
                   | M + M | M − p | M // M | M with B̄
Bindings       B ::= val l = e | type l = T | structure l = M | signature l = S
                   | row l = S | include M
```
*Figure 6. Source syntax.*

Functors are components like structures, and `functor F …` stands for `structure F = functor …`. The examples in the text also apply functors to modules
that are not paths; such a program stands for one that names them first.

### B.2 Signatures

`Γ ⊢ S ⇝ Ξ` elaborates a signature to a semantic one. Each declaration gives an abstract signature with one field:

```
val l : T          {l : [τ]}                 structure l : S     ∃κ̄. {l : Σ}       if S ⇝ ∃κ̄. Σ
type l             ∃α. {l : [= α]}           signature l = S     {l : [= Ξ]}        if S ⇝ Ξ
type l = T         {l : [= τ]}               include S           Ξ                  if S ⇝ Ξ
row l # L          ∃ρ # L. {l : [= ..ρ]}     row l = S           {l : [= r]}        if S ⇝ {r}
```
*Figure 7. Declarations.*

**Sequences.** `sig D₁ … Dₙ end` elaborates its declarations from left to right, each in the scope of the earlier ones. The quantifiers are collected
in front, and the fields are put together as by `+`: labels must be distinct, and at most one part may have a tail, which must lack the other
labels. (An `include` can bring a tail.)

**Tails.** In `sig D̄; ..t end`, `t` is a row variable of an enclosing functor, or a path to a row component. In the second case the component must be a
single variable, `[= ..ρ]`, and the tail is that `ρ`. So the signature in `SERVER` can refer to `internal` while it is abstract. The tail must lack the labels
of `D̄`.

**Functor signatures.** `[ρ̄ # L̄] (X : S₁) → S₂` elaborates `S₁` to `∃κ̄. Σ`, then `S₂` to `Ξ` with `X : Σ` in scope, and gives `∀κ̄ρ̄. Σ → Ξ`. Every `ρ`
must be rooted in `Σ`.

**Transparency.** `S where type p = T` requires that `p` is an abstract type of `S`, a component `[= α]` with `α` bound by the quantifier of `S`. It replaces `α` by
`τ` everywhere and removes it from the quantifier. `S where row p = S'` does the same for a component `[= ..ρ]`. The row of `S'` must be plain and
lack what `ρ` lacks.

### B.3 Operations

All operations work on the fields and tails of two signatures whose quantifiers have been put side by side.

| | Result | Condition |
|---|---|---|
| `Ξ₁ + Ξ₂` | all fields | disjoint labels; at most one tail, lacking the other side's labels |
| `Ξ₁ // Ξ₂` | the fields of `Ξ₁`, and those of `Ξ₂` that `Ξ₁` does not name | at most one tail, lacking the labels taken from the other side |
| `Ξ − p` | `Ξ` without the component at `p` | `p` names a component |
| `Ξ₁ \\ Ξ₂` | the fields of `Ξ₁` that `Ξ₂` does not name | a tail of `Ξ₂` must be the tail of `Ξ₁`, and is then removed |

A component that is only in a tail cannot be removed, since it has no name. For the tail of the right operand of `//` the condition is stronger than the table says: it
must lack *all* labels of `Ξ₁`, also those that `Ξ₂` names itself.

**Clean-up.** After `−`, `\\`, `//` and `with`, variables that no longer occur are dropped from the quantifier. (For `with` on modules, only row variables are, as in structures.) If a row variable still occurs but is no longer rooted, the
operation is undefined: its row could not be found by matching. For example, `SERVER − internal − H` is an error, because `internal` still occurs in
`Register`, and `SERVER − internal` is not, because its row is also the tail of `H`.

**Theorem B.1.** On well-formed signatures the operations give well-formed signatures, when they are defined. `Ξ₁ + Ξ₂` is a subtype of `Ξ₁` and of `Ξ₂`, and `Ξ₁ // Ξ₂` of
`Ξ₁`. `Ξ` is a subtype of `Ξ − p`, and `Ξ₁` of `Ξ₁ \\ Ξ₂`.

**`with`.** `S with D̄` elaborates `D̄` in the scope of the components of `S`, and lets new declarations replace old ones. It differs from `//` in that `D̄` can refer to
`S`. It differs from `where` in that nothing else changes: if `S` is `sig type t; val f : t → t end`, then `S with type t = int` has `t : [= int]`, but `f` still
has its old type, for a type that has lost its name.

**Join.** `S₁ \/ S₂` has the components of both, where shared abstract types and hidden rows are identified. We do not need it in this paper, and refer to the Lean development.

### B.4 Modules

A structure elaborates like a signature, with two differences. A later binding may replace an earlier one with the same label. And a type variable that no longer occurs
stays in the quantifier, as in F-ing, while a row variable is dropped.

* `structure l = M` requires that `M` is a structure or a functor. A path to a single value or type is not a module.
* `row l = S` binds the row of `S`, which must not be abstract (Figure 3).
* `include M` adds the components of `M`, with its tail, if it has one.
* A path looks up a component, also through nested tails. It fails for a component of which only the row variable is known.

`M − p` and `M with B̄` are as for signatures, up to the clean-up of `with`.

## References

* M. V. Aponte. *Extending record typing to type parametric modules with sharing.* POPL 1993, 465–478.
* X. Bi, B. C. d. S. Oliveira, T. Schrijvers. *The essence of nested composition.* ECOOP 2018, LIPIcs 109, 22.
* C. Blaudeau. *Retrofitting and strengthening the ML module system.* PhD thesis, Université Paris Cité, 2024.
* C. Blaudeau, D. Rémy, G. Radanne. *Fulfilling OCaml modules with transparency.* Proc. ACM Program. Lang. 8 (OOPSLA1), 2024, 194–222.
* A. Chlipala. *Ur: statically-typed metaprogramming with type-level record computation.* PLDI 2010, 122–133.
* K. Crary. *Modules, abstraction, and parametric polymorphism.* POPL 2017, 100–113.
* D. Dreyer, A. Rossberg. *Mixin' up the ML module system.* ICFP 2008, 307–320.
* K. Fisher, J. C. Mitchell. *On the relationship between classes, objects, and data abstraction.* Theory and Practice of Object Systems 4(1), 1998, 3–25.
* J. Garrigue. *Private row types: abstracting the unnamed.* APLAS 2006, LNCS 4279, 44–60.
* B. Gaster, M. Jones. *A polymorphic type system for extensible records and variants.* Technical report NOTTCS-TR-96-3, University of Nottingham, 1996.
* R. Harper, M. Lillibridge. *A type-theoretic approach to higher-order modules with sharing.* POPL 1994, 123–137.
* R. Harper, B. Pierce. *A record calculus based on symmetric concatenation.* POPL 1991, 131–142.
* J. Hu, O. Lhoták. *Undecidability of D<: and its decidable fragments.* Proc. ACM Program. Lang. 4 (POPL), 2020, article 9.
* A. Hubers, J. G. Morris. *Generic programming with extensible data types; or, making ad hoc extensible data types less ad hoc.* Proc. ACM Program. Lang. 7 (ICFP), 2023, 356–384.
* M. Lillibridge. *Translucent sums: a foundation for higher-order module systems.* PhD thesis, Carnegie Mellon University, 1997 (CMU-CS-97-122).
* J. Mackay, A. Potanin, J. Aldrich, L. Groves. *Syntactically restricting bounded polymorphism for decidable subtyping.* APLAS 2020, LNCS 12470, 125–144. [2020a]
* J. Mackay, A. Potanin, J. Aldrich, L. Groves. *Decidable subtyping for path dependent types.* Proc. ACM Program. Lang. 4 (POPL), 2020, article 66. [2020b]
* H. Makholm, J. B. Wells. *Type inference, principal typings, and let-polymorphism for first-class mixin modules.* ICFP 2005, 156–167.
* J. G. Morris, J. McKinna. *Abstracting extensible data types: or, rows by any other name.* Proc. ACM Program. Lang. 3 (POPL), 2019, article 12.
* B. C. Pierce. *Bounded quantification is undecidable.* POPL 1992, 305–315.
* N. Ramsey, K. Fisher, P. Govereau. *An expressive language of signatures.* ICFP 2005, 27–40.
* D. Rémy. *Type checking records and variants in a natural extension of ML.* POPL 1989, 77–88.
* J. C. Reynolds. *Types, abstraction and parametric polymorphism.* Information Processing 83, 513–523.
* [RFC] *include functor.* Proposal for Jane Street's OCaml, `github.com/ccasin/RFCs`.
* A. Rossberg. *1ML – core and modules united.* Journal of Functional Programming 28, 2018, e22.
* A. Rossberg, D. Dreyer. *Mixin' up the ML module system.* ACM Transactions on Programming Languages and Systems 35(1), 2013, 1–84.
* A. Rossberg, C. Russo, D. Dreyer. *F-ing modules.* Journal of Functional Programming 24(5), 2014, 529–607.
* C. Russo. *Types for modules.* PhD thesis, University of Edinburgh, 1998 (ECS-LFCS-98-389).
* Z. Shao. *Transparent modules with fully syntactic signatures.* ICFP 1999, 220–232.
* A. Takikawa, T. S. Strickland, C. Dimoulas, S. Tobin-Hochstadt, M. Felleisen. *Gradual typing for first-class classes.* OOPSLA 2012, 793–810.
* W. Tang, D. Hillerström, J. McKinna, M. Steuwer, O. Dardha, R. Fu, S. Lindley. *Structural subtyping as parametric polymorphism.* Proc. ACM Program. Lang. 7 (OOPSLA2), 2023, 1093–1121.
* M. Wand. *Complete type inference for simple objects.* LICS 1987, 37–44.
* N. Xie, B. C. d. S. Oliveira, X. Bi, T. Schrijvers. *Row and bounded polymorphism via disjoint polymorphism.* ECOOP 2020, LIPIcs 166, 27.
