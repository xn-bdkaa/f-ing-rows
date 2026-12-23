import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "Calculus" =>

# Signatures

```
Ξ ::= ∃κ̄. Σ                    abstract signatures
Σ ::= [τ]                      values
    | [= τ] | [= Ξ] | [= r]    type, signature and row components
    | { r }                    structures
    | ∀κ̄. Σ → Ξ                functors
r ::= ∅ | l : Σ, r | ..ρ       rows, which may end in a row variable
κ ::= type | row # L           types, and rows lacking the labels L
```

As in F-ing, abstract types and rows are bound outside, by `∃` or `∀`, and fields do not depend on
each other.

:::more "Well-formed signatures"
- A record has distinct labels, and its tail lacks them.
- Every row binder is _rooted_: it is the tail of a record or a row component, reached through
  records. This is how matching finds rows.
- A type binder in a signature written by the user need not be rooted: `∃α. { f : [α → α] }`.
:::

# Subtyping

```
{r₁} ≤ {r₂}           if each field of r₂ is in r₁, at a subtype,
                      and r₂ has no tail, or the tail of r₁
[= r₁] ≤ [= r₂]       if {r₁} ≤ {r₂} and {r₂} ≤ {r₁}
[= Ξ₁] ≤ [= Ξ₂]       if Ξ₁ ≤ Ξ₂ and Ξ₂ ≤ Ξ₁

∀κ̄. Σ → Ξ  ≤  ∀κ̄'. Σ' → Ξ'
                      if Σ' ≤ Σ and Ξ ≤ Ξ', for some choice of κ̄
∃κ̄. Σ  ≤  ∃κ̄'. Σ'
                      if Σ ≤ Σ', for some choice of κ̄'
```

A row chosen for `ρ` must be well-formed, lack `ρ`'s labels, and respect its level.

:::more "Levels"
A row variable has a level, 0 unless annotated. A row fits a variable of level `i` when everything
in it is at level `i` or below. A row variable counts with its own level, and a functor or `∃` that
binds a row of level `j` counts as `j + 1`. This is the idea of predicative universes, applied to
rows. Application does not check levels.
:::

:::more "How the checker finds the types and rows"
- *Rows:* first the exact remainder, the fields that the other side does not name. If that fails, the
  largest row its bounds allow. If that fails too, a row between the bounds, field by field.
- *Types:* by looking up the type component. A type without a name is found by unification.

Every choice is checked again, so a wrong guess can only reject a program.
:::

# Modules

```
M ::= p | struct B̄ end
    | functor [ρ # L] (X : S) ⇒ M | p₁ p₂ | M :> S
    | M + M | M − p | M // M | M with B̄
```

*Application* takes the exact remainder of the argument for each row, and requires that every type
the result mentions is determined by the argument. *Sealing* chooses types and rows once and hides
them: each sealing makes fresh ones.

# Elaboration

Modules become System F terms, and signatures become types. A record's tail becomes a nested record
under a reserved label, and a row variable becomes an ordinary type variable.

Subtyping becomes a function that _rebuilds_ the record with exactly the fields of the larger
signature. So a module has at run time the fields its signature says, and nothing hidden can clash
with a component added later. This is what makes rows sound next to width subtyping.

:::more "The normal form"
`nf` drops unused binders, orders the rest by first use, sorts fields and flattens tails. Two
well-formed signatures are subtypes of each other exactly when their normal forms are equal.
:::

The full rules are in
[layer2-spec.md](https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/layer2-spec.md).
