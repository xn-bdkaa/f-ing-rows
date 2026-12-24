# Appendix B, first draft: the full language

*2026-12-24. Written from the Lean definitions. It completes §3.3, which shows only the rules in which rows play a part.*

---

## B. The full language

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

**Clean-up.** After `−`, `\\`, `//` and `with`, variables that no longer occur are dropped from the quantifier. If a row variable still occurs but is no longer rooted, the
operation is undefined: its row could not be found by matching. For example, `SERVER − internal − H` is an error, because `internal` still occurs in
`Register`, and `SERVER − internal` is not, because its row is also the tail of `H`.

**Theorem B.1.** On well-formed signatures the operations give well-formed signatures, when they are defined. `Ξ₁ + Ξ₂` is a subtype of `Ξ₁` and of `Ξ₂`, and `Ξ₁ // Ξ₂` of
`Ξ₁`. `Ξ` is a subtype of `Ξ − p`, and `Ξ₁` of `Ξ₁ \\ Ξ₂`.

**`with`.** `S with D̄` elaborates `D̄` in the scope of the components of `S`, and lets new declarations replace old ones. It differs from `//` in that `D̄` can refer to
`S`. It differs from `where` in that nothing else changes: if `S` is `sig type t; val f : t → t end`, then `S with type t = int` has `t : [= int]`, but `f` still
has its old type, for a type that has lost its name.

**Join.** `S₁ \/ S₂` has the components of both, where shared components are joined and shared abstract types and hidden rows are identified. Without
hidden rows it is the greatest lower bound. We do not need it in this paper, and refer to the Lean development.

### B.4 Modules

A structure elaborates like a signature, with two differences. A later binding may replace an earlier one with the same label. And a type variable that no longer occurs
stays in the quantifier, as in F-ing, while a row variable is dropped.

* `structure l = M` requires that `M` is a structure or a functor. A path to a single value or type is not a module.
* `row l = S` binds the row of `S`, which must not be abstract (Figure 3).
* `include M` adds the components of `M`, with its tail, if it has one.
* A path looks up a component, also through nested tails. It fails for a component of which only the row variable is known.

`M − p` and `M with B̄` are as for signatures.

---

## Notes for authors

| Here | Lean |
|---|---|
| Fig. 6 | `SigE2`, `DeclE2`, `ModE2`, `BindE2` (`Source2.lean`) |
| Fig. 7, sequences, tails, `where` | `elabD2`, `elabDs2`, `seqRow`, `Cx.tailIdx`, `elabS2` |
| Operations | `ASig2.ext`, `ASig2.override`, `ASig2.remove`, `ASig2.diff` (`Ops2.lean`) |
| Clean-up | `ASig2.close`; the example: `Source2Tests.lean`, "removing components" |
| Theorem B.1 | `ASig2.ext_sub`, `ASig2.override_sub`, `ASig2.remove_sub`, `ASig2.diff_sub` |
| Join | `ASig2.joinB`, `ASig2.join_glb` |
| Modules | `DeclM`, `DeclB`, `DeclBs` (`Decl2.lean`); `Sig2.atomic` |

* The concrete syntax is for the paper. Lean has abstract syntax only.
* Results of `with` and `where row` on signatures are put into normal form in Lean. No rule depends on it.
