# Section 3, first draft: the system

*2026-12-24. Follows `paper-examples.md`. Written from the Lean definitions; the table at the end pairs each figure with its
definition. The worked example in §3.5 is the elaborator's output, simplified.*

---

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

**Theorem 3.1.** Subtyping is transitive and stable under substitutions that respect kinds.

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
lacks a label of `r`, it is undefined. So application never chooses. If `ρ` occurs a second time, the premise `Σ₂ ≤ δΣ` checks that
occurrence. The rule does not ask that the remainder is plain. That is why `Timed` can be applied to a handler that carries
middleware (§2.5).

The last premise is about types. A type is *determined* by `Σ` if it occurs there in a value or type component that is reached
through structures. If the result mentioned another type, different choices would give different results, and we reject the
application.

**Theorem 3.2.** If the subtyping in the rules uses exact remainders throughout, a module has at most one signature.

**Sealing** is where rows are chosen freely. The module's signature must be below `Ξ'`, for some choice of rows, and the result is
`Ξ'` itself, in which they are bound by `∃` and no longer visible.

**Operations.** `Ξ₁ + Ξ₂` and `Ξ₁ // Ξ₂` first put the two quantifiers together, renaming as needed, and then combine the two rows
of fields. For `+` the labels must be disjoint. For `//` the fields of `Ξ₁` win. *At most one of the two rows may have a tail*, and that
tail must lack the labels that come from the other side. With two unknown rests we could not exclude a clash. For `//` this
asks more than it may seem: in `struct val serve = … end // H`, the tail `ρ` of `H` must lack `serve`, which it does because `H` has a
`serve` itself. After `//`, variables that no longer occur are
dropped from the quantifier, and the row variables that stay must still be rooted; otherwise the operation is undefined.

**Theorem 3.3.** If `Γ ⊢ M : Ξ` and `Γ` is well-formed, then `Ξ` is well-formed.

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
would still be there at run time and could clash with one that is added later [Takikawa et al.]. Here a clash is impossible,
and rows and width subtyping can live together.

**Theorem 3.4 (elaboration).** If the elaborator accepts a closed module `M` with signature `Ξ` and term `e`, then `e : ⟦Ξ⟧` in System F, and
`Γ ⊢ M : Ξ` is derivable by the rules above.

**Theorem 3.5 (representation).** A closed value of type `⟦∃κ̄. Σ⟧` is a package whose record has exactly the fields of `Σ`, in
substructures too, and at each tail a value of the type that was chosen for it.

We state 3.4 for the elaborator because that is the function we have verified. The other direction, that it accepts what the
rules derive, holds with limits, in §6.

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

---

## Notes for authors

**Figures and definitions**

| Here | Lean |
|---|---|
| Fig. 1, flat view, well-formedness | `Syntax2.lean`: `Sig2`, `Row2.fields`, `Row2.tailVar`, `Sig2.WF`, `Sig2.RootsAll` |
| `δ : κ̄` | `Subst2.WitSpec` (`SubW.lean`), `Tail2.FitsK` (`Wf2.lean`) |
| Fig. 2 | `SubWH`, `ASubWH`; Theorem 3.1: `SubW.trans`, `SubW.subst` |
| Fig. 3 | `DeclM`, `DeclB` with `wfRel` (`Decl2.lean`, `SubWSound.lean`); remainder: `rowWit`, `Row2.rem`; "determines": `Sig2.detVars` |
| Theorems 3.2, 3.3 | `DeclM.det` (for `exactRel`), `DeclM.ok` |
| Operations | `ASig2.ext`, `ASig2.override`, `ASig2.close` |
| Fig. 4 | `Sig2.tr` (`Translate2.lean`); substitution: `Sig2.tr_subst` |
| Theorem 3.4 | `elabModule_typed`, `elabModule_declW` |
| Theorem 3.5 | `representation2`; for elaborated modules `elab_representation2` |

**Simplified in the text**
* Lean has levels: kinds `row_i L`, and "level at most `i`" for "plain". The text is the case where every level is 0 (Appendix A).
* Lean uses de Bruijn indices, and one list for the variables of a binder. In (M-Fct) the order is `κ̄, ρ̄`.
* In Lean, (M-App) also asks that the signatures involved are well-kinded, which holds whenever the context is.
* Signatures of modules are abstract; a module without abstract types has `∃. Σ`, printed here as `Σ`. The elaborator's terms have the
  corresponding empty packages, left out in §3.5.
* `with`, `−`, `\\`, `where`, `\/` and the elaboration `S ⇝ Ξ` are in Appendix B (`paper-appendix.md`).

**To decide**
* The paper says System F. F-ing and our title-page sentence say Fω. F suffices because all variables have the base kind; type
  components with parameters would need Fω.
* Length: about 1,500 words and four figures, for four planned pages.
