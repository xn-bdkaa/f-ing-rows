# Layer 1, final step: elaboration soundness (E1) and representation (I1)

Status: done (2026-12-10); see `layer1-spec.md` §9. Spec: `layer1-spec.md` §6–§8.

## Decisions

1. **Target: System F with n-ary `∀`/`∃`, exact records and the core types.** Every binder
   of the fragment has kind Ω and functors are generative, so no higher kinds occur. This is
   Fω restricted to kind Ω. Type quantifiers range over core types `Ty` (all witnesses of
   the fragment are core types), so type substitution reuses `Subst := Nat → Ty`.
2. **Typing is an executable checker** `infer : List FTy → Tm → Option FTy` on fully
   annotated (Church-style) terms. E1 states `infer ⟦Γ⟧ e = some ⟦Ξ⟧`; tests can `#guard` it.
   Kinding (scoping of type variables) is not checked; out-of-scope type variables behave as
   opaque constants, which does not affect type safety.
3. **I1 via canonical forms**: a closed value whose type is a translated structure signature
   is a record with exactly that signature's labels. Full type safety of the target is an
   optional follow-up.
4. **Minimal core language**: variables, integer literals, `λ`, application, projection.

## Simplifications

* Record types are exact label lists (no record subtyping, no permutation rule). Field
  reordering by `nf` is done by a coercion term.
* **One coercion generator** `coe Σ Σ'` covers matching, sealing, functor application and
  `nf` repacking. Witnesses at `∃`/`∀` nodes come from the matcher `ASig.matchG` (M1).
  Its typing lemma (C1) needs no subtyping proof: `coe a b = some f` implies
  `infer Γ f = some (⟦a⟧ → ⟦b⟧)`. Completeness (`Sub a b` implies `coe` succeeds) is separate
  and uses M1.

## Encoding `⟦·⟧ : Sig → FTy`

    ⟦[τ]⟧          = τ
    ⟦[= τ]⟧        = τ → {}
    ⟦[= Ξ]⟧        = ⟦Ξ⟧ → {}
    ⟦{l : Σ, …}⟧   = {l : ⟦Σ⟧, …}          (same order)
    ⟦∀n.Σ → Ξ⟧     = ∀n. ⟦Σ⟧ → ⟦Ξ⟧
    ⟦∃n.Σ⟧         = ∃n. ⟦Σ⟧

Core types contain no records, so `[τ]` and `[= τ]` never collide.

## Steps (one commit each)

| Step | Contents | Key lemma(s) |
|---|---|---|
| 6a | `FTy`, `Tm`, type substitution and shifting, `infer` | `infer` stable under type substitution and weakening |
| 6b | `⟦·⟧`; term-level `restrict`, `concat`, `remove_p` | `⟦Σ.subst σ⟧ = ⟦Σ⟧.subst σ`; row operations commute with `⟦·⟧` |
| 6c | `coe`, `coeA` | C1 (typing); completeness from `Sub` via M1 |
| 6d | source language, `elabS`, `elabM`, tests | executable |
| 6e | E1 | `elabM Γ M = some (Ξ, e) → infer ⟦Γ⟧ e = some ⟦Ξ⟧` |
| 6f | values, canonical forms, I1; docs | I1 |

## Risks

* De Bruijn bookkeeping for nested `unpack n`. Mitigation: n-ary `pack`/`unpack` aligned with
  `ASig.ex n`, and the prefix-layout lemmas already proved for the join.
* The functor case of `coe` (instantiate the source `∀` with witnesses, re-pack the codomain).
