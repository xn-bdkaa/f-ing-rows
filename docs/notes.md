# Notes for later (2026-12-10)

Where the project stands, how to work on it, and what is open. Details of each result are in
`layer1-spec.md` §9; the design is in `design.md`; Layer 2 is in `layer2.md`. The roadmap
(aims, research targets, milestones) is in `roadmap.md`; settled vs. open questions are in
`design.md` §8.

## State

**Layer 1 is fully formalized** (about 9,300 lines of Lean, no `sorry`, standard axioms only):

* signature level: W1–W3, O1, subtyping metatheory (`Sub.subst`, `Sub.trans`, `Sub.inj`),
  J1–J3 (J3 restated), N1, M1, for all well-formed kind-Ω signatures;
* elaboration: E1 (`ElabSound.lean`) and I1 (`Representation.lean`) for the source language of
  `Source.lean`, into System F at kind Ω (`Target.lean`).

**Layer 2 (row polymorphism): specified and prototyped, not yet in Lean** (see the handoff at the end). Decisions in `layer2.md` §9 are grouped into tiers; Tier 1 is decided: D1 (exact remainder), D3 (abstract rows
`∃ρ` alongside `∀ρ`), D4 (one tail per record), D7 (row components, option (c)), D8 (functor-subtyping witnesses
solved from bounds; found by the prototype). D6 is decided
(plain Fω, following F-ing), and so is D6′ (lazy flattening). D2, D5 deferred (tier 3). The precise
rules are in `layer2-spec.md` (draft, 2026-12-11). `layer2.md` §11
checks every F-ing type mechanism for its row counterpart.

## Building

    export PATH=/home/evgenii/Code/lean-projects/lean4/build/release/stage1/bin:$PATH
    lake build                                            # everything
    LEAN_PATH=$PWD/.lake/build/lib/lean lean RowModules/X.lean   # one file (deps must be built)

The project website is a separate Lake package in `site/` (Verso); see `site/README.md`. The
built HTML is committed in `site/_site/` and published by `.github/workflows/pages.yml`.

Version control is jj (colocated with git). One commit per step; `main` is moved by hand
(`jj bookmark set main -r @-`). Nothing has been pushed. No attribution lines in commits.

## File map (dependency order)

| File | Contents |
|---|---|
| `Syntax`, `Subst`, `Sub` | semantic signatures (de Bruijn), substitution, F-ing subtyping with explicit witnesses |
| `Rows`, `Join`, `Layer1Facts` | row operations, `nf`, join; W1–W3, O1 |
| `UnifyFacts`, `JoinFacts`, `JoinGen` | unification; J1–J3 |
| `Matching`, `MatchGen`, `MatchGenSound`, `MatchGenComplete` | first-order matcher; general matcher `ASig.matchG` (M1) |
| `NormalForm`, `NormalFormGen`, `NormalFormN1`, `Metatheory` | `nf` facts, N1, `Sub.trans`/`Sub.inj` |
| `Target` | System F at kind Ω: `FTy`, `Tm`, `Tm.infer`, typing-rule lemmas; witnesses are any `FTy` (`FSubst`, `fsubst`), with `infer_tappT`/`infer_packT` for core-type witnesses; `infer_tsubst`, `infer_wk` |
| `Translate` | `Sig.tr` (= ⟦·⟧), `Tm.select`, `Tm.updateRec`, `Tm.removePath` |
| `Coerce` | `coe`/`coeA`/`coeF`; `coe_typed` (C1), `coe_complete` |
| `Source` | source syntax, `Env`, `elabS`, `elabM`; tests in `SourceTests` |
| `ElabSound` | E1 |
| `Representation` | values, canonical forms, I1 |
| `Proto` | independent named-variable prototype, used only to cross-check in tests |
| `ProtoRows`, `ProtoRowsTests`, `ProtoRowsCoverage`, `ProtoRowsLaws` | Layer 2 stage 2a prototype (named variables): matching with exact remainder, subtyping with tails; `layer2.md` §7 examples and per-branch tests and small-scope law checks as `#guard`s; plan in `prototype-plan.md`, inventory check `scripts/check-coverage.py` |

## Things worth remembering

* **Functor witnesses need the codomain.** For `∀n.Σ→Ξ ≤ ∀m.Σ'→Ξ'`, the domain alone can leave
  a `∀` variable free that the codomain constrains. `coe` solves both at once by encoding the
  problem as one `matchG` call (`fctProbSrc`/`fctProbTgt`; `flipField` flips the codomain's
  variance). The same issue is behind J3's restatement and M1's non-unique witnesses.
* **Shared functor components in a join are checked, not unified** (unifying breaks J2; the
  counterexample is in `layer1-spec.md` §4 and `JoinTests`).
* **`nf` is a coercion at the term level**: it reorders fields and quantifiers.
* **E1 has no well-formedness hypothesis**: term-level row operations check each projected field
  and elaboration fails otherwise.
* **`coe` short-circuits on syntactic equality** (`Sig.beq`), which keeps terms small and the
  identity cases trivial.
* `matchG_sound'` states the subtyping *with the returned witnesses*; use it, not the `ASub`
  version, when the witnesses matter.

## Known gaps (Layer 1)

* **Kinding is not checked** in the target: out-of-scope type variables act as constants.
  Adding it needs "witnesses from `matchG` are in scope" (the matcher already checks scopes;
  this would mean proving it).
* **No subject reduction for the target.** I1 is proved for every *value of the elaborated
  type*. Closing this means a small-step semantics for `Tm` and progress/preservation
  (estimated ~800 lines; `infer_tsubst`/`infer_wk` already exist, term substitution does not).
* **No elaboration completeness.** E1 is soundness only. A completeness statement ("if the
  declarative rules give `M : Ξ`, `elabM` succeeds") needs a declarative judgement for modules;
  `coe_complete` is the main ingredient.
* The source language is a kernel: application takes paths; there are no `let`, signature
  bindings at the top level, or module-level join (by design, `layer1.md` §2.4).

## Lean gotchas met so far

* No Mathlib: no `tauto`, `by_contra` (use `Classical.byContradiction`), `omega` is fine.
* `induction` does not work on the mutual `Fields`; recurse by pattern matching instead.
* Well-founded definitions do not unfold by `rfl`: use `simp only [f]` / `rw [f]`.
* Mutual WF proofs: in `decreasing_by`, add `all_goals (try subst_vars)` and keep inversion
  equalities as named hypotheses.
* `simp` unfolds the `FCtx.shift` abbrev and breaks matching with hypotheses; prefer the
  `Tm.infer_*` rule lemmas over `simp [Tm.infer]` for nontrivial terms, and introduce contexts
  with `obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = … := ⟨_, rfl⟩` rather than `let`.
* `(FTy.ex n R).shift n` is only definitionally `ex n (R.subst …)`; rewrite with `FTy.shift_ex`.
* `Σ` is reserved; combining characters (`ρ̂`) are not valid identifiers.

## Handoff (2026-12-11): where to pick up

**Done this session.**
* **Layer 2 spec** (`layer2-spec.md`): stages 2a (`∀ρ`) and 2b (`∃ρ`, row components, row
  sharing). D6′ is decided (lazy flattening) and so is D8 (functor-subtyping witnesses solved
  from their bounds).
* **Prototype** (`ProtoRows*.lean`, plan in `prototype-plan.md`), covering both stages:
  * branch coverage: 348 branches (2a) and 85 (2b), checked by `scripts/check-coverage.py FILE`;
  * small-scope law checks: `ProtoRowsLaws.lean` (2a, with 137 functors) and the end of
    `ProtoRowsAbsTests.lean` (2b, with 51 abstract signatures).
* **Lean target:** type application and `pack` take `FTy` witnesses (`FSubst`,
  `Tm.infer_tsubst`). Layer 1 is unchanged via `infer_tappT`/`infer_packT`, and I1 is stronger.

**Decided after the handoff (2026-12-11).**
* The **D8 extension** is confirmed, option (a): (ex) and sealing use the same witness rule as
  (fct), and only application stays exact (`layer2.md` §9.1, D8, "Extension").
* The Lean syntax is **separate**: `Sig2`/`Fields2`/`ASig2` with an embedding of Layer 1. K1 is
  "the embedding commutes with each operation". Layer 1's proofs stay untouched.
* Still open, minor: `diff` with a closed left and an open right operand, and `override` with
  the same tail (`prototype-plan.md`, "Spec questions"). Both rejections are sound.

**Next: step 3, Lean syntax for both stages, then proofs** (order agreed with the user).

1. **Extend Layer 1's syntax, or add a separate Layer 2 syntax?** Decided: separate (above).
   * *Extend* `Sig`/`Fields`/`ASig` (`Syntax.lean`): new `Fields` tails, `fct` with row arity and
     lacks constraints, `∃ρ` on `ASig`, and `Sig.rcomp`. Every Layer 1 definition and proof
     (about 9,300 lines) then needs the new cases.
   * *Separate* `Sig2`/`Fields2`/`ASig2`, with an embedding of Layer 1. K1 (conservativity)
     becomes "the embedding commutes with each operation". Layer 1's proofs stay untouched, at
     the cost of duplicated definitions.
2. **Representation choices** (from `layer2-spec.md` §1, §6, §9). *Done 2026-12-11*
   (`Syntax2.lean`, `Subst2.lean`, `Translate2.lean`; see the next entry for what changed):
   * ~~row variables in their own de Bruijn index space~~ one index space for both kinds, with
     binders carrying kinds `ty | row L`;
   * tails `∅`, `..ρ` and `..(r)` (nested, from substitution);
   * the flat view `⌊r⌋` with access paths, and the reserved label `•` for a tail in the
     target;
   * the translation `⟦..ρ⟧ = {• : α_ρ}`, `⟦..(r)⟧ = {• : ⟦r⟧}`, `⟦[= r]⟧ = ⟦r⟧ → {}`, with
     row binders adding type binders `α_ρ`.
3. **Proof order** (`layer2-spec.md` §8):
   * T1 (the translation commutes with substitution); *done 2026-12-11*;
   * W4 (lacks and substitution); *done 2026-12-11* (`Wf2.lean`);
   * S1 (subtyping metatheory); *done 2026-12-11* (`Sub2.lean`);
   * M2/M4 (matching; witnesses from bounds); *M2 soundness and completeness (exact rule, first-order linear targets) done 2026-12-11* (`Match2.lean`, `Match2Complete.lean`);
   * W5 and C2; *W5 and C2 (typing) done 2026-12-11* (`Ops2.lean`, `Coerce2.lean`);
   * E2 and I2; *E2 for the kernel and I2 done 2026-12-11* (`Source2.lean`, `ElabSound2.lean`, `Representation2.lean`);
   * ~~K1~~ (superseded: Layer 1 is generalized, see the last section);
   * then stage 2b (S1, M2, J4, N2, E2, I2, K2 for `∃ρ`).
4. **Oracle (P5).** Write a converter from prototype signatures to the Lean syntax. Run the
   prototype tests (`ProtoRowsTests`, `ProtoRowsCoverage`, `ProtoRowsAbsTests`) against the
   formal functions, as `ProtoTests` does for Layer 1.

**Deliberately left out of the prototype.**
* P2.3: unification for unrooted type variables (Layer 1 already proves it).
* P2.4: `[= Ξ]` components.
* K1 against `Proto`: better proved in Lean.
* C10: functors whose results create fresh abstract rows.

**Other open lines** (independent of the above): type safety of the target (closes the I1
caveat, about 800 lines), kinding in `Tm.infer`, and `design.md` §8.2.

## Lean Layer 2 syntax (2026-12-11)

Files: `Syntax2.lean` (objects, flat view, lacks entailment, kinding `WK`, rooting, `WF`,
embedding of Layer 1), `Subst2.lean` (renaming, substitution, identity and extensionality, flat
view after substitution, embedding commutes with substitution), `Translate2.lean` (translation,
T1). About 720 lines, no `sorry`, standard axioms only.

**One index space, not two.** The handoff planned a separate de Bruijn space for row variables.
Instead, type and row variables share one space, and each binder carries a list of kinds
`Kind2 ::= ty | row L`; the lacks constraint of a row variable is its kind. Why:
* the translation is index-preserving, `∀ks ↦ ∀|ks|` and `ρ_i ↦ α_i`, with no interleaving map
  between two spaces and the target's single space;
* T1 is then a plain substitution lemma: `⟦Σ[σ]⟧ = ⟦Σ⟧[σ.toF Γ]` (`Sig2.tr_subst`), where
  `σ.toF Γ` reads each index's kind from Γ;
* one `lift` for both kinds; `P` is never out of sync with ρ̄.

The cost is a kinding judgement (`WK`: each `Ty.var i` has kind `ty`, each tail variable kind
`row _`), which T1 assumes. The spec's notation `∀ᾱ ρ̄. P ⇒ Σ → Ξ` is unchanged; the order of ᾱ
and ρ̄ in `ks` is free.

**Substitution.** `Subst2 = ⟨ty : Nat → Ty, row : Nat → Tail2⟩`. A tail `..ρ_j` becomes
`σ.row j`; instantiation (`Subst2.inst`) maps row binders to nested tails `..(r)`, so nesting
arises only there (D6′). Since a `Tail2` is either `..ρ` or `..(r)`, a substitution can never
flatten a row eagerly.

**K1 so far.** `Sig.emb_subst` (embedding commutes with substitution) and `Sig.tr_emb`
(translation agrees with Layer 1's).

## Decision: generalize Layer 1 into one calculus (2026-12-11)

Supersedes "separate syntax with K1 via an embedding", decided earlier the same day. Layer 1 is
Layer 2 with no row variables, so the end state is **one calculus**: Layer 2's definitions and
theorems, with Layer 1's results recovered as the row-free instances. There is then no second
system to be conservative over, so K1 is not a separate theorem, and `Sig.emb` becomes
unnecessary once the switch is complete.

**How.** One module at a time, Layer 1's Lean is generalized to `Sig2`, reusing its proof
structure. Each Layer 1 file stays until its generalized version builds, then it is deleted
(git keeps it). Where a theorem holds for rows only under a proviso, the general statement
carries the hypothesis, and it is trivially true for row-free signatures.

| Layer 1 (closed records) | Generalized (rows) | Proviso for rows |
|---|---|---|
| `Syntax`, `Subst`, `Translate` | `Syntax2`, `Subst2`, `Translate2`, `Wf2` (W4) *(done)* | well-kinded (T1); witnesses fit their lacks constraints (W4) |
| `Sub`: `Sub.subst`, `Sub.trans`, `Sub.inj` | S1 *(done: subst, trans, refl; `Sub.inj` not yet)* | substitution must respect lacks constraints |
| `Rows`: W1–W3, O1 | W5 *(done: remove, diff, ext, override; `with`/`where` not yet)*, O2 | lacks side conditions of §5.1 |
| `Unify`, `UnifyFacts` | type unification plus Rémy row unification (2b join) | |
| `Join`, `JoinFacts`, `JoinGen`: J1–J3 | join with row sharing *(J1 for stage 2a done; J2/J3 need `nf`; 2b row sharing not yet)* | J2 needs J4's proviso (rows only at positive tails); J3 Layer 1's functor caveat |
| `NormalForm*`: N1 | N2 | |
| `Matching`, `MatchGen*`: M1 | M2–M4 (exact remainder, witnesses from bounds) | |
| `Coerce`: C1 | C2 (nested tails) *(typing done; completeness not yet)* | well-kinded signatures |
| `Source`, `ElabSound`: E1 | E2 *(done except signature `join`/`where` and stage 2b declarations)* | |
| `Representation`: I1 | I2 *(done)* | |
| `Proto`, `ProtoTests` | `ProtoRows*` as the oracle (P5) | |

**Order.** W4, S1, M2/M4, W5/C2, E2/I2 as before, then the Layer 1 results not yet planned for
rows: unification completeness, J1–J3, N1/N2, match completeness. Stage 2b is not a separate
pass: the syntax already covers it, and each module is generalized for both stages at once.

**Docs.** The spec becomes the spec of one calculus; "Layer 1" and "Layer 2" remain as names of
fragments (row-free; with rows), and K1/K2 are read as "the row-free (resp. 2a) instance of each
theorem is Layer 1's (resp. 2a's)".

## S1 in Lean (2026-12-11)

`Sub2.lean` (with `Subst2Comp.lean` for composition and instantiation lemmas). Declarative
subtyping as in Layer 1: (fct) and (ex) take type and row witnesses as constructor arguments, and
each row witness must fit its lacks constraint (`WitFits`). The relation holds if *some*
witnesses work, which is exactly the declarative reading of D8; the algorithm's choice (exact
remainder first, else from bounds) belongs to M2/M4. The D8 non-transitivity was a property of
the *exact* rule; the declarative relation is transitive with no proviso.

Representation choices, each forced by a failed alternative:
* **Heights, and `refl` as a rule.** Layer 1's transitivity recursed on signature size, which
  type substitution preserves. Row substitution does not. So derivations carry a height, and
  substitution preserves it; transitivity is by induction on the sum of heights. A substitution
  adds the same fields to both sides of `{F₁, ..ρ} ≤ {F₂, ..ρ}`; relating them by an admissible
  reflexivity proof would raise the height, so `refl` is a rule.
* **Record fields by membership** in the flat view, not first-match lookup. Then neither
  reflexivity nor stability needs well-formedness; on well-formed rows it is Layer 1's lookup.
* **Row witnesses are tails** (`Nat → Tail2`): `..(r)` for a row, `..ρ'` for renaming, so the
  identity instantiation is literally the identity.
* **Instantiation shifts** the outer context (`Subst2.inst n m`), as Layer 1's `Subst.inst`.
* Substitutions need only respect lacks constraints (`Subst2.LOk`), not kinds or WF.

Layer 1's core-type lemmas (`Ty.subst_comp`, `Subst.lift_comp`) are imported from `UnifyFacts`;
move them to a core file when Layer 1 is retired.

## M2 in Lean: the checker and its soundness (2026-12-11)

`Match2.lean`: matching and algorithmic subtyping, as in the prototype. Witnesses are computed
in the source's context by lookup (types at their root; rows as the exact remainder at the first
root, component roots first; the first root is the lexicographically least path, which is the
prototype's depth-first order over sorted labels). The lacks check is decidable (`fitsB`), and
the final check is `subA`. Soundness: `subA_sound`, `asubA_sound`, `matchApp_sound`.

* **Fuel.** Row substitution makes signatures grow, so no size decreases across (fct); the
  checker takes fuel, and soundness holds for any fuel. Termination of the algorithm in general
  is open (the prototype is `partial`).
* **D8 as a parameter.** (fct) and (ex) try the exact remainder, then the witnesses a `Solver`
  proposes. Soundness holds for every solver, since the final check decides; so the bounds
  solver of §3 can be added (M4) without touching this proof. Application (`matchApp`) is exact
  only.
* **Not yet:** unrooted type variables that occur (Layer 1's `MatchGen` solves them by
  unification under binders); completeness for the exact rule (M2's third bullet).
* `Match2Tests.lean`: sanity `#guard`s (width, tails, Example 2, type lookup, D8's
  counterexample rejected by the exact rule, functor reflexivity).

**D8 solver (2026-12-11).** `Solve2.lean`: `d8Solver` collects upper bounds and required tails
(flipping polarity in functor domains, moving bounds out of binders and dropping those that
mention inner-bound variables), and solves each row with `glbS`/`lubS`. `sub2?` is the checker as
decided (exact remainder first, then the solver); `sub2?_sound` follows from `subA_sound`. The
solver is unverified by design (M4 is tested, not proved). Differences from the prototype, on
the stated gap only: polymorphic functors and row components have a glb only when syntactically
equal (no `nf` for Layer 2 in Lean yet). Tests: `F₃ ≤ F₄` now holds; the D8 extension's
`{H : {a, b}} ≤ ∃ρ # {a, b}. {H : {a, ..ρ}}`; Example 5 (M3) both ways; Example 4's exact
remainder.

**M2 completeness (2026-12-11).** `Match2Complete.lean`: `matchApp_complete`: if the argument is
a subtype of the domain instantiated with the exact-remainder witnesses, and they fit the lacks
constraints, application matching succeeds. Fragment: first-order targets (records, values,
type components) where each row variable is the tail of at most one record (`Sig2.Linear`): the
usual functor domain. Outside it, a second occurrence of ρ compares two parts of the *source*
(possibly functors), whose completeness is D8's (M4, tested, not proved). The proof goes through
a copy condition (`CopyOK`: the remainder fields substituted into the target are the source's
fields at that place), discharged from linearity via paths (`tail_witness_at`). Exactness
(C13): `Row2.rem_exact`. Still open in M2: type witnesses stated for the computed ones, not
"some τ̄" (they agree on occurring variables; Layer 1's `Sub.witness_unique` analog), and
unrooted type variables.

**Retiring Layer 1 (correction).** A Layer 1 file can be deleted only when nothing in Layer 1
still imports it. `Syntax`/`Subst`/`Sub` are imported by every later Layer 1 module (join,
normal form, matching, elaboration), so they go last, not first; retirement proceeds from the
top of the import graph (`Representation`, `ElabSound`, …) down, as each generalized result
lands.

**W5 (2026-12-11).** `Ops2.lean`: removal by path, difference, extension and override on open
records, with flat results, prefixes combined as in Layer 1 (`∃(ks₂ ++ ks₁)`), and the lacks side
conditions decided in the combined context. Each returns a well-formed signature; removal and
difference give supertypes, extension a subtype of both operands, override a subtype of its left
operand. Deviation until Layer 2 has `nf`: an `∃`-bound row left without a root makes the
operation fail (the spec has `nf` collect it when it no longer occurs). Not yet: `with`
(`where type`), O1's override-vs-where comparison. Tests: `Ops2Tests.lean`.

**C2 (2026-12-11).** `Coerce2.lean`: `coe2`/`coeR`/`coeA2` build target coercions, following the
checker (same fuel, same witnesses: `pickFct`/`pickEx` choose the exact remainder if it passes,
else the solver's). Records are rebuilt following the *target's* nesting; source fields are
reached by access paths (`•` steps, then the label), and the target's tail is the source's `•`
field at the end of its nesting, so nesting is invisible both ways. Functor witnesses are passed
as types (`⟦τ⟧`, `⟦r⟧`), and `Subst2.tapp_inst_tr` is T1 at the type-application level.
`coe2_typed`: every coercion has type `⟦Σ⟧ → ⟦Σ'⟧` in every target context, for well-kinded
signatures; `coe2` checks that witnesses are well-kinded (the exact ones always are), since T1
needs it. Not yet: completeness relative to the checker (Layer 1's `coe_complete`).

**E2, kernel (2026-12-11).** `Source2.lean`: the source language with open structure signatures
(`sig D̄ ; ..ρ end`), row-polymorphic functor signatures and functors (`[ρ̄ # L̄] (X : S)`),
application (exact remainder, `matchApp`) and sealing (`coeA2`: exact first, then D8's solver),
over a state `Cx` (kinds, names of row variables, environment). Paths go through nested tails by
access paths, so a field of a lazily nested remainder is reachable (`R.Y.c` in the tests).
`ElabSound2.lean`: `elabM2_sound`, every elaborated term has the translated signature. As in
Layer 1, no well-formedness hypothesis: elaboration checks well-kindedness (decidably) before
building a coercion. Layer 1's target-level helpers (`repack1`, `repack2`, `infer_pack0`) are
reused; they move to a shared file at retirement. Not yet (E2b): module-level `+ − // with`,
signature `join`/`with`/`where`, stage 2b declarations, `include` of open structures (the
"adds flush" functor of Example 2 needs it).

**I2 (2026-12-11).** `Representation2.lean`: `Shape2 σ Γ Σ v`: `v` has exactly the fields of
Σ's representation, with a `•` field exactly at each tail; at `..ρ_j` that field holds a value of
the witness type `σ j`, at `..(r)` it has `r`'s fields. `representation2`: every value of
`⟦∃ks.Σ⟧` is a package whose record has that shape under its witnesses. `tail_row_witness`: when
a witness type is a row translation `⟦r⟧`, the tail value has `r`'s fields, so no field hides in a
tail unaccounted for. `elab_representation2` combines it with E2.

**E2b (2026-12-11).** Module-level `+`, `−`, `//`, `with`; signature `with`; `include` of open
signatures and structures (binding and declaration sequences carry a tail; at most one, and it
must lack the other part's labels). One record builder, `Tm.buildR`, replaces Layer 1's
`select`/`concat`/`updateRec`: fields by access path from the first source that has them,
optional replacements, the tail from its source, nested tails rebuilt; `Tm.infer_buildR` types
it. Example 2's "adds `flush`" functor now elaborates, and its rejection of an argument that
already has `flush` comes from the lacks check, as the spec intends. `with` is not normalised
(Layer 2 has no `nf` in Lean yet). Remaining for E2: signature `join` and `where` (they need the
join and `whereType` for Layer 2), and stage 2b declarations.

**Join, stage 2a (2026-12-11).** `Join2.lean`: the meet of flat views with rigid tails (§5.2's
table, lacks checked), type equations solved by Layer 1's `unify` (core types are unchanged),
prefixes combined as in `ext`. J1 (`ASig2.join_sub`): the join is below both operands. Layer 1
compares shared `[= Ξ]` components and functors through normal forms; until Layer 2 has `nf`,
they must be syntactically equal (functors after `θ`), which keeps J1 and makes the join stricter.
**Dependency found:** J2/J3 and the full join need `nf` first, so the order is now `nf` (N2),
then J2/J3, then 2b row sharing. Signature `join` elaborates (`SigE2.join`).

## Handoff (2026-12-11, second): where to pick up

**Lean Layer 2 so far** (all build, no `sorry`, standard axioms only): `Syntax2`, `Subst2`,
`Subst2Comp`, `Translate2` (T1), `Wf2` (W4), `Sub2` (S1), `Match2` + `Match2Complete` (M2 sound;
complete for first-order linear targets), `Solve2` (D8 solver, unverified by design), `Ops2` (W5),
`Coerce2` (C2 typing), `Source2` + `ElabSound2` (E2 incl. module `+ − // with`, open `include`,
signature `with`, `join`), `Representation2` (I2), `Join2` (stage 2a join, J1). Tests:
`Match2Tests`, `Ops2Tests`, `Coerce2Tests`, `Source2Tests`.

**Next: N2, the normal form for Layer 2** (spec §5.3, §8 N2). Then J2/J3 (the join compares shared
`[= Ξ]`/functor components through `nf`; `Join2` currently uses syntactic equality), then 2b row
sharing (Rémy row unification, spec §5.2), then the smaller items below.
* Model: Layer 1's `NormalForm.lean` (sorted labels, canonical prefix order), `NormalFormGen`,
  `NormalFormN1` (N1: equivalent signatures have equal normal forms). Layer 2 adds: flattening
  (`flat(r)`), collapsing inert rows (only positive tail occurrences for ∃; domain-positive or
  codomain-negative for ∀), canonical row binder order. The prototype's `nf` (`ProtoRows.lean`:
  `nfCore`, `canon`, `inertRow`, `collapse`; `ProtoRowsAbs.lean`: `RSig.nf`) is the reference.
* Uses of `nf` waiting for it: `with` results (`Source2`), `Ops2`'s rooting check (unused ∃-rows
  should be collected, not rejected), `Join2`'s component comparison, the D8 solver's glb of
  polymorphic functors.

**Smaller open items:** `Sub.inj` for Layer 2; unrooted type variables in matching (Layer 1's
`MatchGen`); `coe2` completeness w.r.t. `subA`; signature `where`/`whereType`; stage 2b
declarations (`row r # L`, `row r = S`, `where row`); P5 oracle (convert prototype signatures,
run `ProtoRows*` tests against `subA`/`asubA`/ops).

**Retiring Layer 1:** move the shared target-level helpers (`Value`, canonical forms,
`repack1/2`, `Tm.under`, `infer_pack0`, `FTy.shift_shift`) and core-type lemmas (`Ty.subst_comp`,
`Subst.lift_comp`, `unify` + `UnifyFacts`) into common files, then delete Layer 1 files from the
top of the import graph down.

**Conventions:** jj, one commit per step, `jj bookmark set main -r @-`, no attribution lines, no
push. After each step: spec §9 table, this file, roadmap/site (`site/`, rebuild `_site`), memory.

## N2, parts 1–2: the normal form with rows (Lean, 2026-12-11)

`NormalForm2.lean` defines `Sig2.nf`/`ASig2.nf` bottom-up, following spec §5.3:
* records are rebuilt from their flat view, fields normalised and insertion-sorted by label;
* at a binder (`∃ks` or `∀ks`), one substitution `canon2 n order`, then flattening. `order` lists
  the kept binders: types (rooted, then by occurrence, domain before codomain), then rows
  (component roots, tail roots, then occurrence), minus the inert rows. A kept variable goes to
  its position; a dropped row to `..(∅)`; a dropped type variable to `int` (it does not occur);
  outer variables move down. Label sets are sorted without duplicates (`Kind2.norm`).
* Inert rows are decided by `Sig2.pol P d` (every tail occurrence of a variable of `P` is at a
  position of direction `d`; functor domains flip `d`; `[= Ξ]` and `[= r]` admit none). Each
  candidate is checked alone and the set is checked again as a whole, falling back to none, so
  the proof never needs closure of `pol` under unions. A candidate must also not occur in a core
  type (only ill-kinded input could do that).

**Equivalence** (`NormalForm2Equiv.lean`, `Sig2.nf_eqv`): `Σ ≤ nf Σ ≤ Σ` in any context, with no
hypotheses, since Layer 2 subtyping needs no well-formedness. Proof:
* flattening and sorting keep the flat view's fields up to membership, and its tail;
* `Sig2.pol_collapse`: substituting `∅` for variables of `P` with `pol P d` is a subtyping in
  direction `d` (`{fs, ..ρ} ≤ {fs}` at a tail);
* at a binder, `canon2` instantiates old binders under new ones and `canonInv` new under old
  (both fit their lacks constraints: kept rows keep their label sets, `∅` fits any). Their
  composite equals the collapse on every free variable (`Sig2.subst_ext_fv`), so one direction is
  the collapse lemma and the other is flattening.

**Well-formedness** (`NormalForm2Wf.lean`, `Sig2.nf_wf`): for well-kinded, well-formed input.
`canon2` is a kind-respecting substitution (`canon2_ok`), so W4 applies. Kept row binders were
rooted in the input (WF's `RootsAll`); roots survive `nf` of the body and flattening, and move
to the new index because the order has no duplicates.

**Uses of `nf`.** `Join2` compares shared `[= Ξ]`, row components and functors (after `θ`) by
normal form, and normalises its result; J1 still holds (`Sub2.of_nf_eq` from N2's equivalence).
The D8 solver's glb/lub of polymorphic functors, `[= Ξ]` and row components compares normal
forms. Signature `with` normalises its result, so `S with type t = int` drops t's binder. Not
done: `Ops2`'s rooting check. Normalising results of module operations would reorder fields,
but elaborated terms of `+`/`//` follow the unnormalised field order, so E2 would need a
coercion to the normal form. Unrooted `∃`-rows only arise in stage 2b, so this waits for 2b.

**Next for N2:** commutation with substitution (for rows it can only hold up to flattening:
`nf(Σ[σ]) = nf(nf(Σ)[σ])`), and N1 extended (`S ≤ S'`, `S' ≤ S` ⇒ `nf S = nf S'`), which J2/J3
need.

## `Sub.inj` with tails (Lean, 2026-12-11)

`Sub2Inj.lean`, `Sig2.inj`/`ASig2.inj`: if `Σ[α] ≤ Σ[β]` (Σ well-formed, α and β respecting
lacks constraints), then α and β agree on Σ's free type variables, and at each tail occurrence of
ρ_j the images are ordered by its polarity: positive gives `α j ⊒ β j`, negative `β j ⊒ α j`,
invariant both. Here `t₁ ⊒ t₂` (`Tail2.Le`) means the labels of `t₂` are among `t₁`'s and `t₂`
ends in `∅` or in `t₁`'s tail. Equality is impossible for rows: `{..ρ}[ρ:={a}] ≤ {..ρ}[ρ:=∅]`.

Proof by induction on the derivation height, with inversion lemmas per constructor. Under a binder
the witnesses are composed into one side (as in Layer 1's `ASub.inj`), and outer variables come
out shifted. At a record, WF's distinct labels identify the field the derivation relates; at the
record's own tail, WF's lacks constraint plus `Fits` keeps the tail's labels apart from the
record's, so the label inclusion lands in the tails.

Planned use in N1 extended: composing the two directions' witnesses gives `u` with `Σ ≤ Σ[u]`
and `Ξ[u] ≤ Ξ`. By `Sig2.inj`, u fixes type variables; at a root, a row variable goes to a row with
no fields ending in `∅` or itself; ending in `∅` forces every occurrence to be inert, which a
normal form excludes. So u is the identity up to flattening, and the witnesses are inverse
renamings.

## N2, part 3: `nf` under simple substitutions; idempotence (Lean, 2026-12-11)

`NormalForm2Subst.lean`. A *simple* substitution (`Subst2.simple ft fr`) sends each variable to a
variable or makes it disappear (`int` for a type, `∅` for a row); `canon2` and all renamings are
simple.
* `pol` is closed under unions, so the joint inertness check never fails
  (`inertEx_eq`, `inertFct_eq`: the inert set is the candidate set).
* The lists `nf` reads (free variables by kind, the three kinds of roots) and polarity are
  transported by simple substitutions (`filterMap` of the maps) and unchanged by flattening.
* `Sig2.nf_simple`: `nf (Σ[σ]) = (nf Σ)[σ]↓` for simple σ (↓ = flatten). This is the form
  "commutes with substitution" can take with rows; for arbitrary row substitutions it would be
  `nf (Σ[σ]) = nf ((nf Σ)[σ])`, not proved.
* `Sig2.nf_nf`: **`nf` is idempotent.** The output of a binder step has no inert rows (a kept
  candidate would have been a candidate before the renaming) and computes the identity order.

**Next: N1 extended.** With idempotence, it suffices that two *normal* well-formed signatures
that are subtypes of each other are equal. At a functor, compose the witnesses of the two
directions and apply `Sig2.inj`: types are fixed; each row variable goes to a fieldless row
ending in itself (ending in `∅` would make it inert, which a normal form excludes). So the
witnesses are inverse renamings up to flattening, and since both binder orders are the identity
and `nf` commutes with renamings, the renaming is the identity.

## N1 extended (Lean, 2026-12-11)

`NormalForm2Canon.lean`, `Sig2.nf_canonical`/`ASig2.nf_canonical`: if `Γ ⊢ S ≤ S'` and
`Γ ⊢ S' ≤ S` (both well-kinded and well-formed), then `nf S = nf S'`. With N2's equivalence, the
converse holds too (`ASig2.equiv_of_nf`), so `nf` decides equivalence. N2 is now complete except
for commutation with arbitrary row substitutions (proved for simple ones).

Proof: by idempotence it suffices that normal signatures (`nf S = S`) that are subtypes of each
other are equal (`Sig2.normal_eq`), by induction on the first.
* Records: equal tails (`TailLe` both ways), the same fields (each related by induction, using
  distinct labels), and both sorted, so equal lists.
* Functors and `∃` (`normal_eq_fct`, `normal_eq_ex`): a normal binder has no inert rows, the
  identity order, and every binder used (`NormalFct`, `NormalEx`). Compose the two directions'
  witnesses into `u`. By `Sig2.inj`, u fixes every used type binder, and sends every row binder
  (rooted, hence positive) to a fieldless row ending in `∅` or in itself. Ending in `∅` would
  make it an inert candidate, so u fixes it (`Fixes.of_fct`). Hence the witnesses are a
  bijective renaming of the binders (`wit_fix`, `wit_kinds`). Type binders go to type binders
  because a free type variable of a well-formed signature occurs in every equivalent one
  (`Sig2.tyFv_sub_of_eqv`, from `Sig2.inj` with that variable replaced by `int`). Row binders go
  to row binders by the lacks constraints the witnesses fit. Renaming the other side's body by
  this bijection (`Subst2.ofWit`) gives a normal, well-formed signature equivalent to this side's,
  so they are equal by induction. Both orders being the identity, `nfOrder_rename` forces the
  bijection to be the identity; the binder lists are then equal (label sets sorted, included both
  ways).

**Next:** J2/J3 for the join (they need N1, now available), then stage 2b row sharing.

## `nf` under type substitutions (Lean, 2026-12-11)

`NormalForm2TySubst.lean`: `Sig2.nf_tr` generalizes `nf_simple` to substitutions with arbitrary
core types for type variables (rows still to variables or `∅`); `Sig2.nf_ofTy`:
`nf (Σ[θ]) = (nf Σ)[θ]` for a type substitution θ. Needed by the join: as in Layer 1, the meet
should solve equations *through* shared `[= Ξ]` components (structural equations between normal
forms), and J1–J3 then move between `nf (Ξ[θ])` and `(nf Ξ)[θ]`.

## Join: unification through shared components (Lean, 2026-12-11)

`Join2.lean` now follows Layer 1: a shared `[= Ξ]` or `[= r]` component emits the equations
(under binders) that make the two normal forms syntactically equal (`Sig2.structEqs`), solved
with the value and type equations by Layer 1's `unifyD`. Before, the meet required equal normal
forms, which rejects `sig type t; signature S = sig val x : t end end \/ sig type u; signature S
= sig val x : u end end` (now `t = u`). J1 re-proved: solved structural equations give
`(nf x)[θ] = (nf y)[θ]`, hence `nf (x[θ]) = nf (y[θ])` by `Sig2.nf_ofTy`, hence equivalence.

## J2 for the stage 2a join (Lean, 2026-12-11)

`Join2Glb.lean`, `ASig2.join_glb`: if `Ξ ≤ S₁` and `Ξ ≤ S₂` (all well-kinded, well-formed) and
the join is defined, then `Ξ ≤ join(S₁, S₂)`. As in Layer 1: the two witnesses combine into one
substitution `W` of the joined prefix; Ξ's body is below the meet under `W` (`Sig2.meet_glb`) and
`W` solves its equations, so it factors through the most general θ.

New with rows: at a shared `[= Ξ]`/`[= r]`, the lower bound's component is equivalent to both
instances, so by N1 extended they have equal normal forms, and since `nf` commutes with `W`
(`Sig2.nf_tr`; the result is flat because `W` renames the rows that occur) the structural
equations hold under `W` (`Sig2.structEqs_complete`, for substitutions renaming rows
injectively). N1 needs the instances well-kinded, but a declarative subtyping's witnesses need
not be: the witness of a type variable that occurs is well-kinded because the instance is
equivalent to a well-kinded component (`Sig2.inst_wk`); the others are replaced by `int`
(`Subst2.clean`). Well-formedness ignores types (`Sig2.WF_tyIrrel`).

## J3 for the stage 2a join (Lean, 2026-12-11)

`Join2Glb.lean`, `ASig2.join_defined`: if some Ξ is below both operands, the meet succeeds
(`Sig2.meet_defined`: shapes agree because subtyping preserves head constructors; shared
`[= Ξ]`/`[= r]` components have solvable structural equations by `shared_eqs`; the tail checks
hold because the lower bound's tail lacks its labels, which include both sides'), and `unifyD`
succeeds (`W` solves the equations and is rigid outside the prefix). The join is then defined
exactly when the shared functor components have equal normal forms under θ. So stage 2a's J1–J3
are proved, with Layer 1's J3 caveat for functor components. Next: stage 2b row sharing.

## Handoff (2026-12-11, third): where to pick up

**Done since the second handoff** (all build, no `sorry`, standard axioms):
* N2 complete: `NormalForm2.lean` (definition), `NormalForm2Equiv.lean` (equivalence),
  `NormalForm2Wf.lean` (WF/WK), `NormalForm2Subst.lean` (simple substitutions, idempotence,
  inert set = candidates), `NormalForm2TySubst.lean` (`nf_tr`, `nf_ofTy`),
  `NormalForm2Canon.lean` (N1 extended, `Sig2.nf_canonical`).
* `Sub2Inj.lean`: `Sub.inj` with tails (directional for rows).
* Join, stage 2a: `Join2.lean` unifies through shared `[= Ξ]`/`[= r]` (`Sig2.structEqs` on
  normal forms, Layer 1's `unifyD`), J1; `Join2Glb.lean`: J2 (`ASig2.join_glb`), J3
  (`ASig2.join_defined`), with `structEqs_complete`, `shared_eqs`, `meet_glb`,
  `meet_defined`, `join_witness`.
* `nf` used by the join, the D8 solver, signature `with`. `Ops2`'s rooting check still fails on
  unrooted `∃`-rows (deferred to 2b: normalising module-operation results would need a coercion
  in E2).

**Next: stage 2b row sharing** (spec §5.2): `∃`-bound (flexible) rows in the join's prefix;
record-meet tail table rows for flexible tails (fresh ρ', absorbing `K ∖ L`); row equations from
`[= r]` solved first by Rémy-style row unification (occurs + lacks checks); principal among
sharing joins (J4 2b statement still to be fixed). Source side: 2b declarations `row r # L`,
`row r = S`, `where row`, so abstract rows arise in elaborated signatures; then `Ops2` rooting
via `nf`. Prototype reference: `ProtoRowsAbs.lean`.

**Smaller open items:** `coe2` completeness w.r.t. `subA`; unrooted type variables in matching;
signature `where`/`whereType`; `nf` under arbitrary row substitutions
(`nf(Σ[σ]) = nf((nf Σ)[σ])`, spec wording); P5 oracle; retiring Layer 1 (move shared helpers:
`Value`, canonical forms, `unify`/`UnifyFacts`, `unifyD`/`DHolds` from `JoinGen`, `Ty.shift_inj`,
`Subst.lift_lift`, then delete top-down).

**Conventions:** jj, one commit per step, `jj bookmark set main -r @-`, no attribution lines, no
push. After each step: spec §9 table, this file, roadmap/site (`site/`, rebuild `_site`), memory.

## Join with row sharing, stage 2b (Lean, 2026-12-11)

`Join2b.lean`: `ASig2.joinB`, the join of §5.2 with flexible `∃`-bound rows, and J1 for it.

* **Prefix.** The combined prefix is `fresh(B) ++ ks₂ ++ ks₁`: a block of `B` row variables
  (bounded by the operands' size) from which the meet and the solver draw fresh tails. Unused
  and solved variables are collected by `nf`. *(Superseded 2026-12-12: fresh rows are drawn
  from above Γ and moved to the front afterwards; see "Solver fuel and fresh rows".)*
* **Meet** (`Sig2.meetB`). §5.2's tail table (`meetTail`), threading a fresh-row counter. Besides
  type equations and component checks, it emits absorption requests `(ρ, K, t)`, exact row
  equations from shared `[= r]`, and *tail obligations* `(R, k)`: after the solution σ, every
  field σ puts behind the operand's tail `k` is a field of the meet row `R`, and the tails agree.
* **Solver** (`solveRowsB`, `unifyRowsB`). Rémy's row unification, with §5.2's refinements:
  exact equations first; a request absorbs only labels the row already has, or, if its resolved
  tail is open, labels not excluded by the constraint of any row resolving to that tail.
  Component pairs of unified rows become row equations (rows) or type equations (the rest).
* **Decision: check the solver's result rather than prove the solver.** The join checks
  everything J1 needs: type equations by `unifyD`, component checks by `nf` equality, tail
  obligations (`oblB`), and the lacks constraint of every row witness (`witFitsB`). So J1
  (`ASig2.joinB_sub`) holds whatever the solver returns, and the generalized meet lemma
  (`Sig2.meetB_lower`) is stated for any σ that passes the checks. The solver only decides
  when the join is defined; that is the principality question (J4 2b), still open, and is
  covered by tests for now. This mirrors the D8 solver (`Solve2.lean`), whose output the sound
  checker validates.
* **Result constraints** (`joinKinds`): an unsolved row keeps its constraint, inherits those of
  the rows resolving to it and their labels, and adds the labels next to it in the body.
* **K2 for the join.** Without row binders, `joinB` is the 2a join (`ASig2.joinB_allTy`), so
  J2/J3 of stage 2a apply unchanged there.
* **Tests** (`Join2bTests.lean`): the prototype's C8 joins (`joinR.share`, `.absorb`,
  `.closed`, `.rigid`, `.rcomp`, `.lacks`, `.rigidlacks`, `.exactfirst`), all with the
  prototype's results, plus one hidden row shared by two records.
* **Not yet:** principality among sharing joins (J4 2b); `Ops2`'s rooting check via `nf`.

## Stage 2b source declarations (Lean, 2026-12-11)

`Source2.lean` now elaborates the 2b kernel of §7:
* `row r # L` ⇝ `∃ρ # L. {r : [= ..ρ]}`, hoisted by the declaration sequence like `type t`.
* `row r = S` (declaration and binding) ⇝ `{r : [= r']}` when S elaborates to `∃∅.{r'}`; the
  binding's term is `{r = λ_ : ⟦r'⟧. {}}`, proved like a `signature` binding (E2's new case).
* `S where row p = S'`: `Σ.p` must be `[= ..ρ]` with ρ bound by S's prefix and `S' ⇝ ∃∅.{r}`
  with `Γ ⊢ r # L` for ρ's constraint L (`fitsB`); the result is `nf(∃ks. Σ[r/ρ])`, where `nf`
  drops ρ's binder, now unused.
* **Tails by path.** `sig D̄ ; ..t end` takes `t` as a header row variable or, failing that, a
  row component by (dotted) path whose row is a bare variable (`Cx.tailIdx`). This is how
  `module H : sig val serve ; ..internal end` refers to the `row internal` declared before it.
* Signature `join` uses the row-sharing join `ASig2.joinB`.
* Matching needed nothing new: `rowWit` already takes the first root, a component root if
  there is one, so sealing finds an abstract row by lookup at its `[= r]` component.

**Tests** (`Source2Tests.lean`), `layer2.md` Example 6: the `SERVER` signature; the library
sealed with `row internal = sig val metrics, trace end`; a client's row-polymorphic middleware
applied to `S.H` (σ := ρ) and the result passed back to `S.Register`; rejected: reading
`T.metrics`, extending `T` with `metrics`, forging a handler; `where row` makes the row
transparent (and checks lacks); manifest `row r = S` in signatures; the join of two views of
the hidden row shares it, and the library seals against the join.

**Not yet:** signature `where` (types); `Ops2`'s rooting check via `nf`; J4 2b principality;
generative abstract rows from functor results (C10).

## Handoff (2026-12-11, fourth): where to pick up

**Done since the third handoff** (all build, no `sorry`, standard axioms):
* `Join2b.lean`: the join with row sharing (`ASig2.joinB`): flexible `∃`-rows, fresh-row block
  `fresh(B) ++ ks₂ ++ ks₁`, meet with tail obligations (`Sig2.meetB`), untrusted Rémy solver
  (`solveRowsB`), result checked; **J1** `ASig2.joinB_sub` (via `Sig2.meetB_lower` for any σ
  passing the checks); K2 for the join `ASig2.joinB_allTy`. Tests `Join2bTests.lean`.
* `Source2.lean`: `row r # L`, `row r = S` (decl and binding), `S where row p = S'`, tails by
  component path (`Cx.tailIdx`); signature `join` uses `joinB`. E2 extended (`.row` binding).
  Example 6 (`SERVER`) in `Source2Tests.lean`.

**Next, in order:**
1. ~~`Ops2`'s rooting check via `nf`~~ done, see "Collecting binders in module operations" below.
2. J4 2b (statement fixed 2026-12-12, see "J4 2b: the statement" below): fix the principality statement ("below every lower bound obtained by a row and type
   substitution identifying the shared components") and prove it, or a completeness result for
   the solver.
3. Smaller: signature `where`/`whereType`; `coe2` completeness w.r.t. `subA`; unrooted type
   variables in matching; `nf` under arbitrary row substitutions (spec wording); P5 oracle;
   generative abstract rows from functor results (C10).
4. Retiring Layer 1 (move shared helpers first: `unifyD`/`DHolds` from `JoinGen`,
   `Ty.shift_inj`, `Subst.lift_lift`, …, then delete top-down).

**Conventions:** jj, one commit per step, `jj bookmark set main -r @-`, no attribution lines, no
push. After each step: spec §9 table, this file, roadmap/site (`site/`, rebuild `_site`), memory.

## Collecting binders in module operations (Lean, 2026-12-11)

Removal, difference and override can leave an `∃`-bound variable behind. Two cases, as the spec
says (§5.1, C6): the variable no longer occurs, and is collected; or it still occurs (in a functor
or `[= Ξ]`) but has lost its root, which stays an error.

**Decision: collect in place, not by `nf`.** Signature results could be normalised, but module
results cannot be normalised for free: the elaborated term follows the record's field order and
the binder order of its package. So `ASig2.gc` drops only the binders that do not occur, keeping
the others in order, and renames the body with `nf`'s `canon2` (no collapsing, no sorting).
When nothing is dropped it returns its input unchanged, so existing results are untouched.
`ASig2.close` = `gc`, then the rooting check. `ASig2.gc_eqv` (equivalence, reusing `canon2`'s
lemmas from N2) and `ASig2.close_spec` (well-kinded, well-formed, equivalent).

**Terms.** At module level, `−` and `//` build their term against the raw result (as before) and
then `finishM` closes it: when a binder was dropped, the term is coerced by `coeA2` from the raw
signature to the collected one (`coeA2_typed` needs only well-kindedness, which the unrooted raw
signature has). `finishM_sound` keeps E2. `override` became `overrideWith close`, and the
elaborator uses `overrideWith (fun ks s => some (.ex ks s))` for the raw result.

**W5** now assumes well-kinded operands (collecting substitutes through `canon2`, whose WF lemma
needs WK); new `Sig2.removePath_wk`, `ASig2.left_wk`, `right_wk`.

Tests: `Ops2Tests.lean` (collection keeps binder order, unused type binders go too, unrooted
row inside a functor rejected, diff and override collect); `Source2Tests.lean` on `SERVER`:
removing `Register`, `internal` and then `H` collects ρ (module and signature), removing
`internal` and `H` leaves ρ unrooted in `Register`'s domain and is rejected, and overriding `H`
from the left drops the right's hidden row.

## J4 2b: the statement (2026-12-12)

**Decision (the user's): absorbing principality.** The first choice was "sharing principality":
the join is below every lower bound whose witnesses satisfy the meet's constraints. Fixing the
statement against the code showed it is **false**:
`x = ∃ρ. {H : {a, ..ρ}, R : [= ..ρ]}`, `y = {H : {a, b}}`. The join absorbs `b` into ρ, giving
`∃ρ'. {H : {a, b, ..ρ'}, R : [= {b, ..ρ'}]}`. `{H : {a, b}, R : [= ∅]}` is a lower bound whose
witness (ρ := ∅) satisfies all the meet's constraints, yet it is not below the join. The
non-absorbing `∃ρ'. {H : {a, b, ..ρ'}, R : [= ..ρ']}` is a lower bound incomparable with the
join. Absorbing more is harmless at positive and negative positions (records, functor domains),
which is why the prototype's law checks did not see it. At invariant positions (`[= …]`) it is a
choice. Tests in `Join2bTests.lean` confirm all four facts with the sound checker.

Options offered then: (1) absorbing principality: count maximal absorption as part of sharing;
(2) plain sharing principality under the proviso that no absorbing row occurs invariantly (more
work, and excludes signatures); (3) record and defer. **Chosen: (1).** The statement is in the
spec (J4): definedness (an absorbing sharing lower bound exists ⇒ the join is defined) and
principality (every absorbing sharing lower bound is below the join). `layer2.md`'s claims
(D4, §10 item 7) now say "principal among maximally absorbing joins".

**Proof plan.** Solver completeness plus a most-general-solution property, then a J2-style
argument (as in `Join2Glb.lean`) for the body. Risks, in order:
1. *Exclusion sets depend on processing order.* `solveRowsB` computes `eff` (constraints of rows
   with the same resolved tail) from the partial solution when it handles each request. A later
   merge can grow a class after a label was absorbed. Likely fix: compute the tail classes first
   (they do not depend on which labels are absorbed, except through component pairs), then
   absorb. Also check whether same-tail rows really need to exclude each other's labels, or only
   rows that are equal.
2. *Fuel and fresh block.* The fuel is a constant (10000), and `c' ≤ B` is a check. Both need a
   size measure for completeness.
3. *Result constraints.* `joinKinds` adds inherited and adjacent labels; any absorbing sharing σ
   must fit them (expected from the operands' well-formedness and the obligations).

## Exact sharing (2026-12-12)

Starting on risk 1 of the J4 2b plan confirmed it: with the 2026-12-11 refinement (a row absorbs
only labels it may contain), `∃ρ.{A : {..ρ}, B : {..ρ}} ∨ ∃τ, σ#{l}.{A : {l, ..τ}, B : {..σ}}`
was undefined, and defined (`{A : {l}, B : {}}`) with fields `B` before `A`. The request at `A`
absorbed `l` before the request at `B` tied ρ to σ # {l}. Computing exclusions from the final
tail classes (iterating the solver) over-excluded: it broke `{a, b, ..ρ₁} ∨ {a, ..ρ₂}`, where ρ₂
rightly absorbs `b` in front of the tail it shares with ρ₁ # {b}. The precise exclusion set
("rows that end up containing what ρ absorbs") is hard to state, and a maximal absorption need
not be unique.

**Decision (the user's): exact sharing.** Options were exact sharing, keeping the refinement and
fixing the order by iteration, or deferring. Each record meet now unifies the two views (Rémy;
closed side width-open, rigid tails kept); a request `(ρ, K, t)` is `ρ ≐ (K ; t)`. Lacks
constraints are checked on the result by the existing `witFitsB`; that is complete, since every
unifier is an instance of the most general one and fresh tails inherit constraints
(`joinKinds`). The solver lost `lacksOf`, `flexs` and the exclusion filter. J1 untouched.

Consequences:
* `Join2bTests`: the "exact equations first" case is now `none` (the views disagree on `b`); new
  tests show both field orders of the example agree (both `none`: the shared row would hold and
  lack `l`).
* J4 2b statement (spec): *sharing* lower bounds are those whose witnesses satisfy the meet's
  equations, absorption included. This subsumes "absorbing principality"; the exclusion clause
  is gone. Proof: Rémy mgu, then the lacks argument, then a J2-style argument for the body.
* Plain J3's 528 failures (the refinement's motivation) are not failures of the restricted J3.
* The prototype (`ProtoRowsAbs.lean`) still has the refinement; the spec says so.

## Handoff (2026-12-12, fifth): where to pick up

**Done since the fourth handoff** (all build, no `sorry`, standard axioms):
* `Ops2.lean`: module operations collect unused `∃`-binders in place (`ASig2.gc`, `close`,
  `gc_eqv`, `close_spec`); unrooted rows that still occur stay an error (C6). `Source2.finishM`
  coerces the term by `coeA2` when a binder is dropped (`finishM_sound`). W5 now assumes
  well-kinded operands.
* J4 2b statement fixed (spec J4): principal among *sharing* lower bounds, sharing including
  absorption. Plain "inclusion" sharing is false (counterexample in `Join2bTests.lean`).
* Exact sharing in the 2b join (`solveRowsB` is plain Rémy; lacks checked by `witFitsB`); the
  2026-12-11 refinement dropped because it made the join depend on field order.

**Next, in order:**
1. J4 2b proof. Steps:
   a. Make `solveRowsB` provable: fuel from a size measure (not 10000), and derive that the
      fresh counter stays `≤ B` (or size `B` from the measure). `resolveR` fuel and
      `RBind.rows` iteration likewise.
   b. Rémy mgu: any sharing σ (satisfies row equations and requests as flat-view equalities)
      factors through the solver's solution; the solver succeeds when such σ exists.
   c. Types: `unifyD`'s `UnifyDSpec.mgu` for `o.eqs ++ E'`.
   d. Lacks: the solution fits whenever an instance does; every sharing σ fits `joinKinds`.
   e. Body: J2-style argument (as `Join2Glb.lean`) that every sharing lower bound is below
      `nf(∃ks'. m[σ₀])`; component checks by `nf` equality under instances.
2. Optionally bring the prototype (`ProtoRowsAbs.lean`) in line with exact sharing.
3. Smaller: signature `where`/`whereType`; `coe2` completeness w.r.t. `subA`; unrooted type
   variables in matching; `nf` under arbitrary row substitutions; P5 oracle; C10.
4. Retiring Layer 1 (move shared helpers first, then delete top-down).

**Environment:** if `lake` fails with missing `libstdc++`/`libuv`, the shell's `LD_LIBRARY_PATH`
is wrong (the user fixed it 2026-12-12); do not hack around it, ask.

**Conventions:** jj, one commit per step, `jj bookmark set main -r @-`, no attribution lines, no
push. After each step: spec §9 table, this file, roadmap/site (`site/`, rebuild `_site`), memory.
The project's public name is now "F-ing Rows" (user's rename).

## Solver fuel and fresh rows (J4 2b step 1a, 2026-12-12)

The handoff's step 1a asked for a size-based fuel and a proof that the fresh counter stays
`≤ B`. Both are now settled, the second by removing the need for it.

* **Fresh rows above Γ.** The meet and the solver now work in `ks₂ ++ ks₁ ++ Γ` (the left
  operand shifted by `|ks₂|`, the right one by `joinRight`), and fresh rows are numbered from
  `|ks₂ ++ ks₁| + |Γ|` up. A fresh row cannot collide with an operand's variable, whatever the
  counter reaches. Afterwards `joinOut` moves everything into the result's prefix
  `fresh(B) ++ ks₂ ++ ks₁`, with `B` the number of fresh rows actually drawn. The solution is
  the solver-space substitution followed by that renaming (`postRen`). The check `c' ≤ B` is
  gone.
* **Cost: J1 now assumes well-kinded operands** (`joinB_sub hkx hky hx hy h`). The witnesses
  agree with the instantiation only on the operands' variables in scope (`Sig2.subst_ext_fv`):
  the solver space has no room for out-of-scope variables beyond Γ, since the fresh rows live
  there. The only caller is `Source2`'s signature `join`, which has no theorem attached yet.
* **Fuel.** The solver now keeps the list `D` of solved row equations, and `pushNew` queues only
  equations not already queued or solved. Skipping loses nothing: a solved equation stays solved
  as the bindings grow, and a re-solve would only produce trivial pairs. Every equation is a pair
  of *input rows* (`solverRows`: rows reachable through fields, not under binders, from the row
  equations and the requests' fields), because bindings only hold fields of resolved rows, and
  those come from the input. So a run takes at most `R²` equation steps, plus one per request
  and the last. `solveRows` gives fuel `R² + |A| + 1`.
* **Proved** (`Join2bFuel.lean`): the invariant `SolveInv` (rows of queued and solved equations
  are input rows, queue ++ solved has no duplicates, binding and request fields reach only
  input rows) is kept by both kinds of step, and the measure `(R² - |D|) + |A|` drops.
  `solveRowsB_fuel`: under the invariant, any fuel above the measure gives the same result.
  `solveRows_fuel`: `solveRows` equals the solver with any larger fuel. The completeness proof
  (step b) can therefore reason about an unbounded run.
* **Not needed for fuel, still needed for step b:** acyclicity of the bindings (so `resolveR`'s
  fuel `|φ| + 1` resolves completely, and `RBind.rows`'s `|φ| + 1` rounds reach a fixpoint).
  That needs fresh rows unused when drawn, hence again well-kinded operands. The plan: an
  invariant "each binding's target is unbound when it is added", which bounds chains by `|φ|`.
* Join results and tests are unchanged: `nf` canonicalises the prefix.


## J4 2b step b: Rémy completeness and generality (2026-12-16)

**Decided (user, 2026-12-12 session):** sharing is *flat-view equality*: the two views are equal
up to field order and tail nesting, recursively, also under binders (`Sig2.flatSort`). The
solver's type equations from component pairs are now `structEqs` of flat-sorted forms
(`pairWork`), not of normal forms, so step b needs no new `nf` theory. Tests unchanged.

**Proved so far** (`Join2bRemy.lean`, no `sorry`):
* A size `Sig2.sz` kept by `flatSort` and renaming, and grown by substitution
  (`sz_subst_ge`): a sharing σ never meets the occurs check (`ViewEq.no_occurs`).
* Flat views under σ (`flatI`, `tailI`, `viewI`), `ViewEq` (equal flat views), `NdI` (no repeated
  labels), `Resp σ φ` (σ agrees with every binding). Resolving keeps the view (`resolve_agree`);
  no acyclicity is needed for completeness.
* **One step** (`unifyRowsB_complete`): on a sharing σ (rigid rows to distinct row variables),
  `unifyRowsB` succeeds, its component pairs have equal flat views (`PairOk`), and σ, changed only
  on the fresh row (set to the common remainder, `ViewEq.split`), respects the new bindings.

* **The solver** (`solveRowsB_complete`, `solveRows_complete`, 2026-12-16): on a sharing σ
  (row equations `EqOk`, requests `ReqOk`, rigid rows to distinct variables, fresh rows
  flexible), the solver returns bindings that σ, extended on the fresh rows, respects, and type
  equations each generated by a component pair with equal flat views (`GenOk`). The fuel file's
  steps are exported (`SolveInv.stepQ`, `stepA`). `LNd` now covers every row, also under
  binders (`Sig2.allRows`), as lemma S needs.

* **Type equations** (`Join2bTypes.lean`, 2026-12-16): `GenOk.holds`, so the equations the
  solver generates hold under σ. Via `Sig2.lnd_flatSort` (flat-sorting keeps "no repeated
  label"), C `Sig2.flatSort_subst_flatSort` (flat-sorting commutes with substitution up to
  flat-sorting, given no repeated labels), and S `Sig2.structEqs_flat` (`structEqs` holds under
  any σ giving equal flat-sorted forms). Step b's completeness half is done.

* **Generality, b2** (`Join2bGen.lean`, 2026-12-16): σ factors through the solution.
  `Sig2.flatSort_solution`: if σ respects the bindings and absorbs the type solution θ
  (`(θ i)[σ] = σ i`), then `(s[σ₀])[σ]` and `s[σ]` have the same flat-sorted form for every `s`
  with no repeated labels under σ, where σ₀ = `rowsSubst flex θ (φ.rows …)` before the output
  renaming. **No acyclicity needed** (the plan above assumed it): `resolve_agree` and each round
  of `RBind.rows` keep "the row, instantiated by σ, has σ's flat-sorted form" (`RowAgree`,
  `RBind.rows_agree`) whether or not a fixpoint is reached. Tools: the congruence
  `Sig2.flatSort_congr` (substitutions agreeing on flat-sorted rows, `SortAgree`, give equal
  flat-sorted forms), `Sig2.flatSort_rename`, `Sig2.lnd_of_flatSort` (converse of
  `lnd_flatSort`), `Row2.flatSort_of_viewEq` (converse of `viewEq_of_flatSort`). `Resp` now also
  records that the bound row's view has no repeated label (`NdI σ ([], some v)`), which
  resolving from `v` needs.

## J4 2b definedness, step 1: meet and types (2026-12-16)

`Join2bDefined.lean`, no `sorry`:
* **Meet** (`Sig2.meetB_defined`, `joinB_meet_defined`): if `∃kZ.Z` (well-formed) is below
  both well-kinded operands, `meetB` succeeds in `ks₂ ++ ks₁ ++ Γ`. The combined witness
  (`joinB_witness`) is `inst |ks₂ ++ ks₁| |kZ| ts rs` from the two derivations; unlike stage 2a
  it needs no "outer rows" argument, since both operands' row witnesses are used as they are.
  Only rigid tails can make `meetTail` fail (`meetTail_defined`), and rigid row variables are
  Γ's (`joinFlexOf_rigid`), which the witness renames injectively with their kinds
  (`RigidCtx`, stated for row variables only: the row part of `W` at a type binder is junk).
  `joinFlexOf` is `joinFlex`'s flexibility test (definitionally).
* **Types, step c** (`types_complete`): if σ solves the meet's type equations `o.eqs`, then
  `unifyD n (o.eqs ++ E')` succeeds (E' holds by `GenOk.holds`) and σ absorbs θ
  (`UnifyDSpec.mgu`), the hypothesis of `Sig2.flatSort_solution`.

**Decided (user, 2026-12-16): definedness weakened as in 2a.** The spec's "a sharing lower
bound exists ⇒ the join is defined" is false: shared functor and `[= Ξ]` components emit only a
check, no row equations, so rows linked only through them stay apart in the solution
(`x = ∃ρ₁.{H : {..ρ₁}, F : {..ρ₁} → {}}`, `y` the same with `G`; tests in `Join2bTests.lean`).
Options were: weaken as J3 in 2a (chosen), fix the algorithm (structural unification of such
components under binders, feeding the solver; recorded as future work), or a syntactic side
condition. New statement: below a sharing lower bound the meet, solver and type unification
succeed, and the join is defined exactly when the shared functor and `[= Ξ]` components agree
under the solution; principality as before. Still to prove for definedness: the solution
unifies the row equations, so the tail obligations and the `[= r]` checks pass, and lacks.

**Fix (2026-12-16): tail obligations compare components by normal form.** `oblB` required
each field of σ(k) to occur syntactically in the meet row, so `∃ρ.{A : {..ρ}, B : {..ρ}}` joined
with `{A : {l : {a, b}}, B : {l : {b, a}}}` was undefined, but defined with `B`'s fields in the
other order: again a dependence on field order, against the exact-sharing decision. Now a field
with the same label and normal form suffices (`OblOk`); J1 uses `Sub2.of_nf_eq` there. Test in
`Join2bTests.lean`.

**Decided (user, 2026-12-16): solver pairs become checks.** The exception also bit inside
shared rows: the solver pairs components of two views (e.g. `F : {..ρ₀} → {}` with
`F : {..ρ₁} → {}`), which gave neither row equations nor checks, so the join failed at a tail
obligation (test in `Join2bTests.lean`). Now `pairWork` returns the non-row pairs, the solver
accumulates them, and `joinFlex` derives their type equations (`pairEqs`) and checks them by
normal form with the meet's checks. `GenOk` is now "every pair has equal flat views";
`GenOk.holds` gives `DHolds σ.ty (pairEqs P)`. J1 and the tests unchanged.

**Also (2026-12-16): `RBind.rows` iterates `rs ↦ rows₀[rs]`** (substituting into the resolved
bindings, not into the current rows), so a fixpoint satisfies the bindings outright.

## J4 2b definedness, step 2: the solution satisfies the bindings (2026-12-16)

`Join2bAcyclic.lean`, no `sorry`:
* **Invariant** `BindInv` (keys distinct; a binding's tail is bound, if at all, by a later
  binding), kept by each step (`unifyRowsB_shape`, `unifyRowsB_bindInv`) and by the solver on a
  sharing σ (`solveRows_bindInv`, which also gives that only flexible rows are bound).
* **Resolution** (`resolveR_full`, `resolve_unb`): from the invariant alone, resolving reaches
  an unbound tail within the solver's fuel, and more fuel changes nothing (`resolve_unfold`).
* **Components** (`rowsIt_stable`, `rows_fix`): any rank that drops along "occurs in a
  component of the resolved binding" makes `RBind.rows` final after `|φ| + 1` rounds. A sharing
  σ gives one (`szRank`, `sz_edge`: such a row is strictly smaller under σ).
* **Result** (`sol_binding`): the solution `sol flex φ = rowsSubst flex Ty.var (φ.rows flex)`
  satisfies every binding with equal flat views, exactly (not only up to order).

## J4 2b definedness, step 3: the solver is sound up to normal forms (2026-12-16)

`Join2bSound.lean`, no `sorry`. `solveRows_sound`: for any τ that satisfies the bindings exactly
(`Sat`), makes the returned component pairs agree by normal form (`NfEq`), and has no repeated
labels in the views of the processed items (`NdL`; the items are input rows or requests, `Src`),
every row equation and request holds with views equal up to the normal form of components
(`NViewEq`). Records with such views have equal normal forms (`Sig2.nf_str_of_nview`).
* One step: `unifyRowsB_spec` (explicit: extra fields, pairs), `resolveR_sat`, `nview_core`,
  `unifyRowsB_sound`.
* The run: `solveRowsB_trace` records each processed equation or request with its pairs
  (`ItemOk`), closed under row pairs at the end (`Closed`); `Closed.sound` by induction on the
  size of the left view (a row pair inside a component is smaller under τ).

## J4 2b definedness, step 4: the tail obligations pass (2026-12-16)

`Join2bFinal.lean`, no `sorry`:
* The join's final substitution `joinSol flex θ φ f` is the solution followed by a renaming of
  rows (`joinSol_eqv`), so it satisfies the bindings (`joinSol_sat`), and it has no repeated
  labels in a row's view whenever a sharing σ has none (`ndL_joinSol`, through
  `Sig2.flatSort_congr`; nested rows by `Sig2.ndI_rowsIn`).
* Every tail obligation of the meet is covered (`Sig2.meetB_obls`): its tail is rigid and kept
  by the meet row, or a request binds it to fields of the meet row and the meet row's tail.
* A covered obligation holds under any τ that keeps rigid rows as variables and satisfies the
  requests up to normal forms (`OblCovered.ok`), so `oblB` passes (`oblB_complete`).

## J4 2b definedness, assembled from a sharing σ (2026-12-16)

`Join2bAssemble.lean`, no `sorry`. `Sharing flex c n k o σ` is "sharing σ" in the solver's
terms (type equations, row equations and requests with equal flat views and no repeated labels,
fresh; rigid rows to distinct variables; Γ's type variables in place). **`joinFlex_defined`**:
given the meet's output and a sharing σ, the solver and the type unification succeed, and
`joinFlex` is defined exactly when the component checks (the meet's and the solver's pairs) pass
by normal form and the lacks check (`joinLacksOk`) passes. The tail obligations need no
condition (`joinFlex_sharing`).

## J4 2b step d: lacks (2026-12-16)

`Join2bLacks.lean`, no `sorry`. Below a sharing σ whose operand row witnesses fit their
constraints in the lower bound's context Δ (`hfit`) and which sends Γ's rows to Δ's of the same
kind (`hrigK`), every operand row witness fits in the result (`witness_fits`): unbound, it is a
result row keeping its constraint; bound to a row ending in a flexible row, `joinKinds` gives that
row the binder's constraint and the row's labels; ending in a rigid row, σ factors through the
solution (`sol_vs_sharing`: labels among σ's, σ's tail is that row's image) and σ's fit covers
it. So the lacks check passes (`joinLacksOk_of_fits`). The meet's fresh counter only grows
(`Sig2.meetB_mono`).

**`joinFlex_defined_full`** (J4 2b definedness, in the weakened form decided 2026-12-16): below
such a sharing σ, the solver and the type unification succeed, and the join is defined exactly
when the shared components (the meet's checks and the solver's pairs) agree by normal form.

## J4 2b definedness in the spec's terms (2026-12-16)

`Join2bSharing.lean`, no `sorry`. The spec's sharing σ is formalised in two parts:
`LowerUnder` (σ instantiates the operands' binders into `kZ ++ Γ` with `Subst2.Ok`, keeps Γ in
place, and by convention sends the row part of type binders and the type part of fresh rows out
of the way; `Z` is below both instantiated operands) and `MeetSat` (σ satisfies the meet's
type equations and checks, and its row equations and requests with equal flat-sorted forms).
**`joinFlex_J4_defined`**: for well-kinded, well-formed operands and a well-formed `Z`,
`LowerUnder` makes the meet defined, and with `MeetSat` the join is defined exactly when the
shared components agree by normal form. The bridge (`sharing_of_lower`, `LowerUnder.fits`)
gets "no repeated labels" from well-formedness (`Sig2.lnd_of_wf` after `Sig2.WF_subst`) and
from flat-sorted equality (one side without repeats forces the other), and the rows' origin
from a structural lemma on the meet (`Sig2.meetB_parts`).

Left open in the statement: relating `LowerUnder` to `ASub2` derivations of the lower bound
(their witnesses, extended on fresh rows and normalised by the convention, give a σ; needs
`subst_ext_fv` on the operands' free variables).

## J4 2b step e (principality) in progress (2026-12-16)

`Join2bPrincipal.lean`, no `sorry` so far:
* `Sig2.nf_flatSort`: flat-sorting keeps normal forms (no label condition needed: `sortF`
  commutes with label-preserving maps and is idempotent), so `Sub2.of_flatSort_eq`.
* `Sig2.meetB_glb`: under σ satisfying the requests with equal flat-sorted forms (`ReqEq`) and
  sending rigid rows to row variables, a well-formed `Z` below both instantiated sides is below
  the instantiated meet. Fields behind a fresh tail are covered through the request and
  `Sub2.of_flatSort_eq`; a rigid kept tail contributes no fields.

**Remaining plan.** Witnesses for the result prefix `fresh(B) ++ ks₂ ++ ks₁`: σ' (the sharing σ
extended on the fresh rows by completeness) read through the inverse of `joinOut` on
`[0, c')`. Then `(m[τ])[W]` should agree, up to flat-sorting, with `m[σ']` (generality), which
`Z` is below (glb). **Obstacle:** `joinOut` is not injective beyond `c'`, so unlike stage 2a no
global equation `W ∘ joinOut = σ'` exists; the argument must be restricted to the variables that
occur. That needs free-variable bounds: the meet's and the solver's type equations mention only
type variables below `n + g` (structEqs, nf and flatSort keep bounds; a solver invariant that
fields' components come from the inputs), hence θ's free variables are bounded (mgu argument),
and a free-variable version of `Sig2.flatSort_congr`. Then the witnesses' fits (result kinds:
inherited and adjacent labels, from σ's fits and the meet's well-formedness under σ). Then the
`[= r]` checks pass under the final σ (components compared by `nf`: likely needs `nf` of
flat-sorted forms, or `nf` under row substitutions), then the output renaming `joinOut`, lacks (d),
body (e).

**Superseded plan:** acyclicity moves to *definedness*: the join's checks (`o.checks` by `nf` under σ₀,
`oblB`, `witFitsB`) must pass whenever a sharing σ exists, which needs σ₀ itself to unify,
i.e. `resolveR` and `RBind.rows` to reach fixpoints within their bounds (invariant "each
binding's target is unbound when added"; fresh rows unused, i.e. well-kinded operands). Also:
θ is most general for the type equations (step c, `UnifyDSpec.mgu`), the output renaming
`joinOut`, then lacks (d), body (e). Step e will likely need subtyping to respect flat-sorted
equality.

## J4 2b step e: principality (2026-12-16)

`Join2bFits.lean`, no `sorry`. **`joinFlex_J4_principal`**: for well-kinded, well-formed
operands and a sharing σ in the spec's terms (`LowerUnder`, `MeetSat`), whenever `joinFlex` is
defined its result is above `∃kZ. Z`. The witnesses are `body_below`'s (σ', extended on the
solver's fresh rows, read through `joinIn`); the remaining obligation was that they fit the
result's kinds (`joinWit_fits`):
* **Fits of each flexible row's image.** An operand row: σ's fit. A row the meet drew: it occurs
  in the meet (`Sig2.meetB_occ`), which is well-formed under σ (`Sig2.meetB_wf`: the tail cases
  use the requests' label permutations, `ReqEq.perm`, and rigid tails keep their lacks
  constraints), so `Sig2.adj_fits` applies. A row the solver drew: a new solver invariant,
  `FreshSub` (added to `unifyRowsB_complete` / `solveRows_complete`): its image is part of an
  earlier flexible row's (the split case of Rémy's step), so it inherits the fit (`SubRowT.fits`).
* **Inherited labels.** A row `v` resolving to `u`: σ'(v)'s labels are the solution's labels
  followed by σ'(u)'s (`sol_perm`), so σ'(u) fits v's constraint and those labels
  (`Tail2.Fits.part`).
* **Adjacent labels.** The instantiated body is well-formed: it has the same flat-sorted form as
  the meet under σ (`body_below` now also returns this transfer and `FreshSub`), and
  well-formedness only sees flat views (`Sig2.WF_flatSort_iff`). In a well-formed instance, an
  occurring row variable's witness fits the labels next to it (`Sig2.adj_fits`); a row that does
  not occur has none (`Sig2.adj_nil`).
The meet's variables are bounded by its counter (`Sig2.meetB_wk`), which `body_below`'s transfer
needs.

**Left open** (as before): relating `LowerUnder` to `ASub2` derivations of the lower bound; then
the smaller items (signature `where`, coe2 completeness, `nf` under row substitutions) and the
remaining Layer 1 results.

## J4 2b: from derivations to sharing σ (2026-12-16)

`Join2bBridge.lean`, no `sorry`. Two derivations `∃kZ. Z ≤ ∃ksᵢ. {rᵢ}` give witnesses
`(tsᵢ, rsᵢ)`; `joinWit` combines them on the solver's context `ks₂ ++ ks₁ ++ Γ` (Γ moved past
`kZ`, the row part of a type binder out of the way, any `ext` on the meet's fresh rows).
**`LowerUnder.of_wit`**: if each witness substitution respects kinds and lacks constraints
(`Subst2.Ok`), the combination satisfies `LowerUnder` (the operands under it are the
instantiated operands, by `subst_ext_fv` on their free variables). **`joinFlex_J4_of_sub`**:
J4 2b (definedness of the meet; principality) stated directly from the derivations.

**Gap found.** `ASubH.ex` (and `fct`) only ask the row witnesses to *fit* (`WitFits`); they need
not be well-kinded or well-formed. Witness components are supertypes of the lower bound's, and a
supertype's functor domain is a *sub*type, which may carry extra, ill-formed fields: e.g.
`{f : {a : int} → {}} ≤ ∃ρ.{..ρ}` with `ρ := {f : {a : int, a : int} → {}}` (a repeated label).
The principality proof uses well-formed witnesses (the meet is well-formed under σ, no repeated
labels for the solver), so the bridge keeps `Subst2.Ok` as a hypothesis. The spec's J4 says only
that an instantiation "maps the operands' rows to rows that fit their lacks constraints".

**Decision (2026-12-16):** J4 2b requires well-formed witnesses: a sharing lower bound's
witnesses are well-kinded, well-formed and fit (`Subst2.Ok`), as `joinFlex_J4_of_sub` assumes;
the spec's J4 is restated. Adding the premise to `ASub2`'s (ex)/(fct) rules is future work (it
would mean redoing S1, M2 soundness and what builds on them).

## Signature `where type` in Layer 2 (2026-12-16)

`Source2.lean`: `S where type p = T` (`SigE2.whereType`). As Layer 1's `ASig.whereType`, the
component at `p` must be `[= α]` for a type binder α of S's prefix; α is instantiated with T
(elaborated in the outer context, shifted past the prefix) and `nf` collects the binder, as for
`where row`. Tests in `Source2Tests.lean` (transparency for clients, a failing refinement, a
non-abstract component, a row binder in front). Signature elaboration carries no proof
obligations (E2 is about module elaboration), so none are added.

## C2 completeness: `coe2` succeeds when `subA` accepts (2026-12-16)

`Coerce2Complete.lean`, no `sorry`. `coe2` follows `subA` step by step, so the proof is an
induction on fuel (`coe2_complete`, with `coeA2` for `asubA` and `coeR_complete` for records).
The two differ in two places:
* `coe2` checks that its witnesses are well-kinded (`witWKB`). The exact witnesses are parts of
  the well-formed source (`wits_ok`, via `Sig2.lookupPath_ok` and `rem_ok`); the solver's are
  assumed well-kinded and well-formed (`SolverOk`). The instantiated sides then stay
  well-kinded and well-formed (`Subst2.inst_ok'`, W4), which the induction needs.
* `coe2` finds a field by its access path in `⟦r⟧` (`Row2.access`), which stops at a `•` label;
  well-formed rows have none, so the path exists whenever the flat view has the field
  (`Row2.access_of_lookup`, `Row2.tailAccess_of_tailVar`).
`Solver.none` (the exact rule) satisfies `SolverOk` (`coe2_complete_exact`). Whether
`d8Solver` does (well-formedness of its glb/lub construction) is open; it is unverified by
design, and its proposals are checked by `subA`, not by `coe2`'s well-kindedness test.

## `nf` under arbitrary substitutions (2026-12-16)

`NormalForm2RowSubst.lean`: `Sig2.nf_subst`, `ASig2.nf_subst`: `nf (Σ[σ]) = nf ((nf Σ)[σ])` for
any σ respecting kinds and lacks constraints (`Subst2.Ok`), arbitrary rows included. No new
induction: Σ and `nf Σ` are equivalent (N2), S1 carries the equivalence through σ, W4 keeps both
instances well-formed, and N1 extended (`nf_canonical`) equates their normal forms.

## Matching with unrooted type variables: the algorithm (2026-12-16)

User decision: port Layer 1's `MatchGen` (unification under a mixed prefix) to Layer 2.
`Match2Gen.lean`, `matchG2`: the exact rule for rows, unification for all type witnesses (spec
§4, step 2). Design:
* **Global form, locally nameless.** Free variables are fixed ids (outer `i` ↦ `2i+1`, slots
  `2k`); de Bruijn indices still bind inside, and a global id `g` appears as `g + d` under `d`
  binders, so the walk instantiates binders with `Subst2.inst` and needs no environments (Layer 1
  carried environments instead).
* Abstract binders (target functor's `∀`, source's `∃`) become constants; row constants keep
  their lacks sets (`G2.kinds`), which `fitsG` reads. Instantiated type binders become flexible
  slots with the constants in scope; instantiated row binders get their exact remainder from the
  source in global form (`rowWit`, unchanged), lacks-checked. Rows are never unified.
* Equations: `[τ] ≤ [τ']`, `[= τ]`, and for `[= Ξ]` the structural equations of the normal
  forms (`Sig2.structEqs`), their binders closed by fresh constants (`closeD`). Solved once by
  Layer 1's `unifyP`, grounded, escape-checked; witnesses translated back (`backG`).
* No D8 fallback here (exact rule); `subA` keeps D8.
Tests: `Match2GenTests.lean` (Layer 1's cases in Layer 2 syntax; rows with lacks; an unrooted α
next to a row in a functor domain solved from the codomain; outer rigid rows; a case `asubA`
rejects). Next: soundness (`Match2GenSound.lean`), then wiring it into the checker.

## Matching with unrooted type variables: soundness (2026-12-16)

`Match2GenSound.lean`, no `sorry`, no hypotheses on the signatures. **`matchG2_sound`**: if
`matchG2` returns witnesses, they fit and `Σ ≤ Σ'[τ̄, r̄]`; `matchG2_asub` gives `ASub2`.
Proof structure:
* **Reading back.** After solving, global ids are read in a local context Δ by
  `Jg ρ θ = ofTy θ ; ρ` (θ the grounded solution, ρ a renaming of rigid ids into Δ). Under a
  binder of arity n, ρ is extended by the new constants and shifted (`extR`). The escape check
  (`Fin2.esc`) makes θ's images mention only rigid ids in scope (`Allowed`), so the reading of
  everything met earlier is just shifted (`Ty.subst_extR`).
* **Binders.** Instantiating with constants then reading is the lifted reading (`const_sig`);
  instantiating with witnesses then reading is the lifted reading followed by `inst` with the
  read witnesses (`wit_sig`). The invariant `Pt` (state extended by the final one, scope older
  than the counter and never flexible, ρ respecting kinds) is kept by `Pt.step`, which also
  gives the witnesses' fits (`step_fits`, from `fitsG`).
* **Scope of free ids** (`TyOkG`, `RowOkG`) propagates through both instantiations
  (`step_tyOk_const`, `step_tyOk_wit`, using that remainders' variables are the source's,
  `rowWit_fv`).
* **`[= Ξ]`** (`sig_sound`): the closed structural equations give `DHolds θ` (the closing
  constants are fresh and fixed), then `structEqs_sound` and N2's equivalence; this needs that
  `nf` adds no free type variables (`ASig2.tyFv_nf`, via `nf_ofTy`) and a membership version of
  the equations' variables (`structEqs_mem`).
Algorithm adjustments made for the proof (behaviour unchanged on the tests): constants' kinds
live in the scope (`Scope`), placeholder witnesses at the other kind are `int` and `∅`,
`backG` reads constants then shifts everything else, `outG` names the outer embedding.

**Open:** `matchG2` completeness (Layer 1's `MatchGenComplete` analogue), and wiring it into
the checker (`asubA` could fall back to it when a type witness is unrooted) and into
elaboration (`coeA2` needs the witnesses, which `matchG2` returns).

## Unrooted type variables in the checker and elaboration (2026-12-16)

The `Solver` hook now proposes type witnesses too: `Solver` returns `(types, rows)`, and the
checker (`subA`, `asubA`), coercion generation (`pickFct`, `pickEx`) and application
(`matchApp`, new fallback when the exact witnesses are missing) try the solver's pair after the
exact witnesses. Soundness is unchanged (everything is re-checked); `coe2_complete` now asks
`SolverOk` for the solver's types as well.
* `d8Solver` returns the exact type witnesses when the problem has them (its behaviour is
  unchanged), else `int`.
* `genSolver` (`Match2GenSolver.lean`): D8 when every type binder is rooted in the root
  signature; otherwise the generator (`matchG2` for `∃` and application, `matchFctG2` for a
  functor's `∀`; exact rows, so application stays exact, D1). Found by the tests: an unrooted
  α that does not occur in a functor's domain gets `int` from lookup, so `wits` succeeds, yet α
  may occur in the codomain; hence the rootedness test rather than "`wits` failed".
* `Source2` uses `genSolver`. Tests: `Match2GenSolver.lean` (D8 vs generator), and in
  `Source2Tests.lean` sealing and functor application against `S₀ − t`
  (`∃α. {x : [α], f : [α → α]}` with α := `int → int`).
Open: `matchG2` completeness; `SolverOk genSolver` (WK/WF of the generator's witnesses), which
`coe2_complete` would need for `genSolver`.

## Matching with unrooted type variables: completeness, stage 1 (2026-12-17)

User decision (2026-12-16): option B, completeness for types given exact rows, staged.
`Match2GenComplete.lean`, no `sorry`. **`matchG2_complete`**: if `ASubXH Γ n (∃ks. Σ) (∃ks'. Σ')`
and `n ≤ f + 1`, then `matchG2 f` succeeds.
* `SubXH`/`ASubXH`/`FSubXH`: subtyping with exact witnesses (`ExactWits`: each row witness is
  `rowWit`'s exact remainder and fits; type witnesses well-kinded; `int`/`∅` at the other kind),
  fields found by lookup. Stage 1 has no rule for `[= Ξ]` components. `SubXH.sub`: it is a
  sub-relation of `Sub2`.
* The exact remainder commutes with row renamings (`rowWit_subst_rowVar`, via
  `pathsWhere_subst`, `lookupPath_subst_rowVar`, `rem_subst_rowVar`), so the generator's
  remainders read back to the declarative ones.
* Invariants: `SPt` (state and an assignment ρg of the flexible slots: equations solved, slots'
  values within their scopes, equations mention existing ids) and `ScPt` (scope: R keeps kinds,
  is injective on rigid ids in scope, U picks preimages). At a binder (`binder_complete`) the
  declarative type witnesses, translated to global ids through U, are assigned to the new slots
  (`updT`); the reading back of the instantiation is the declarative one. `SPt`/`ScPt` imply the
  soundness invariants (`ScPt.ptF`, `SPt.fin`), so the soundness step lemmas are reused.
* `gSub2_complete`/`gASub2_complete`/`gRec2_complete`: the generator succeeds and the final
  assignment solves its equations. The top level then uses `unifyP_complete` (the assignment
  fixes rigid ids injectively) and passes the escape check: a non-flexible variable of θ's image
  stays in the assignment's image (mgu), which respects scopes.

## Matching with unrooted type variables: completeness, stage 2 (2026-12-17)

`[= Ξ]` components. `SubXH.sig` asks for mutual subtyping (so `SubXH.sub` keeps the height) and
equal normal forms (which follow from it for well-formed signatures, `ASig2.nf_canonical`; the
generator needs them directly). `matchG2_complete` now covers all components. Proof of the case
(`sig_complete`):
* `nf` commutes with the reading `Jg R ρ` (`ASig2.nf_Jg`: it is a `Subst2.tr`, a type
  substitution with a row renaming, so `nf_tr` applies, and flattening is the identity on normal
  forms renamed by variables). So the global normal forms are equal under the reading.
* `structEqs_complete` needs a row substitution that is injective on variables, but R is
  injective only on ids allowed in the scope. `dblR` (2·R on allowed ids, odd elsewhere) is
  globally injective and agrees, on the normal forms' free variables, with the reading followed
  by doubling. Both sides are doubled, the equations come out complete under `dblR`, and they
  transfer to the assignment because a type substitution followed by an injective renaming is
  cancellable under binders (`DHolds.of_ren`).
* The closed equations hold under the assignment because it fixes the fresh closing constants
  (`closeD_subst`, `SPt.addDEqs`); their ids stay below the counter (`structEqs_mem`).

## The checker's solver is `SolverOk` (2026-12-17)

`SolverOk` is unconditional (any problem), and D8 is unverified by design, so instead of proving
the proposals well-formed, `genSolver` checks them: `genSolver := rawGenSolver.guard`, where
`Solver.guard` passes a proposal on only when `witOkB` holds (`witWKB`, plus `Tail2.wfB` for
each row witness; `Sig2.wfB` decides WF with `rootsAllB` and `lacksB`). The checker re-checks
proposals anyway, so soundness is unchanged; tests unchanged. `Match2GenSolverOk.lean`:
`wfB_sound`, `witOkB_sound`, `Solver.guard_ok`, **`genSolver_ok`**, and **`coe2_complete_gen`**
(C2 completeness for the solver Source2 uses).

## Retiring Layer 1 (2026-12-17)

User decision: keep a thin row-free core, delete the rest. Layer 2 used from Layer 1 only: core
types and substitutions, the unifiers with their specs, the target and translation, source core
syntax and elaboration helpers, values, and Layer 1's `Sig`/`ASig`/`Fields` for the embedding
laws (`Sig.emb_subst`, `Sig.tr_emb`; found by a metaprogram over the environment).
* New `Unify.lean` (from `Rows`, `Join`, `UnifyFacts`, `JoinGen`, `Metatheory`, `NormalForm`,
  `NormalFormGen`, `MatchGenSound`): `unifyP`/`unify`/`unifyD` and their specs, `Ty.fv`,
  `Subst.shiftBy`, `dedupNat`, composition and shift/lift lemmas.
* New `ElabCore.lean` (from `Source`, `ElabSound`, `Representation`, `Coerce`): `TyE`, `ExpE`,
  `SPath`, `repack1/2`, `Tm.under` and their typing lemmas, `Value` and canonical forms.
* `Target.lean` imports `Unify` (was `MatchGenComplete`); `Translate.lean` keeps only `tr`.
* Deleted: `Sub`, `Rows`, `RowsTests`, `Layer1Facts`, `Join`, `JoinTests`, `UnifyFacts`,
  `JoinFacts`, `Matching`, `NormalForm`, `Metatheory`, `NormalFormGen`, `NormalFormN1`,
  `JoinGen`, `MatchGen`, `MatchGenSound`, `MatchGenComplete`, `Coerce`, `Source`, `ElabSound`,
  `Representation`. The prototypes (`Proto*`) stay. Build: 141 jobs (was 179).
* `layer1-spec.md` §9 maps each Layer 1 result to its Layer 2 counterpart; O1 and
  `Sub.witness_unique` have none. The old proofs are in the history (commit `cbbaf180dbfe`).

## C10 done, P5 dropped (2026-12-17)

**C10** (generative abstract rows) already holds in Lean: application returns the functor's
`∃ρ. …` result and the binding sequence hoists each result's binders separately, as for types.
Tests in `Source2Tests.lean`: `functor Mk (X : sig end) = Impl :> SERVER`, `A = Mk E`,
`B = Mk E` give two hidden rows; `A.Register A.H` and `B.Register B.H` check, `A.Register B.H`
is rejected. `elabM2_sound` covers the terms; nothing new to prove.

**P5 oracle dropped** (user decision): the Lean checker's soundness and completeness proofs
supersede a differential test against the prototype, and the prototype's key examples are
already Lean tests. Residual gap, noted: D8 (`d8Solver`) stays tested-not-proved (M4); its
prototype cases could be ported as `#guard`s if needed.

With this, the core scope's open list is empty. Remaining lines (not core): type safety of the
target (closes the I1 caveat), kinding in `Tm.infer`, `ASub2` requiring WF witnesses (J4 2b
bridge), `with` in W5, M3 widening.

## Docs brought up to date (2026-12-17)

After the big-picture review: the site's Results page now covers Layer 2 (theorem names checked
against the build) and opens with "What the results do and do not say"; Front, Goals and
Roadmap pages carry current statuses; `roadmap.md` has a "Status and caveats" section, M1 is
marked open (nothing done, now stated for Layer 2), M2 done; spec §9's K2 and O2 rows filled.
The review's correction: the core scope is *not* finished, M1 (target type safety, kinding,
declarative judgement and elaboration completeness, conservativity over F-ing) is open.

## M1.1: target type safety (2026-12-17)

User: "let's close the formal gaps" (M1, in order). `TargetSafety.lean` (about 400 lines, no
`sorry`): call-by-value small-step `Step` (beta, type beta, unpack of a pack, projection,
left-to-right congruences); term substitution `Tm.subst j v` with `v` given in the result context
(weakened under term binders, type-shifted under type binders); inversion lemmas for `infer`;
`Tm.infer_subst`; **`Step.preserve`** (any context), canonical forms for `lam`/`tlam`,
**`Tm.progress`**, **`type_safety`** (multi-step). `Representation2.lean`:
**`eval_representation2`** (I2 for the value a module evaluates to) and **`elab_safe`**.
Kinding is not needed: `infer` treats out-of-scope type variables as opaque constants.
**Next:** M1.2 kinding in the target.

## M1.2: kinding in the target, in progress (2026-12-17)

User decisions: (b) a separate well-scopedness judgement, not a scope-checking `Tm.infer`; and
well-scopedness of elaborated signatures is to be *proved preserved*, not checked at run time.
Done so far:
* `TargetScope.lean` (stage 1): `FTy.WS`, `Tm.WS`; `Sig2.WS_tr` (translations of well-kinded
  signatures are well-scoped), `witTys_WS`, `coe2_ws`/`coeA2_ws` (coercions are well-scoped, so
  every solver witness is in scope).
* `UnifyFv.lean`: `unifyP_fv`, `unifyD_fv` (solutions mention only the equations' (free)
  variables), needed for the joins.
Plan for stage 2 (refined): the elaboration invariant is *scoping* (every free type and row
variable `< |kinds|`), not full well-kindedness. Scoping is what `Tm.WS` needs; kinds are needed
only by coercions and witnesses, which the elaborator already checks. Full well-kindedness
preservation (for M1.3's completeness: showing the elaborator's `wkB` checks pass) needs kind
tracking through the 2b join's solver, and is deferred to M1.3. Steps: scoping predicate on
`Sig2` with its `tr` lemma; preservation by `ext`, `remove`, `diff`, `override`, `close`, `nf`,
`where row`/`where type`, `seqRow`, the 2a and 2b joins; then `elabS2`/`elabM2` produce
well-scoped signatures and terms (`Cx` invariant: environment entries scoped).

## M1.2 done: kinding in the target (2026-12-17)

The stage 2 plan changed back from scoping to full well-kindedness: the join's existing lemmas
take well-kinded operands, so a scoping invariant would have meant re-proving them, and M1.3
needs well-kindedness anyway. Files: `OpsWK.lean` (close, remove, diff, ext, override, seqRow,
where row/type), `JoinWK.lean` (2a meet: well-kinded, equations' free variables type-kinded
(`EqK`); `unifyD_wk`; `ASig2.join_wk`), `JoinFlexWK.lean` (kind-compatible contexts `KindLe`;
`meetB_eqK`, `pairEqs_eqK`; the solver's keys and tails are rows (`unifyRowsB_fresh`,
`solveRowsB_tails`); resolved rows well-kinded; `joinOut_renOk`, `joinKinds_le`;
**`ASig2.joinFlex_wk`**, **`ASig2.joinB_wk`**), `ElabWK.lean` (term scoping under weakening,
type shifting, repacking, record building; `CxWK`; **`elabS2_wk`**, **`elabM2_ws`**,
**`elab_ws`**). M1.3 can use `elabS2_wk`/`elabM2_ws` to show the elaborator's `wkB` checks
pass. **Next:** M1.3 (declarative module judgement and elaboration completeness) and M1.4
(conservativity over F-ing), which share F-ing's declarative rules.

## M1.3/M1.4 design proposal (2026-12-17)

Drafted in `m1-declarative.md`. Relational rules `C ⊢ M : Ξ` mirroring the elaborator, with
existential witnesses only at application (type witnesses; rows by the exact remainder, D1)
and `ASub2` premises at sealing and binder-dropping operations; no terms. Targets: determinacy,
soundness w.r.t. the rules, completeness, so the elaborator decides the rules. Two gaps found:
fixed fuel (`elabFuel = 256`) and `WF` preservation (M1.2 proved only `WK`). M1.4: a separate
F-ing reference (`Fing.lean`, from JFP 2014), `FSub ↔ Sub2` and `FingM ↔ ⊢` on row-free
sources; terms checked rule by rule in the spec. Decided (user): rules mirroring the elaborator, fuel as a parameter, M1.4 in Lean for signatures
plus a spec check for terms.

**Step 0 done (2026-12-17).** Fuel is a field of `Cx` (`fuel : Nat := elabFuel`, kept by
`Cx.bind`/`Cx.push`), used for matching and coercions. `elab_ws`, `elab_representation2`,
`eval_representation2` and `elab_safe` now hold for any fuel `⟨[], [], [], f⟩`.

**Step 1 done (2026-12-17): `Decl2.lean`.** `DeclM`/`DeclB`/`DeclBs` with the elaborator's
shape; signatures, types, expressions and paths by their functions; module operations by the
spec's `ASig2.ext`/`override`/`remove`; subtyping premises in `SubXH` (user decision: completeness
cannot be stated against `Sub2`, whose nested row witnesses go to the unverified D8 search);
application asks a determined codomain (user decision: reject undetermined applications, which
the elaborator grounded to `int`). `DeclM.det`: determinacy. New steps: 1b (the elaborator
rejects undetermined applications) and 3b (the checker is complete for `SubXH`). See
`m1-declarative.md` §4–§5.

**Step 1b done (2026-12-17).** User decision: detect undetermined applications syntactically.
`Sig2.detVars` (type variables at `val`/`type` components reached through records) and
`appDetB` in `Source2.lean`; the elaborator's application checks it. `Decl2.lean`: the rule's
premise `AppDet`, `Sig2.det_agree` (two instances above a common subtype agree on determined
variables), `AppWits.unique`, determinacy from it. Tests: `S − a` with `a` only in a nested
functor's domain and used by the codomain is rejected (it was accepted with `a := int`; checked
by disabling the check), accepted with `val v : a` or when the codomain does not use `a`.

**Step 2 done (2026-12-17): `Decl2Sound.lean`, `elabM2_decl`.** Elaboration ⇒ the rules with
the spec's subtyping. The rules are now generic in the subtyping relation (`SubRel`; `exactRel`
= `SubXH`, `specRel` = `Sub2`, `DeclM.toSpec`), giving the sandwich `DeclM exactRel ⇒ elab ⇒
DeclM specRel` (same Ξ); the gap is D8's. The application rule keeps the WK side conditions
(needed for uniqueness: placeholder witnesses are unconstrained), and the elaborator checks the
exact remainder explicitly (`exactRowsB`). Helper facts: `coeA2_asub`, `finishM_close`,
`ASig2.overrideWith_eq`. Proof went through first time (about 250 lines).

**Step 3, part 1: shadowing fix (2026-12-17).** While starting WF preservation: a structure whose
binding shadows a sealed module with an abstract row kept the row binder, now unused and unrooted,
so the elaborated signature was not WF (found with `wfB`). Signature `with` had the same issue
(`nf` collects unused binders but does not check rooting). Fixed like module operations:
structures and module `with` end with `finishM` (collect, check rooting, coerce), signature `with`
with `close` before `nf`. The rules' `struct`/`with_` take a `close` premise. Programs where a
shadowed abstract row is still referenced (unrooted) are now rejected, as module operations
already did. User chose (2026-12-17) to prove WF preservation including both joins (the join's
WF was never proved; J1 gives only "below both operands").

**Step 3, part 2 (2026-12-17).** `ElabWF.lean`: `nf` is WF when only the row binders that occur
are rooted (`ASig2.nf_wf'`, with `Sig2.rowFv_nf`); the 2a meet and join are WF
(`Sig2.meet_wf`, `ASig2.join_wf`). Small-scope check before proving the 2b join WF: 5,968 defined
joins over 174 WF signatures, all WF. Second gap found: a source label equal to the reserved `•`
(nested tails in the translation) was accepted, giving a non-WF signature; `seqRow` now rejects
it (tests).

**Step 3 done except the 2b join (2026-12-17).** `ElabWF.lean`: environments (`CxOk`,
`resolve_wf`), records (`seqRow_wf`, `seqRow_rooted`), signatures (`elabS2_wf`, incl. `where
row` via `nf_wf'` and `rowAt_ok`), modules (`elabM2_wf`, application via `WF_inst` with
`rowWit_ok`), `elab_wf_of`. All given `JoinFlexWF` (the 2b join returns WF signatures), which
the user decided to prove last (after steps 3b and 4), as an explicit hypothesis meanwhile.

**Bug fixed (2026-12-17): shadowing took the earlier value.** Found while planning step 4's
record-builder lemmas: `elabBs2` built the new record with sources `[old structure, new
binding]`, and `Tm.buildR` takes a field from the first source with that label *and the same
signature*, so `struct val x = 1; val x = 2 end` produced `x = 1` (typing theorems cannot see
this: both fields have type `int`). Sources are now `[new binding, old structure]`; test added.
Step 3b is deferred after step 4 (user decision): step 4 is proved against the checker relation
`checkRel` (the elaborator's checker accepts for all large enough fuel), and 3b (SubXH ⊆
checkRel) composes later.

**Step 4, part 1 (2026-12-17): `finishM` repacks directly.** Collecting binders (`gc`) only
drops binders that do not occur and renames the others in order, so the coercion is a plain
repack (`gcCoe`: unpack, pack with the kept binders as witnesses), typed by `gcCoe_typed`
(instantiating the renamed body with the kept binders gives the body back, `gc_inst_eq`) and
scoped by `gcCoe_ws`. Before, `finishM` called the coercion generator, so its success depended
on the checker (and on step 3b) and on fuel; now it needs neither. The decidable WK check stays
(it always passes, M1.2).

Plan for step 4 (refined): completeness against the rules with exact subtyping, assuming as
named hypotheses what step 3b will prove: (H1) the checker accepts `SubXH` for all large fuel,
(H2) application with an unrooted type parameter (the matcher path) succeeds; plus `JoinFlexWF`.
This replaces the separate `checkRel` relation: same order of work, simpler statement.

**Step 4 done given 3b (2026-12-17): `Decl2Complete.lean`, `elab_complete_of`.** If the rules
with exact subtyping give a closed `M : Ξ`, the elaborator returns `Ξ` for all large enough fuel.
Assumed as named hypotheses (no `sorry`): `CheckerComplete` (the checker accepts `ASubXH`
between WK/WF signatures for all large fuel) and `MatchAppComplete` (matching for application
finds witnesses passing its checks with the same codomain), both step 3b, and `JoinFlexWF`
(step 3). Pieces: fuel independence of signature elaboration (`elabS2_fuel`), record builder
completeness (`Tm.buildR_ofFlat`, `Tm.buildR_two`, shapes of `+`/`//`/`seqRow` results),
`removePath2_complete`, `finishM_complete` (with `finishM` repacking directly), rooting
check completeness (`rootsAllB_complete`). Next: 3b, then `JoinFlexWF`.

**Bug fixed (2026-12-17): the solver's problems were mis-scoped.** Starting step 3b: when exact
witnesses fail, `subA`/`asubA` (and `pickFct`/`pickEx`) call the solver with problems whose two
sides must share one context. The flexible side was passed under its own binders over Γ, not
moved under the other side's binders, so outer variables pointed at the wrong binders: e.g. with
Γ = [α], `∃β. {a : [β], b : [α]} ≤ ∃γ. {a : [γ], b : [α]}` (γ unrooted) was rejected. Soundness
was unaffected (the checker re-checks the solver's witnesses); completeness was not. The
problems are now built by `fctProbs`/`exProbs` with the shift; tests in `Match2GenSolver.lean`.

**Exact subtyping's `[= Ξ]` rule asks exact subtyping both ways (2026-12-17).** `SubXH.sig` now
takes `ASubXH` both ways (and equal normal forms, as before) instead of plain `ASubH`. The
checker compares `[= Ξ]` components by `asubA` both ways, so it can only be complete for the
exact relation there; it cannot use normal forms (`NormalForm2` imports `Match2`). Only
`SubXH.sub` needed adjusting.

**Step 3b done on the rooted fragment (2026-12-17): `CheckerRooted.lean`.** User decision:
prove the rooted part now (every type parameter rooted at a `type` component, `Sig2.Rt`, by
lookup), leave the unrooted matcher path as the hypotheses `CheckerComplete`/`MatchAppComplete`.
Lemmas: lookup under substitution, rootedness under renaming/substitution (`Rt_subst`), roots
vs lookups on WF signatures (`typeRoot_lookup`, `typeRoot_isSome`), exact subtyping along a path
(`SubXH.path`), exact witnesses exist and agree with a derivation's (`wits_agree`,
`inst_agree`), exact witnesses instantiate well (`ExactWits.inst`), and the checker induction
(`subA_rooted`/`asubA_rooted`/`fsub_rooted`). Result: `elab_complete_rooted` — the rooted rules
⇒ the elaborator returns the same Ξ, assuming only `JoinFlexWF`. About 600 lines.

**M1.3 done on the rooted fragment (2026-12-17).** User decision: the 2b join checks that its
result is well-formed (`wfB`, moved to `Join2b.lean`), rather than proving it; `joinFlexWF` is
immediate, J4 2b definedness gains the conjunct "and the result is well-formed" (not yet proved
to hold under a lower bound). Final theorems (`CheckerRooted.lean`): `elab_wf` (elaborated
signatures are WF), `elab_complete_rooted'` (rooted rules ⇒ elaborator returns the same Ξ, no
hypotheses), `elab_complete_exact` (exact rules, given the open `CheckerComplete` /
`MatchAppComplete`); with `elabM2_decl` (elaborator ⇒ rules with `Sub2`) and `DeclM.det`.
Next: M1.4 (conservativity over F-ing), site update.

**M1.4 started (2026-12-17).** User decisions: compare F-ing's rules (row-free core,
generative functors; val/type/module/signature/include, sealing, application to paths,
`where type`) with our *rooted* rules, signatures equal up to normal forms. And: structures and
module `with` now drop only unused *row* binders (`gcOrder`/`gc`/`close` take a flag `kt`;
`finishM kt`, `gcCoe kt`), keeping unused type binders as F-ing does, so on row-free programs
our elaboration follows F-ing's step by step. Consequence found: F-ing's structure signatures
may have unrooted (even occurring) type binders, e.g. `struct module A = (M :> sig type t; val
x : t end); val y = A.x; module A = struct end end : ∃α. {y : [α], A : {}}`; only target-side
binders are instantiated, so the rooted fragment's rootedness must become polarity-aware.

**`where type` no longer normalises (2026-12-17, user decision for M1.4).** `S where type p = T`
substitutes and drops the binder with `close`, keeping binder and field order (as F-ing's rule),
instead of applying `nf`. Signatures stay WF and nf-equivalent; tests updated. With structures
keeping unused type binders, row-free elaboration now follows F-ing's rules syntactically.
Also decided: M1.4 uses a *row-free* relation with polarity-aware rootedness (targets' ∃
binders and functors' binders rooted, sources' ∃ binders free); M1.3's rooted theorem stays.

**M1.4 progress (2026-12-17).** `FingChecker.lean`: row-free signatures (`RF`), rootedness by
polarity (`RtP` sources: functor binders rooted in their domain; `RtN` targets: `∃` binders
rooted), relation `rfRel`, checker and application matching complete for it,
`elab_complete_rf` (no hypotheses). `Fing.lean`: F-ing's subtyping (`FSub`/`FASub`/`FFields`,
Fig. 10, witnesses are well-kinded types) coincides with exact subtyping on row-free signatures
(`SubXH.fing`; `FSub.exact` on WK/WF ones, `[= Ξ]` via `nf_canonical`).

Plan for the rest: F-ing's rules `FingS`/`FingD`/`FingDs` (signatures; declarations with
distinct labels, concatenated records) and `FingM`/`FingB`/`FingBs` (modules; structures with
shadowing, application with type witnesses and `FSub`, sealing with `FASub`), representation as
ours; row-free sources (`RFS`/`RFM`…); invariants: F-ing signature outputs fully rooted (`Rt`),
module outputs `RtP`, environment entries `RF ∧ RtP`; WK/WF of outputs via our elaborator
(completeness + `elab_wf`). Theorems: `FingS ↔ elabS2 = some`, `FingM ↔ DeclM rfRel` (same
signature, syntactically), corollary: the elaborator accepts exactly F-ing's row-free programs.

**M1.4 done (2026-12-18): conservativity over F-ing.** `FingRules.lean`: F-ing's rules for the
row-free fragment (JFP 2014; signatures, declarations with distinct labels, structures with
shadowing, generative functors, application with type witnesses and `FSub`, sealing with
`FASub`), represented as ours. `FingConserv.lean`: `fingS_iff` (F-ing's signature rules ⇔ our
signature elaboration, row-free signatures, row-free context). `FingConservM.lean`: invariants
(F-ing signature outputs rooted in both polarities, `FingS.rt`, via `tyRooted_seq` and
`tyRooted_where`; module outputs rooted as sources), `fingM_iff` (F-ing's module rules ⇔ our
row-free rules `rfRel`, same signature syntactically), and `elab_of_fing` (every F-ing-typable
row-free program elaborates, with F-ing's signature). Not yet proved: the converse corollary
(whatever the elaborator accepts in the fragment is F-ing-typable); it needs the elaborator's
subtyping (`Sub2`, from `elabM2_decl`) converted to F-ing's on row-free signatures (witnesses
may be ill-kinded for unused binders), or the elaborator shown sound for `rfRel` directly.

**M1.4 converse done (2026-12-18): `FingSound.lean`, `elab_iff_fing`.** A closed row-free
program elaborates with signature Ξ (for enough fuel) iff F-ing's rules give it Ξ. The converse
direction avoids `Sub2`: the checker's acceptance gives F-ing's subtyping directly
(`subA_fing`/`asubA_fing`), since every witness it uses is well-kinded (lookups in a
well-kinded source, `int`, or the guarded solver's); with F-ing's reflexivity (`FSub.refl`) for
the checker's equality shortcut, and `coeA2_fing` for sealing. M1.4 has no remaining gap for
the chosen fragment.

**D-Doc: the worked examples run on the Lean elaborator (2026-12-18).** `ExamplesTests.lean`:
`layer2.md` §7 Examples 1 (`Cached` on `WEATHER`: extra components kept through ρ, sharing
`C.wind = W.wind`, `C` matches `WEATHER` again, `Cached C` rejected, `Cached (C − flush)`
accepted), 2 (an argument already having `flush` is rejected), 3 (sealing again packs fresh
types), 5 (`G₁ ≤ G₂`, not `G₂ ≤ G₁`), and `design.md`'s `AddLogging`; Example 6 (`SERVER`) was
already in `Source2Tests.lean`. All as the design says; nothing needed changing.

**D-Doc done (2026-12-18).** User decision: extend the site. New pages Semantics (the calculus:
signatures with rows, operations, subtyping and matching, the join, `nf`, elaboration into Fω,
declarative rules) and Examples (Cached on WEATHER, lacks of codomain labels, sealing again,
functor subtyping with rigid rows, AddLogging, SERVER, override vs `where type`, each checked in
`ExamplesTests.lean`/`Source2Tests.lean`); Front's status refreshed; a backslash-rendering bug
(`\\` in code blocks) fixed on Idea.

**Closing the gaps (user decision 2026-12-18): all four** — J4 2b WF conjunct, unrooted
completeness (`CheckerComplete`, `MatchAppComplete`), the D8 solver (reopening the "tested,
not proved" decision; design step first), fuel and termination. Order: J4, fuel, unrooted, D8.

**Plan: the J4 2b WF conjunct (gap 1).** Show that under `joinFlex_J4_defined`'s hypotheses
(WK/WF operands, WF lower bound Z with `LowerUnder`, `MeetSat`) the join's result
`joinResult = (∃ks'. m[τ]).nf` passes `wfB`. Via `ASig2.nf_wf'`, three parts:
1. *WK of the body* `m[τ]` in `ks' ++ Γ`: as in `JoinFlexWK` (pre-nf facts there).
2. *Labels and lacks of the body*: labels distinct and no `•` reflect back from the WF instance
   `m[τ][W]` (`body_below`, `Sig2.WF_of_flatSort_eq` as in `joinFlex_J4_principal`); a record's
   tail that is a result binder `i` lacks the record's labels by construction (`joinKinds` puts
   `body.adj i` into `i`'s constraint); outer and nested tails keep their kinds under `W`.
3. *Rootedness of the occurring result binders* (`RootsOcc`): the crux. Every unsolved variable
   occurring in `m[τ]` is the final tail of `τ(u)` for an operand row binder or a fresh meet
   tail `u`; every operand binder is rooted in its operand at a path that exists in the meet
   (the meet keeps all fields), where the meet's record (or row component) has a tail `w` with
   final tail of `τ(w)` = final tail of `τ(u)` (absorption requests hold for τ: `joinSol_sat`,
   available here since a sharing σ exists, `Resp σ φ`); fresh tails are rooted at their own
   record. Fields inside resolved rows come from operand fields, so their variables are again
   final tails of operand binders (induction along the solver's acyclic order, `rows_fix`).
Estimate 800–1,500 lines.

**Gap 1 progress (2026-12-18): `Join2bWFJ4.lean`.** F3 `SubH.rooted` (subtyping reflects
rootedness) and F5 `Sig2.meetB_rooted` (every variable of the meet's result is an operand
variable or rooted in the result) are proved. With F2 (the body is below each operand under the
join's substitution, as in `joinFlex_sub`) and F4 (`Sig2.Rooted_subst'`), the final tail of
τ's image of every *anchor* (a variable of the meet's result or an operand variable) is rooted
in the body. Remaining (F6): every variable occurring in the body is the final tail of an
anchor's image — fields of resolved rows come from operand fields, so their variables are
again images of anchors; needs the resolution's fixpoint (`rows_fix`, available under J4) and an
induction on resolved rows.

**Gap 1 closed (2026-12-18).** `Join2bWFJ4.lean`: `joinResult_wfB` — under J4's hypotheses
plus "the operands root their row binders" (`RootsAll`; the elaborator's operands are
well-formed existentials, so this holds there), once the shared components agree the join's
result passes `wfB`. Pieces: `joinBody_wk` (from `joinFlex_wk`'s proof), `joinBody_rootsOcc`
(F6: induction along `szRank`; a result row in the body is the final tail of an anchor's image,
rooted via the operands (`SubH.rooted`, `meetB_lower`) or the meet (`meetB_rooted`), or comes
from a component of a binding, whose variables are operand variables, `joinComp_lt`),
`Sig2.WF_unsubst` (WF reflects through the lower bound's instantiation `W` when each variable
is either renamed by `W` to one of the same kind or has a constraint covering its neighbours,
`ReflOk`; result rows occurring in the body are unsolved, `joinSol_vars`, so `joinKinds` gives
them `body.adj`), `wfB_complete`. `joinFlex_J4_defined` restated without the conjunct (with the
`RootsAll` hypotheses); the old statement is `joinFlex_J4_defined_wf`. Next gap: fuel.

**Gap 2 (user decision 2026-12-18): prove termination** of the checker (not only an explicit
fuel bound). The elaborator recurses on syntax; only `subA`/`asubA`/`matchApp` and the
coercions use fuel. Risk: no size decreases at (fct)/(ex), since row witnesses carry whole
fields (functors included) to the other side.

**Termination of the checker: paper analysis (2026-12-18, user: research first).**
*Model.* At (fct), `(∀ks.s → x) ≤ (∀ks'.s' → x')` instantiates the left binders with pieces of
`s'` (exact remainders at root paths) and recurses on `s' ≤ s[σ]` and `x[σ] ≤ x'`; at (ex) the
pieces flow from left to right; `[= Ξ]` and row components are compared both ways.
*Measures that fail.* (1) Heights, functor depth or binder counts of the actual terms:
`s[σ]` can be deeper than both functors (a deep piece of `s'` planted under a functor of `s`).
(2) The multiset of origin heights of all nodes (Dershowitz–Manna): fine for the first (fct)
step, but at a nested comparison `s'.h ≤ h[σ]` the left binders are instantiated with pieces
of `dom(h[σ])` that came from `s'` and can be higher than both roots being removed; the copies
duplicate elements that stay in the problem, so the multiset grows. (3) Path orderings on
closures `u[θ]` (raw head + environment of closures): the new closure `dom(u)[θ ∪ σ]` absorbs
pieces of the other side and is dominated by neither operand.
*Diagnosis.* A functor comparison behaves like a β-redex whose argument is a piece of the other
side, and the pieces may contain further functors (redexes). Cascading copies are what makes
System F's normalization need reducibility candidates rather than a measure. OCaml's
abstract-signature loop and full 1ML's undecidability need instantiation to add binders to a
functor's prefix; row substitution never does (rows carry no prefix), so those loops do not
transfer and no diverging example was found. Status: open either way.
*What does work.* If row witnesses carry no functor, `[= Ξ]` or `∃` (a *predicative* or
"small" row, as 1ML's small types), copies add no binder nodes, and the lexicographic measure
(number of `fct`/`ex`/`sig` nodes of both sides, then total size) decreases at every call:
(fct)/(ex)/(sig) remove binder nodes and add none; records and row components descend.

**Plan: unrooted completeness (gap 3, 2026-12-18).** Prove `CheckerComplete` and
`MatchAppComplete` (exact rules, no rootedness). At a functor or `∃` level whose type binders
all have roots, `wits` succeeds and the rooted argument (`subA_rooted`) applies locally. Otherwise
`genSolver` calls `matchFctG2` / `matchG2`, and we need:
* **G3 reheight**: `SubXH` heights depend only on the type-erased skeleton (`Sig2.er`): a second
  derivation between erase-equal signatures can be given the first one's height. Needed because
  the solver's type witnesses differ from the derivation's.
* **G1**: the generator's `[= Ξ]` case also recurses both ways (it now only adds the normal
  forms' structural equations), so that its soundness can build `SubXH.sig` without a separate
  "equal normal forms ⇒ exact subtyping" theory.
* **G2**: generator soundness in `SubXH` form (exact rows by `rowWit` under the back-renaming,
  lookups for fields).
* **G5**: `matchFctG2` completeness (as `matchG2_complete`).
* **G4/G6**: assemble `subA`/`asubA` completeness by induction on height; `matchApp`.
*Refinement (2026-12-19).* `SubXH` asks type witnesses to be well-kinded at every level; the
generator's nested witnesses are not known to be, and its completeness needs them to be. So:
`SubXW` (`SubXHErase.lean`) drops that requirement and the normal-form condition at `[= Ξ]`
(the checker uses neither); reheight is for `SubXW`; the generator is sound for `SubXW` (G2);
and **W**: a `SubXW` derivation between well-kinded signatures gives a `SubXH` one, by applying
a kind-cleaning map (ill-kinded type variables to `int`) to the derivation, which fixes both
sides and makes every witness well-kinded. The main induction runs on `SubXW`; at a solver step
W gives the `SubXH` derivation that matcher completeness needs.
*Progress (2026-12-19).* Done: G3 reheight (`SubXHErase.lean`, for `SubXW`), G1 (the
generator's `[= Ξ]` case is mutual exact subtyping only; its normal-form equations were dropped,
and `SubXH.sig` lost its nf condition, which only the generator used), G2 (`Match2GenExact.lean`:
`gSub2_soundX`, `matchG2_soundX`, `matchFctG2_soundX`), W (`SubXWKind.lean`, `SubXW.toH`), G5
(`Match2GenFctComplete.lean`, `matchFctG2_complete`). Next: G4, `subA`/`asubA` complete by
induction on `SubXW` height (local case split: all type binders rooted → lookup witnesses; else
the solver, then reheight), and G6 `matchApp`.

**Gap 3 closed (2026-12-19).** `CheckerExact.lean`: `checker_exact` (induction on `SubXW`
height), `checkerComplete : CheckerComplete`, `matchAppComplete : MatchAppComplete`,
`elab_complete` (no hypotheses). Design changes made on the way (internal, behaviour-preserving
for accepted programs): the generator's `[= Ξ]` case is mutual exact subtyping only; `SubXH.sig`
lost its nf condition; `Solver.guard` kind-cleans proposed type witnesses (only proposals that
were rejected before change). Remaining gap: D8's solver (design step first).

**D8 gap: design options (2026-12-19).** The statement is spec M4: if some row witnesses
satisfy (fct)'s premises (lacks, domain, codomain), the solved ones do, provided every glb they
need exists. Soundness is already free (the checker re-checks). Why M4 is plausible: an
occurrence of ρ on the smaller side of a record comparison needs r_ρ to *have* a label (upper
bound on its component), one on the larger side needs r_ρ to have *few* labels with *large*
components; the solved witness takes exactly the labels with upper bounds, the glb of each
label's upper bounds, and a tail only if required, which is extremal for both kinds.
Where it may fail, or the Lean solver may fall short of the spec:
1. *Invariant positions*: ρ inside `[= Ξ]` or a row component `[= ..ρ]` constrains r_ρ up to
   equivalence, not by bounds; the solver only collects record bounds.
2. *Bounds under binders*: `collectS` drops an upper bound that mentions a variable bound
   inside the other side (`unshift?`), although a smaller component avoiding it may exist (e.g.
   a functor whose domain mentions β).
3. *Glbs*: polymorphic functors, `[= Ξ]` and row components have a glb only when their normal
   forms are equal (the spec's proviso).
4. *Mixed polarity*: the "fewest labels, greatest components" argument needs a monotonicity
   theorem for exact-free subtyping under row substitution, by polarity (depth, functor
   contravariance, invariant components), which does not exist yet.

**D8 probe results (2026-12-19; user: probe, then prove).** Small-scope brute force: one row
binder ρ # L on the left functor, an optional rigid π on the right; candidate witnesses are all
rows over the problem's labels and components, with or without π; premises checked by the
checker itself (`subA genSolver`). M4 fails in exactly the three predicted places:
* *row components* `{g : [= ..ρ]}` against `{g : [= b : int, ..]}`: 42 problems with a
  witness, all missed (the solver collects bounds only at record pairs);
* *`[= Ξ]` components* `{s : [= ∃.{..ρ}]}`: 44 of 120 missed (same reason, invariant);
* *upper bounds under binders* (`{k : ∀α. {y:[α]} → {l : {y:[α]} → {}}}`): 40 of 48 missed;
  the bound mentions α, is dropped, and the witness `{l : {} → {}}` is not found.
Everything else passes: record tails, nested and contravariant (functor-domain) uses, rigid
tails, bounds under binders that do not mention them (about 7,700 problems).
*Decisions and fix (2026-12-19).* User: fix the solver for invariant components (done:
`collectS` walks row components and `[= Ξ]` both ways; probe now 7,680/7,680 and all invariant
cases pass); bounds under binders stay a proviso of M4. Probe kept as `D8ProbeTests.lean`
(sampled, about 3 s). Proof scope: asked; recommended the first-order fragment (ρ only in record
tails outside functors and invariant components), 1,000–1,500 lines.

**M4 counterexample: glbs are not greatest (2026-12-19).** With `c = ∀ρ'. {..ρ'} → {..ρ'}`,
`U₁ = {a} → {a}`, `U₂ = {b} → {b}`: `c ≤ U₁` and `c ≤ U₂` (ρ' instantiated differently), but
`c ≰ U₁ ⊓ U₂ = {} → {a, b}`. So for
`F = ∀ρ # {m}. {..ρ} → {u : {..ρ}, v : {..ρ}}` and
`G = {l : c, m : int} → {u : {l : U₁}, v : {l : U₂}}`, the witness `ρ := {l : c}` passes all
premises (the exact remainder fails the lacks check), the solver proposes `ρ := {l : {} → {a, b}}`,
and the checker rejects `F ≤ G`. The glb exists, so the spec's proviso does not cover this: §3's
`⊓` is greatest only among monomorphic lower bounds. M4 (even first-order) needs a stronger
proviso. Reproduction: scratch file, to be added to `D8ProbeTests.lean`.
*Decision (2026-12-19): semantic proviso.* Plan for M4, first-order fragment, in spec terms
(`Sub2` premises, as M4 is stated): left functor `∀ks. Σ → ∃[]. C`, right `∀ks'. Σ' → ∃[]. C'`;
type binders rooted in Σ (genSolver's D8 branch); every row binder occurs in Σ and C only as
record tails reachable through record fields (no functor, no `[= Ξ]`, no row component on the
way). Then bounds are collected at depth 0 (no binder proviso needed) and only from C (Σ's
record pairs are compared the other way). Steps: P2 the fragment predicate and a declarative
description of the bounds (by paths); P3 `collectS` computes them (enough fuel); P4 the domain:
`Σ[r] ≤ Σ[r*]` when r* has fewer labels and larger components (`r ≥ r*`), then transitivity;
P5 the codomain: `C[r*] ≤ C'` field by field (labels from bounds, components by the glbs being
below every bound, `glbS`/`lubS` soundness); P6 lacks for r*; P7 type witnesses (lookup agrees
with the given ones, `Sub2` paths); P8 assembly. Proviso as a hypothesis: for each bound set,
every component below all bounds is below the computed glb.

**Gap 4 closed on the first-order fragment (2026-12-19).** `M4Fo.lean`: P4 `Sig2.mono_FO`, P5
`Sig2.cod_FO`, P3 `collectS_neg`/`collectS_pos_sound`/`collectS_pos_complete`, `solveRow_spec`,
`m4_core`, P7 `wits_of_sub`, `m4_shared`, `m4` (proviso `GlbOk`). `M4Glb.lean`: `glbS_sound`,
`lubS_sound` (on `Nice` signatures: distinct labels, record domains of monomorphic functors; ⊓
falls back to domain `{}` when domains have no lub), `m4_greatest` (proviso: glbs greatest).
All four gaps handled: J4 WF closed, termination recorded open, unrooted completeness closed,
D8 closed on the first-order fragment with the glb limit recorded.

**Termination: exploration plan (2026-12-19).** Builds on the paper analysis above.
*Questions, kept apart.* Q1: does the checker (`subA`/`asubA` with `genSolver`, and `coe2`)
stabilise, i.e. is there for each input a fuel beyond which the answer no longer changes? Q2:
is the declarative relation (`SubXH`; `Sub2` with D8) decidable at all? Q3: what does the
elaborator lose with its fixed `elabFuel = 256`? A no to Q1 with a yes to Q2 means a better
algorithm; a no to Q2 is a result in itself (as OCaml's abstract signatures).
*Sources of growth, to isolate.* (a) exact witnesses copying functor-bearing rows into the other
side (β-like); (b) solver proposals building new nodes (D8's ⊔/⊓, `matchG2`'s unification);
(c) `[= Ξ]` and row components compared both ways; (d) `nf` inside checks (terminates).
*Phase 1, probe (≈ 1 step).* An instrumented checker returning `none` on fuel exhaustion
(`subO`); for each problem, the least fuel that decides it. Small-scope enumeration of functor
pairs whose row witnesses carry functor fields, plus targeted families: a self-similar
"copy-and-compare" pattern (a functor whose codomain compares the instantiated rows against
another functor of the same shape), and adaptations of Pierce's F<: encoding and Rossberg's
OCaml loop. Watch for needed fuel growing without bound along a family, and log a candidate
potential per call (origin-height multiset, closure nesting depth) to test measures on real runs.
*Phase 2, by outcome.*
* Divergence found: minimise it, prove non-termination in Lean (a run that revisits a state, or
  a family needing unbounded fuel), then ask whether the relation itself is undecidable (encode
  F<: subtyping or a two-counter machine). Decide with the user: restrict the language (below)
  or keep the fuel.
* No divergence: (i) prove termination for **stratified rows** (row binders carry a level; a
  level-n row's fields contain only functors quantifying rows of level < n; small rows are level
  0); measure: lexicographic over levels of (binder nodes, size); covers the examples; a design
  decision if it becomes a kind restriction. (ii) Attempt the full case by **simulation**: map
  checker problems to terms of a calculus known to normalise (System F with records, or Fω),
  each recursive call a reduction step, functor comparison a β-step; termination of the checker
  then follows from strong normalisation. Fallback: a Tait/Girard reducibility argument directly
  on comparison problems.
*Also cheap, either way:* Q3 by the probe (smallest fuel each example needs vs 256), and an
explicit fuel bound from a derivation's height (completeness already gives ∃ f₀).

**Termination, Phase 1 results (2026-12-19).** `TermProbe.lean` (not imported by the root; build
with `lake build RowModules.TermProbe`): an instrumented checker `subO` (none on fuel exhaustion;
the solver's own fuel stays hidden, so "decided" is not final — use `stab`), random problems with
nested row-polymorphic functors and functor-carrying fields (`gen`, `mutate`; a copy-biased
`genB` reusing binders in nested domains and codomains), `stab` (the last fuel at which the real
checker's answer changes), and hill-climbing on the excess `stab − (depth F + depth G)`.
* About 15,000 random problems (depths 3–7) and 80 hill-climbs: every answer settles by fuel 18;
  no `true → false` flips; nothing still changing in the top half of the fuel range.
* In every case `stab ≤ depth F + depth G − 1` (all constructors counted in the depth).
* The one apparent disagreement was the solver running out of its own fuel at low fuel and
  proposing nothing (`false`), then succeeding at higher fuel (`true`): answers are monotone in
  fuel here, but "the first decided answer" is not final.
*Conjecture (depth bound).* The checker's answer is stable from fuel `depth F + depth G` on.
Why it can hold despite the copying: fuel measures recursion *depth*, not work; record steps
descend both sides, and a deep copied piece is only traversed against matching structure that the
other side must already contain. It could fail through copies of copies across alternating
functor comparisons (the left side becomes a substituted term after two swaps), which random
problems rarely produce. If it holds, termination follows, and `elabFuel = 256` suffices for
signatures of depth up to about 128.
*Next.* (a) Hand-built alternation families (copies of copies through nested functors, both
sides polymorphic) to attack the conjecture; (b) if they keep to the bound, attempt a proof
(potential: a depth bounded per segment between functor swaps).

**Termination, Phase 1b: attacking the conjecture (2026-12-19).** Equality shortcuts make naive
copy families trivial (a copied piece meeting its own source is decided at once), so the attack
needs *near-identical* deep pieces at a binder's second occurrence. `genC` builds those: thin
deep record chains ending in row variables, binders used at several chain ends, nested
polymorphic functors; `plant` adds one small difference at a random depth.
* About 7,900 chain problems (generator depths 5–9, signatures up to depth 25): answers settle by
  fuel 26; in every case `stab ≤ max(depth F, depth G)`, a sharper bound than the sum.
* A hand-built three-level alternation family (row binders at each level, deep chains on both
  sides, `m` = chain length up to 40) settles at fuel 7 for every `m`, answer `true` or `false`:
  the solver instantiates the rows so that the long chains are compared with bare row variables
  and never traversed. Copying in this checker appears to move deep pieces only to places where
  they meet a variable or an equal copy.
*Sharpened conjecture.* `stab ≤ max(depth F, depth G)`. No counterexample found, including under
hill-climbing and the copy-biased and chain generators.

**Termination, proof start: the max bound is false (2026-12-19).** On paper, copies of copies do
arise: (fct) copies pieces of the right domain into the left codomain, and the codomain's `∃`
witnesses are then taken from that substituted codomain. The probes missed this for two reasons:
a copy compared with its own source is cut short by the equality check, and when rows are only
in covariant positions the solver legitimately picks empty rows, which are cheap. The copy-swap
family (`TermProbe.lean`, `copySwap`) forces the rows with `rcomp` and gives each row binder its
own deep piece, so the codomain compares one copy against another:
`stab = 2m + 6` while `depth A = m + 4` and `depth B = m + 5`. So `stab ≤ max(depth F, depth G)`
is **refuted**. The original bound `stab ≤ depth F + depth G` still holds there (2m + 6 ≤ 2m + 9).
*Consequence for the proof.* "No copies of copies" is false, so a proof cannot just charge
every step to one side's original material. A traversal can run through a copy of the right side
placed inside the left, so a proof of the sum bound must charge each traversal segment to
original material from either input. A segment can occur after several alternations (copies
placed inside copies), and the open question is whether those segments come from *disjoint*
regions of the inputs (sum bound) or can reuse one region (no polynomial bound in the depth, but
perhaps one in the size).

**Termination: the sum bound is false too (2026-12-19).** The k-level copy-swap family
(`TermProbe.lean`, `copySwapK`) takes the copies further: each level extends the previous
level's copies by a chain of length `n`, inside a functor domain where those copies are bare row
variables, so the syntax stays shallow. It then compares two extended copies. With `n = m = 8`
the least deciding fuel is 35, 47, 59, 71 for 2–5 levels (+ `m + 4` per level), while each
side's depth grows by only 3 per level (16, 19, 22, 25). Needed fuel is therefore **not bounded
by any linear function of the depths**: the number of levels and the chain length can both grow
with the depth, so the fuel grows like depth².
*Why growth stays additive (paper argument, to be proved).* A witness piece is taken from the
other side, whose free variables are rigid in the current frame, so a piece never contains a
variable that a later step instantiates. A level can therefore add only one original chain to
an existing copy, and copies are never stacked inside themselves.
*New target.* Stabilisation from fuel `size F + size G` (each node of either input charged at
most once along a recursion path), or the weaker `O(depth²)`. Both still give termination.
`elabFuel = 256` stays fine for the examples, but it is not a depth guarantee.

**Termination: toward the size bound (2026-12-19).**
*Gap in the paper argument.* "A piece never contains a variable instantiated later" holds by
scoping: pieces come from the other side, in the context `ks' ++ Γ`, where the left binders
`ks` are not in scope. That rules out a copy being stacked inside *itself*. It does not rule out
a recursion path passing through two different copies of the same input region, for example a
copy of `X` on the left path whose functor is instantiated with a right-side piece that holds
another copy of `X`. That pattern is what the classical F<: loop exploits, so the size bound
needs the stronger invariant: along any path of any term in the call tree, input nodes do not
repeat.
*Evidence.* New generator `genE` with `∃` row binders in codomains and `rcomp` records. The
earlier generators produced neither, and the copy-swap pattern needs both. Results:
* 4,500 random problems at depths 4–5: needed fuel exceeds the max depth by at most 3 (so copies
  of copies do occur), and never exceeds `size F + size G`.
* 30 hill-climbs on `stab − max depth`, with size capped at 120: excess at most 3.
*Hand attempt at a loop.* I tried to encode self-application: A's binder is filled with a piece
of B's domain that contains `A`, and the right codomain's `∃` re-copies it. It fails: a functor's
codomain is never a row variable, so a self-reproducing right side would have to contain its own
codomain, which no finite term does. The functor spine of the right side seems to come from
original material, and that spine is what can be traced.

**Termination: origin tracking (2026-12-19).** `TermProbe.lean`, `subL`: every record node of
the inputs gets a tag field `§n`, ignored by the comparisons. The instrumented checker decides on
erased terms but substitutes on tagged ones, so copied pieces keep their origins. It agrees with
`subA` on all problems tried.
* *No repeats is false.* 42 of 2,000 random `genE` problems consume some input node twice on a
  recursion path. The copy-swap families have no repeats.
* *Cause: nested occurrences.* In every case inspected, a row variable occurs again below its
  own root, e.g. `{a:⟨..ρ⟩, b:{a:{b:⟨b:⟨..ρ⟩⟩, ..ρ}, ..ρ}}`. The piece is spliced at each
  occurrence, so a path through the nested occurrences meets the piece's root once per
  occurrence. That costs only the skeleton distance between occurrences, not extra copies.
* *Bounded, and saturating.* Hill-climbing on the multiplicity (largest number of times one tag
  is consumed per side on one path) reaches 4 at size ≤ 150. On the climbed problems both the
  multiplicity and the total number of calls stop changing from fuel 20 on (checked up to 160).
  There is no sign of a loop.
*Revised invariant.* Along any path, an input node's multiplicity is bounded by the number of
nested occurrences of the row variables whose pieces carry it. Over the levels of copying this
should be additive, not multiplicative: a level-2 piece holding k₁ nested copies, spliced at k₂
nested sites, gives k₁ + k₂ along one path. If so, terms stay within depth O(size × occurrences)
and the answer stabilises. A proof needs (i) this additivity and (ii) a bound on the number of
copying levels along a recursion path.

**Termination: the checker does not terminate (2026-12-19).** Before attempting piece (ii), I
checked whether the classical loops can be expressed here. Rossberg's OCaml loop can, with a
two-line pair (`TermLoop.lean`):
`N = ∀ρ. {p : ⟨..ρ⟩, q : {n : K}} → {}`, `K = {p : ⟨..ρ⟩, q : {..ρ}} → {}`, `M = K[ρ := n : N]`.
Checking `N ≤ M`: the `rcomp` field `p` forces `ρ := (n : N)`, so N's domain becomes
`{p : ⟨n : N⟩, q : {n : M}}`, and the contravariant domain check compares `M`'s `q = {n : N}`
with `{n : M}`, which is `N ≤ M` again. Both signatures are well-formed (`N_wf`, `M_wf`) and
closed.
* `top`, `dom_step`: the exact checker's run at fuel `f + 4` equals its run at `f + 1`.
* `loop_false`: hence `subA Solver.none f [] N M = false` for every `f`. A fuel-free checker
  would run forever.
* With `genSolver` (probe `subO`): undecided at every fuel tried. Calls grow with fuel
  (7, 33, 97, 217 at fuel 4–16), and so does the origin multiplicity (1, 1, 3, 4), the growth
  that piece (ii) would have had to rule out.
*What this means.* The fuelled checker is a semi-decision procedure: soundness at any fuel,
completeness with enough fuel, but a non-derivable problem may only be refuted by running out
of fuel. Whether `Sub2 [] N M` is derivable is not proved. The argument that it is not: `p` forces
`ρ ≡ (n : N)` up to equivalence, and every derivation then needs a strictly smaller derivation
of `N ≤ M`. Whether `Sub2` is decidable at all, by another algorithm, is open. The 2026-12-18
claim that such loops need instantiation to add binders to a functor's prefix was wrong: copying
a functor that mentions the binder being instantiated is enough (self-application through the
witness). *Small rows* (witnesses without functor, `[= Ξ]` or `∃` fields) still look sufficient
for termination, since the loop needs a functor in the witness.

**`N ≤ M` is a genuine non-subtyping (2026-12-19).** `subA_rooted`, `asubA_rooted`,
`fsub_rooted` and `recA_of` (`CheckerRooted.lean`) are now stated for any solver: their proofs
only use the exact witnesses, which are tried first. With `Solver.none`, rooted completeness and
`loop_false` give `not_subXH : ¬ ∃ n, SubXH [] n N M`, and so `not_exactRel` for `exactRel`, the
relation the elaborator is complete for. N and M are kinded, well-formed and rooted (`N_wk`,
`N_rt`, `M_wk`, `M_rt`). So the checker cannot refute a problem that fails exact subtyping.
Non-derivability in `Sub2`, which has transitivity, is not proved, and neither is decidability of
either relation by some other algorithm.

**Termination with small rows (2026-12-19; user decisions: a checker variant, exact rule
first).**
`SmallRows.lean` defines binder nodes `bn` (functors, `[= Ξ]`, `∃`), the size `ssz`, and small
tails (`bn = 0`). `subS` is `subA` with `smallWitsB` added to every witness check. Results:
* `subS_sound`: `subS` is sound for `Sub2`.
* `Sig2.bn_subst`: substituting small rows adds no binder node.
* `subS_stable` (`SmallRowsStable.lean`): with `Solver.none`, every problem's answer is
  eventually constant in fuel. The proof is by induction on binder nodes, then size (`StabAt`):
  binder steps remove a node on each side, and record steps descend into strictly smaller
  fields.
* On 3,000 random `genE` problems, `subS` and `subA` (exact rule) agree on every one. `subS`
  rejects `N ≤ M` at once.
*Generalised (same day).* `subS_stable` holds for any solver satisfying `SolverStable` (its
proposals are eventually constant in fuel); the exact rule is `subS_stable_exact`. Small
proposals are not needed as a hypothesis, because `subS` checks them.
*The real solver (same day).* `SolverStable.lean`, `genSolver_stable`, gives
`subS_stable_gen`: the small-row checker with `genSolver` terminates.
* D8: `glbS_sat`, `lubS_sat`, `collectS_sat`: results are equal at any two fuels above the first
  argument's depth `Sig2.cd`, which counts `rcomp` twice. Folds and maps of eventually constant
  steps are eventually constant (`EvC`, `EvC.forall_list`). `d8Core` restates D8 with its
  fuel-dependent steps as parameters, which avoids match-auxiliary mismatches.
* The generator: `gSub2_mono`, `gASub2_mono`, `gRec2_mono`: a successful run is unchanged by
  more fuel. With `EvC.of_mono` (classical: either some fuel succeeds, or none ever does), its
  output is eventually constant even where it may loop.
*Completeness (same day).* `SmallRowsComplete.lean`: `SubXHS` is `SubXH` with `SmallW` premises
in the `fct` and `ex` rules (`SubXHS.toH` maps it back). `subS_complete` holds for any solver on
rooted, kinded, well-formed signatures; its proof mirrors `subA_rooted` and adds
`smallWitsB_of`, which shows the computed witnesses are small. `wits_rows_ty` covers the type
positions.
*Open.* The unrooted case (mirroring `checker_exact`). Wiring `subS` into the elaborator. The
language decision on small rows.

**Medium rows (2026-12-19; user: "cover as much as possible to be decidable").**
`MediumRows.lean`: `Sig2.rbn` counts the row-binding nodes (functors or `∃` with a row binder).
`mediumWitsB` requires rows for row binders to have `rbn = 0`, and the unused witnesses at type
binders to be small. `subM` is the checker with that check, and `subM_sound` holds.
`MediumRowsStable.lean`: `stabAtM` is a triple induction on (rbn, bn, size). Instantiating row
binders drops `rbn` (`Sig2.rbn_subst`), even when it adds type-only functors. Type-only
instantiation substitutes small rows (`mediumWitsB_small`), so `bn` drops. This gives
`subM_stable` for any stable solver, and `subM_stable_gen`. `MediumRowsComplete.lean`: `SubXHM`
and `subM_complete`, on the rooted fragment, for any solver. On 3,000 random `genE` problems,
`subA`, `subM` and `subS` all agree. The `MediumTest` example separates `subM` from `subS`.
*Beyond medium (not done).* Stratified row variables: give each row binder a level, and let a
witness for a level-ℓ binder carry row-binding nodes of level below ℓ only. The measure would be
the multiset of levels, which is lexicographic on counts per level and bounded by the input's
maximum level. That covers everything except impredicative self-application such as the loop.
It needs levels in `Kind2` (a syntax change), so it is a design decision.

**Stratified rows (2026-12-19; user: "Stratified levels").** I avoided the `Kind2` refactor (652
occurrences in 78 files) by making everything parametric in `lvl : List Kind2 → Nat`. Binder
lists are unchanged by substitution, so the level of every copy is fixed.
`StratRows.lean`:
* `Sig2.tl` is the top level plus one, and `Sig2.cn lvl j` counts the nodes of level `j`.
* Lemmas: `tl_subst` (bounded by the maximum with the pieces), `cn_subst` (unchanged when the
  pieces have no level-`j` node), `cn_of_tl`.
* `lvlWitsB` is the witness check, `subT` the checker, and `subT_sound` its soundness.
`StratRowsStable.lean`:
* `LexF N` is the lexicographic order on positions `0…N`, well-founded by `lexF_wf` (via
  `Prod.lex`). `LexF.of_prefix` gives a decrease when one position is smaller and no earlier one
  is larger.
* `mvec` is the measure vector, with four decrease lemmas (`mvec_level`, `mvec_bn`,
  `mvec_size`, `mvec_tag`).
* `stabT` is a single well-founded induction over all three problem kinds; it gives
  `subT_stable` and `subT_stable_gen`.
`StratRowsComplete.lean`: `SubXHT` and `subT_complete`, generated from the medium-row file.
`StratRowsTests.lean` has the `#guard`s.
*Gap.* Passing a functor through one with the same binder list is impossible under any `lvl`
that depends only on binder lists. Declared levels close it.
*Idea, not done.* Several assignments can be combined into one checker with `||`, which stays
sound and terminating.

**Decidable elaborator, step (a1) (2026-12-19; user: "(a) then (b)").** `ElabT.lean` holds the
level-checked versions of everything the elaborator's module part calls:
* witness checks `fctOkT`, `exOkT` (with `lvlWitsB`), and pickers `pickFctT`, `pickExT`;
* coercions `coe2T`, `coeRT`, `coeA2T`, typed by `coe2T_typed` and `coeA2T_typed`;
* application matching `matchAppT` (`matchAppT_sound`), and `coeA2T_asub`;
* the elaborator `elabMT`, `elabBT`, `elabBsT`. Signature elaboration is shared, since it calls
  no checker.
`ElabTSound.lean`: `elabMT_sound` (typing) and `elabMT_decl` (declarative, `specRel`), generated
from `ElabSound2.lean` and `Decl2Sound.lean`.
*Correction: stabilisation is not decidability.* `subS_stable_gen`, `subM_stable_gen` and
`subT_stable_gen` say that the answer is eventually constant in fuel. They do not give a
computable fuel bound.
* D8 saturates at a computable depth.
* `EvC.of_mono` (the generator) is classical: either some fuel succeeds, or none ever does.
* The generator copies witnesses like `subA` and is not level-checked, so it can presumably loop
  on inputs like N/M with an extra unrooted type parameter. Its output is then `none` at every
  fuel, but no algorithm can know that.
So with `genSolver` the checkers are not yet shown decidable. With `Solver.none` (exact rule),
`subT` is decidable in principle: a fuel-free version can be defined by well-founded recursion
on the same measure. That is not done yet.
*Fix.* Level-check the generator's witnesses too (`G2.wits`), so that it terminates by the same
measure. Then state decidability as: a fuel-free definition by well-founded recursion, or a
computable fuel bound.

**A decision procedure for subtyping (2026-12-19).** `StratRowsW.lean`: `subTW lvl sv K` is
`subT` without fuel, defined by well-founded recursion on the measure. `LV K` wraps measure
vectors with the order `LexF`, and there is one decrease lemma `dec_*` per recursive call. It is
parametric in a fuel-free solver `SolverW`. `subTD` sets `K` to the inputs' top level.
`StratRowsWEq.lean`:
* `subTW_lim`: with the solver used at every fuel, `subT` equals `subTW` from some fuel on.
* Hence `subTD_sound` (spec relation) and `subTD_complete` (rooted, `SubXHT`, any solver).
* `#print axioms`: every stabilisation proof uses `Classical.choice` through tactics, so the
  fuel-free definition, not a constructivity argument, is what establishes decidability.
`StratRowsTests.lean`: with exact witnesses only, `subTD` passes a level-1 functor through a
level-2 one and rejects the loop. A non-occurring row binder needs a solver (D8), and the exact
rule alone rejects such problems.
*Next.* Fuel-free D8 (computed fuel) as a `SolverW`; the level-checked generator; fuel-free
coercions and elaborator.

**The decidable elaborator (2026-12-23), step (a) done.**
* `CoeTW.lean`: `coe2TW`, `coeRTW`, `coeA2TW` by well-founded recursion, pickers `pickFctTW` and
  `pickExTW`, and `matchAppTW` on `subTD`. Guards are `if h : ...` with non-dependent matches, so
  proofs can rewrite the discriminants. `Tail2.ssz` now counts `nest`, because the record
  coercion recurses through nested tails.
* `CoeTWEq.lean`: `eqC`, the limit theorem, gives `coeD_typed`, `coeAD_typed`, `coeAD_asub`.
* `ElabD.lean`: `elabMD`, `elabMD_sound`, `elabMD_decl`, and `stdSolver`.
* The level-checked generator turned out not to be needed for decidability: any solver run at a
  computed fuel is total, and the checker re-checks it. It matters for unrooted completeness,
  where the fuel must be shown sufficient.
* `ElabDTests.lean`: the 83 checks of the suite pass with `stdSolver`. With exact witnesses only,
  some fail: sealing at an unrooted type parameter (`∃t. {x : t, ..}`) needs the generator.
* (Step (b), same day, is below.) Whether the generator really loops on an unrooted variant of N/M is not established. The
  variant tried returns `none` at once at the computed fuel. Completeness of `subS` for an exact
relation restricted to small witnesses. Whether the language should adopt small rows (kinds
`row L` ranging over small rows).

**Unrooted completeness of the decision procedure (2026-12-23), step (b) done.** The generator
needs fuel at least the height of an exact derivation, and copying rules out a simple size
formula. But heights depend only on the type-erased skeleton (`SubXW.reheight`), and row
witnesses are found by lookup, so the height is computable:
* `SubXWT.lean`: `SubXW` with levels, `Sig2.tl_er` (levels survive erasure), `reheight`.
* `HeightW.lean`: `hgtS`, `hgtR`, `hgtA` by well-founded recursion with `rowsOf` and `int` for
  types. `SubXWT.hgt`: a derivable problem has a derivation of exactly that height.
* `SubTDComplete.lean`: `complSolver`, and `subTW_exact`, the induction of `checker_exact` on
  the fuel-free checker. Result: `subTD_complete_all`.
On the k-level copy-swap family (`m = 8`) the computed heights are 37, 50, 63 for 2 to 4 levels,
close to the measured least fuel (35, 47, 59), and `subTD` accepts at once. The 83 suite checks
pass with `complSolver`.

**Consolidation (2026-12-23, user decision: stratified, archive the rest).** `Official.lean`
names the official system (`stdLvl`, `subtypeB`, `elabModule`). Shared definitions moved to
`Measure.lean` and `StratRowsMeasure.lean`; `ElabT.lean` became `CoeT.lean`, the fuelled scaffold
of the coercions. Archived in `RowModules/Archive/`, a separate target (`lake build
RowModulesArchive`): `SmallRows*`, `MediumRows*`, `SolverStable`, `StratRowsStable` (stabilisation
of `subT`), `ElabT` (`elabMT`), `StratRowsTests`, `TermProbe`. File names in earlier entries refer
to the old places.

**The official elaborator is complete and conservative (2026-12-23), step (c) done.** About 1,100
lines, against an estimate of 2,000 or more.
* *Application drops the level check* (user decision). Termination needs levels only inside a
  comparison. With the check, `Id` (one row binder) could not be applied to a module containing
  `Id`; it is now a test. Hence `exactFuel` no longer level-checks the outer witnesses
  (`SubXWT.inst_fuel`).
* `CoeTComplete.lean`: coercions exist where the checker accepts, by the limit theorems.
* `DeclOk.lean`: what the rules derive is well-kinded and well-formed, for any relation. This
  replaces copies of `elabM2_ws` and `elabM2_wf`.
* `ElabDComplete.lean`: `stratRel`, `elabMD_complete` (any relation that sealing and matching are
  complete for), `elabMD_complete_strat`.
* `FingOfficial.lean`: row-free exact subtyping respects any levels (`SubXH.strat`), so every
  F-ing program elaborates; the converse is `elabMD_fing`; together `elabMD_iff_fing`.

**Literature check (2026-12-23).** The F-ing rules were compared with the JFP 2014 text, and the
decidability story with 1ML; the findings are in `prior-art.md` §1.
* *A real mismatch.* F-ing's B-MOD requires a non-atomic signature. Our `FingB.module`, the
  declarative rule and the elaborators lacked the condition, so `elabModule_iff_fing` was about a
  slightly larger language than the paper's. Fixed: `Sig2.atomic`, checked in `elabB2`, `elabBD` and
  the rules; all theorems still hold.
* *Credit.* The loop is Lillibridge's; Rossberg brought it to OCaml. The measure "quantifiers, then
  size" is 1ML's.
* *The same-binder-count limit, tested.* A first example was accepted, because the solver may pick
  a smaller row when the result does not mention ρ. With the identity functor it is rejected.

**Levels in the kinds of rows (2026-12-23).** `Kind2.row` carries `RowK` (lacks labels, level). The
record keeps the shape of existing patterns; no default level, so every site was visited.
* `Tail2.Fits` stays the lacks condition, which application uses (`WitLacks`, `witLacksB`).
  `Tail2.FitsK` adds the level, for subtyping (`WitFits`, `Subst2.LOk`).
* Exact subtyping: `ExactWits` for application, `ExactWitsK` with levels for `SubXH`. The generator does
  not know levels, so `SubXW` has none; `SubXWT` has them, and `SubXWT.reheight` transfers them to
  the generator's derivation by erasure (`Sig2.LvLe_er`). `matchG2_sound` (for `Sub2`) is gone: it
  would need levels, nothing used it, and `matchG2_soundX` with the checker's re-check replaces it.
* Join: `LevelLemmas.lean` (`LvLe_change`, `LvLe_vars`: levels of instances, both ways) and
  `Join2bLevels.lean`. Every fresh row of the meet is requested by an operand's row
  (`Sig2.meetB_req`), which bounds its level.
* `lvl := maxLv` for the measure: `LvW` follows from the level premise, so `subtypeB_complete` and
  `elabModule_complete` are for exact subtyping itself.

**Step 2, first prototype (2026-12-23).** The idea of trying both the largest and the smallest row was
refuted by search. Interpolation along the subtyping derivation works on the whole pool
(`Archive/Interpolate.lean`, `levels.md`).

**Interpolation with several bounds (2026-12-23).** Two shapes were found by misses: the lower bound's
functor with its level lowered (`Id@1 ≤ Id@0`), and `∀ρ. {G : T, ..ρ} → …`, where a field too high for
ρ is named because every bound provides it, with `T` interpolated too. No misses on the pools now.

**A checker with interpolated rows (2026-12-23).** `Archive/InterpChecker.lean`: no broken chains on
four pools of functor problems (rows demanded once, twice, in opposite directions, and polymorphic
functors on both sides), against 177 for `subtypeB`. Termination and completeness are open.

**The interpolating checker is total and sound (2026-12-23).** `Interp.lean`. Eight mutually recursive
functions with one well-founded recursion exhausted the memory (Lean was killed by the kernel).
The working form: non-recursive functions taking the checker for smaller problems as an argument
(`Fns`), and a single recursive definition `fns` whose decrease is a hypothesis of each call. It
compiles in seconds, and soundness is one induction on the measure (`fns_sound`).

**`leT` accepts all that `subtypeB` accepts (2026-12-23).** `fns_of_subTW`, by induction on the common
measure. It uses the official solver (`complSolver`) as its second candidate, not a fixed fuel.

**The interpolating checker is official (2026-12-23).** `InterpCoe.lean` generates coercions in the
same style (`CFns`, `cfns`); interpolated witnesses are now checked to be well-kinded and well-formed
(`witOkB`), so a coercion exists whenever the checker accepts. The elaborator is generic in the
algorithm (`SubAlg`, `elabMD A`), with instances `stratAlg` (without interpolation) and `Interp.alg`
(official); `subtypeB_sound/_complete` and `elabModule_typed/_decl/_complete/_iff_fing` keep their
statements. In entries before this one, "`subtypeB`" is `subTD`.

*Found on the way: refusal was exponential.* Without binders all candidates coincide, and each was
tried again, at the functor and at its result: a factor 9 per nesting level (86 s at depth 6). The
earlier official checker had the same fault with a factor 4. `firstOk` skips repeats.

**Interpolation without binders (2026-12-23).** `mid A B`: the upper bound's fields, recursively, with
the domains swapped at functors. The proof instantiates a polymorphic `W`: its witnesses respect
levels, so an instance has no higher level (`Sig2.LvLe_subst`) and still lies between the bounds, which
do not mention `W`'s binders (`fct_between`, `ex_between`). Neither end suffices even here, since a free
row variable has a level (`MidTest`). The checker tries `mid` first (`monoMid`). It is not checked against the
bounds at that point: the measure would refuse, as `mid A B` can be larger than either bound; the
instantiated premises are checked anyway. `[= Ξ]` and `[= r]` are left out of the fragment.

**Rule (fct) with row parameters is complete with one bound on each side (2026-12-23).** `rowI_core`,
then `leT_fct_complete`. The given witnesses need only fit (lacks and level); their fields need not be
well-formed, and the solved ones are. The domain is proved by a walk dual to P5 (`dom_new`), since P4's
monotonicity needs the solved row above the given one. The solver's collection now runs on a fuel
computed from the problem (`probFuel`), not on 40. `FctTest` has a pair that meets every
hypothesis, that the checker without interpolation rejects. Open: several bounds on one field, abstract
results, bounds with binders.

**Several bounds (2026-12-23).** `mid` became `midL as bs`, and the condition of one bound on each side is
gone from `leT_fct_complete`. The induction needs a weaker hypothesis than a common `W`: a polymorphic
`W` below several functors has a different instance for each, so only *pairs* of bounds stay separated
(`Pairs`). That is enough, because a record's field is demanded pair by pair, and the lower bounds agree
on tails. Lower bounds exist because a row parameter is rooted in the domain (`reach_root`).

**Abstract results and sealing (2026-12-23).** Before proving (∃), a probe found a miss: a demand on a
row that mentions a type hidden by the result was dropped by the collector. The test pools had no
functor with a row parameter against an abstract result. Fix (`solveF`): the types behind the result's
binders are looked up in the argument's own fields (`ownRows`), since `[= τ]` is invariant; its rows are
taken empty; the problem is then solved under the left result's binders, and the rows are moved out of
them. Pool "abstract results": the checker without interpolation breaks 490 of 15,933 chains, the
official one none of 16,777.
Proofs: `leAT_ex_complete` (nothing is demanded of hidden rows, `drop_rows`), `leT_fct_complete` with
`∃` on both sides. `midL` mentions only variables that both sides mention (`Sig2.Free`), so the rows can
be moved out.

**Polymorphic bounds: 1,414 misses found and fixed (2026-12-23).** Brute force with two lower and two upper
bounds (`Archive/InterpBrute.lean`). Causes:
1. *Ill-formed answers.* Keeping the upper bounds' binders could give `∀ρ. {} → {}`, where `ρ` is no
   longer rooted. The caller rejected it and the next case was never tried. Now each case's answer must
   be well-formed.
2. *A missing case.* Keep the binders and domain of **one** bound and take the lower bounds' results at
   that domain (`resultsAt`), for upper bounds and for lower ones at lowered levels.
3. *Results at a domain* must use the largest rows that fit, not only the exact remainder.
4. *Bounds implied by others* are dropped (`prune`).
5. *A refusal by the measure.* `Id@1 ≤ Id@0` was refused although `Id@0` was the answer: the earlier
   remark that no refusal occurs held only for the pools of that time. The check is not needed, since
   lowering a level goes up.
A second family, not used for the fixes, has no misses. The list of cases is still found by search.

**A logical relation for the target (2026-12-23).** `LogRel.lean`. Terms are erased (types do not
affect evaluation) and evaluated by a big-step relation, which is related to the small steps
(`Ev.steps`). Types are read as relations between values; a quantified type ranges over all of them,
which `Prop` allows. `fundamental` gives normalisation and abstraction. Contexts must hold values (call by
value), so only relations between values are readings (`VRel.Vals`). Typing of the related terms is not
required.
*Coherence, plan.* For `c₁, c₂` from two derivations of `S ≤ T`, show them related at `S → T`. At a functor
with a row parameter the two instantiate it at different rows; the relation to pick for the parameter is
the pairs of the two coerced arguments. The result then composes the coercion into the row's field with
the one out of it, so the induction must be about compositions `A ≤ W ≤ U`, not single coercions.

**Coherence, first part (2026-12-23).** `Archive/Coherence.lean` compares the coercions of all rows that
work, on built inhabitants: no differences; a control (changed constants) is seen in 1,024 of 1,576
comparisons. `CoherenceMono.lean`: a *conversion* is what one or several coercions do to values (`Conv`).
Two conversions between the same signatures take related values to related values, by induction on the
first with inversion of the second; they compose, by induction on the middle signature (domains swap the
order). The relation need not be symmetric or transitive, so abstract types may be read by any relation.
*Next:* rule (fct) with row parameters, on the fragment of `leT_fct_complete`: read `ρ` by the pairs of
rows the two coercions make of related arguments; the result needs `A → W₁ → U` against `A → W₂ → U`,
which is `Conv.comp` with `Conv.coherent`.

**Coherence for row parameters (2026-12-23).** `CoherenceRow.lean`, as planned. A row parameter is read as
`RowR`: two values, each converted from one of two related records. `intro_rel`: arguments converted into two
instances of `Σ` are related at `Σ` itself, which is also coherence of sealing. `elim_rel`: results related
at `C`, converted out of the two instances, are related. One extra step: the second conversion must apply
to the functor's result, so that result must be a value of the instance. It is, by using the functor's
relation once more with the **same** row on both sides (`rowR_same`, `same_inst`).
Open: abstract results together with row parameters, where both ends of a conversion are open; that the
solver's rows have no binders inside, so that `coeT` itself is covered without that hypothesis.

**Undecidability without levels (2026-12-23).** Lillibridge's thesis has a full proof (Thm 10.9.17), by
Pierce's rowing machines; only contravariance, opaque and transparent types are needed. `Undecidable.lean`
does it for rows. `¬A` is `A → {}`, and a register is a row `x : ¬F`. One step of the machine is two uses of
rule (fct).
*The gap for the specification's rule.* `⟨..ρ⟩` fixes `ρ` up to mutual subtyping only. Going from a
derivation to a run is by induction on height; exchanging a witness for an equivalent one costs height
(transitivity adds). A sandwich `state ≤ S ≤ₖ T ≤ L` with only the middle bounded does not close either, as the
middle may be reflexivity. It would follow from: signatures that are subtypes of each other are equal up
to a normal form, with height-preserving exchange. `ASig2.nf_canonical` says so for the relation with
levels; at the tag `baseline-stratified` the relation had none.

**Undecidability for the specification's own rule (2026-12-23).** The gap above is closed, without normal
forms. Derivations are measured by *cost*: how deeply instantiations that put a row with fields for a
parameter are nested. Matching binders with binders, or with the empty row, is free. Substitution keeps the
cost and transitivity adds it (`CH.subst`, `CH.trans`). `free_equiv`: what is equivalent to a signature of
the encoding is so for free. The induction reads each variable of the other signature in two ways, one per
direction; it is linked to a parameter of ours (a component `⟨..ρ⟩` meets one), or rigid and unknown in one
direction, and then the empty row does in the other. So registers can replace the witnesses a derivation
happens to use, and each machine step costs at least one.

**The specification's relation, and usefulness (2026-12-23).** `SubW` replaces `Sub2` as the specification's subtyping:
witnesses must be well-formed. It was added beside `Sub2`, not by changing it: soundness is proved for the
narrower relation, completeness for the wider, so both statements are the strong ones. Where the checker is
complete the two agree (`sub2_iff_subW_fct`). `usefulness.md` looks for real functors that lose components, and
for uses of levels.

**Coherence for abstract results (2026-12-23, `CoherenceHide.lean`).** The two rows hidden behind a functor's
result need not be compared at all: in the fragment a hidden row occurs only as a record tail, so any two
values may be read as related there (`topR`). For the named components, forgetting the hidden rows is a
conversion to one common signature, and what is related after forgetting was related before (`fgt_raise`).

**Completeness for libraries, and rows inside functors (2026-12-23).** `InterpLib.lean`: structures that contain
row-polymorphic functors (`Lib`), by induction on the checker's measure. `InterpRows.lean`: rows anywhere in
bodies without binders (`rows_core`, bounds from both directions), so `SERVER` without its component `row internal` is covered by `leAT_ex_complete` (corrected 2026-12-24: `Sig2.Mono` excludes row and signature components). Not
covered: a library whose *hidden* rows occur inside functors when it also contains polymorphic functors; and a
functor whose result hides something while a row occurs inside a functor of the result.
*A miss found while doing this* (`HidTest`): `F ≤ Gc ≤ G` accepted, `F ≤ G` rejected, because demands through a hidden
row were ignored. Fixed by `solveHid`, not proved complete.
*Tested (2026-12-24, `Archive/HiddenBrute.lean`).* Every row of a pool is tried, so the test does not rely on the
code it checks. It found 18 more misses: two parameters linked through one hidden row (`ρ₀ ≤ ρ' ≤ ρ₁`). Bounds are now
passed along such links, in rounds. Then 0 of 3,979 solvable problems are missed; without `solveHid`, 414. The
earlier suites were rerun and give the same numbers as before.

**The checker was still incomplete for hidden rows; now proved, with a size limit (2026-12-24).** While looking for a
proof that `solveHid` is complete, three misses were found by hand (`HidMiss` in `InterpHid.lean`), although 0 of 3,979
tested problems failed: bounds that mention a parameter were left out, and a hidden row met only inside a parameter's
own field was not seen. The test pool had neither. `solveHid` now computes the least solution for all unknown rows at once
(`Least.lean`; `levels.md`). `leT_fct_least` proves it complete if some solution has rows without binders and of size at
most `rowCap`. The pool now contains these shapes
(`nested`: 282 solvable problems, 0 missed; the previous solver misses only 2 of them, so the test is weak and the proof
carries the claim). The other suites were rerun with the new solver: no miss in 159,180 problems, no broken chain, no
difference in the coherence runs. Not joined with `leT_lib_complete`: that theorem still asks
for hidden rows that are record tails.

**Coherence with rows inside functors (2026-12-24).** `rel_both` proves "into the parameters" and "out of them" by one
induction, as a functor swaps them. A conversion was assumed to be defined on the values of an instance; the argument of a
functor is related through two different rows and need not be such a value. It is enough that it has the structure of one
(`Inh`, redefined), since converting a functor only wraps it. `seal_coherent` and `fct_coherent` now have no condition
on where rows occur, so sealing with `SERVER` is covered, once the component `row internal` is removed (corrected 2026-12-24; later that day proved with it, `coeAT_coherent_exact`). `fct_coherent_ex` still asks that the hidden rows are record
tails, and the parameters too when the left result hides something: there the two sides have unknown rows, and `RowR`
relates only through a known record.
