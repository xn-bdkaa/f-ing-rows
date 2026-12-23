# M1.3 and M1.4: declarative rules, completeness, conservativity (design proposal)

Status: **M1.3 done on the rooted fragment (2026-12-17); M1.4 done (2026-12-18)**, including the converse (`elab_iff_fing`). User decisions (§5): rules mirroring the elaborator; fuel as a
parameter; M1.4 as a Lean theorem on signatures plus a spec check on terms.

**Scope (2026-12-23).** The text below is about the unrestricted elaborator `elabM2`, a
semi-decision procedure: its checker loops on some inputs. Both results now also hold for the
official, total elaborator `elabModule` (stratified rows): `elabModule_complete`, for the rules
with stratified exact subtyping, and `elabModule_iff_fing`.

## 1. What the two items have to say

* **M1.3, completeness.** If the declarative rules give `Γ ⊢ M : Ξ`, the elaborator succeeds
  on `M`. With soundness (`elabM2_sound`, M1.1, M1.2) this makes the elaborator a decision
  procedure for the rules, not just a checker that may reject well-typed programs.
* **M1.4, conservativity.** On sources without row constructs, the declarative rules are
  F-ing's rules (Rossberg, Russo, Dreyer, JFP 2014) for the shared fragment, and the
  signatures agree. So "an extension of F-ing" becomes a theorem.

Both need a declarative judgement that is not the elaborator. Today the only reference is the
elaborator itself (`Source2.lean`) and the declarative subtyping `ASub2` (`Sub2.lean`).

## 2. Where the elaborator makes choices

Elaboration is syntax-directed, as in F-ing. It only makes real choices in three places:

1. **Witnesses at application.** `matchApp` picks type witnesses (by lookup or unification) and
   row witnesses (the exact remainder). The declarative rule says "for some witnesses `τ̄`, with
   `r̄ = rem(Σ, Σ_dom)`" (D1, decided 2026-12-11: the exact remainder is part of the rule).
2. **Witnesses at sealing and in nested subtyping.** These are `ASub2`'s explicit witnesses.
   They don't affect the result signature, which is the sealing signature.
3. **Coercion terms.** These are generated from a subtyping check. The declarative judgement
   needs only the fact that the coercion exists.

Everything else is a function in the spec too: `ext`, `remove`, `diff`, `override`, `with`,
`joinB`, `nf`, `where row` and `where type`. That matches F-ing, whose signature-level operations
(`where`, `include`) are also functions inside the rules.

**Determinacy.** Type witnesses are fixed wherever the binder occurs:
* `Sub2` compares `type` and `val` components by equality;
* mutual subtyping on `[= Ξ]` forces the same labels;
* `gc` drops binders that do not occur.

So the declarative result signature should be unique. This is a lemma to prove first (step 1),
not an assumption.

## 3. Proposal

### 3.1 The judgement (M1.3)

Relational rules `C ⊢ M : Ξ`, `C ⊢ S ⇒ Ξ`, `C ⊢ D ⇒ Ξ` (an inductive family mirroring
`elabM2`/`elabS2`/`elabD2`). Differences from the elaborator:

* **Application** has existential type witnesses and a `Sub2` premise:

      C ⊢ P₁ : ∀ks. Σ → Ξ    C ⊢ P₂ : Σ₂    r̄ = rem(Σ₂, Σ)    WitFits r̄
      Sub2 Γ Σ₂ Σ[τ̄, r̄]
      ─────────────────────────────────────────────────────────────────
      C ⊢ P₁ P₂ : Ξ[τ̄, r̄]

* **Sealing** has an `ASub2` premise instead of `coeA2`.
* **Operations that may drop binders** (`override`, `remove`) have an `ASub2` premise in place
  of `finishM`'s coercion.
* **Side conditions** in Prop: `WK` and `WF` instead of `wkB`, `RootsAll` instead of
  `rootsAllB`, `Fits` instead of `fitsB`, `Lacks` instead of `lacksB`.
* **No terms.** The judgement types modules; it doesn't translate them. Soundness already gives
  well-typed terms (`elabM2_sound`), and the terms differ from any declarative translation only
  in coercions.

**Theorems:**
* **Determinacy:** `C ⊢ M : Ξ₁ → C ⊢ M : Ξ₂ → Ξ₁ = Ξ₂`.
* **Soundness w.r.t. the rules:** `elabM2 C M = some (Ξ, e) → C ⊢ M : Ξ`. This should follow
  from `matchApp_sound`, `coe2_typed`, and the `*B_sound` lemmas.
* **Completeness:** `C ⊢ M : Ξ → ∃ e, elabM2 C M = some (Ξ, e)`, for a well-kinded,
  well-formed context. Ingredients:
  * `matchG2_complete` and `matchApp_complete` (witnesses);
  * `coe2_complete_gen` (coercions);
  * M1.2's `elabS2_wk`/`elabM2_ws` (the run-time `wkB` checks);
  * the `*B` ↔ Prop lemmas.
* **Corollary:** the elaborator decides `C ⊢ M : Ξ`.

### 3.2 Two gaps found while drafting

1. **Fuel.** The elaborator runs the matcher and coercions with a fixed `elabFuel = 256`, so
   completeness fails for signatures deeper than that. Options:
   * **(a)** parametrise elaboration by fuel and state completeness as "for some fuel";
   * **(b)** keep 256 and add a depth hypothesis.

   **(a) is recommended.** It is a small refactor (`elabFuel` becomes an argument, and the
   current entry point passes 256), and the theorem is then unconditional.
2. **Well-formedness (distinct labels).** `coe2_complete_gen` needs `WF` signatures. M1.2
   proved `WK` preservation, not `WF`. Completeness needs a `WF` analogue of M1.2. It should be
   much shorter: the operations already check disjointness, and the meet's WF lemmas exist
   (`Join2bFits.lean`: `meetB_wf`). Estimate: 400–700 lines.

### 3.3 F-ing reference and conservativity (M1.4)

A new file `Fing.lean`:
* **Fragment.** `RowFree` predicates on `ModE2`/`SigE2`/`DeclE2`. The predicates exclude:
  * row binders on functors;
  * tails;
  * `row` declarations and bindings;
  * `where row`;
  * `+`, `−`, `//`, `\`, `with`, and the join (not in F-ing).

  They keep paths, structures, functors, application to paths, sealing, `include`, signature
  declarations, `where type`.
* **F-ing's signatures** are the row-free part of `Sig2`: no `.row` kinds, no tails, no
  `.rcomp`. F-ing's subtyping (JFP 2014, Fig. 13) is stated directly on these as its own
  inductive, `FSub`.
* **F-ing's rules** (JFP 2014, Figs. 11 and 14, restricted to the fragment) form their own inductive,
  `FingM`. It is written from the paper and not by copying our rules, so the theorem has content.

**Theorems:**
* `FSub ↔ Sub2` on row-free signatures.
* For row-free `M`: `FingM Γ M Ξ ↔ C ⊢ M : Ξ`, and `Ξ` is row-free.
* Corollary with M1.3: on row-free sources, the elaborator succeeds exactly on F-ing-typeable
  modules and gives F-ing's signatures.

**Terms are compared by a rule-by-rule check in the spec, not in Lean.** F-ing's coercion terms
and ours differ syntactically (ours go through `coe2`'s record builder), so equality would have
to be up to βη. The Lean statement covers signatures, the spec check covers the translation, and
`elabM2_sound` covers the term's type.

## 4. Plan

| step | content | estimate |
|------|---------|----------|
| 0 | fuel as a parameter (gap 1) — **done**: a field of `Cx` | small |
| 1 | the judgement (`Decl2.lean`), determinacy — **done** | 150 lines |
| 1b | elaborator rejects undetermined applications (decisions 4, 6) — **done** | 150 lines |
| 2 | soundness w.r.t. the rules (`Decl2Sound.lean`, `elabM2_decl`, for the rules with `Sub2`) — **done** | 250 lines |
| 3 | WF preservation (gap 2) — **done except the 2b join** (`ElabWF.lean`, `elab_wf_of`; the 2b join's WF is the named hypothesis `JoinFlexWF`, proved last, decision 8) | 900 lines so far |
| 3b | the checker is complete and matching for application is complete — **done on the rooted fragment** (`CheckerRooted.lean`: `rootedRel`, `checkerComplete_rooted`, `matchAppComplete_rooted`, `elab_complete_rooted`); the unrooted matcher path: **done 2026-12-19** (`CheckerExact.lean`: `checkerComplete`, `matchAppComplete`, `elab_complete`) | 600 + 2,300 lines |
| 4 | completeness — **done** given 3b's two statements and `JoinFlexWF` (`Decl2Complete.lean`, `elab_complete_of`; record builders, `removePath2`, fuel independence, `finishM` now repacks directly) | 700 lines |
| 5 | `Fing.lean`: fragment, `FSub`, `FingM`; `FSub ↔ Sub2` | 400–600 |
| 6 | conservativity theorem; spec rule-by-rule term check | 300–500 |

M1.3 is steps 0–4, M1.4 is steps 5–6. Step 5 can start after step 1.

## 4a. What step 1 settled

* **Signatures, core types and expressions, and paths** are elaborated by their functions
  (`elabS2`, `elabTy2`, `elabE2`, `Env2.resolve`) inside the module rules. They involve no
  choice; F-ing's signature elaboration is likewise syntax-directed. (Refines §3.1, which
  listed a relational `C ⊢ S ⇒ Ξ`.)
* **Module operations** use the spec's operations (`ASig2.ext`, `ASig2.override`,
  `ASig2.remove`, which collect unused binders). The coercion `finishM` builds and the record
  terms of `Tm.buildR` are not premises; completeness must show they always succeed.
* **Subtyping premises are `SubXH`/`ASubXH`** (decision 5), not `Sub2`.
* **Application** (`AppWits`): exact row witnesses, well-kinded type witnesses (`ExactWits`),
  `SubXH` from the argument to the instantiated domain, and `AppDet` (decision 6): every type
  parameter the codomain uses occurs in the domain at a `val`/`type` component reached through
  records (`Sig2.detVars`). Then all witnesses give the same codomain (`AppWits.unique`). The
  elaborator checks the same condition (`appDetB`, step 1b); tests in `Source2Tests.lean`.
* **Determinacy** (`DeclM.det`) is then a direct induction.

## 4b. The sandwich (step 2)

The rules take the subtyping relation as a parameter (`SubRel`): `exactRel` (`SubXH`) and
`specRel` (`Sub2`), with `DeclM.toSpec` from the first to the second. The elaborator's checker
can also succeed through the unverified D8 bounds search (non-exact nested row witnesses), so it
is sound for the `Sub2` rules and complete for the `SubXH` rules, with the same signature:

    DeclM exactRel C M Ξ  ⇒  elabM2 C M = some (Ξ, _)  ⇒  DeclM specRel C M Ξ

The first arrow is step 4; the second is `elabM2_decl` (step 2). The application rule keeps the
elaborator's well-kindedness side conditions, and the elaborator now checks explicitly that
application's row witnesses are the exact remainders (`exactRowsB`, D1); this rejects nothing
the exact remainder could not already handle.

## 5. Decisions (decided 2026-12-17: 1 as recommended, 2 (a), 3 Lean + spec)

1. **Judgement style:** relational rules mirroring the elaborator, with existential witnesses
   only where the elaborator chooses (recommended). The alternative is a looser,
   F-ing-like presentation, for example joins as least upper bounds. That would make
   completeness hold only up to equivalence, and the non-monotone operations (`+`, `\`) do not
   respect equivalence the way they respect equality.
2. **Fuel:** (a) parameter (recommended) or (b) depth hypothesis.
3. **M1.4 form:** a Lean theorem for signatures plus a spec check for terms (recommended); only
   a spec check; or Lean for terms too (up to βη, much larger).
4. **Undetermined applications** (decided 2026-12-17): a type parameter that occurs in the domain
   only inside a nested functor's argument can be instantiated freely, e.g.
   `F : (X : ∃α. {module G : {type t = α} → {}}) → {type u = α}` applied to a polymorphic `G`.
   The elaborator used to ground it to `int`. **Decided: reject** when the codomain uses such a
   parameter, so the rules require a determined instantiation and the elaborator decides them.
   F-ing rejects these too (α is unrooted).
5. **Subtyping in the rules** (decided 2026-12-17): `Sub2` allows any row witnesses in nested
   functor subtyping, and the D8 bounds search for that case is unverified, so completeness
   cannot be stated against `Sub2`. **Decided: the rules use `SubXH`** (exact-remainder rows at
   every level; `matchG2` is complete for it), plus a new step proving the checker the
   elaborator uses (`subA` with `genSolver`) complete for `SubXH`. The stated D8 gap stays.
6. **How undetermined applications are detected** (decided 2026-12-17): **syntactically, on the
   functor's domain** (`AppDet`/`appDetB`), not by asking unification whether a parameter stayed
   unsolved. Independent of the argument; rejects some applications a particular argument would
   determine (e.g. through a monomorphic nested functor), still more permissive than F-ing's
   rootedness since `val` positions count.
7. **WF preservation includes the joins** (decided 2026-12-17): prove that elaboration keeps
   signatures WF, both joins included (J1 never stated that the join is WF). Two gaps found and
   fixed on the way: shadowing in structures/`with` left unrooted binders (now collected and
   checked, as module operations do), and the reserved label `•` was accepted as a source label
   (now rejected in `seqRow`).
8. **The 2b join's WF is proved last** (decided 2026-12-17): it needs an induction along the
   Rémy solver's acyclic binding order (800–1,500 lines). Until then it is the explicit
   hypothesis `JoinFlexWF`, threaded through the theorems (no `sorry`); a small-scope search
   found no counterexample (5,968 joins).
9. **Order: step 4 before 3b** (decided 2026-12-17). 3b turned out larger (1,500–2,500 lines:
   `matchFctG2` completeness, the matcher's soundness in exact form, the checker induction).
   Step 4 is proved against a third relation, `checkRel` ("the elaborator's checker accepts for
   all large enough fuel"), then 3b shows `SubXH ⊆ checkRel` and the two compose. Then
   `JoinFlexWF`.
10. **Step 3b on the rooted fragment** (decided 2026-12-17). The full 3b needs the matcher's
    soundness in exact form and a transitivity theory for exact subtyping (2,500–4,000 lines).
    Proved instead where every type parameter is rooted (F-ing's condition; `rootedRel`): the
    checker's exact witnesses then exist and agree with any exact derivation's, so the matcher is
    never used. This covers every F-ing program (what M1.4 needs). The rules carry an
    application side condition (`SubRel.app`) for this. Two checker bugs were found and fixed on
    the way (solver problems mis-scoped; see notes), and `SubXH`'s `[= Ξ]` rule now asks exact
    subtyping both ways.
11. **The 2b join checks its result is well-formed** (decided 2026-12-17). A direct proof needs
    acyclicity of the Rémy solver's bindings without a reference solution (1,500–3,000 lines).
    Instead `joinFlex` checks `wfB` on its result; `JoinFlexWF` is then immediate
    (`joinFlexWF`), and the J4 2b definedness theorems gain the conjunct "and the result is
    well-formed". No join test changed. With this, `elab_complete_rooted'` has no hypotheses.
    *Closed 2026-12-18* (`Join2bWFJ4.lean`): under J4's lower bound, with operands that root
    their row binders, the check always passes (`joinResult_wfB`), and `joinFlex_J4_defined`
    is again "iff the shared components agree" (the version with the conjunct is
    `joinFlex_J4_defined_wf`).
