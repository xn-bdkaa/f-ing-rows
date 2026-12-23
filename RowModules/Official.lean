import RowModules.FingOfficial

/-!
# The official checker and elaborator: stratified rows (user decision, 2026-12-23)

A functor or `∃` that binds a row has a *level*: its number of binders (`stdLvl`). When signatures
are compared (functor subtyping, sealing), a row instantiating one of its row variables may carry
row-binding functors and `∃` of lower levels only. Applying a functor is not restricted. This
makes subtyping and elaboration total functions, without fuel:
* `subtypeB`: sound for the spec relation (`subtypeB_sound`), complete for exact subtyping with
  level-respecting row witnesses (`subtypeB_complete`).
* `elabModule`: the term has the translated signature (`elabModule_typed`); the declarative rules
  derive the signature (`elabModule_decl`); whatever the rules derive with stratified exact
  subtyping is returned (`elabModule_complete`); and on row-free programs it is exactly F-ing,
  for the fragment of `FingRules.lean` (`elabModule_iff_fing`).

Soundness is for the spec relation and completeness for the stratified exact one, which is
smaller: the elaborator may also accept programs that need non-exact row witnesses (D8).

`elabM2` (`Source2.lean`) is the *unrestricted* system: no levels, a checker on fuel that loops
on some inputs (`TermLoop.lean`). The theorems below hold for every level assignment (`subTD`,
`elabMD`); `stdLvl` needs no annotations. Known gap: when signatures are compared, a row-binding
functor cannot pass through one with the same number of binders or fewer, and `subtypeB` is not
transitive (`ElabDTests.lean`).
-/

namespace RowModules

/-- The official levels: the number of binders. -/
def stdLvl : List Kind2 → Nat := List.length

/-- `Γ ⊢ s ≤ t`, decided. -/
def subtypeB (Γ : Ctx2) (s t : Sig2) : Bool := subTD stdLvl (complSolver stdLvl) Γ s t

/-- Elaboration of modules, decided. -/
def elabModule (C : Cx) (M : ModE2) : Option (ASig2 × Tm) :=
  elabMD stdLvl (complSolver stdLvl) C M

theorem subtypeB_sound {Γ : Ctx2} {s t : Sig2} (h : subtypeB Γ s t = true) : Sub2 Γ s t :=
  subTD_sound _ _ h

theorem subtypeB_complete {Γ : Ctx2} {n : Nat} {s t : Sig2} (d : SubXHT stdLvl Γ n s t)
    (sk : s.WK Γ) (sw : s.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ) : subtypeB Γ s t = true :=
  subTD_complete_all _ d sk sw tk tw

theorem elabModule_typed {C : Cx} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabModule C M = some (x, e)) : Tm.infer C.env.tr e = some x.tr :=
  elabMD_sound _ _ C M x e h

theorem elabModule_decl {C : Cx} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabModule C M = some (x, e)) : DeclM specRel C M x :=
  elabMD_decl _ _ C M x e h

/-- **Completeness**: a closed module that the stratified rules give `Ξ` elaborates to `Ξ`. -/
theorem elabModule_complete {f : Nat} {M : ModE2} {x : ASig2}
    (d : DeclM (stratRel stdLvl) ⟨[], [], [], f⟩ M x) :
    ∃ e, elabModule ⟨[], [], [], f⟩ M = some (x, e) :=
  elabMD_complete_strat stdLvl d (by constructor <;> intro _ h <;> cases h)

/-- **Conservativity over F-ing**: a closed row-free module elaborates to `Ξ` exactly when F-ing's
rules, for the fragment of `FingRules.lean`, give it `Ξ`. -/
theorem elabModule_iff_fing {f : Nat} {M : ModE2} (hM : ModE2.RF M) {x : ASig2} :
    (∃ e, elabModule ⟨[], [], [], f⟩ M = some (x, e)) ↔ FingM ⟨[], [], [], f⟩ M x := by
  refine elabMD_iff_fing stdLvl hM ⟨?_, ?_, ?_⟩
  · constructor <;> intro _ h <;> cases h
  · intro _ h; cases h
  · intro _ h; cases h

end RowModules
