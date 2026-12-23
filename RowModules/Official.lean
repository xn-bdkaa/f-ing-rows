import RowModules.SubTDComplete

/-!
# The official checker and elaborator: stratified rows (user decision, 2026-12-23)

A functor or `∃` that binds a row has a *level*: its number of binders (`stdLvl`). A row
instantiating one of its row variables may carry row-binding functors and `∃` of lower levels
only. This makes subtyping and elaboration total functions, without fuel:
* `subtypeB`: sound for the spec relation (`subtypeB_sound`), complete for exact subtyping with
  level-respecting row witnesses (`subtypeB_complete`).
* `elabModule`: the term has the translated signature (`elabModule_typed`), and the declarative
  rules derive the signature (`elabModule_decl`). *Not proved:* completeness for the declarative
  rules.

`elabM2` (`Source2.lean`) is the *unrestricted* system: no levels, a checker on fuel that loops
on some inputs (`TermLoop.lean`). Completeness (`elab_complete`) and conservativity over F-ing
(`elab_iff_fing`) are proved for it, and are not yet transferred to `elabModule`.

The theorems hold for every level assignment (`subTD`, `elabMD`); `stdLvl` needs no annotations.
Its known gap: a row-binding functor cannot pass through one with equally many binders.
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

end RowModules
