import RowModules.InterpAlg

/-!
# The official checker and elaborator: levelled rows (user decisions, 2026-12-23)

A row kind has a *level* (`RowK.lv`; `docs/levels.md`). A row fits a row variable of level `i` when
everything in it is at level `i` or below: free row variables by their kinds, and a functor or `∃`
binding a row of level `j` counting as `j + 1`. This is part of the specification's subtyping
(`Sub2`). Applying a functor does not check levels. A row without an annotation has level 0
(`RowE`).

Subtyping and elaboration are total functions, without fuel:
* `subtypeB`: sound for the spec relation (`subtypeB_sound` for `Sub2`; `subtypeB_soundW`, `SubWSound.lean`, for
  `SubW`, the specification's relation with well-formed witnesses), complete for exact subtyping
  (`subtypeB_complete`): every row witness is the exact remainder.
* `elabModule`: the term has the translated signature (`elabModule_typed`); the declarative rules
  derive the signature (`elabModule_decl`); whatever the rules derive with exact subtyping is
  returned (`elabModule_complete`); and on row-free programs it is exactly F-ing,
  for the fragment of `FingRules.lean` (`elabModule_iff_fing`).

Soundness is for the spec relation, which is transitive (`Sub2.trans`), and completeness for the
exact one, which is smaller: the elaborator may also accept programs that need non-exact row
witnesses, from D8's solver or interpolated between their bounds (`Interp.lean`).

Termination uses the highest row level of a binder list (`stdLvl`): instantiating a binder copies
only binders of lower levels. The level check on witnesses implies this condition (`WitLv.lvW`).
`elabM2` (`Source2.lean`) is the system without interpolated rows, with a checker on fuel.
-/

namespace RowModules

/-- The measure's level of a binder list: its highest row level. -/
def stdLvl : List Kind2 → Nat := maxLv

/-- `Γ ⊢ s ≤ t`, decided. -/
def subtypeB (Γ : Ctx2) (s t : Sig2) : Bool := Interp.leT Γ s t

/-- Elaboration of modules, decided. -/
def elabModule (C : Cx) (M : ModE2) : Option (ASig2 × Tm) :=
  elabMD Interp.alg C M

theorem subtypeB_sound {Γ : Ctx2} {s t : Sig2} (h : subtypeB Γ s t = true) : Sub2 Γ s t :=
  Interp.leT_sound h

theorem subtypeB_complete {Γ : Ctx2} {n : Nat} {s t : Sig2} (d : SubXH Γ n s t)
    (sk : s.WK Γ) (sw : s.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ) : subtypeB Γ s t = true :=
  Interp.leT_complete d sk sw tk tw

theorem elabModule_typed {C : Cx} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabModule C M = some (x, e)) : Tm.infer C.env.tr e = some x.tr :=
  elabMD_sound _ C M x e h

theorem elabModule_decl {C : Cx} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabModule C M = some (x, e)) : DeclM specRel C M x :=
  elabMD_decl _ C M x e h

/-- **Completeness**: a closed module that the rules with exact subtyping give `Ξ` elaborates to
`Ξ`. -/
theorem elabModule_complete {f : Nat} {M : ModE2} {x : ASig2}
    (d : DeclM exactRel ⟨[], [], [], f⟩ M x) :
    ∃ e, elabModule ⟨[], [], [], f⟩ M = some (x, e) :=
  elabMD_complete Interp.sealComplete Interp.appComplete d.strat (by constructor <;> intro _ h <;> cases h)

/-- **Conservativity over F-ing**: a closed row-free module elaborates to `Ξ` exactly when F-ing's
rules, for the fragment of `FingRules.lean`, give it `Ξ`. -/
theorem elabModule_iff_fing {f : Nat} {M : ModE2} (hM : ModE2.RF M) {x : ASig2} :
    (∃ e, elabModule ⟨[], [], [], f⟩ M = some (x, e)) ↔ FingM ⟨[], [], [], f⟩ M x := by
  refine elabMD_iff_fing Interp.alg_fing Interp.sealComplete_rf Interp.appComplete_rf hM ⟨?_, ?_, ?_⟩
  · constructor <;> intro _ h <;> cases h
  · intro _ h; cases h
  · intro _ h; cases h

end RowModules
