import RowModules.LogRel
import RowModules.Official

/-!
# Modules: normalisation and abstraction (step 4 of `docs/levels.md`, 2026-12-23)

`LogRel.lean`, for the programs the official elaborator accepts.
* `elabModule_normalises`: a closed module evaluates to a value.
* `module_abstraction`: a client cannot tell apart two modules of one signature that are related there.
  The abstract types and rows of the signature may be read by any relation between values, so the two
  may represent them differently.

`Repr` is an example with an abstract type, implemented by `int` and by `int → int`; `ReprRow` one with an
abstract row, implemented by the empty row and by a row with one more field.
-/

namespace RowModules

/-- **Closed modules evaluate to a value.** -/
theorem elabModule_normalises {f : Nat} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabModule ⟨[], [], [], f⟩ M = some (x, e)) : ∃ v, Steps e v ∧ Value v :=
  normalisation (elabModule_typed h)

/-- **Abstraction for modules.** -/
theorem module_abstraction {f : Nat} {M M' : ModE2} {x : ASig2} {e e' c : Tm}
    (_h : elabModule ⟨[], [], [], f⟩ M = some (x, e)) (_h' : elabModule ⟨[], [], [], f⟩ M' = some (x, e'))
    {β : String → VRel} (hβ : ∀ b, (β b).Vals) (r : x.tr.E β REnv.none e.erase e'.erase)
    (hc : Tm.infer [x.tr] c = some .int) :
    ∃ k, Steps (.app (.lam x.tr c) e) (.lit k) ∧ Steps (.app (.lam x.tr c) e') (.lit k) :=
  abstraction hβ REnv.none_vals r hc

/-! ## Examples -/

open ETm

/-- `∃α. {x : α, get : α → int}` -/
def Repr.T : FTy := .ex 1 (.rcons "x" (.var 0) (.rcons "get" (.arr (.var 0) .int) .rnil))
/-- `α = int`: `{x = 1, get = λz. z}` -/
def Repr.m₁ : Tm := .pack [.int] (.rcons "x" (.lit 1) (.rcons "get" (.lam .int (.var 0)) .rnil))
  (.rcons "x" (.var 0) (.rcons "get" (.arr (.var 0) .int) .rnil))
/-- `α = int → int`: `{x = λ_. 1, get = λf. f 0}` -/
def Repr.m₂ : Tm := .pack [.arr .int .int] (.rcons "x" (.lam .int (.lit 1))
    (.rcons "get" (.lam (.arr .int .int) (.app (.var 0) (.lit 0))) .rnil))
  (.rcons "x" (.var 0) (.rcons "get" (.arr (.var 0) .int) .rnil))
#guard Tm.infer [] Repr.m₁ == some Repr.T && Tm.infer [] Repr.m₂ == some Repr.T

/-- They are related, reading `α` as "the number `1`, and the function that returns `1`". -/
theorem Repr.related (β : String → VRel) : Repr.T.E β REnv.none Repr.m₁.erase Repr.m₂.erase := by
  let R : REnv := fun _ v w => v = .lit 1 ∧ w = .lam (.lit 1)
  refine ⟨_, _, .pack (.rcons .lit (.rcons .lam .rnil)), .pack (.rcons .lam (.rcons .lam .rnil)),
    _, _, rfl, rfl, R, fun _ v w h => ?_, _, _, _, _, rfl, rfl, ⟨rfl, rfl⟩, _, _, _, _, rfl, rfl,
    ⟨_, _, rfl, rfl, ?_⟩, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨.lit, .lam⟩
  · rintro a a' ⟨rfl, rfl⟩
    exact ⟨_, _, .lit, .app .lam .lit .lit, 1, rfl, rfl⟩

/-- So no client can tell them apart. -/
theorem Repr.same {c : Tm} (hc : Tm.infer [Repr.T] c = some .int) :
    ∃ k, Steps (.app (.lam Repr.T c) Repr.m₁) (.lit k) ∧ Steps (.app (.lam Repr.T c) Repr.m₂) (.lit k) :=
  abstraction (β := fun _ _ _ => False) (fun _ _ _ h => h.elim) REnv.none_vals
    (Repr.related _) hc

/-- `∃ρ. {a : int, ..ρ}`, whose hidden row is a field `•` of an abstract type. -/
def ReprRow.x : ASig2 := .ex [.row ⟨["a"], 0⟩] (.str (.cons "a" (.val .int) (.tail (.var 0))))
/-- The hidden row is empty. -/
def ReprRow.m₁ : Tm := .pack [.rnil] (.rcons "a" (.lit 7) (.rcons tailLabel .rnil .rnil))
  (.rcons "a" .int (.rcons tailLabel (.var 0) .rnil))
/-- The hidden row is `{b : int}`. -/
def ReprRow.m₂ : Tm := .pack [.rcons "b" .int .rnil]
  (.rcons "a" (.lit 7) (.rcons tailLabel (.rcons "b" (.lit 3) .rnil) .rnil))
  (.rcons "a" .int (.rcons tailLabel (.var 0) .rnil))
#guard Tm.infer [] ReprRow.m₁ == some ReprRow.x.tr && Tm.infer [] ReprRow.m₂ == some ReprRow.x.tr

/-- **A hidden row cannot be observed**: the field `b` makes no difference to a client. -/
theorem ReprRow.same {c : Tm} (hc : Tm.infer [ReprRow.x.tr] c = some .int) :
    ∃ k, Steps (.app (.lam ReprRow.x.tr c) ReprRow.m₁) (.lit k) ∧
      Steps (.app (.lam ReprRow.x.tr c) ReprRow.m₂) (.lit k) := by
  refine abstraction (β := fun _ _ _ => False) (fun _ _ _ h => h.elim) REnv.none_vals ?_ hc
  let R : REnv := fun _ v w => v = .rnil ∧ w = .rcons "b" (.lit 3) .rnil
  refine ⟨_, _, .pack (.rcons .lit (.rcons .rnil .rnil)),
    .pack (.rcons .lit (.rcons (.rcons .lit .rnil) .rnil)),
    _, _, rfl, rfl, R, fun _ v w h => ?_, _, _, _, _, rfl, rfl, ⟨7, rfl, rfl⟩, _, _, _, _, rfl, rfl,
    ⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h; exact ⟨.rnil, .rcons .lit .rnil⟩

end RowModules
