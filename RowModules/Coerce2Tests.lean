import RowModules.Coerce2

/-!
# Tests for coercions with tails (`Coerce2.lean`)

Each test builds a coercion and runs the target type checker on it: the term must have type
`⟦Σ⟧ → ⟦Σ'⟧`. C2 proves this in general; the tests check that `coe2` succeeds where it should.
-/

namespace RowModules.Coerce2Tests

open RowModules

def rec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 :=
  .str (Row2.ofFlat fs t)
def vI : Sig2 := .val .int
def fuel : Nat := 50

def typed (Γ : Ctx2) (s t : Sig2) : Bool :=
  match coe2 d8Solver fuel Γ s t with
  | some e => Tm.infer [] e == some (.arr s.tr t.tr)
  | none => false

def Γρ : Ctx2 := [.row ⟨["a", "b"], 0⟩]

-- width, depth
#guard typed [] (rec [("a", vI), ("b", vI)]) (rec [("a", vI)])
#guard typed [] (rec [("x", rec [("a", vI), ("b", vI)])]) (rec [("x", rec [("b", vI)])])
-- open-closed and open-open
#guard typed Γρ (rec [("a", vI), ("b", vI)] (some 0)) (rec [("b", vI)])
#guard typed Γρ (rec [("a", vI), ("b", vI)] (some 0)) (rec [("a", vI)] (some 0))
-- nesting is invisible: {a, ..(b, ..ρ)} and {a, b, ..ρ} coerce both ways
def nested : Sig2 := .str (.cons "a" vI (.tail (.nest (.cons "b" vI (.tail (.var 0))))))
def flat : Sig2 := rec [("a", vI), ("b", vI)] (some 0)
#guard typed Γρ nested flat
#guard typed Γρ flat nested
-- a closed source against a rigid tail: no coercion
#guard !typed Γρ (rec [("a", vI)]) (rec [("a", vI)] (some 0))

-- functors: D8's F₃ ≤ F₄ (π := ∅), with a row witness passed as a type
def F₃ : Sig2 := .fct [.row ⟨["a", "b"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec [("b", vI)] (some 0)))
def F₄ : Sig2 := .fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec []))
#guard typed [] F₃ F₄
-- `∀ρ # {a}. {a, ..ρ} → {a, ..ρ}` ≤ `{a, b} → {a, b}` (ρ := {b})
def idA : Sig2 := .fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec [("a", vI)] (some 0)))
#guard typed [] idA (.fct [] (rec [("a", vI), ("b", vI)]) (.ex [] (rec [("a", vI), ("b", vI)])))

-- sealing with the D8 extension: {H : {a, b}} :> ∃ρ # {a, b}. {H : {a, ..ρ}}
def sealTyped (s : Sig2) (x : ASig2) : Bool :=
  match coeA2 d8Solver fuel [] (.ex [] s) x with
  | some e => Tm.infer [] e == some (.arr (ASig2.ex [] s).tr x.tr)
  | none => false
#guard sealTyped (rec [("H", rec [("a", vI), ("b", vI)])])
  (.ex [.row ⟨["a", "b"], 0⟩] (rec [("H", rec [("a", vI)] (some 0))]))
-- sealing a type: {t = int, x : int} :> ∃α. {t = α, x : α}
#guard sealTyped (rec [("t", .typ .int), ("x", vI)])
  (.ex [.ty] (rec [("t", .typ (.var 0)), ("x", .val (.var 0))]))

end RowModules.Coerce2Tests
