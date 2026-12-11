import RowModules.Ops2

/-!
# Tests for the open-record operations (`Ops2.lean`, spec §5.1)
-/

namespace RowModules.Ops2Tests

open RowModules

def rec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 :=
  .str (Row2.ofFlat fs t)

def vI : Sig2 := .val .int
def body : Option ASig2 → Option Sig2
  | some (.ex _ s) => some s
  | none => none

-- Γ = ρ # {a, b}
def Γ : Ctx2 := [.row ["a", "b"]]

-- ext: {a, ..ρ} + {b} = {a, b, ..ρ}, since ρ lacks b
#guard body (ASig2.ext Γ (.ex [] (rec [("a", vI)] (some 0))) (.ex [] (rec [("b", vI)])))
  == some (rec [("a", vI), ("b", vI)] (some 0))
-- ext: {a, ..ρ} + {c} fails: ρ is not known to lack c
#guard (ASig2.ext Γ (.ex [] (rec [("a", vI)] (some 0))) (.ex [] (rec [("c", vI)]))).isNone
-- ext: two tails
#guard (ASig2.ext Γ (.ex [] (rec [("a", vI)] (some 0))) (.ex [] (rec [("b", vI)] (some 0)))).isNone

-- diff: {a, b, ..ρ} \\ {a, ..ρ} = {b} (the shared tail goes too)
#guard body (ASig2.diff (.ex [] (rec [("a", vI), ("b", vI)] (some 0))) (.ex [] (rec [("a", vI)] (some 0))))
  == some (rec [("b", vI)])
-- diff: {a, b, ..ρ} \\ {a} = {b, ..ρ}
#guard body (ASig2.diff (.ex [] (rec [("a", vI), ("b", vI)] (some 0))) (.ex [] (rec [("a", vI)])))
  == some (rec [("b", vI)] (some 0))
-- diff: a closed left operand with an open right one is rejected (spec question, prototype-plan)
#guard (ASig2.diff (.ex [] (rec [("a", vI)])) (.ex [] (rec [("a", vI)] (some 0)))).isNone

-- override: {a, ..ρ} // {a, b} = {a, b, ..ρ}: ρ lacks the contributed b
#guard body (ASig2.override Γ (.ex [] (rec [("a", vI)] (some 0))) (.ex [] (rec [("a", vI), ("b", vI)])))
  == some (rec [("a", vI), ("b", vI)] (some 0))
-- override: {c} // {a, ..ρ}: the right tail must lack dom F₁ = {c}; ρ does not
#guard (ASig2.override Γ (.ex [] (rec [("c", vI)])) (.ex [] (rec [("a", vI)] (some 0)))).isNone

-- remove: {H : {a, b, ..ρ}} − H.b = {H : {a, ..ρ}}
#guard body (ASig2.remove ["H", "b"] (.ex [] (rec [("H", rec [("a", vI), ("b", vI)] (some 0))])))
  == some (rec [("H", rec [("a", vI)] (some 0))])
-- remove: a label that could only be inside the tail is an error (L5)
#guard (ASig2.remove ["c"] (.ex [] (rec [("a", vI)] (some 0)))).isNone
-- remove: removing the root of an ∃-bound row fails (until nf collects it)
#guard (ASig2.remove ["H"] (.ex [.row []] (rec [("H", rec [] (some 0)), ("x", vI)]))).isNone

end RowModules.Ops2Tests
