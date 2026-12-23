import RowModules.Solve2

/-!
# Tests for the Layer 2 checker (`Match2.lean`)

Sanity checks that the sound checker accepts what it should and rejects what it should, on
`layer2.md`'s small cases. The full oracle comparison with the prototype is step P5.
-/

namespace RowModules.Match2Tests

open RowModules

def rec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 :=
  .str (Row2.ofFlat fs t)

def vI : Sig2 := .val .int
def fuel : Nat := 50

-- Width: `{a, b} ≤ {a}`.
#guard subA Solver.none fuel [] (rec [("a", vI), ("b", vI)]) (rec [("a", vI)])
-- Not the other way.
#guard !subA Solver.none fuel [] (rec [("a", vI)]) (rec [("a", vI), ("b", vI)])
-- Open-closed: `{a, ..ρ} ≤ {a}` under `ρ # {a}`.
#guard subA Solver.none fuel [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (rec [("a", vI)])
-- Closed source, open target with rigid ρ: no rule.
#guard !subA Solver.none fuel [.row ⟨["a"], 0⟩] (rec [("a", vI)]) (rec [("a", vI)] (some 0))
-- Open-open, same tail.
#guard subA Solver.none fuel [.row ⟨["a", "b"], 0⟩] (rec [("a", vI), ("b", vI)] (some 0))
  (rec [("a", vI)] (some 0))

-- Matching `{a, b} ≤ ∃ρ # {a}. {a, ..ρ}`: exact remainder `{b}`.
#guard asubA Solver.none fuel [] (.ex [] (rec [("a", vI), ("b", vI)]))
  (.ex [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)))

-- `layer2.md` Example 2: the argument already has `flush`, and ρ must lack it.
#guard (matchApp Solver.none fuel [] (rec [("get", vI), ("flush", vI)]) [.row ⟨["get", "flush"], 0⟩]
  (rec [("get", vI)] (some 0))).isNone
-- Without `flush` it matches, with remainder `{}`.
#guard (matchApp Solver.none fuel [] (rec [("get", vI)]) [.row ⟨["get", "flush"], 0⟩]
  (rec [("get", vI)] (some 0))).isSome

-- A type witness by lookup: `{t = int, x : int} ≤ ∃α. {t = α, x : α}`.
#guard asubA Solver.none fuel [] (.ex [] (rec [("t", .typ .int), ("x", vI)]))
  (.ex [.ty] (rec [("t", .typ (.var 0)), ("x", .val (.var 0))]))
#guard !asubA Solver.none fuel [] (.ex [] (rec [("t", .typ .int), ("x", .val (.base "b"))]))
  (.ex [.ty] (rec [("t", .typ (.var 0)), ("x", .val (.var 0))]))

/-- `F₃ = ∀π # {a, b}. {a, ..π} → {b, ..π}`: D8's counterexample (`layer2-spec.md` §3). -/
def F₃ : Sig2 := .fct [.row ⟨["a", "b"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec [("b", vI)] (some 0)))
/-- `F₄ = ∀π # {a}. {a, ..π} → {}`. -/
def F₄ : Sig2 := .fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec []))
/-- `{a} → {}`. -/
def Fm : Sig2 := .fct [] (rec [("a", vI)]) (.ex [] (rec []))

#guard subA Solver.none fuel [] F₃ Fm
#guard subA Solver.none fuel [] Fm F₄
-- The exact rule alone rejects `F₃ ≤ F₄` (π := π' breaks `π # {a, b}`); D8's solver is next.
#guard !subA Solver.none fuel [] F₃ F₄
-- Reflexivity on a functor.
#guard subA Solver.none fuel [] F₃ F₃

-- With D8's solver: `F₃ ≤ F₄` with π := ∅ (transitivity restored).
#guard sub2? fuel [] F₃ F₄
#guard sub2? fuel [] F₃ Fm
#guard sub2? fuel [] Fm F₄

-- The D8 extension to (ex): `{H : {a, b}} ≤ ∃ρ # {a, b}. {H : {a, ..ρ}}` with ρ := ∅ (the exact
-- remainder `{b}` breaks the lacks constraint).
def H₂ : Sig2 := rec [("H", rec [("a", vI), ("b", vI)])]
def Hρ : ASig2 := .ex [.row ⟨["a", "b"], 0⟩] (rec [("H", rec [("a", vI)] (some 0))])
#guard !asubA Solver.none fuel [] (.ex [] H₂) Hρ
#guard asubA d8Solver fuel [] (.ex [] H₂) Hρ

-- M3 (`layer2.md` Example 5): `∀ρ # L. {a, ..ρ} → {a, ..ρ} ≤ ∀ρ' # L'. {a, b, ..ρ'} → {a, b, ..ρ'}`
-- iff `L ⊆ L'` and `b ∉ L`.
def idF (L : List Label) (fs : List (Label × Sig2)) : Sig2 :=
  .fct [.row ⟨L, 0⟩] (rec fs (some 0)) (.ex [] (rec fs (some 0)))
#guard sub2? fuel [] (idF ["a"] [("a", vI)]) (idF ["a", "b"] [("a", vI), ("b", vI)])
#guard !sub2? fuel [] (idF ["a", "b"] [("a", vI)]) (idF ["a", "b"] [("a", vI), ("b", vI)])
#guard !sub2? fuel [] (idF ["a", "c"] [("a", vI)]) (idF ["a", "b"] [("a", vI), ("b", vI)])

-- Example 4 (O2, D1): application takes the exact remainder, so a wider argument gives a wider
-- result; here the witness for `{a, b, c}` against `∀ρ # {a}. {a, ..ρ}` is `{b, c}`.
#guard (matchApp d8Solver fuel [] (rec [("a", vI), ("b", vI), ("c", vI)]) [.row ⟨["a"], 0⟩]
    (rec [("a", vI)] (some 0))).map (fun w => (w.2 0).labels) == some ["b", "c"]

end RowModules.Match2Tests
