import RowModules.NormalForm2

/-!
# Tests for the Layer 2 normal form (`NormalForm2.lean`, spec §5.3)
-/

namespace RowModules.NormalForm2Tests

open RowModules

def rec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 :=
  .str (Row2.ofFlat fs t)

def vI : Sig2 := .val .int
def nfA (x : ASig2) : Sig2 := .sig x.nf
def A (ks : List Kind2) (s : Sig2) : Sig2 := .sig (.ex ks s)

-- 4. sorting, recursively
#guard (rec [("b", vI), ("a", rec [("d", vI), ("c", vI)])]).nf
  == rec [("a", rec [("c", vI), ("d", vI)]), ("b", vI)]
-- 1. flattening: {a, ..({b, ..ρ₀})} = {a, b, ..ρ₀}
#guard (Sig2.str (.cons "a" vI (.tail (.nest (.cons "b" vI (.tail (.var 0))))))).nf
  == rec [("a", vI), ("b", vI)] (some 0)
-- 2. ∃ρ # {b}. {a, ..ρ} = {a}: the tail is unobservable
#guard nfA (.ex [.row ⟨["b"], 0⟩] (rec [("a", vI)] (some 0))) == A [] (rec [("a", vI)])
-- ... also nested inside a field
#guard nfA (.ex [.row ⟨[], 0⟩] (rec [("a", rec [] (some 0))])) == A [] (rec [("a", rec [])])
-- ... but not when the row is a component root: ∃ρ. {r : [= {..ρ}]}
#guard nfA (.ex [.row ⟨[], 0⟩] (rec [("r", .rcomp (Row2.ofFlat [] (some 0)))]))
  == A [.row ⟨[], 0⟩] (rec [("r", .rcomp (Row2.ofFlat [] (some 0)))])
-- 2. ∀ρ. {a, ..ρ} → ∃.{x} collapses: ρ occurs only positively in the domain
#guard (Sig2.fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec [("x", vI)]))).nf
  == .fct [] (rec [("a", vI)]) (.ex [] (rec [("x", vI)]))
-- ... not when ρ also occurs positively in the codomain: ∀ρ. {a, ..ρ} → {r : {..ρ}}
#guard (Sig2.fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec [("r", rec [] (some 0))]))).nf
  == .fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0)) (.ex [] (rec [("r", rec [] (some 0))]))
-- ... but yes when it occurs negatively there: ∀ρ. {a, ..ρ} → {f : ∀. {..ρ} → {}}
#guard (Sig2.fct [.row ⟨["a"], 0⟩] (rec [("a", vI)] (some 0))
    (.ex [] (rec [("f", .fct [] (rec [] (some 0)) (.ex [] (rec [])))]))).nf
  == .fct [] (rec [("a", vI)]) (.ex [] (rec [("f", .fct [] (rec []) (.ex [] (rec [])))]))
-- 3 and 5. binders reordered by first root, unused ones dropped, outer variables moved down:
-- ∃α₀ α₁ α₂. {x : [= α₁], y : [= α₀], z : [α₃]}  (α₃ outer)
#guard nfA (.ex [.ty, .ty, .ty] (rec [("y", .typ (.var 0)), ("x", .typ (.var 1)),
    ("z", .val (.var 3))]))
  == A [.ty, .ty] (rec [("x", .typ (.var 0)), ("y", .typ (.var 1)), ("z", .val (.var 2))])
-- 5. types before rows: ∃ρ α. {a : [= α], ..ρ, r : [= {..ρ}]}
#guard nfA (.ex [.row ⟨["a", "r"], 0⟩, .ty]
    (rec [("r", .rcomp (Row2.ofFlat [] (some 0))), ("a", .typ (.var 1))] (some 0)))
  == A [.ty, .row ⟨["a", "r"], 0⟩] (rec [("a", .typ (.var 0)), ("r", .rcomp (Row2.ofFlat [] (some 1)))]
    (some 1))
-- 6. label sets sorted without duplicates
#guard nfA (.ex [.row ⟨["r", "a", "r"], 0⟩] (rec [("r", .rcomp (Row2.ofFlat [] (some 0)))]))
  == A [.row ⟨["a", "r"], 0⟩] (rec [("r", .rcomp (Row2.ofFlat [] (some 0)))])
-- functor binders: ∀ρ α. {t : [= α], ..ρ} → {f : [α], g : {..ρ}}, reordered to α first
#guard (Sig2.fct [.row ⟨["t"], 0⟩, .ty] (rec [("t", .typ (.var 1))] (some 0))
    (.ex [] (rec [("g", rec [] (some 0)), ("f", .val (.var 1))]))).nf
  == .fct [.ty, .row ⟨["t"], 0⟩] (rec [("t", .typ (.var 0))] (some 1))
    (.ex [] (rec [("f", .val (.var 0)), ("g", rec [] (some 1))]))
-- Example: the result of a module extension with an unused ∃-row is collected
#guard nfA (.ex [.ty, .row ⟨[], 0⟩] (rec [("t", .typ (.var 0))]))
  == A [.ty] (rec [("t", .typ (.var 0))])

end RowModules.NormalForm2Tests
