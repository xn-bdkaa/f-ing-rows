import RowModules.Match2Gen

/-! # Tests for `matchG2` (matching with unrooted type variables) -/

namespace RowModules.Match2GenTests

def rec (xs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat xs none)
def recT (xs : List (Label × Sig2)) (j : Nat) : Sig2 := .str (Row2.ofFlat xs (some j))
def v (i : Nat) : Ty := .var i
def fn (ks : List Kind2) (d : Sig2) (ks' : List Kind2) (c : Sig2) : Sig2 := .fct ks d (.ex ks' c)
def ty (n : Nat) : List Kind2 := List.replicate n .ty

def m (x y : ASig2) := matchG2 50 [] x y
def w0 (x y : ASig2) : Option Ty := (m x y).map (·.1 0)

-- Layer 1's first-order examples: an unrooted α (no `type t` in the target) solved from values
#guard w0 (.ex [] (rec [("t", .typ .int), ("zero", .val .int), ("incr", .val (.arr .int .int))]))
  (.ex (ty 1) (rec [("zero", .val (v 0)), ("incr", .val (.arr (v 0) (v 0)))])) == some .int
#guard w0 (.ex [] (rec [("zero", .val (.base "bool")), ("incr", .val (.arr .int .int))]))
  (.ex (ty 1) (rec [("zero", .val (v 0)), ("incr", .val (.arr (v 0) (v 0)))])) == none
-- the source's abstract type as witness
#guard w0 (.ex (ty 1) (rec [("t", .typ (v 0)), ("x", .val (v 0))]))
  (.ex (ty 1) (rec [("x", .val (v 0))])) == some (.var 0)
#guard (m (.ex (ty 1) (rec [("x", .val (v 0))])) (.ex [] (rec [("x", .val .int)]))).isNone
-- a target variable determined inside a functor's codomain
#guard w0 (.ex [] (rec [("f", fn [] (rec []) [] (rec [("y", .val .int)]))]))
  (.ex (ty 1) (rec [("f", fn [] (rec []) [] (rec [("y", .val (v 0))]))])) == some .int
-- the source functor's own `∀` is instantiated from its codomain
#guard (m (.ex [] (rec [("f", fn (ty 1) (rec []) [] (rec [("y", .val (v 0))]))]))
  (.ex [] (rec [("f", fn [] (rec []) [] (rec [("y", .val .int)]))]))).isSome
-- but not the other way round: the target's `∀` stays abstract
#guard (m (.ex [] (rec [("f", fn [] (rec []) [] (rec [("y", .val .int)]))]))
  (.ex [] (rec [("f", fn (ty 1) (rec []) [] (rec [("y", .val (v 0))]))]))).isNone
-- escape: a target variable cannot be the source codomain's abstract type
#guard (m (.ex [] (rec [("f", fn [] (rec []) (ty 1) (rec [("y", .val (v 0))]))]))
  (.ex (ty 1) (rec [("f", fn [] (rec []) [] (rec [("y", .val (v 0))]))]))).isNone
-- the target codomain's own `∃` can be that abstract type
#guard (m (.ex [] (rec [("f", fn [] (rec []) (ty 1) (rec [("y", .val (v 0))]))]))
  (.ex [] (rec [("f", fn [] (rec []) (ty 1) (rec [("y", .val (v 0))]))]))).isSome
-- `[= Ξ]`: equivalence up to field order solves the outer variable
#guard w0 (.ex [] (rec [("M", .sig (.ex (ty 1) (rec [("t", .typ (v 0)), ("g", .val (.arr (v 0) .int))])))]))
  (.ex (ty 1) (rec [("M", .sig (.ex (ty 1) (rec [("g", .val (.arr (v 0) (v 1))), ("t", .typ (v 0))])))]))
  == some .int

-- rows: `∃α ρ#{x}. {x : [α], ..ρ}` against `{x : [int], y : [bool]}`: α := int, ρ := {y : [bool]}
#guard (m (.ex [] (rec [("x", .val .int), ("y", .val (.base "bool"))]))
  (.ex [.ty, .row ⟨["x"], 0⟩] (recT [("x", .val (v 0))] 1))).map (fun w =>
    (w.1 0, Sig2.str (.tail (w.2 1)))) ==
  some (.int, Sig2.str (.tail (.nest (Row2.ofFlat [("y", .val (.base "bool"))] none))))
-- the lacks constraint of the row is checked
#guard (m (.ex [] (rec [("x", .val .int), ("y", .val (.base "bool"))]))
  (.ex [.ty, .row ⟨["x", "y"], 0⟩] (recT [("x", .val (v 0))] 1))).isNone
-- an unrooted α next to a row inside a functor domain (contravariant), solved from the codomain:
-- `∀α ρ#{x}. {x : [α], ..ρ} → {r : [α]}` ≤ `∀ρ'#{x}. {x : [int], ..ρ'} → {r : [int]}`
#guard (m (.ex [] (rec [("f", fn [.ty, .row ⟨["x"], 0⟩] (recT [("x", .val (v 0))] 1) []
    (rec [("r", .val (v 0))]))]))
  (.ex [] (rec [("f", fn [.row ⟨["x"], 0⟩] (recT [("x", .val .int)] 0) [] (rec [("r", .val .int)]))]))).isSome
-- …and the codomain's type must agree
#guard (m (.ex [] (rec [("f", fn [.ty, .row ⟨["x"], 0⟩] (recT [("x", .val (v 0))] 1) []
    (rec [("r", .val (v 0))]))]))
  (.ex [] (rec [("f", fn [.row ⟨["x"], 0⟩] (recT [("x", .val .int)] 0) [] (rec [("r", .val (.base "b"))]))]))).isNone
-- where `subA` (type witnesses by lookup) gives up: α unrooted in the target
#guard subA Solver.none 50 [] (rec [("x", .val .int)])
  (rec [("f", fn [] (rec []) (ty 1) (rec []))]) == false
#guard !(asubA Solver.none 50 [] (.ex [] (rec [("zero", .val .int)])) (.ex (ty 1) (rec [("zero", .val (v 0))])))
#guard (m (.ex [] (rec [("zero", .val .int)])) (.ex (ty 1) (rec [("zero", .val (v 0))]))).isSome

-- an outer rigid row: under `ρ₀ # {x}`, `{x : [int], ..ρ₀} ≤ ∃α ρ#{x}. {x : [α], ..ρ}` with
-- `ρ := ..ρ₀` (back in the local context) and `α := int`
#guard (matchG2 50 [.row ⟨["x"], 0⟩] (.ex [] (recT [("x", .val .int)] 0))
  (.ex [.ty, .row ⟨["x"], 0⟩] (recT [("x", .val (v 0))] 1))).map (fun w =>
    (w.1 0, Sig2.str (.tail (w.2 1)))) ==
  some (.int, Sig2.str (.tail (.nest (Row2.ofFlat [] (some 0)))))
-- …under a source binder: `∃β. {x : [β], ..ρ₀}` gives `α := β` (local 0) and `ρ := ..ρ₀` (local 1)
#guard (matchG2 50 [.row ⟨["x"], 0⟩] (.ex (ty 1) (recT [("x", .val (v 0))] 1))
  (.ex [.ty, .row ⟨["x"], 0⟩] (recT [("x", .val (v 0))] 1))).map (fun w =>
    (w.1 0, Sig2.str (.tail (w.2 1)))) ==
  some (.var 0, Sig2.str (.tail (.nest (Row2.ofFlat [] (some 1)))))

end RowModules.Match2GenTests
