import RowModules.Official
import RowModules.Join2b
/-!
# Exhaustive transitivity test for levelled rows (2026-12-23)

Every chain `A ≤ B ≤ C` in fixed pools of well-formed signatures, with levels 0, 1 and 2 in
covariant, contravariant and invariant positions, nested and side by side, for the
checker `subTD` (official until rows were interpolated). Run with

    lake env lean --run RowModules/Archive/LevelledRows.lean

Result: 31,054 chains, none broken. The earlier prototype, before kinds had levels, gave the same
counts; levels by binder count broke 1,665 of 32,562. The pools do not trigger the solver's misses
(`LevelLimit` in `D8ProbeTests.lean`), which do break transitivity of the checker.
-/

open RowModules
namespace LevProto

def rk (i : Nat) (L : List Label := []) : Kind2 := .row ⟨L, i⟩
def subL (_ : Nat) (Γ : Ctx2) (a b : Sig2) : Bool := subTD stdLvl (complSolver stdLvl) Γ a b

local instance : Monad List where
  pure a := [a]
  bind l f := l.flatMap f

def cx (s : Sig2) : ASig2 := .ex [] s
def E : Sig2 := .str .nil
def flds (fs : List (Label × Sig2)) (t : Row2 := .nil) : Row2 := fs.foldr (fun p r => .cons p.1 p.2 r) t
def mono : Sig2 := .fct [] E (cx E)
def idL (i : Nat) : Sig2 := .fct [rk i] (.str (.tail (.var 0))) (cx (.str (.tail (.var 0))))
def exL (i : Nat) : Sig2 := .fct [] E (.ex [rk i ["h"]] (.str (.cons "h" (.rcomp (.tail (.var 0))) (.tail (.var 0)))))

/-- shapes in a tail `t`: positive, negative, invariant -/
def shapes : List (Row2 → Sig2) :=
  [ fun t => .str t,
    fun t => .str (.cons "G" (.fct [] (.str t) (cx E)) .nil),
    fun t => .str (.cons "G" (.fct [] E (cx (.str t))) .nil),
    fun t => .str (.cons "p" (.rcomp t) t) ]
def cods : List (Row2 → Sig2) := (fun _ => E) :: shapes
def polys : List Sig2 := do
  let i ← [0,1,2]; let d ← shapes; let c ← cods
  [.fct [rk i ["F","G","p"]] (d (.tail (.var 0))) (cx (c (.tail (.var 0))))]
def rows : List Row2 := [.nil, flds [("a", .val .int)], flds [("a", mono)], flds [("a", idL 0)], flds [("a", idL 1)], flds [("a", exL 0)], flds [("a", exL 1)], flds [("a", mono), ("b", idL 0)]]
def insts : List Sig2 := do
  let r ← rows; let d ← shapes; let c ← cods
  [.fct [] (d r) (cx (c r))]
/-- two binders, mixed levels: ρ (0) and ρ' (1) -/
def twos : List Sig2 := do
  let i ← [0,1,2]; let j ← [0,1,2]
  let t0 := Row2.tail (.var 0); let t1 := Row2.tail (.var 1)
  [ .fct [rk i ["A","B"], rk j ["A","B"]] (.str (flds [("A", .str t0), ("B", .str t1)])) (cx (.str (flds [("A", .str t0), ("B", .str t1)]))),
    .fct [.ty, rk j ["t"]] (.str (.cons "t" (.typ (.var 0)) t1)) (cx (.str t1)) ]
def twoI : List Sig2 := do
  let r ← rows; let q ← rows
  [.fct [] (.str (flds [("A", .str r), ("B", .str q)])) (cx (.str (flds [("A", .str r), ("B", .str q)])))]
def ids : List Sig2 := [idL 0, idL 1, idL 2] ++ rows.map (fun r => .fct [] (.str r) (cx (.str r)))
  ++ rows.map (fun r => .fct [] (.str (.cons "t" (.typ .int) r)) (cx (.str r)))
def exs : List Sig2 := [exL 0, exL 1, exL 2] ++ rows.map fun r => .fct [] E (cx (.str (.cons "h" (.rcomp r) r)))
def base := polys ++ insts ++ exs
def wrapN (s : Sig2) : Sig2 := .fct [] (.str (.cons "W" s .nil)) (cx E)
def pool2 := twos ++ twoI ++ ids ++ exs
def pool3 := (twos ++ ids ++ exs).map wrapN

/-- mixed levels nested: ρ' bound under ρ, in domain and codomain -/
def nests : List Sig2 := do
  let i ← [0,1,2]; let j ← [0,1,2]
  let t0 := Row2.tail (.var 0); let t1 := Row2.tail (.var 1)
  [ .fct [rk i] (.str t0) (cx (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str (flds [("A", .str t1), ("B", .str t0)])))) .nil))),
    .fct [rk i] (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str t1))) .nil)) (cx (.str t0)),
    .fct [rk i] (.str t0) (.ex [rk j] (.str (flds [("A", .str t1), ("B", .str t0), ("p", .rcomp t0)]))) ]
def nestI : List Sig2 := do
  let r ← rows; let j ← [0,1,2]
  let t0 := Row2.tail (.var 0)
  [ .fct [] (.str r) (cx (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str (flds [("A", .str r), ("B", .str t0)])))) .nil))),
    .fct [] (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str r))) .nil)) (cx (.str r)) ]
def pool4 := nests ++ nestI ++ ids
def pool5 := pool4.map wrapN

def run (name : String) (m : Nat) (P : List Sig2) : IO Unit := do
  let P := P.filter fun s => s.wfB [] && s.wkB []
  let A := P.toArray; let n := A.size
  let M := A.map fun a => A.map fun b => subL m [] a b
  let mut acc := 0; let mut tri := 0; let mut bad := 0; let mut lev := 0
  let mut ex : Array (Nat × Nat × Nat) := #[]
  for i in [0:n] do for j in [0:n] do
    if M[i]![j]! then
      acc := acc + 1
      if i != j then for k in [0:n] do
        if j != k && M[j]![k]! then
          tri := tri + 1
          if !M[i]![k]! then
            bad := bad + 1
            if m != 0 && subL 0 [] A[i]! A[k]! then
              lev := lev + 1
              if ex.size < 3 then ex := ex.push (i,j,k)
  IO.println s!"{name} mode {m}: pool {n}, accepted {acc}, chains {tri}, not transitive {bad}, accepted without levels {lev}"; (← IO.getStdout).flush
end LevProto
open LevProto

def main : IO Unit := do
  for m in [2] do run "pool2" m pool2; run "pool3(contra)" m pool3; run "nested" m pool4; run "nested(contra)" m pool5; run "base" m base
