import RowModules.StratRowsStable
import RowModules.StratRowsWEq
import RowModules.MediumRowsStable
import RowModules.TermLoop

/-!
# Tests for the stratified checker (2026-12-19)

* With `lvl = fun _ => 0` it behaves as the medium-row checker.
* With the annotation-free assignment `lvl ks = ks.length`, a row-polymorphic functor can be
  passed through a functor with more binders. `subA` and `subT` accept that; `subM` rejects it.
* The loop of `TermLoop.lean` is rejected under every assignment tried.
-/

namespace RowModules.StratTest

open MediumTest

/-- `∀ρ. {..ρ} → {..ρ}` (level 1 under `lvl = length`) -/
def Fid1 : Sig2 := Fid
/-- `∀ρ ρ₂. {..ρ} → {..ρ}` (level 2 under `lvl = length`) -/
def Fid2 : Sig2 := .fct [.row [], .row []] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
/-- `{g : Fid1} → {g : Fid1}` -/
def Gpoly : Sig2 := .fct [] (.str (.cons "g" Fid1 .nil)) (.ex [] (.str (.cons "g" Fid1 .nil)))

def byLength : List Kind2 → Nat := List.length

-- medium rows as the zero assignment
#guard subT (fun _ => 0) genSolver 30 [] Fid Gsp
-- a row-polymorphic functor through a functor of higher level
#guard subA genSolver 30 [] Fid2 Gpoly
#guard subT byLength genSolver 30 [] Fid2 Gpoly
#guard !subM genSolver 30 [] Fid2 Gpoly
-- but not through one of the same level
#guard !subT byLength genSolver 30 [] Fid1 Gpoly
-- the loop is excluded under every assignment
#guard !subT byLength genSolver 30 [] TermLoop.N TermLoop.M
#guard !subT (fun _ => 0) genSolver 30 [] TermLoop.N TermLoop.M
#guard !subT (fun ks => 7 * ks.length + 3) genSolver 30 [] TermLoop.N TermLoop.M

end RowModules.StratTest

/-! ## The fuel-free decision procedure -/

namespace RowModules.StratTest
open MediumTest

def noSolver : SolverW := fun _ _ _ => none

/-- `∀ρ ρ₂. {h : {..ρ₂}, ..ρ} → {h : {..ρ₂}, ..ρ}`: both row binders occur (level 2 by length). -/
def Fid2e : Sig2 :=
  let d : Sig2 := .str (.cons "h" (.str (.tail (.var 1))) (.tail (.var 0)))
  .fct [.row [], .row []] d (.ex [] d)
/-- `{h : {}, g : Fid1} → {h : {}, g : Fid1}` -/
def Gpoly2 : Sig2 :=
  let d : Sig2 := .str (.cons "h" (.str .nil) (.cons "g" Fid1 .nil))
  .fct [] d (.ex [] d)

-- exact witnesses only: a level-1 functor through a level-2 one
#guard subTD byLength noSolver [] Fid2e Gpoly2
#guard !subTD (fun _ => 0) noSolver [] Fid2e Gpoly2
#guard !subTD byLength noSolver [] Fid1 Gpoly
#guard subTD (fun _ => 0) noSolver [] Fid Gsp
#guard !subTD byLength noSolver [] TermLoop.N TermLoop.M
#guard !subTD (fun ks => 7 * ks.length + 3) noSolver [] TermLoop.N TermLoop.M

end RowModules.StratTest
