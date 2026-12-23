import RowModules.Archive.StratRowsStable
import RowModules.Archive.MediumRowsStable
import RowModules.TermLoop

/-!
# Tests for the stratified checker (2026-12-19)

* With `lvl = fun _ => 0` it behaves as the medium-row checker.
* With the annotation-free assignment `lvl ks = ks.length`, a row-polymorphic functor can be
  passed through a functor with more binders. `subA` and `subT` accept that; `subM` rejects it.
* The loop of `TermLoop.lean` is rejected under every assignment tried.

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules.StratTest

open MediumTest

/-- `∀ρ. {..ρ} → {..ρ}` (level 1 under `lvl = length`) -/
def Fid1 : Sig2 := Fid
/-- `∀ρ ρ₂. {..ρ} → {..ρ}` (level 2 under `lvl = length`) -/
def Fid2 : Sig2 := .fct [.row ⟨[], 1⟩, .row ⟨[], 1⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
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
#guard !subT byLength genSolver 30 [] (TermLoop.N 0) (TermLoop.M 0)
#guard !subT (fun _ => 0) genSolver 30 [] (TermLoop.N 0) (TermLoop.M 0)
#guard !subT (fun ks => 7 * ks.length + 3) genSolver 30 [] (TermLoop.N 0) (TermLoop.M 0)

end RowModules.StratTest

