import RowModules.StratRowsWEq
import RowModules.TermLoop

/-!
# Tests for the stratified decision procedure

Levels are the number of binders (or as given); exact witnesses only.
-/

namespace RowModules.StratTest

def unitA : ASig2 := .ex [] (.str .nil)
/-- A functor field without row binders. -/
def Fld : Sig2 := .fct [] (.str (.cons "a" (.val .int) .nil)) unitA
/-- `∀ρ. {..ρ} → {..ρ}` -/
def Fid : Sig2 := .fct [.row []] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
/-- `{g : Fld} → {g : Fld}` -/
def Gsp : Sig2 := .fct [] (.str (.cons "g" Fld .nil)) (.ex [] (.str (.cons "g" Fld .nil)))

/-- `{g : Fid} → {g : Fid}`: carries a row-polymorphic functor. -/
def Gpoly : Sig2 := .fct [] (.str (.cons "g" Fid .nil)) (.ex [] (.str (.cons "g" Fid .nil)))

def byLength : List Kind2 → Nat := List.length

def noSolver : SolverW := fun _ _ _ => none

/-- `∀ρ ρ₂. {h : {..ρ₂}, ..ρ} → {h : {..ρ₂}, ..ρ}`: both row binders occur (level 2 by length). -/
def Fid2e : Sig2 :=
  let d : Sig2 := .str (.cons "h" (.str (.tail (.var 1))) (.tail (.var 0)))
  .fct [.row [], .row []] d (.ex [] d)
/-- `{h : {}, g : Fid} → {h : {}, g : Fid}` -/
def Gpoly2 : Sig2 :=
  let d : Sig2 := .str (.cons "h" (.str .nil) (.cons "g" Fid .nil))
  .fct [] d (.ex [] d)

-- exact witnesses only: a level-1 functor through a level-2 one
#guard subTD byLength noSolver [] Fid2e Gpoly2
#guard !subTD (fun _ => 0) noSolver [] Fid2e Gpoly2
#guard !subTD byLength noSolver [] Fid Gpoly
#guard subTD (fun _ => 0) noSolver [] Fid Gsp
#guard !subTD byLength noSolver [] TermLoop.N TermLoop.M
#guard !subTD (fun ks => 7 * ks.length + 3) noSolver [] TermLoop.N TermLoop.M

end RowModules.StratTest
