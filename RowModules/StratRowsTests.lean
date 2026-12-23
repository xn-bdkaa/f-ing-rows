import RowModules.StratRowsWEq

/-!
# Tests for the decision procedure, with exact witnesses only

`subTD maxLv` without a solver: every row witness is the exact remainder.
-/

namespace RowModules.StratTest

def unitA : ASig2 := .ex [] (.str .nil)
/-- A functor field without row binders. -/
def Fld : Sig2 := .fct [] (.str (.cons "a" (.val .int) .nil)) unitA
/-- `∀ρ@i. {..ρ} → {..ρ}` -/
def Fid (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
/-- `{g : s} → {g : s}` -/
def Gsp (s : Sig2) : Sig2 := .fct [] (.str (.cons "g" s .nil)) (.ex [] (.str (.cons "g" s .nil)))

def noSolver : SolverW := fun _ _ _ => none

/-- `∀ρ@i ρ₂@j. {h : {..ρ₂}, ..ρ} → {h : {..ρ₂}, ..ρ}`: each row has its own level. -/
def Fid2e (i j : Nat) : Sig2 :=
  let d : Sig2 := .str (.cons "h" (.str (.tail (.var 1))) (.tail (.var 0)))
  .fct [.row ⟨["h"], i⟩, .row ⟨[], j⟩] d (.ex [] d)
/-- `{h : {a : s}, g : t} → {h : {a : s}, g : t}` -/
def Gpoly2 (s t : Sig2) : Sig2 :=
  let d : Sig2 := .str (.cons "h" (.str (.cons "a" s .nil)) (.cons "g" t .nil))
  .fct [] d (.ex [] d)

def le (s t : Sig2) : Bool := subTD maxLv noSolver [] s t

#guard le (Fid 0) (Gsp Fld)
#guard !le (Fid 0) (Gsp (Fid 0))
#guard le (Fid 1) (Gsp (Fid 0))
#guard !le (Fid 1) (Gsp (Fid 1))
-- the check is per variable, not per binder list
#guard le (Fid2e 1 0) (Gpoly2 Fld (Fid 0))
#guard !le (Fid2e 0 1) (Gpoly2 Fld (Fid 0))
#guard le (Fid2e 0 1) (Gpoly2 (Fid 0) Fld)

end RowModules.StratTest
