import OneML.InferStops

/-!
# Inference at work

`principal` (`OneML/InferStops.lean`) on small programs. Each `#guard` runs the algorithm while this file is checked.
-/

namespace OneML.Principal.Examples

open OneML.Principal

/-- The answer as text: new abstract types are `t0`, `t1`, …; unknowns are `'0`, `'1`, … in order of appearance. -/
def ren (l : List Nat) (i : Nat) : String := s!"'{(l.eraseDups.idxOf i)}"

mutual
def showTy (l : List Nat) : Ty → String
  | .int => "int" | .bool => "bool" | .con i => s!"t{i}" | .unk i => ren l i
  | .arr a b => s!"({showTy l a} -> {showTy l b})"
  | .typ a => s!"[= {showTy l a}]"
  | .rcd r => "{" ++ showRow l r ++ "}"
  | .nil => "" | .cons _ _ _ => "?"
def showRow (l : List Nat) : Ty → String
  | .cons m a .nil => s!"{m} : {showTy l a}"
  | .cons m a r => s!"{m} : {showTy l a}; {showRow l r}"
  | .nil => ""
  | t => "..." ++ showTy l t
end

def showDen (l : List Nat) : Den → String
  | .sm t => showTy l t
  | .mod r b => s!"{showTy l (.rcd r)} + {b.labels}"
  | .fct _ _ _ => "functor"
  | _ => "?"

/-- New abstract types, and the type (`fillIn .unk` puts the fields in order) -/
def run (e : ExpF) (h : e.Deep := by decide) : String :=
  match principal e h with
  | none => "no type"
  | some σ => (if σ.news.isEmpty then "" else s!"new {σ.news.length}. ") ++
      let d := σ.den.fillIn .unk
      showDen d.unks d

-- `fun x => x`
#guard run (.lam (.var 0)) = "('0 -> '0)"
-- `fun x => x x`
#guard run (.lam (.app (.var 0) (.var 0))) = "no type"
-- `let id = fun x => x in id id`
#guard run (.let_ (.lam (.var 0)) (.app (.var 0) (.var 0))) = "('0 -> '0)"
-- `fun x => x.a`: the rest stays
#guard run (.lam (.dot (.var 0) "a")) = "({a : '0; ...'1} -> '0)"
-- `fun x => {include x without a; a = 1}`
#guard run (.lam (.ext (.drop (.var 0) "a") "a" .int)) = "({a : '0; ...'1} -> {a : int; ...'1})"
-- `fun x => {include x; a = 1}`, applied to a record with `a`: rule B
#guard run (.app (.lam (.ext (.var 0) "a" .int)) (.ext .emp "b" .bool)) = "{a : int; b : bool}"
#guard run (.app (.lam (.ext (.var 0) "a" .int)) (.ext .emp "a" .bool)) = "no type"

/-- `{type t; v : t}` -/
def sigTF : SigF := .base sigT
/-- `{type t = int; v = 3} :> {type t; v : t}` -/
def counter : ExpF := .seal (.ext (.ext .emp "t" (.typ .int)) "v" .int) sigTF
#guard run counter = "new 1. {t : [= t0]; v : t0}"
-- An abstract type is not `int`.
#guard run (.app (.lam (.app (.lam (.var 0)) .int)) (.dot counter "v")) = "no type"

/-- `{}` -/
def sigE : SigF := .base ⟨[], .nil, none⟩
def ididF : ExpF := .app (.lam (.var 0)) (.lam (.var 0))
/-- The functor of Dreyer and Blume: `G (X : {}) = {M = counter; f = id id}` -/
def G : ExpF := .fn sigE (.let_ counter (.ext (.ext .emp "M" (.var 0)) "f" ididF))
-- `f` may take the type that the call makes.
#guard run (.app G .emp) = "new 1. {M : {t : [= t0]; v : t0}; f : ('0 -> '0)}"
#guard run (.let_ (.app G .emp) (.app (.dot (.var 0) "f") (.dot (.dot (.var 0) "M") "v"))) = "new 1. t0"
-- Two calls make two types.
#guard run (.let_ G (.ext (.ext .emp "a" (.dot (.dot (.app (.var 0) .emp) "M") "v")) "b" .int)) = "no type"
#guard run (.let_ G (.let_ (.app (.var 0) .emp) (.let_ (.app (.var 1) .emp)
  (.ext (.ext .emp "a" (.dot (.dot (.var 1) "M") "v")) "b" (.dot (.dot (.var 0) "M") "v"))))) = "new 2. {a : t0; b : t1}"

/-- `{type t; v : t; ... \ ls}` -/
def sigR (ls : List String) : SigF := .base ⟨["t"], .cons "v" (.own 0) .nil, some ls⟩
/-- `(fun (X : {type t; v : t; ... \ ls}) => {include X without v; w = X.v}) {type t = int; v = 1; u = true}` -/
def rename (ls : List String) : ExpF :=
  .app (.fn (sigR ls) (.ext (.drop (.var 0) "v") "w" (.dot (.var 0) "v"))) (.ext (.ext (.ext .emp "t" (.typ .int)) "v" .int) "u" .bool)
-- The rest, here `u`, comes out again.
#guard run (rename ["w"]) = "{t : [= int]; u : bool; w : int}"
-- Without `\ w`, the rest might have a `w` already: rule F.
#guard run (rename []) = "no type"

-- A functor as a parameter
#guard run higher = "int"
-- A functor that returns a functor
#guard run (.app (.app (.fn sigE (.fn sigTF (.dot (.var 0) "v"))) .emp) (.ext (.ext .emp "t" (.typ .bool)) "v" .bool)) = "bool"

end OneML.Principal.Examples
