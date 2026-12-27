import OneML.InferStops
import OneML.References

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

/-! ## References -/

/-- How a run of a program ends: the value, for numbers, truth values and records of them -/
def showV : Store.V → String
  | .int => "int" | .bool => "bool" | .tyv => "type" | .clo _ _ | .rd _ | .wr _ => "function"
  | .rnil => "." | .rcons l v r => s!"{l} = {showV v}; {showV r}"

def result (e : ExpF) (n : Nat := 30) : String :=
  match Store.run n [] [] e with
  | .val v σ => s!"{showV v} ({σ.length} cells)" | .wrong => "wrong" | .more => "more"

/-- `!e` and `e := e'` -/
def get (e : ExpF) : ExpF := .app (.dot e "get") .emp
def put (e e' : ExpF) : ExpF := .app (.dot e "set") e'

#guard run (.ref .int) = "{get : ({} -> int); set : (int -> {})}"
#guard run (get (.ref .int)) = "int"
#guard result (get (.ref .int)) = "int (1 cells)"

/-- `fun x => (x.a; x)` -/
def useA : ExpF := .lam (.let_ (.dot (.var 0) "a") (.var 1))
/-- `let r = ref (fun x => x) in r := (fun x => (x.a; x)); !r 1` -/
def unsafe₁ : ExpF := .let_ (.ref (.lam (.var 0))) (.let_ (put (.var 0) useA) (.app (get (.var 1)) .int))
-- It goes wrong, and has no type, because `ref _` is not a value: `r` has one type only.
#guard result unsafe₁ = "wrong"
#guard run unsafe₁ = "no type"
-- Each use alone has a type, so the program would have one if `let` gave `r` all its types.
#guard run (put (.ref (.lam (.var 0))) useA) = "{}"
#guard run (.app (get (.ref (.lam (.var 0)))) .int) = "int"
#guard run (.let_ (.ref (.lam (.var 0))) (.var 0)) = "{get : ({} -> ('0 -> '0)); set : (('0 -> '0) -> {})}"

/-- `let r = ref (fun x => x) in r := (fun x => !r x); !r 1`: recursion through a cell. It never ends. -/
def knot : ExpF := .let_ (.ref (.lam (.var 0))) (.let_ (put (.var 0) (.lam (.app (get (.var 1)) (.var 0)))) (.app (get (.var 1)) .int))
#guard run knot = "int"
#guard result knot 200 = "more"

/-- `{type t; new : {} -> t; read : t -> int}` -/
def sigCell : SigF := .base ⟨["t"], .cons "new" (.arr (.rcd .nil) (.own 0)) (.cons "read" (.arr (.own 0) .int) .nil), none⟩
/-- `{type t = …; new = fun _ => ref 0; read = fun r => !r} :> {type t; new : {} -> t; read : t -> int}`, where `t` is the type of references to `int` -/
def cells : ExpF := .seal (.ext (.ext (.ext .emp "t" (.typ (.rcd (.cons "get" (.arr (.rcd .nil) .int) (.cons "set" (.arr .int (.rcd .nil)) .nil)))))
  "new" (.lam (.ref .int))) "read" (.lam (get (.var 0)))) sigCell
#guard run cells = "new 1. {new : ({} -> t0); read : (t0 -> int); t : [= t0]}"
#guard run (.let_ cells (.app (.dot (.var 0) "read") (.app (.dot (.var 0) "new") .emp))) = "new 1. int"
#guard result (.let_ cells (.app (.dot (.var 0) "read") (.app (.dot (.var 0) "new") .emp))) = "int (1 cells)"

/-- `G (X : {}) = {M = counter; r = ref (id id)}`: the program of Dreyer and Blume with a cell in the module -/
def GR : ExpF := .fn sigE (.let_ counter (.ext (.ext .emp "M" (.var 0)) "r" (.ref ididF)))
-- Each call makes a cell, so each call may choose its type, here the abstract type that the call makes.
#guard run (.let_ GR (.let_ (.app (.var 0) .emp) (.app (get (.dot (.var 0) "r")) (.dot (.dot (.var 0) "M") "v")))) = "new 1. t0"
#guard result (.let_ GR (.let_ (.app (.var 0) .emp) (.let_ (.app (.var 1) .emp) (.app (get (.dot (.var 0) "r")) (.dot (.dot (.var 0) "M") "v"))))) = "int (2 cells)"

end OneML.Principal.Examples
