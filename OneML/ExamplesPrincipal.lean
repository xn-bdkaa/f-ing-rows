import OneML.InferFast
import OneML.References

/-!
# Inference at work

`principal` (`OneML/InferStops.lean`) on small programs. Each `#guard` runs the algorithm while this file is checked.
-/

namespace OneML.Principal.Examples

open OneML.Principal

/-- The answer as text: new abstract types are `t0`, `t1`, …; unknowns are `'0`, `'1`, … in order of appearance. -/
def ren (l : List Nat) (i : Nat) : String := s!"'{(l.eraseDups.idxOf i)}"

/-- The parameters of a type constructor: `a`, `b`, … -/
def param (i : Nat) : String := String.singleton (Char.ofNat ('a'.toNat + i))
def params (m : Nat) : String := " ".intercalate ((List.range (m + 1)).map param)

mutual
/-- `ar` says how many arguments a constructor takes, minus one. -/
def showTy (ar : Nat → Nat) (l : List Nat) : Ty → String
  | .int => "int" | .bool => "bool" | .con i => s!"t{i}" | .unk i => ren l i
  | .arr a b => s!"({showTy ar l a} -> {showTy ar l b})"
  | .typ a => s!"[= {showTy ar l a}]"
  | .rcd r => "{" ++ showRow ar l r ++ "}"
  | .nil => "" | .cons _ _ _ => "?"
  | .app c a => s!"(t{c} {showArgs ar l (ar c) a})" | .lam m a => s!"(type {params m} => {showTy ar l a})" | .bv _ i => param i
def showRow (ar : Nat → Nat) (l : List Nat) : Ty → String
  | .cons m a .nil => s!"{m} : {showTy ar l a}"
  | .cons m a r => s!"{m} : {showTy ar l a}; {showRow ar l r}"
  | .nil => ""
  | t => "..." ++ showTy ar l t
def showArgs (ar : Nat → Nat) (l : List Nat) : Nat → Ty → String
  | m + 1, .arr a b => s!"{showTy ar l a} {showArgs ar l m b}"
  | _, t => showTy ar l t
end

def showDen (ar : Nat → Nat) (l : List Nat) : Den → String
  | .sm t => showTy ar l t
  | .tc m t => s!"type {params m} => {showTy ar l t}"
  | .mod r b => s!"{showTy ar l (.rcd r)} + \{{showDen ar l b}}"
  | .field m d .nil | .field m d (.tail true) => s!"{m} : {showDen ar l d}"
  | .nil | .tail true => ""
  | .tail false => "..."
  | .field m d b => s!"{m} : {showDen ar l d}; {showDen ar l b}"
  | .fct _ _ _ => "functor"
  | .poly (.anyV _ _) _ _ => "a value of a signature"
  | .poly _ _ a => s!"all {showDen ar l a}"
  | _ => "?"

/-- New abstract types, and the type (`fillIn .unk` puts the fields in order) -/
def showS : Option SchemeF → String
  | none => "no type"
  | some σ => (if σ.news.isEmpty then "" else s!"new {σ.news.length}. ") ++
      let d := σ.den.fillIn .unk
      showDen (fun c => match σ.news[c]? with | some (.con m) => m | _ => 0) d.unks d

/-- The answer of both algorithms -/
def run (e : ExpF) (h : e.Deep := by decide) : String :=
  let a := showS (principal e h)
  match inferFast 1000 e with
  | none => "fast: gave up"
  | some b => if showS b = a then a else s!"{a}, but fast: {showS b}"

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

/-- `F₀ = fun X => {}`, `F₁ = fun X => {let _ = F₀ {} in F₀ {}}`, …: each functor calls the one before twice. -/
def chain : Nat → ExpF
  | 0 => .app (.var 0) .emp
  | n + 1 => .let_ (.fn sigE (.let_ (.app (.var 1) .emp) (.app (.var 2) .emp))) (chain n)
def unknowns (r : Option (Option SchemeF)) : Option Nat := r.bind fun σ => σ.map (·.us.length)
-- Unknowns made: fourfold for each functor, or four more
#guard [1, 2, 3].map (fun n => unknowns (infer 40 (.let_ (.fn sigE .emp) (chain n)))) = [some 14, some 66, some 278]
#guard [1, 2, 3, 6].map (fun n => unknowns (inferFast 40 (.let_ (.fn sigE .emp) (chain n)))) = [some 6, some 10, some 14, some 26]

/-- `{type t = int; v = 1}` -/
def plain : ExpF := .ext (.ext .emp "t" (.typ .int)) "v" .int
/-- `F₀ = fun X => X :> {type t; v : t}`, `F₁ = fun X => let A = F₀ X in F₀ A`, …: each call makes types. -/
def makes : Nat → ExpF
  | 0 => .app (.var 0) plain
  | n + 1 => .let_ (.fn sigTF (.let_ (.app (.var 1) (.var 0)) (.app (.var 2) (.var 0)))) (makes n)
def makes₀ (n : Nat) : ExpF := .let_ (.fn sigTF (.seal (.var 0) sigTF)) (makes n)
/-- The same with functors that are fields of modules -/
def fields : Nat → ExpF
  | 0 => .app (.dot (.var 0) "f") plain
  | n + 1 => .let_ (.ext .emp "f" (.fn sigTF (.let_ (.app (.dot (.var 1) "f") (.var 0)) (.app (.dot (.var 2) "f") (.var 0))))) (fields n)
def fields₀ (n : Nat) : ExpF := .let_ (.ext .emp "f" (.fn sigTF (.seal (.var 0) sigTF))) (fields n)
/-- `fun x => …`: the functors use `x.a`, and the type of `x` is not known when they are defined. -/
def within (n : Nat) : ExpF := .lam (.let_ (.fn sigE (.dot (.var 1) "a")) (chain n))
#guard run (makes₀ 1) = "new 2. {t : [= t1]; v : t1}"
#guard run (fields₀ 1) = "new 2. {t : [= t1]; v : t1}"
#guard run (within 1) = "({a : '0; ...'1} -> '0)"
#guard [1, 2].map (fun n => [makes₀ n, fields₀ n, within n].map fun e => unknowns (infer 60 e)) = [[some 268, some 320, some 67], [some 1738, some 2104, some 279]]
#guard [1, 2].map (fun n => [makes₀ n, fields₀ n, within n].map fun e => unknowns (inferFast 60 e)) = [[some 46, some 60, some 20], [some 76, some 102, some 30]]

/-- How a run of a program ends: the value, for numbers, truth values and records of them -/
def showV : Store.V → String
  | .int => "int" | .bool => "bool" | .tyv => "type" | .clo _ _ | .rd _ | .wr _ => "function"
  | .rnil => "." | .rcons l v r => s!"{l} = {showV v}; {showV r}"

def result (e : ExpF) (n : Nat := 30) : String :=
  match Store.run n [] [] e with
  | .val v σ => s!"{showV v} ({σ.length} cells)" | .wrong => "wrong" | .more => "more"

/-! ## Type constructors -/

/-- `{type t a; v : t int}` -/
def sigC : SigF := .con "t" 0 (.base ⟨[], .cons "v" (.ownA 0 .int) .nil, none⟩)
/-- `{type t a = {x : a}; v = {x = 3}}` -/
def box : ExpF := .ext (.ext .emp "t" (.tcon 0 (.rcd (.cons "x" (.bv 0 0) .nil)))) "v" (.ext .emp "x" .int)
#guard run box = "{v : {x : int}} + {t : type a => {x : a}}"
-- Sealing hides what `t` is.
#guard run (.seal box sigC) = "new 1. {v : (t0 int)} + {t : type a => (t0 a)}"
#guard run (.dot (.dot box "v") "x") = "int"
#guard run (.dot (.dot (.seal box sigC) "v") "x") = "no type"
-- `t a = a` and `t a = int` fit as well; `t a = bool` does not.
#guard run (.seal (.ext (.ext .emp "t" (.tcon 0 (.bv 0 0))) "v" .int) sigC) = "new 1. {v : (t0 int)} + {t : type a => (t0 a)}"
#guard run (.seal (.ext (.ext .emp "t" (.tcon 0 .int)) "v" .int) sigC) = "new 1. {v : (t0 int)} + {t : type a => (t0 a)}"
#guard run (.seal (.ext (.ext .emp "t" (.tcon 0 .bool)) "v" .int) sigC) = "no type"
-- A type is not a constructor.
#guard run (.seal (.ext (.ext .emp "t" (.typ .int)) "v" .int) sigC) = "no type"
-- `fun (X : {type t a; v : t int}) => X.v`: a call puts the constructor of the argument in.
#guard run (.app (.fn sigC (.dot (.var 0) "v")) box) = "{x : int}"
-- The new constructor of the argument needs a name, as for abstract types.
#guard run (.app (.fn sigC (.dot (.var 0) "v")) (.seal box sigC)) = "no type"
#guard run (.let_ (.seal box sigC) (.app (.fn sigC (.dot (.var 0) "v")) (.var 0))) = "new 1. (t0 int)"
/-- `fun (X : {type t a; v : t int}) => {w = X.v} :> {w : X.t a}` -/
def useC (a : WTy) : ExpF := .fn sigC (.seal (.ext .emp "w" (.dot (.var 0) "v")) (.base ⟨[], .cons "w" (.pathA 0 ["t"] a) .nil, none⟩))
#guard run (.app (useC .int) box) = "{w : {x : int}}"
-- `t int` is not `t bool`, also for an argument that does not use its parameter: the body is typed for all of them.
#guard run (.app (useC .bool) box) = "no type"
/-- `{type t a; type u; v : t (t u); ... \ ls}`: constructors, types and a rest together -/
def sigCR (ls : List String) : SigF := .con "t" 0 (.base ⟨["u"], .cons "v" (.ownA 2 (.ownA 2 (.own 0))) .nil, some ls⟩)
/-- `{type t a = {x : a}; type u = bool; v = {x = {x = true}}; z = 1}` -/
def deep : ExpF := .ext (.ext (.ext (.ext .emp "t" (.tcon 0 (.rcd (.cons "x" (.bv 0 0) .nil)))) "u" (.typ .bool)) "v" (.ext .emp "x" (.ext .emp "x" .bool))) "z" .int
#guard run (.app (.fn (sigCR ["t"]) (.drop (.var 0) "v")) deep) = "{u : [= bool]; z : int} + {t : type a => {x : a}}"
-- The rest must not have a `t`: `\ t` is needed.
#guard run (.app (.fn (sigCR []) (.drop (.var 0) "v")) deep) = "no type"
-- Constructors are not small: a function without a signature does not take them.
#guard run (.app (.lam (.var 0)) box) = "no type"

/-! ## Polymorphic fields -/

/-- `{n = m.id 1; b = m.id true}`, where `m` is a name -/
def useId (m : ExpF) : ExpF := .ext (.ext .emp "n" (.app (.dot m "id") .int)) "b" (.app (.dot m "id") .bool)
/-- `{val id = fun x => x}` -/
def idM : ExpF := .extP .emp "id" (.lam (.var 0))
/-- `{id : 'a => a -> a}` -/
def sigId : SigF := .val "id" 1 (.arr (.own 0) (.own 0)) (.base ⟨[], .nil, none⟩)
#guard run idM = "{} + {id : all ('0 -> '0)}"
#guard run (.app (.fn sigId (useId (.var 0))) idM) = "{b : bool; n : int}"
#guard result (.app (.fn sigId (useId (.var 0))) idM) = "b = bool; n = int; . (0 cells)"
-- `fun x => 1` has type `'a -> int`, which is not enough.
#guard run (.app (.fn sigId (useId (.var 0))) (.extP .emp "id" (.lam .int))) = "no type"
-- A field that is not polymorphic has one type.
#guard run (.app (.fn sigId (useId (.var 0))) (.ext .emp "id" (.lam (.var 0)))) = "no type"
-- `{id : int -> int}` takes an instance.
#guard run (.app (.fn (.base ⟨[], .cons "id" (.arr .int .int) .nil, none⟩) (.app (.dot (.var 0) "id") .int)) idM) = "int"
-- A signature keeps a value polymorphic, and so does a call: `(fun (X : {id : 'a => a -> a}) => X) M`.
#guard run (.let_ (.seal idM sigId) (useId (.var 0))) = "{b : bool; n : int}"
#guard run (.let_ (.app (.fn sigId (.var 0)) idM) (useId (.var 0))) = "{b : bool; n : int}"
-- A function without a signature gets one instance.
#guard run (.app (.lam (.app (.dot (.var 0) "id") .int)) (.low idM)) = "int"
#guard run (.app (.lam (useId (.var 0))) (.low idM)) = "no type"
-- Only values are polymorphic.
#guard run (.extP .emp "id" ididF) = "no type"
-- A module with polymorphic fields and a rest of small types: the rest has an instance.
#guard run (.app (.fn (sigR ["w"]) (.drop (.var 0) "v")) (.extP plain "id" (.lam (.var 0)))) = "{id : ('0 -> '0); t : [= int]}"

/-- `{type t a; mk : 'a => a -> t a; un : 'a => t a -> a}` -/
def sigBox : SigF := .con "t" 0 (.val "mk" 1 (.arr (.own 0) (.pathA 0 ["t"] (.own 0))) (.val "un" 1 (.arr (.pathA 0 ["t"] (.own 0)) (.own 0)) (.base ⟨[], .nil, none⟩)))
/-- `{type t a = {x : a}; val mk = fun y => {x = y}; val un = fun b => b.x}` -/
def boxM : ExpF := .extP (.extP (.ext .emp "t" (.tcon 0 (.rcd (.cons "x" (.bv 0 0) .nil)))) "mk" (.lam (.ext .emp "x" (.var 0)))) "un" (.lam (.dot (.var 0) "x"))
/-- `{n = B.un (B.mk 1); b = B.un (B.mk true)}` -/
def useBox (m : ExpF) : ExpF := .ext (.ext .emp "n" (.app (.dot m "un") (.app (.dot m "mk") .int))) "b" (.app (.dot m "un") (.app (.dot m "mk") .bool))
-- An abstract type constructor with polymorphic operations: hidden, but usable at all types.
#guard run (.let_ (.seal boxM sigBox) (useBox (.var 0))) = "new 1. {b : bool; n : int}"
#guard result (.let_ (.seal boxM sigBox) (useBox (.var 0))) = "b = bool; n = int; . (0 cells)"
#guard run (.let_ (.seal boxM sigBox) (.dot (.app (.dot (.var 0) "mk") .int) "x")) = "no type"
#guard run (.app (.fn sigBox (useBox (.var 0))) boxM) = "{b : bool; n : int}"
-- `fun x => B.un x`: the hidden constructor is found.
#guard run (.let_ (.seal boxM sigBox) (.lam (.app (.dot (.var 1) "un") (.var 0)))) = "new 1. ((t0 '0) -> '0)"
-- `un` and `mk` for a constructor that forgets its parameter: `un` does not match.
#guard run (.seal (.extP (.extP (.ext .emp "t" (.tcon 0 .int)) "mk" (.lam .int)) "un" (.lam .int)) sigBox) = "no type"

/-! ### Several parameters -/

/-- `a -> b` as the arguments `a b` -/
def pair (a b : WTy) : WTy := .arr a b
/-- `{type t a b; mk : 'a 'b => a -> b -> t a b; fst : 'a 'b => t a b -> a; snd : 'a 'b => t a b -> b}` -/
def sigPair : SigF :=
  .con "t" 1 (.val "mk" 2 (.arr (.own 0) (.arr (.own 1) (.pathA 0 ["t"] (pair (.own 0) (.own 1)))))
    (.val "fst" 2 (.arr (.pathA 0 ["t"] (pair (.own 0) (.own 1))) (.own 0)) (.val "snd" 2 (.arr (.pathA 0 ["t"] (pair (.own 0) (.own 1))) (.own 1)) (.base ⟨[], .nil, none⟩))))
/-- `{type t a b = {x : a; y : b}; val mk = fun a => fun b => {x = a; y = b}; val fst = fun p => p.x; val snd = fun p => p.y}` -/
def pairM : ExpF := .extP (.extP (.extP (.ext .emp "t" (.tcon 1 (.rcd (.cons "x" (.bv 1 0) (.cons "y" (.bv 1 1) .nil)))))
  "mk" (.lam (.lam (.ext (.ext .emp "x" (.var 1)) "y" (.var 0))))) "fst" (.lam (.dot (.var 0) "x"))) "snd" (.lam (.dot (.var 0) "y"))
def mk₂ (m a b : ExpF) : ExpF := .app (.app (.dot m "mk") a) b
#guard run (.ext .emp "t" (.tcon 1 (.arr (.bv 1 1) (.bv 1 0)))) = "{} + {t : type a b => (b -> a)}"
-- `P.fst (P.mk 1 true)` and `P.snd (P.mk 1 true)`
#guard run (.let_ (.seal pairM sigPair) (.app (.dot (.var 0) "fst") (mk₂ (.var 0) .int .bool))) = "new 1. int"
#guard run (.let_ (.seal pairM sigPair) (.app (.dot (.var 0) "snd") (mk₂ (.var 0) .int .bool))) = "new 1. bool"
#guard result (.let_ (.seal pairM sigPair) (.app (.dot (.var 0) "snd") (mk₂ (.var 0) .int .bool))) = "bool (0 cells)"
#guard run (.let_ (.seal pairM sigPair) (mk₂ (.var 0) .int .bool)) = "new 1. (t0 int bool)"
#guard run (.let_ (.seal pairM sigPair) (.dot (mk₂ (.var 0) .int .bool) "x")) = "no type"
-- `fun p => P.fst p`: the constructor and both arguments are found.
#guard run (.let_ (.seal pairM sigPair) (.lam (.app (.dot (.var 1) "fst") (.var 0)))) = "new 1. ((t0 '0 '1) -> '0)"
-- `fun k => {p = k (P.mk a b); q = k (P.mk 1 true)}`: the order of the arguments matters.
def order (a b : ExpF) : ExpF := .let_ (.seal pairM sigPair) (.lam (.ext (.ext .emp "p" (.app (.var 0) (mk₂ (.var 1) a b))) "q" (.app (.var 0) (mk₂ (.var 1) .int .bool))))
#guard run (order .int .bool) = "new 1. (((t0 int bool) -> '0) -> {p : '0; q : '0})"
#guard run (order .bool .int) = "no type"
-- `fst` and `snd` in the wrong order do not match.
#guard run (.seal (.extP (.drop (.low (.seal pairM sigPair)) "snd") "snd" (.lam (.dot (.var 0) "x"))) sigPair) = "no type"
-- A constructor with one parameter does not match one with two.
#guard run (.seal boxM sigPair) = "no type"
/-- `{type t a b; type u; v : t w}`: there must be two arguments in `w`. -/
def sigU (w : WTy) : SigF := .con "t" 1 (.base ⟨["u"], .cons "v" (.ownA 1 w) .nil, none⟩)
#guard run (.fn (sigU (.arr .int (.own 0))) .int) = "functor"
#guard run (.fn (sigU (.own 0)) .int) = "no type"
#guard run (.fn (sigU .int) .int) = "no type"
-- A name for a function type is one argument, not two: `T.t X.f`, where `type t a b = int` and `type f = int -> bool`
#guard run (.let_ (.ext .emp "t" (.tcon 1 .int)) (.let_ (.ext .emp "f" (.typ (.arr .int .bool))) (.typ (.pathA 1 ["t"] (.path 0 ["f"]))))) = "no type"
#guard run (.let_ (.ext .emp "t" (.tcon 1 .int)) (.let_ (.ext .emp "f" (.typ (.arr .int .bool))) (.typ (.pathA 1 ["t"] (.arr (.path 0 ["f"]) .int))))) = "[= int]"

/-! ## Rests with large fields: `{…; ... large \\ ls}` -/

/-- `{... large \\ ls}` -/
def sigL (ls : List String) : SigF := .large [] .nil ls
/-- `{type t = int; v = 1; val id = fun x => x; type u a = {x : a}; f = fun (X : {type t; v : t}) => X.v}` -/
def lib : ExpF := .ext (.ext (.extP plain "id" (.lam (.var 0))) "u" (.tcon 0 (.rcd (.cons "x" (.bv 0 0) .nil)))) "f" (.fn sigTF (.dot (.var 0) "v"))
/-- `withTotal = fun (X : {... large \\ total}) => {include X; total = 1}` -/
def withTotal : ExpF := .fn (sigL ["total"]) (.ext (.var 0) "total" .int)
-- Everything comes out again: the polymorphic value, the type constructor and the functor.
#guard run (.app withTotal lib) = "{t : [= int]; total : int; v : int} + {f : functor; u : type a => {x : a}; id : all ('0 -> '0)}"
-- They can be used: `let A = withTotal lib in {n = A.id 1; b = A.id true}`, `A.f A`
#guard run (.let_ (.app withTotal lib) (useId (.var 0))) = "{b : bool; n : int}"
#guard run (.let_ (.app withTotal lib) (.app (.dot (.var 0) "f") (.var 0))) = "int"
-- `{w = {x = 1}} :> {w : A.u int}`
#guard run (.let_ (.app withTotal lib) (.seal (.ext .emp "w" (.ext .emp "x" .int)) (.base ⟨[], .cons "w" (.pathA 0 ["u"] .int) .nil, none⟩))) = "{w : {x : int}}"
#guard result (.let_ (.app withTotal lib) (.app (.dot (.var 0) "f") (.var 0))) = "int (0 cells)"
-- A module that has `total` already, also as a large field, does not fit.
#guard run (.app withTotal (.extP plain "total" (.lam (.var 0)))) = "no type"
-- Without `\\ total` the definition is wrong.
#guard run (.fn (sigL []) (.ext (.var 0) "total" .int)) = "no type"
-- The body does not see the fields in the rest: that is checked at the definition, and is then enough for all calls (`call_ok`).
#guard run (.app (.fn (sigL []) (.dot (.var 0) "id")) lib) = "no type"
-- A module with an unknown rest is not small; if the rest is known, `low` makes it small.
#guard run (.fn (sigL []) (.low (.var 0))) = "no type"
#guard run (.low (.app withTotal (.extP plain "id" (.lam (.var 0))))) = "{id : ('0 -> '0); t : [= int]; total : int; v : int}"
-- Through two functors: `fun (X : {... large \\ total}) => withTotal X`
#guard run (.let_ withTotal (.let_ (.app (.fn (sigL ["total"]) (.app (.var 1) (.var 0))) idM) (useId (.var 0)))) = "{b : bool; n : int}"
-- `\\ total` is passed on: without it, `withTotal X` is wrong at the definition.
#guard run (.let_ withTotal (.fn (sigL []) (.app (.var 1) (.var 0)))) = "no type"
-- Sealing with a large rest hides what the rest has.
#guard run (.let_ (.seal lib (sigL [])) (.dot (.var 0) "id")) = "no type"

/-! ## References -/

/-- `!e` and `e := e'` -/
def get (e : ExpF) : ExpF := .app (.dot e "get") .emp
def put (e e' : ExpF) : ExpF := .app (.dot e "set") e'

-- Constructors take no part in a run.
#guard result (.let_ (.seal box sigC) (.dot (.var 0) "v")) = "x = int; . (0 cells)"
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
