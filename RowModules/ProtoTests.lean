import RowModules.Proto

/-! Tests for the Layer 1 prototype: examples E1–E6 of `docs/layer1.md` and the weather note. -/

namespace RowModules.Proto.Tests
open RowModules.Proto

/-! ### Tiny DSL -/

def bases : List String := ["int", "bool", "unit", "string", "loc", "day", "temp", "wind"]
def T (s : String) : TyE := if s ∈ bases then .base s else .name (s.splitOn ".")
infixr:25 " ⇒ " => TyE.arr
def val (x : String) (t : TyE) : DeclE := .val x t
def typ (x : String) : DeclE := .typ x
def typEq (x : String) (t : TyE) : DeclE := .typEq x t
def module (x : String) (s : SigE) : DeclE := .module x s
def sig (ds : List DeclE) : SigE := .sig ds
def S (n : String) : SigE := .name n

def env : Env := defineSigs [
  ("COUNTER", sig [typ "t", val "zero" (T "t"), val "incr" (T "t" ⇒ T "t"), val "get" (T "t" ⇒ T "int")]),
  ("SET", sig [typ "elem", typ "set", val "insert" (T "elem" ⇒ T "set" ⇒ T "set")]),
  ("ORD", sig [typ "elem", val "compare" (T "elem" ⇒ T "elem" ⇒ T "int")]),
  ("WEATHER", sig [typ "data", val "getWeatherData" (T "loc" ⇒ T "day" ⇒ T "data"),
                   val "getWind" (T "loc" ⇒ T "day" ⇒ T "wind"),
                   val "getTemp" (T "loc" ⇒ T "day" ⇒ T "temp")]),
  ("NESTED", sig [module "A" (sig [typ "t", val "v" (T "t")]), val "f" (T "A.t" ⇒ T "int")])
]

/-! ### Basics -/

#guard run env (S "COUNTER") ==
  "∃a. {get : [a → int], incr : [a → a], t : [= a], zero : [a]}"
#guard run env (S "NESTED") ==
  "∃a. {A : {t : [= a], v : [a]}, f : [a → int]}"

/-! ### E1: removal hides a name but keeps abstraction -/

#guard run env (.remove (S "COUNTER") ["t"]) ==
  "∃a. {get : [a → int], incr : [a → a], zero : [a]}"
#guard (modMatches env (sig [typEq "t" (T "int"), val "zero" (T "int"), val "incr" (T "int" ⇒ T "int"), val "get" (T "int" ⇒ T "int")])
        (.remove (S "COUNTER") ["t"]))
#guard !(modMatches env (sig [typEq "t" (T "int"), val "zero" (T "bool"), val "incr" (T "int" ⇒ T "int"), val "get" (T "int" ⇒ T "int")])
        (.remove (S "COUNTER") ["t"]))

/-! ### Removal at a path -/

#guard run env (.remove (S "NESTED") ["A", "t"]) ==
  "∃a. {A : {v : [a]}, f : [a → int]}"
#guard run env (.remove (S "NESTED") ["A", "nope"]) ==
  "error: no component `A.nope`"

/-! ### E3: join as sharing -/

#guard run env (.join (S "SET") (S "ORD")) ==
  "∃a b. {compare : [a → a → int], elem : [= a], insert : [a → b → b], set : [= b]}"

/-! ### E4: join clash -/

#guard run env (.join (sig [typEq "t" (T "int")]) (sig [typEq "t" (T "bool")])) ==
  "error: `t` is int in one signature and bool in the other"

/-! ### Join specialises (like `where type`) and is idempotent -/

#guard run env (.join (S "COUNTER") (sig [typEq "t" (T "int")])) ==
  "{get : [int → int], incr : [int → int], t : [= int], zero : [int]}"
#guard run env (.join (S "COUNTER") (S "COUNTER")) ==
  "∃a. {get : [a → int], incr : [a → a], t : [= a], zero : [a]}"

/-! ### E5: override disconnects; `where type` does not -/

#guard run env (.over (sig [typEq "t" (T "int")]) (S "COUNTER")) ==
  "∃a. {get : [a → int], incr : [a → a], t : [= int], zero : [a]} ⚠ override disconnects the abstract type previously named `t` (still used by get, incr, zero)"
#guard run env (.whereType (S "COUNTER") ["t"] (T "int")) ==
  "{get : [int → int], incr : [int → int], t : [= int], zero : [int]}"

/-! ### O1: override-version is strictly more abstract than where-version -/

#guard (subtype env (.whereType (S "COUNTER") ["t"] (T "int")) (.over (sig [typEq "t" (T "int")]) (S "COUNTER")))
#guard !(subtype env (.over (sig [typEq "t" (T "int")]) (S "COUNTER")) (.whereType (S "COUNTER") ["t"] (T "int")))

/-! ### Dependent `with` (L0) -/

#guard run env (.with_ (S "WEATHER") [val "log" (T "data" ⇒ T "unit")]) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWeatherData : [loc → day → a], getWind : [loc → day → wind], log : [a → unit]}"
#guard run env (.with_ (S "WEATHER") [val "getWeatherData" (T "loc" ⇒ T "day" ⇒ T "int")]) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWeatherData : [loc → day → int], getWind : [loc → day → wind]}"
#guard run env (.with_ (S "WEATHER") [typEq "data" (T "int")]) ==
  "∃a. {data : [= int], getTemp : [loc → day → temp], getWeatherData : [loc → day → a], getWind : [loc → day → wind]} ⚠ with disconnects the abstract type previously named `data` (still used by getWeatherData)"

/-! ### Independent operands cannot see each other's types (the reason for `with`) -/

#guard run env (.over (sig [val "log" (T "data" ⇒ T "unit")]) (S "WEATHER")) ==
  "error: unbound type `data`"

/-! ### E6: the weather note's operations -/

#guard run env (.remove (S "WEATHER") ["getWeatherData"]) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWind : [loc → day → wind]}"
#guard run env (.diff (S "WEATHER") (sig [typ "data", val "getWeatherData" (T "int")])) ==
  "{getTemp : [loc → day → temp], getWind : [loc → day → wind]}"
#guard run env (.over (sig [val "getWeatherData" (T "loc" ⇒ T "day" ⇒ T "int")]) (S "WEATHER")) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWeatherData : [loc → day → int], getWind : [loc → day → wind]}"
#guard run env (.join (S "WEATHER") (S "WEATHER")) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWeatherData : [loc → day → a], getWind : [loc → day → wind]}"

/-! ### Extension: disjoint only -/

#guard run env (.ext (S "ORD") (sig [val "x" (T "int")])) ==
  "∃a. {compare : [a → a → int], elem : [= a], x : [int]}"
#guard run env (.ext (S "SET") (S "ORD")) ==
  "error: duplicate component `elem`"

/-! ### Width facts -/

#guard (subtype env (S "COUNTER") (.remove (S "COUNTER") ["incr"]))
#guard (subtype env (.ext (S "ORD") (sig [val "x" (T "int")])) (S "ORD"))
#guard (subtype env (.join (S "SET") (S "ORD")) (S "SET"))
#guard (subtype env (.join (S "SET") (S "ORD")) (S "ORD"))

/-! ### Deep join, join through a dependency, sort mismatch -/

#guard run env (.join (sig [module "A" (sig [typ "t"])]) (sig [module "A" (sig [typ "t", val "v" (T "t")])])) ==
  "∃a. {A : {t : [= a], v : [a]}}"
#guard run env (.join (sig [typ "t", typ "u", val "f" (T "t" ⇒ T "u")]) (sig [typ "u", typEq "t" (T "u" ⇒ T "int")])) ==
  "∃a. {f : [(a → int) → a], t : [= a → int], u : [= a]}"
#guard run env (.join (sig [val "t" (T "int")]) (sig [typ "t"])) ==
  "error: component `t` has different sorts"

end RowModules.Proto.Tests
