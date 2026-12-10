import RowModules.Rows

/-!
# Tests for the formal Layer 1 operations (step 4a.2)

The signature-level examples of `ProtoTests` that do not involve the join (step 4b) or the
source-level `with`. Expected strings are copied from the prototype (minus its warnings, which
the formal operations do not produce). This is the differential test: formal definitions against
the independent prototype.
-/

namespace RowModules.RowsTests
open RowModules

/-! ## Printing (canonical names via `nf`) -/

def varName (i : Nat) : String := String.singleton (Char.ofNat (97 + i % 26))

def Ty.show (nm : Nat → String) : Ty → String
  | .var i => nm i
  | .int => "int"
  | .base b => b
  | .arr a b =>
      let sa := match a with
        | .arr _ _ => "(" ++ Ty.show nm a ++ ")"
        | _ => Ty.show nm a
      sa ++ " → " ++ Ty.show nm b

/-- Names under `n` more binders: the new ones are `x0, x1, …`, the rest as before. -/
def under (n : Nat) (nm : Nat → String) : Nat → String :=
  fun i => if i < n then s!"x{i}" else nm (i - n)

mutual
  def Sig.show (nm : Nat → String) : Sig → String
    | .val t => "[" ++ Ty.show nm t ++ "]"
    | .typ t => "[= " ++ Ty.show nm t ++ "]"
    | .sig x => "[= " ++ ASig.show nm x ++ "]"
    | .str r => "{" ++ Fields.show nm r ++ "}"
    | .fct n s x => s!"∀{n}. " ++ Sig.show (under n nm) s ++ " → " ++ ASig.show (under n nm) x
  def ASig.show (nm : Nat → String) : ASig → String
    | .ex 0 s => Sig.show nm s
    | .ex n s => "∃" ++ " ".intercalate ((List.range n).map varName) ++ ". " ++
        Sig.show (fun i => if i < n then varName i else nm (i - n)) s
  def Fields.show (nm : Nat → String) : Fields → String
    | .nil => ""
    | .cons l s .nil => l ++ " : " ++ Sig.show nm s
    | .cons l s r => l ++ " : " ++ Sig.show nm s ++ ", " ++ Fields.show nm r
end

def render : Option ASig → String
  | some x => ASig.show (fun i => s!"?{i}") x.nf
  | none => "error"

/-! ## Signatures (semantic form, as the prototype elaborates them) -/

def rec (xs : List (Label × Sig)) : Sig := .str (Fields.ofList xs)
def v (i : Nat) : Ty := .var i
def b (s : String) : Ty := .base s
infixr:25 " ⟶ " => Ty.arr

def COUNTER : ASig := .ex 1 (rec [("t", .typ (v 0)), ("zero", .val (v 0)),
  ("incr", .val (v 0 ⟶ v 0)), ("get", .val (v 0 ⟶ .int))])
def SET : ASig := .ex 2 (rec [("elem", .typ (v 0)), ("set", .typ (v 1)),
  ("insert", .val (v 0 ⟶ v 1 ⟶ v 1))])
def ORD : ASig := .ex 1 (rec [("elem", .typ (v 0)), ("compare", .val (v 0 ⟶ v 0 ⟶ .int))])
def WEATHER : ASig := .ex 1 (rec [("data", .typ (v 0)),
  ("getWeatherData", .val (b "loc" ⟶ b "day" ⟶ v 0)),
  ("getWind", .val (b "loc" ⟶ b "day" ⟶ b "wind")),
  ("getTemp", .val (b "loc" ⟶ b "day" ⟶ b "temp"))])
def NESTED : ASig := .ex 1 (rec [("A", rec [("t", .typ (v 0)), ("v", .val (v 0))]),
  ("f", .val (v 0 ⟶ .int))])
def closed (xs : List (Label × Sig)) : ASig := .ex 0 (rec xs)

/-! ## Basics -/

#guard render (some COUNTER) ==
  "∃a. {get : [a → int], incr : [a → a], t : [= a], zero : [a]}"
#guard render (some NESTED) ==
  "∃a. {A : {t : [= a], v : [a]}, f : [a → int]}"

/-! ## E1 and removal at a path -/

#guard render (COUNTER.remove ["t"]) ==
  "∃a. {get : [a → int], incr : [a → a], zero : [a]}"
#guard render (NESTED.remove ["A", "t"]) ==
  "∃a. {A : {v : [a]}, f : [a → int]}"
#guard render (NESTED.remove ["A", "nope"]) == "error"

/-! ## E5: override vs `where type` -/

#guard render ((closed [("t", .typ .int)]).override COUNTER) ==
  "∃a. {get : [a → int], incr : [a → a], t : [= int], zero : [a]}"
#guard render (COUNTER.whereType ["t"] .int) ==
  "{get : [int → int], incr : [int → int], t : [= int], zero : [int]}"

/-! ## E6: the weather note's operations -/

#guard render (WEATHER.remove ["getWeatherData"]) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWind : [loc → day → wind]}"
#guard render (WEATHER.diff (.ex 1 (rec [("data", .typ (v 0)), ("getWeatherData", .val .int)]))) ==
  "{getTemp : [loc → day → temp], getWind : [loc → day → wind]}"
#guard render ((closed [("getWeatherData", .val (b "loc" ⟶ b "day" ⟶ .int))]).override WEATHER) ==
  "∃a. {data : [= a], getTemp : [loc → day → temp], getWeatherData : [loc → day → int], getWind : [loc → day → wind]}"

/-! ## Extension: disjoint only -/

#guard render (ORD.ext (closed [("x", .val .int)])) ==
  "∃a. {compare : [a → a → int], elem : [= a], x : [int]}"
#guard render (SET.ext ORD) == "error"

/-! ## Prefix bookkeeping: two prefixes combine and are ordered canonically -/

#guard render (SET.ext (.ex 1 (rec [("u", .typ (v 0))]))) ==
  "∃a b c. {elem : [= a], insert : [a → b → b], set : [= b], u : [= c]}"

/-! ## Functor binders are normalised: unused `∀` variables dropped, the rest ordered -/

-- `∀ a b c. {x : [c], y : [a]} → {}` becomes `∀ x0 x1. {x : [x0], y : [x1]} → {}`
#guard render (some (.ex 0 (rec [("F", .fct 3 (rec [("y", .val (v 0)), ("x", .val (v 2))])
    (.ex 0 (rec [])))]))) ==
  "{F : ∀2. {x : [x0], y : [x1]} → {}}"
-- a rooted domain variable comes first
#guard render (some (.ex 0 (rec [("F", .fct 2 (rec [("a", .val (v 0)), ("t", .typ (v 1))])
    (.ex 0 (rec [("r", .val (v 0))])))]))) ==
  "{F : ∀2. {a : [x1], t : [= x0]} → {r : [x1]}}"

end RowModules.RowsTests
