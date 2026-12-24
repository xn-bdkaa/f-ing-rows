import RowModules.Source2Tests

/-!
# The design's worked examples, on the Lean elaborator (D-Doc)

The examples of `layer2.md` §7 and `design.md` §4, written in the source syntax of
`Source2.lean` and checked with `#guard`: each elaborates (and its term has the translated
signature, `check`) or is rejected (`fails`). Example 6 (`SERVER`) is in `Source2Tests.lean`.
Core types `loc`, `day`, `unit`, `string` are base types; implementations use plain lambdas
(no `memoise` or effects in the core language).
-/

namespace RowModules.ExamplesTests

open RowModules RowModules.Source2Tests

def loc : TyE := .base "loc"
def day : TyE := .base "day"
def unit : TyE := .base "unit"
def str : TyE := .base "string"
def query (t : TyE) : TyE := .arr loc (.arr day t)
def lam2 (body : ExpE) : ExpE := .lam "l" loc (.lam "d" day body)

/-! ## Example 1: `Cached` on `WEATHER` (the motivating case) -/

/-- `sig type data; val getWeatherData : loc → day → data; type wind; …; type temp; … end` -/
def WEATHER : SigE2 := .decls (decls [
  .typ "data", .val "getWeatherData" (query (.path ["data"])),
  .typ "wind", .val "getWind" (query (.path ["wind"])),
  .typ "temp", .val "getTemp" (query (.path ["temp"]))]) none

/-- An implementation, with every type `int`. -/
def weatherImpl : ModE2 := .struct (binds [
  .typ "data" .int, .val "getWeatherData" (lam2 (.lit 1)),
  .typ "wind" .int, .val "getWind" (lam2 (.lit 2)),
  .typ "temp" .int, .val "getTemp" (lam2 (.lit 3))])

/-- `functor Cached [ρ # {data, getWeatherData, flush}]
      (X : sig type data; val getWeatherData : loc → day → data; ..ρ end)
    = (X − getWeatherData) + struct val getWeatherData = X.getWeatherData;
                                    val flush = fun (u : unit) ⇒ u end` -/
def Cached : ModE2 :=
  .fct [("ρ", ["data", "getWeatherData", "flush"])] "X"
    (.decls (decls [.typ "data", .val "getWeatherData" (query (.path ["data"]))]) (some "ρ"))
    (.ext (.remove (.path ["X"]) ["getWeatherData"])
      (.struct (binds [.val "getWeatherData" (.path ["X", "getWeatherData"]),
        .val "flush" (.lam "u" unit (.path ["u"]))])))

#guard check Cached

/-- `structure W :> WEATHER = …; structure C = Cached W`, then more bindings. -/
def weatherProg (more : List BindE2) : ModE2 := .struct (binds ([
  .sig "WEATHER" WEATHER,
  .module "Cached" Cached,
  .module "W" (.seal weatherImpl (.path ["WEATHER"])),
  .module "C" (.app ["Cached"] ["W"])] ++ more))

#guard check (weatherProg [])
-- `C` keeps `wind`, `getWind`, `temp`, `getTemp` (through ρ) and has `flush`
#guard check (weatherProg [.val "w" (.path ["C", "getWind"]), .val "t" (.path ["C", "getTemp"]),
  .val "f" (.path ["C", "flush"])])
-- sharing through the functor: `C.wind` is `W.wind`, with no `where type`
#guard check (weatherProg [.module "T" (.seal (.struct (binds [.val "f" (.path ["C", "getWind"])]))
  (.decls (decls [.val "f" (query (.path ["W", "wind"]))]) none))])
-- … and not `W.temp`
#guard fails (weatherProg [.module "T" (.seal (.struct (binds [.val "f" (.path ["C", "getWind"])]))
  (.decls (decls [.val "f" (query (.path ["W", "temp"]))]) none))])
-- `C` matches `WEATHER` again (with `flush` extra)
#guard check (weatherProg [.module "C'" (.seal (.path ["C"]) (.path ["WEATHER"]))])
-- `Cached C` is rejected: the remainder of `C` contains `flush`, which ρ must lack (D1)
#guard fails (weatherProg [.module "D" (.app ["Cached"] ["C"])])
-- `Cached (C − flush)` works
#guard check (weatherProg [.module "C1" (.remove (.path ["C"]) ["flush"]),
  .module "D" (.app ["Cached"] ["C1"])])

/-! ## Example 2: the lacks constraint includes the codomain's labels -/

-- an argument that already has `flush` is rejected (rather than producing a duplicate label)
#guard fails (weatherProg [.module "W'" (.ext (.path ["W"])
    (.struct (binds [.val "flush" (.lit 0)]))),
  .module "D" (.app ["Cached"] ["W'"])])
-- the user removes it first
#guard check (weatherProg [.module "W'" (.ext (.path ["W"])
    (.struct (binds [.val "flush" (.lit 0)]))),
  .module "W''" (.remove (.path ["W'"]) ["flush"]),
  .module "D" (.app ["Cached"] ["W''"])])

/-! ## Example 3: abstract types inside ρ, then sealing again -/

-- sealing `C` with `WEATHER` packs fresh abstract types: `C'.wind` is not `W.wind`
#guard fails (weatherProg [.module "C'" (.seal (.path ["C"]) (.path ["WEATHER"])),
  .module "T" (.seal (.struct (binds [.val "f" (.path ["C'", "getWind"])]))
    (.decls (decls [.val "f" (query (.path ["W", "wind"]))]) none))])
#guard check (weatherProg [.module "C'" (.seal (.path ["C"]) (.path ["WEATHER"])),
  .module "T" (.seal (.struct (binds [.val "f" (.path ["C'", "getWind"])]))
    (.decls (decls [.val "f" (query (.path ["C'", "wind"]))]) none))])

/-! ## Example 5: functor-signature subtyping with rigid rows -/

/-- `G₁ : ∀ρ. ρ # {a} ⇒ {a : [int], ..ρ} → {a : [int], ..ρ}` -/
def G1sig : SigE2 := .fct [("ρ", ["a"])] "X"
  (.decls (decls [.val "a" .int]) (some "ρ")) (.decls (decls [.val "a" .int]) (some "ρ"))
/-- `G₂ : ∀ρ'. ρ' # {a, b} ⇒ {a, b : [int], ..ρ'} → {a, b : [int], ..ρ'}` -/
def G2sig : SigE2 := .fct [("ρ'", ["a", "b"])] "X"
  (.decls (decls [.val "a" .int, .val "b" .int]) (some "ρ'"))
  (.decls (decls [.val "a" .int, .val "b" .int]) (some "ρ'"))
def G1 : ModE2 := .fct [("ρ", ["a"])] "X" (.decls (decls [.val "a" .int]) (some "ρ")) (.path ["X"])
def G2 : ModE2 := .fct [("ρ'", ["a", "b"])] "X"
  (.decls (decls [.val "a" .int, .val "b" .int]) (some "ρ'")) (.path ["X"])

#guard check (.seal G1 G1sig)
#guard check (.seal G2 G2sig)
-- `G₁ ≤ G₂`: the remainder `{b, ..ρ'}` lacks `{a}`
#guard check (.seal G1 G2sig)
-- `G₂ ≤ G₁` fails: `G₂` needs a `b` that `G₁`'s callers need not provide
#guard fails (.seal G2 G1sig)

/-! ## `AddLogging` (`design.md` §4): wrap an interface, keep the rest -/

/-- `functor AddLogging [ρ # {run, log}] (X : sig val run : unit → unit; ..ρ end)
      = X + struct val log = fun (s : string) ⇒ s end` -/
def AddLogging : ModE2 :=
  .fct [("ρ", ["run", "log"])] "X" (.decls (decls [.val "run" (.arr unit unit)]) (some "ρ"))
    (.ext (.path ["X"]) (.struct (binds [.val "log" (.lam "s" str (.path ["s"]))])))

def app₀ : ModE2 := .struct (binds [.val "run" (.lam "u" unit (.path ["u"])),
  .val "name" (.lit 7), .typ "state" .int, .val "init" (.lit 0)])

#guard check AddLogging
-- the extra components (`name`, `state`, `init`) survive the wrapper, with their types
#guard check (.struct (binds [.module "F" AddLogging, .module "A" app₀,
  .module "B" (.app ["F"] ["A"]),
  .val "n" (.path ["B", "name"]), .val "i" (.path ["B", "init"]), .val "l" (.path ["B", "log"]),
  .module "T" (.seal (.struct (binds [.val "z" (.path ["B", "init"])]))
    (.decls (decls [.val "z" (.path ["B", "state"])]) none))]))
-- an argument that already logs is rejected (ρ # {log})
#guard fails (.struct (binds [.module "F" AddLogging,
  .module "A" (.struct (binds [.val "run" (.lam "u" unit (.path ["u"])),
    .val "log" (.lit 0)])),
  .module "B" (.app ["F"] ["A"])]))

/-! ## One row, two abstract types: a limit

A row is one list of components with its types chosen. Two modules whose types `t` differ cannot share a row, which
OCaml's abstract module types allow (Blaudeau's thesis, §4.5). Two rows work, and so does a functor without
arguments around each module. -/

private def tmod (t : TyE) (e : ExpE) : ModE2 := .struct (binds [.typ "t" t, .val "v" e])
private def m₁ : ModE2 := tmod .int (.lit 1)
private def m₂ : ModE2 := tmod (.arr .int .int) (.lam "x" .int (.path ["x"]))
private def pairFct (rows : List String) (r₁ r₂ : String) : ModE2 :=
  .fct (rows.map (·, { lacks := [] })) "Y" (.decls (decls [
    .module "X1" (.decls .nil (some r₁)), .module "X2" (.decls .nil (some r₂))]) none) (.path ["Y"])
private def useFct (F a b : ModE2) : ModE2 := .struct (binds [.module "F" F,
  .module "A" (.struct (binds [.module "X1" a, .module "X2" b])), .module "R" (.app ["F"] ["A"])])

#guard check (useFct (pairFct ["r"] "r" "r") m₁ m₁)
#guard fails (useFct (pairFct ["r"] "r" "r") m₁ m₂)
#guard check (useFct (pairFct ["r", "s"] "r" "s") m₁ m₂)

/-- `sig row u ; module U1 : sig ..u end ; module U2 : sig ..u end end` -/
private def LIB : SigE2 := .decls (decls [.rowAbs "u" { lacks := [] },
  .module "U1" (.decls .nil (some "u")), .module "U2" (.decls .nil (some "u"))]) none
private def TV : SigE2 := .decls (decls [.typ "t", .val "v" (.path ["t"])]) none
private def lib (r : SigE2) (a b : ModE2) : ModE2 :=
  .seal (.struct (binds [.row "u" r, .module "U1" a, .module "U2" b])) LIB
private def delayed (m : ModE2) : ModE2 :=
  .struct (binds [.module "get" (.fct [] "_" (.decls .nil none) (.seal m TV))])

#guard fails (.struct (binds [.row "u" TV]))
#guard fails (lib TV m₁ m₂)
#guard check (lib (.decls (decls [.module "get" (.fct [] "_" (.decls .nil none) TV)]) none)
  (delayed m₁) (delayed m₂))

end RowModules.ExamplesTests
