import RowModules.Official
import RowModules.ExamplesTests

/-!
# Functors from OCaml libraries, with rows (2026-12-23)

Three functors found in published OCaml code (`docs/usefulness.md`), cut down to our core language: no
polymorphic values, no effects, and bodies that keep only the types. Each is checked twice: with a row, where the
argument's other components survive, and as in OCaml, where they do not.
-/

namespace RowModules.RealExamplesTests

open RowModules RowModules.Source2Tests RowModules.ExamplesTests

/-- Accepted by the official elaborator, and the term has the translated signature. -/
def ok (M : ModE2) : Bool :=
  match elabModule ⟨[], [], [], 0⟩ M with
  | some (x, e) => Tm.infer [] e == some x.tr
  | none => false

def pr (a b : TyE) : TyE := .arr a b

/-! ## cohttp-mirage, `static_server.ml`: `Generated_index (KV : RO) : RO with type t = KV.t`

It overrides `get` and `exists` and includes the rest. The result has the components of `RO` only, so the
program calls `Dir.connect` although it serves `Store = Generated_index (Dir)`. -/

def KVdecls : Decls2 := decls [.typ "t", .val "get" (pr (.path ["t"]) str), .val "exists" (pr (.path ["t"]) .int),
  .val "list" (pr (.path ["t"]) str)]

def genIndex (rows : List (String × RowE)) (tail : Option String) : ModE2 :=
  .fct rows "KV" (.decls KVdecls tail)
    -- the left operand of `//` wins
    (.over (.struct (binds [
      .val "get" (.lam "x" (.path ["KV", "t"]) (.app (.path ["KV", "list"]) (.path ["x"]))),
      .val "exists" (.lam "x" (.path ["KV", "t"]) (.lit 1))])) (.path ["KV"]))

def Dir : ModE2 := .seal
  (.struct (binds [.typ "t" str, .val "connect" (.lam "s" str (.path ["s"])),
    .val "get" (.lam "s" str (.path ["s"])), .val "exists" (.lam "s" str (.lit 0)),
    .val "list" (.lam "s" str (.path ["s"]))]))
  (.decls (decls [.typ "t", .val "connect" (pr str (.path ["t"])), .val "get" (pr (.path ["t"]) str),
    .val "exists" (pr (.path ["t"]) .int), .val "list" (pr (.path ["t"]) str)]) none)

def store (F : ModE2) (more : List BindE2) : ModE2 := .struct (binds ([
  .module "Generated_index" F, .module "Dir" Dir, .module "Store" (.app ["Generated_index"] ["Dir"])] ++ more))

def rowIdx := genIndex [("ρ", ["t", "get", "exists", "list"])] (some "ρ")
#guard ok (store rowIdx [])
-- `Store.connect` is there, and what it returns can be given to `Store.get`
#guard ok (store rowIdx [.val "c" (.path ["Store", "connect"]),
  .val "g" (.lam "s" str (.app (.path ["Store", "get"]) (.app (.path ["Store", "connect"]) (.path ["s"]))))])
-- the new component wins, not the argument's: here `get` changes its type to `t → int`
#guard ok (.struct (binds [.module "Dir" Dir,
  .module "G" (.fct [("ρ", ["t", "get", "exists", "list"])] "KV" (.decls KVdecls (some "ρ"))
    (.over (.struct (binds [.val "get" (.lam "x" (.path ["KV", "t"]) (.lit 1))])) (.path ["KV"]))),
  .module "Store" (.app ["G"] ["Dir"]),
  .module "T" (.seal (.struct (binds [.val "g" (.path ["Store", "get"])]))
    (.decls (decls [.val "g" (pr (.path ["Dir", "t"]) .int)]) none))]))
-- without the row it is lost
#guard ok (store (genIndex [] none) [])
#guard !ok (store (genIndex [] none) [.val "c" (.path ["Store", "connect"])])

/-! ## Core, `identifiable.ml`: `Extend (M : Base.Identifiable.S) (B : Binable with type t = M.t)`

`Core.Char`, `Core.Bool`, `Core.Int` and others apply it to `Base.X` and include `Base.X` again next to it. -/

def extend (rows : List (String × RowE)) (tail : Option String) : ModE2 :=
  .fct rows "M" (.decls (decls [.typ "t", .val "hash" (pr (.path ["t"]) .int)]) tail)
    (.fct [] "B" (.decls (decls [.val "bin_size" (pr (.path ["M", "t"]) .int)]) none)
      (.ext (.path ["M"]) (.path ["B"])))

def BaseChar : ModE2 := .struct (binds [.typ "t" (.base "char"),
  .val "hash" (.lam "c" (.base "char") (.lit 3)), .val "uppercase" (.lam "c" (.base "char") (.path ["c"]))])

def coreChar (F : ModE2) (more : List BindE2) : ModE2 := .struct (binds ([
  .module "Extend" F, .module "Base_char" BaseChar,
  .module "Bin" (.struct (binds [.val "bin_size" (.lam "c" (.base "char") (.lit 1))])),
  .module "E" (.app ["Extend"] ["Base_char"]), .module "Char" (.app ["E"] ["Bin"])] ++ more))

def rowExt := extend [("ρ", ["t", "hash", "bin_size"])] (some "ρ")
#guard ok (coreChar rowExt [.val "u" (.path ["Char", "uppercase"]), .val "b" (.path ["Char", "bin_size"])])
#guard ok (coreChar (extend [] none) [.val "b" (.path ["Char", "bin_size"])])
#guard !ok (coreChar (extend [] none) [.val "u" (.path ["Char", "uppercase"])])

/-! ## Base, `applicative.ml`: `Make_let_syntax (X) (Intf : sig module type S end) (Impl : Intf.S)`

`Intf` exists only to name the signature of `Impl`, which is passed through. A row does this without `Intf`. -/

def letSyntax : ModE2 :=
  .fct [] "X" (.decls (decls [.typ "t", .val "return" (pr .int (.path ["t"]))]) none)
    (.fct [("ρ", ([] : List Label))] "Impl" (.decls (decls []) (some "ρ"))
      (.struct (binds [.val "return" (.path ["X", "return"]), .module "Open_on_rhs" (.path ["Impl"])])))

#guard ok (.struct (binds [.module "Make" letSyntax,
  .module "Opt" (.struct (binds [.typ "t" .int, .val "return" (.lam "n" .int (.path ["n"]))])),
  .module "Impl" (.struct (binds [.val "watch" (.lit 5), .typ "u" str])),
  .module "M" (.app ["Make"] ["Opt"]), .module "L" (.app ["M"] ["Impl"]),
  .val "w" (.path ["L", "Open_on_rhs", "watch"])]))

/-! ## A functor over functors: what `include` at the call site cannot give

`Twice (L) (K) = L (L (K))` for any layer `L`. In OCaml its result has the components of `RO` only, whatever `L` and
`K` are; the program was run on OCaml 5.5.2 (`docs/usefulness.md`). -/

def layerLacks : RowE := ["t", "get", "exists", "list"]
def roSig (t : DeclE2) (tail : Option String) : SigE2 := .decls (decls [t, .val "get" (pr (.path ["t"]) str),
  .val "exists" (pr (.path ["t"]) .int), .val "list" (pr (.path ["t"]) str)]) tail
def layerSig (rows : List (String × RowE)) (tail : Option String) : SigE2 :=
  .fct rows "K" (roSig (.typ "t") tail) (roSig (.typEq "t" (.path ["K", "t"])) tail)
/-- `One = L K`, `Two = L One`. -/
def twice (rows : List (String × RowE)) (tail : Option String) : ModE2 :=
  .fct [] "L" (layerSig rows tail) (.fct rows "K" (roSig (.typ "t") tail)
    (.struct (binds [.module "One" (.app ["L"] ["K"]), .module "Two" (.app ["L"] ["One"])])))
def twiceProg (rows : List (String × RowE)) (tail : Option String) (more : List BindE2) : ModE2 :=
  .struct (binds ([.module "Idx" (genIndex rows tail), .module "Twice" (twice rows tail), .module "Dir" Dir,
    .module "T" (.app ["Twice"] ["Idx"]), .module "Store" (.app ["T"] ["Dir"])] ++ more))

-- with a row, `Store.Two.connect` is there and fits `Store.Two.get`
#guard ok (twiceProg [("ρ", layerLacks)] (some "ρ") [.val "g" (.lam "s" str
  (.app (.path ["Store", "Two", "get"]) (.app (.path ["Store", "Two", "connect"]) (.path ["s"]))))])
#guard ok (twiceProg [] none [])
#guard !ok (twiceProg [] none [.val "c" (.path ["Store", "Two", "connect"])])

/-! ## The paper's running example: middleware for a server (`docs/paper.md`)

`MIDDLEWARE = [ρ # {serve}] (H : sig val serve : req → resp; ..ρ end) → sig val serve : req → resp; ..ρ end`.
`Compose` builds a middleware from two. `SERVER` hides what its handlers carry besides `serve`. -/

def mwSig (rows : List (String × RowE)) (tail : Option String) : SigE2 :=
  .fct rows "H" (.decls (decls [serveD]) tail) (.decls (decls [serveD]) tail)
/-- Replaces `serve`, keeps the rest. -/
def mw (rows : List (String × RowE)) (tail : Option String) : ModE2 :=
  .fct rows "H" (.decls (decls [serveD]) tail)
    (.over (.struct (binds [.val "serve" (.lam "r" .int (.app (.path ["H", "serve"]) (.path ["r"])))])) (.path ["H"]))
def compose (rows : List (String × RowE)) (tail : Option String) : ModE2 :=
  .fct [] "F" (mwSig rows tail) (.fct [] "G" (mwSig rows tail) (.fct rows "H" (.decls (decls [serveD]) tail)
    (.struct (binds [.module "Inner" (.app ["G"] ["H"]), .module "Outer" (.app ["F"] ["Inner"])]))))
/-- `Out.Outer` is `Timed (Logged (S.H))`, for a sealed server `S`. -/
def mwProg (rows : List (String × RowE)) (tail : Option String) (more : List BindE2) : ModE2 :=
  .struct (binds ([.module "S" (.seal Impl SERVER), .module "Timed" (mw rows tail), .module "Logged" (mw rows tail),
    .module "Compose" (compose rows tail), .module "C" (.app ["Compose"] ["Timed"]), .module "Both" (.app ["C"] ["Logged"]),
    .module "Out" (.app ["Both"] ["S", "H"])] ++ more))

-- with a row, the server takes the wrapped handler back
#guard ok (mwProg [("ρ", ["serve"])] (some "ρ") [.module "U" (.app ["S", "Register"] ["Out", "Outer"])])
-- without, the internals are gone
#guard ok (mwProg [] none [])
#guard !ok (mwProg [] none [.module "U" (.app ["S", "Register"] ["Out", "Outer"])])
-- the client sees neither the internals nor a way to make them up
#guard !ok (mwProg [("ρ", ["serve"])] (some "ρ") [.val "m" (.path ["Out", "Outer", "metrics"])])
#guard !ok (mwProg [("ρ", ["serve"])] (some "ρ") [.module "P" (.struct (binds [.val "serve" (.lam "r" .int (.path ["r"]))])),
  .module "U" (.app ["S", "Register"] ["P"])])

/-! ### Lacks constraints and levels, for `docs/paper.md` -/

def openMw : List (String × RowE) := [("ρ", ["serve"])]
def Timed₂ : ModE2 := mw openMw (some "ρ")
/-- Adds `count`, so its row must lack `count` too. -/
def Counted : ModE2 := .fct [("ρ", ["serve", "count"])] "H" (.decls (decls [serveD]) (some "ρ"))
  (.ext (.path ["H"]) (.struct (binds [.val "count" (.lit 0)])))
def My : ModE2 := .struct (binds [.val "serve" (.lam "r" .int (.path ["r"])), .val "metrics" (.lit 7)])
def countProg (more : List BindE2) : ModE2 := .struct (binds ([.module "Counted" Counted, .module "Timed" Timed₂,
  .module "My" My, .module "A" (.app ["Counted"] ["My"]), .module "B" (.app ["Timed"] ["A"])] ++ more))

#guard ok (countProg [.val "c" (.path ["B", "count"]), .val "m" (.path ["B", "metrics"])])
-- counting twice would give two `count`s; removing the first one is the user's choice
#guard !ok (countProg [.module "C" (.app ["Counted"] ["B"])])
#guard ok (countProg [.module "B'" (.remove (.path ["B"]) ["count"]), .module "C" (.app ["Counted"] ["B'"])])
-- so `Counted` is not a `MIDDLEWARE`, which must take any handler, and `Timed` is
#guard ok (.seal Timed₂ (mwSig openMw (some "ρ")))
#guard !ok (.seal Counted (mwSig openMw (some "ρ")))

/-- A handler that carries a middleware. -/
def carry (r : RowE) : SigE2 := .decls (decls [serveD, .module "M" (mwSig [("ρ", r)] (some "ρ"))]) none
def onCarry (r : RowE) : SigE2 := .fct [] "H" (carry r) (carry r)
-- a middleware can be *applied* to it
#guard ok (.struct (binds [.module "Timed" Timed₂, .module "H" (.struct (binds [
    .val "serve" (.lam "r" .int (.path ["r"])), .module "M" Timed₂])),
  .module "A" (.app ["Timed"] ["H"]), .module "B" (.app ["A", "M"] ["A"])]))
-- also inside a functor from `CARRY` to `CARRY`
#guard ok (.struct (binds [.module "Timed" Timed₂, .module "F" (.seal
    (.fct [] "H" (carry ["serve"]) (.app ["Timed"] ["H"])) (onCarry ["serve"]))]))
-- `Compose` does not take `Counted`
#guard !ok (.struct (binds [.module "Compose" (compose openMw (some "ρ")), .module "Counted" Counted,
  .module "C" (.app ["Compose"] ["Counted"])]))
-- but its signature is a subtype of the one for such handlers only with a level
#guard !ok (.seal Timed₂ (onCarry ["serve"]))
#guard ok (.seal (mw [("ρ", { lacks := ["serve"], lv := 1 })] (some "ρ")) (onCarry ["serve"]))

/-! ### What the comparisons of functors do, and do not (review of 2026-12-27) -/

/-- Middleware for handlers without a `count` -/
def mwNoCount : SigE2 := mwSig [("ρ", ["serve", "count"])] (some "ρ")
-- `Counted` is one: that it returns more does not matter, only that it refuses a `count` does
#guard ok (.seal Counted mwNoCount)
/-- `Compose` for such middleware, applied to `Counted`, `Timed` and `My` -/
def composeNoCount (more : List BindE2) : Bool :=
  let r : List (String × RowE) := [("ρ", ["serve", "count"])]
  ok (.struct (binds ([.module "My" My, .module "Compose" (compose r (some "ρ")), .module "Counted" Counted, .module "Timed" Timed₂,
    .module "C" (.app ["Compose"] ["Counted"]), .module "D" (.app ["C"] ["Timed"]), .module "R" (.app ["D"] ["My"])] ++ more)))
-- `metrics` passes through, and the new `count` is forgotten
#guard composeNoCount [.val "m" (.path ["R", "Outer", "metrics"])] && !composeNoCount [.val "c" (.path ["R", "Outer", "count"])]

-- An application compares functors if the argument has functors: `P (F : (H : CARRY) → CARRY)` does not take `Timed`, but its eta-expansion.
def takesOnCarry (e : List BindE2) (f : String) : Bool :=
  ok (.struct (binds ([.module "P" (.fct [] "F" (onCarry ["serve"]) (.struct .nil)), .module "Timed" Timed₂] ++ e ++ [.module "R" (.app ["P"] [f])])))
#guard !takesOnCarry [] "Timed" && takesOnCarry [.module "E" (.fct [] "H" (carry ["serve"]) (.app ["Timed"] ["H"]))] "E"

/-- `functor W [ρ # {serve}] (X : {serve, ..ρ}) = struct structure L = Timed :> (H : {serve, ..ρ}) → {serve, ..ρ} end` -/
def Wrap : ModE2 :=
  let s : SigE2 := .decls (decls [serveD]) (some "ρ")
  .fct openMw "X" s (.struct (binds [.module "L" (.seal (.path ["Timed"]) (.fct [] "H" s s))]))
-- Typing is not stable under inlining: applied to a handler that carries middleware, `W` gives what `Timed :> (H : CARRY) → CARRY` does not.
#guard ok (.struct (binds [.module "Timed" Timed₂, .module "W" Wrap,
  .module "A" (.struct (binds [.val "serve" (.lam "r" .int (.path ["r"])), .module "M" Timed₂])),
  .module "R" (.app ["W"] ["A"]), .module "Q" (.seal (.path ["R", "L"]) (onCarry ["serve"]))]))

/-- `functor F [ρ] (X : sig structure a : sig ..ρ end; structure b : sig ..ρ end end)`, applied to structures with the components `p` and `q` -/
def twoRoots (p q : List String) : Bool :=
  let st (l : List String) : ModE2 := .struct (binds (l.map fun x => .val x (.lit 1)))
  ok (.struct (binds [.module "F" (.fct [("ρ", ([] : List Label))] "X" (.decls (decls [.module "a" (.decls .nil (some "ρ")),
      .module "b" (.decls .nil (some "ρ"))]) none) (.path ["X", "a"])),
    .module "A" (.struct (binds [.module "a" (st p), .module "b" (st q)])), .module "R" (.app ["F"] ["A"])]))
-- The remainder is taken at the first place.
#guard twoRoots ["x"] ["x"] && twoRoots ["x"] ["x", "y"] && !twoRoots ["x", "y"] ["x"]

/-! ### What a row of level 0 may contain (`docs/paper.md`)

`Timed` is sealed with `(H : E) → E`, where `E` is `serve` and one more component, which `ρ` has to stand for. -/

def timedAt (i : Nat) : ModE2 := mw [("ρ", { lacks := ["serve"], lv := i })] (some "ρ")
def carries (i : Nat) (d : DeclE2) : Bool :=
  let E : SigE2 := .decls (decls [serveD, d]) none
  ok (.seal (timedAt i) (.fct [] "H" E E))
def mwAt (i : Nat) : SigE2 := mwSig [("ρ", { lacks := ["serve"], lv := i })] (some "ρ")
/-- `(X : sig type t; val v : t end) → sig val w : int end`: polymorphic in a type only. -/
def tyFct : SigE2 := .fct [] "X" (.decls (decls [.typ "t", .val "v" (.path ["t"])]) none)
  (.decls (decls [.val "w" .int]) none)

-- values, types, functors over types, a sealed server (its row is bound outside)
#guard carries 0 (.val "metrics" .int) && carries 0 (.typ "t") && carries 0 (.module "F" tyFct) &&
  carries 0 (.module "S" SERVER)
-- not a functor that binds a row, nor a signature that hides one
#guard !carries 0 (.module "M" (mwAt 0)) && !carries 0 (.sig "SERVER" SERVER)
#guard carries 1 (.module "M" (mwAt 0)) && carries 1 (.sig "SERVER" SERVER)
-- and so on
#guard !carries 1 (.module "M" (mwAt 1)) && carries 2 (.module "M" (mwAt 1))
-- a higher level is a stronger promise: it can be used where a lower one is asked for
#guard ok (.seal (timedAt 1) (mwAt 0)) && !ok (.seal (timedAt 0) (mwAt 1))

/-! ### How rows are found (`docs/paper.md`)

Each comparison needs one more step of the search: the exact remainder, the largest row, a row in between. -/

def hsig (ds : List DeclE2) : SigE2 := .decls (decls (serveD :: ds)) none
def fctS (a b : SigE2) : SigE2 := .fct [] "H" a b
/-- Accepted with exact remainders only. -/
def byExact (m : ModE2) (s : SigE2) : Bool :=
  match elabM2 C₀ m, elabS2 C₀ s with
  | some (.ex _ a, _), some (.ex _ b) => subA (fun _ _ _ _ => none) 40 [] a b
  | _, _ => false
/-- Accepted with exact remainders and largest rows. -/
def byLargest (m : ModE2) (s : SigE2) : Bool := (elabM2 C₀ (.seal m s)).isSome
def steps (m : ModE2) (s : SigE2) : Bool × Bool × Bool := (byExact m s, byLargest m s, ok (.seal m s))

def mwS : SigE2 := mwSig openMw (some "ρ")
/-- `(H : HANDLER) → HANDLER`, and the same for handlers that carry a middleware. -/
def onAny : SigE2 := fctS (hsig []) (hsig [])
def onM : SigE2 := fctS (hsig [.module "M" mwS]) (hsig [])

#guard steps Timed₂ (fctS (hsig [.val "metrics" .int]) (hsig [.val "metrics" .int])) == (true, true, true)
-- the remainder has a `count`, which the row must lack
#guard steps Counted (fctS (hsig [.val "count" .int, .val "metrics" .int]) (hsig [.val "count" .int, .val "metrics" .int]))
  == (false, true, true)
-- the remainder binds a row, and nobody asks for it
#guard steps Timed₂ onM == (false, true, true)
-- `F : MIDDLEWARE` is given and `F : onM` is asked for: both bind rows, `F : onAny` is between them
#guard steps Timed₂ (fctS (hsig [.module "F" mwS]) (hsig [.module "F" onM])) == (false, false, true)
#guard ok (.seal Timed₂ onAny) && ok (.fct [] "X" (hsig [.module "F" onAny]) (.seal (.path ["X"]) (hsig [.module "F" onM])))

end RowModules.RealExamplesTests
