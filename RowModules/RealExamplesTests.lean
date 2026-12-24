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

end RowModules.RealExamplesTests
