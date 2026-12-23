import RowModules.Source2

/-!
# Tests for Layer 2 elaboration (`Source2.lean`)

Each test elaborates a closed module and runs the target type checker on the term against the
translated signature (E2 proves this in general). Layer 1's examples, then row polymorphism.
-/

namespace RowModules.Source2Tests

open RowModules

def decls : List DeclE2 → Decls2
  | [] => .nil
  | d :: ds => .cons d (decls ds)

def binds : List BindE2 → Binds2
  | [] => .nil
  | b :: bs => .cons b (binds bs)

def C₀ : Cx := ⟨[], [], [], elabFuel⟩

def check (M : ModE2) : Bool :=
  match elabM2 C₀ M with
  | some (x, e) => Tm.infer [] e == some x.tr
  | none => false

def fails (M : ModE2) : Bool := (elabM2 C₀ M).isNone

-- Layer 1's examples
def M₀ : ModE2 := .struct (binds [.typ "t" .int, .val "x" (.lit 3),
  .val "f" (.lam "y" (.path ["t"]) (.path ["y"]))])
#guard check M₀
def S₀ : SigE2 := .decls (decls [.typ "t", .val "x" (.path ["t"]),
  .val "f" (.arr (.path ["t"]) (.path ["t"]))]) none
#guard check (.seal M₀ S₀)
#guard fails (.seal M₀ (.decls (decls [.val "x" (.base "b")]) none))
def F₀ : ModE2 := .fct [] "X" S₀ (.struct (binds [.val "y" (.app (.path ["X", "f"]) (.path ["X", "x"]))]))
#guard check F₀
#guard check (.struct (binds [.module "F" F₀, .module "A" (.seal M₀ S₀), .include (.app ["F"] ["A"])]))

-- Row polymorphism: `fun [ρ # {get}] (X : sig val get : int ; ..ρ end) ⇒ X`
-- applied to a wider structure keeps the extra fields (exact remainder).
def idGet : ModE2 := .fct [("ρ", ["get"])] "X" (.decls (decls [.val "get" .int]) (some "ρ")) (.path ["X"])
#guard check idGet
def wide : ModE2 := .struct (binds [.val "get" (.lit 1), .val "flush" (.lit 2)])
#guard check (.struct (binds [.module "F" idGet, .module "A" wide, .module "B" (.app ["F"] ["A"]),
  .val "z" (.path ["B", "flush"])]))

-- Example 2: a functor that adds `flush` needs ρ # {get, flush}; an argument that already has
-- `flush` is rejected.
def addFlush : ModE2 := .fct [("ρ", ["get", "flush"])] "X" (.decls (decls [.val "get" .int]) (some "ρ"))
  (.struct (binds [.include (.path ["X"])]))
-- (`include X` brings the open structure; `val flush` then needs ρ # {flush})
def addFlush' : ModE2 := .fct [("ρ", ["get", "flush"])] "X" (.decls (decls [.val "get" .int]) (some "ρ"))
  (.struct (binds [.include (.path ["X"]), .val "flush" (.lit 0)]))
#guard check addFlush'
-- the same functor with too weak a lacks constraint is rejected
#guard fails (.fct [("ρ", ["get"])] "X" (.decls (decls [.val "get" .int]) (some "ρ"))
  (.struct (binds [.include (.path ["X"]), .val "flush" (.lit 0)])))
-- applied to an argument without flush: fine; with flush: rejected (Example 2)
#guard check (.struct (binds [.module "F" addFlush', .module "A" (.struct (binds [.val "get" (.lit 1),
  .val "size" (.lit 2)])), .module "B" (.app ["F"] ["A"]), .val "s" (.path ["B", "size"])]))
#guard fails (.struct (binds [.module "F" addFlush', .module "A" wide, .module "B" (.app ["F"] ["A"])]))

-- A functor whose result mentions the remainder: `fun [ρ # {a}] (X : sig val a : int ; ..ρ end) ⇒
-- struct module Y = X ; val b = X.a end`; the remainder is reachable through `Y`.
def keep : ModE2 := .fct [("ρ", ["a"])] "X" (.decls (decls [.val "a" .int]) (some "ρ"))
  (.struct (binds [.module "Y" (.path ["X"]), .val "b" (.path ["X", "a"])]))
#guard check keep
#guard check (.struct (binds [.module "F" keep,
  .module "A" (.struct (binds [.val "a" (.lit 1), .val "c" (.lit 2)])),
  .module "R" (.app ["F"] ["A"]), .val "w" (.path ["R", "Y", "c"])]))
-- the argument must have `a`
#guard fails (.struct (binds [.module "F" keep, .module "A" (.struct (binds [.val "c" (.lit 2)])),
  .module "R" (.app ["F"] ["A"])]))

-- Sealing into an open signature is not expressible without a header row; sealing to a
-- narrower closed signature drops fields.
#guard check (.seal wide (.decls (decls [.val "get" .int]) none))

-- module operations (Layer 1's examples)
def M₁ : ModE2 := .struct (binds [.val "z" (.lit 1)])
#guard check (.ext M₀ M₁)
#guard fails (.ext M₀ M₀)
#guard check (.remove M₀ ["x"])
#guard check (.over M₀ (.struct (binds [.val "x" (.lit 4), .val "w" (.lit 5)])))
#guard check (.with_ (.seal M₀ S₀) (binds [.val "g" (.app (.path ["f"]) (.path ["x"]))]))
#guard check (.remove (.struct (binds [.module "A" M₀, .val "v" (.lit 0)])) ["A", "f"])
#guard check (.seal (.ext M₀ M₁) (.remove (.ext S₀ (.decls (decls [.val "z" .int]) none)) ["f"]))

-- module operations on open structures, inside a row-polymorphic functor
def openOps : ModE2 := .fct [("ρ", ["a", "b"])] "X" (.decls (decls [.val "a" .int]) (some "ρ"))
  (.struct (binds [
    .module "E" (.ext (.path ["X"]) (.struct (binds [.val "b" (.lit 1)]))),
    .module "O" (.over (.path ["X"]) (.struct (binds [.val "a" (.lit 2), .val "b" (.lit 3)]))),
    .module "W" (.with_ (.path ["X"]) (binds [.val "b" (.path ["a"])])),
    .module "R" (.remove (.path ["E"]) ["b"])]))
#guard check openOps
-- removing a label that could only be in the tail is an error (L5)
#guard fails (.fct [("ρ", ["a"])] "X" (.decls (decls [.val "a" .int]) (some "ρ"))
  (.remove (.path ["X"]) ["c"]))

-- signature `with`
#guard check (.seal M₀ (.with_ S₀ (decls [.val "x" .int])))
-- `with type t = int` leaves the binder of the old `t` unused; `nf` drops it and sorts the fields:
-- `sig type t ; val x : t ; val f : t → t end with type t = int ; val x : int ; val f : int → int`
#guard (elabS2 C₀ (.with_ S₀ (decls [.typEq "t" .int, .val "x" .int,
    .val "f" (.arr .int .int)]))).map Sig2.sig ==
  some (.sig (.ex [] (.str (Row2.ofFlat [("f", .val (.arr .int .int)), ("t", .typ .int),
    ("x", .val .int)] none))))

-- unrooted type variables: `S₀ − t` is `∃α. {x : [α], f : [α → α]}` (α no longer a component);
-- sealing and application unify α (here `int → int`, which D8's `int` default would miss)
def S₀t : SigE2 := .remove S₀ ["t"]
def Mu : ModE2 := .struct (binds [.val "x" (.lam "y" .int (.path ["y"])),
  .val "f" (.lam "z" (.arr .int .int) (.path ["z"]))])
#guard check (.seal Mu S₀t)
#guard check (.seal M₀ S₀t)
#guard fails (.seal (.struct (binds [.val "x" (.lit 1), .val "f" (.lam "z" (.arr .int .int) (.path ["z"]))])) S₀t)
def F₁ : ModE2 := .fct [] "X" S₀t (.struct (binds [.val "y" (.app (.path ["X", "f"]) (.path ["X", "x"]))]))
#guard check (.struct (binds [.module "F" F₁, .module "A" Mu, .module "B" (.app ["F"] ["A"])]))

-- signature `where type`: `S₀ where type t = int` is transparent (no binders, `t = int`); the
-- binder is dropped, binder and field order kept (2026-12-17, as F-ing)
#guard (elabS2 C₀ (.whereType S₀ ["t"] .int)).map Sig2.sig ==
  some (.sig (.ex [] (.str (Row2.ofFlat [("t", .typ .int), ("x", .val .int),
    ("f", .val (.arr .int .int))] none))))
#guard check (.seal M₀ (.whereType S₀ ["t"] .int))
-- clients see `t = int` through it, but not through `S₀`
#guard check (.struct (binds [.module "S" (.seal M₀ (.whereType S₀ ["t"] .int)),
  .val "y" (.app (.path ["S", "f"]) (.lit 1))]))
#guard fails (.struct (binds [.module "S" (.seal M₀ S₀),
  .val "y" (.app (.path ["S", "f"]) (.lit 1))]))
-- the refinement must hold of the module
#guard fails (.seal M₀ (.whereType S₀ ["t"] (.base "b")))
-- `where type` needs an abstract type component
#guard (elabS2 C₀ (.whereType (.whereType S₀ ["t"] .int) ["t"] .int)).isNone
#guard (elabS2 C₀ (.whereType S₀ ["x"] .int)).isNone
-- with a row binder in front: `sig type t ; row r ; val x : t end where type t = int`
-- keeps the abstract row and makes `x : int`
#guard (elabS2 C₀ (.whereType (.decls (decls [.typ "t", .rowAbs "r" { lacks := [] }, .val "x" (.path ["t"])])
    none) ["t"] .int)).map Sig2.sig ==
  some (.sig (.ex [.row ⟨[], 0⟩] (.str (Row2.ofFlat [("t", .typ .int), ("r", .rcomp (.tail (.var 0))),
    ("x", .val .int)] none))))

-- signature join: `sig type t ; val x : t end \\/ sig type u ; val x : u ; val y : int end`
-- unifies t and u; M₀ (t = int, x : int) seals against it only with y
def J₁ : SigE2 := .decls (decls [.typ "t", .val "x" (.path ["t"])]) none
def J₂ : SigE2 := .decls (decls [.typ "u", .val "x" (.path ["u"]), .val "y" .int]) none
#guard check (.seal (.struct (binds [.typ "t" .int, .typ "u" .int, .val "x" (.lit 1), .val "y" (.lit 2)]))
  (.join J₁ J₂))
#guard fails (.seal (.struct (binds [.typ "t" .int, .typ "u" .int, .val "x" (.lit 1)])) (.join J₁ J₂))
-- shared `[= Ξ]` components are compared by normal form: field order does not matter
#guard (elabS2 C₀ (.join
    (.decls (decls [.sig "S" (.decls (decls [.val "a" .int, .val "b" .int]) none)]) none)
    (.decls (decls [.sig "S" (.decls (decls [.val "b" .int, .val "a" .int]) none)]) none))).isSome
#guard (elabS2 C₀ (.join
    (.decls (decls [.sig "S" (.decls (decls [.val "a" .int]) none)]) none)
    (.decls (decls [.sig "S" (.decls (decls [.val "a" .int, .val "b" .int]) none)]) none))).isNone
-- shared `[= Ξ]` components drive unification (as in Layer 1): `t` and `u` are identified
#guard (elabS2 C₀ (.join
    (.decls (decls [.typ "t", .sig "S" (.decls (decls [.val "x" (.path ["t"])]) none)]) none)
    (.decls (decls [.typ "u", .sig "S" (.decls (decls [.val "x" (.path ["u"])]) none)]) none))).isSome
-- conflicting components: no join
#guard fails (.seal M₀ (.join (.decls (decls [.val "x" .int]) none)
  (.decls (decls [.val "x" (.base "b")]) none)))
-- the same rigid tail on both sides: `sig val a : int ; ..ρ end \\/ sig val b : int ; ..ρ end`
-- needs ρ # {a, b}
#guard check (.fct [("ρ", ["a", "b"])] "X" (.join (.decls (decls [.val "a" .int]) (some "ρ"))
  (.decls (decls [.val "b" .int]) (some "ρ"))) (.path ["X"]))
#guard fails (.fct [("ρ", ["a"])] "X" (.join (.decls (decls [.val "a" .int]) (some "ρ"))
  (.decls (decls [.val "b" .int]) (some "ρ"))) (.path ["X"]))

/-! ## Stage 2b: abstract rows (`layer2.md` §7, Example 6) -/

def handler : TyE := .arr .int .int
def serveD : DeclE2 := .val "serve" handler
/-- `sig val serve : req → resp ; ..t end` -/
def withServe (t : String) : SigE2 := .decls (decls [serveD]) (some t)

/-- `signature SERVER = sig row internal # {serve} ; module H : sig val serve ; ..internal end ;
functor Register (X : sig val serve ; ..internal end) : sig end end` -/
def SERVER : SigE2 := .decls (decls [.rowAbs "internal" ["serve"],
  .module "H" (withServe "internal"),
  .module "Register" (.fct [] "X" (withServe "internal") (.decls .nil none))]) none

def internals : SigE2 := .decls (decls [.val "metrics" .int, .val "trace" .int]) none
/-- A client's middleware: `fun [σ # {serve}] (X : sig val serve ; ..σ end) ⇒ X`. -/
def Timed : ModE2 := .fct [("σ", ["serve"])] "X" (withServe "σ") (.path ["X"])

-- the signature elaborates to `∃ρ # {serve}. {H : {serve, ..ρ}, Register : …, internal : [= ..ρ]}`
#guard (elabS2 C₀ SERVER).isSome
#guard check (.struct (binds [.row "r" internals]))
/-- The library: its row `internal` is `{metrics : int, trace : int}`. -/
def Impl : ModE2 := .struct (binds [
  .row "internal" internals,
  .module "H" (.struct (binds [.val "serve" (.lam "r" .int (.path ["r"])),
    .val "metrics" (.lit 1), .val "trace" (.lit 2)])),
  .module "Register" (.fct [] "X" (.decls (decls [serveD, .val "metrics" .int, .val "trace" .int]) none)
    (.struct .nil))])
#guard check Impl
-- sealing finds ρ at the component root `internal`
#guard check (.seal Impl SERVER)

/-- `module S = Impl :> SERVER ; module Timed = … ; module T = Timed S.H` -/
def client (rest : List BindE2) : ModE2 := .struct (binds ([.module "S" (.seal Impl SERVER),
  .module "Timed" Timed, .module "T" (.app ["Timed"] ["S", "H"])] ++ rest))
-- σ := ρ (the exact remainder of S.H is the abstract row); the library gets its internals back
#guard check (client [.module "U" (.app ["S", "Register"] ["T"])])
-- `T.metrics` is rejected: ρ is abstract
#guard fails (client [.val "m" (.path ["T", "metrics"])])
-- `T + struct val metrics = … end` is rejected: ρ is not known to lack `metrics`
#guard fails (client [.module "V" (.ext (.path ["T"]) (.struct (binds [.val "metrics" (.lit 0)])))])
-- handlers cannot be forged: `{serve}` is not `{serve, ..ρ}`
#guard fails (client [.module "F" (.struct (binds [.val "serve" (.lam "r" .int (.path ["r"]))])),
  .module "U" (.app ["S", "Register"] ["F"])])

-- `SERVER where row internal = sig val metrics : int ; val trace : int end` is transparent:
-- `{H : {metrics, serve, trace}, Register : …, internal : [= {metrics, trace}]}`, no binders
#guard (elabS2 C₀ (.whereRow SERVER ["internal"] internals)).map (fun x => match x with
  | .ex ks _ => ks.length) == some 0
#guard check (.seal Impl (.whereRow SERVER ["internal"] internals))
-- … and then clients may read the internals
#guard check (.struct (binds [.module "S" (.seal Impl (.whereRow SERVER ["internal"] internals)),
  .val "m" (.path ["S", "H", "metrics"])]))
-- the row must lack what the abstract row lacks (`serve`)
#guard (elabS2 C₀ (.whereRow SERVER ["internal"]
  (.decls (decls [serveD]) none))).isNone
-- `where row` needs an abstract row component
#guard (elabS2 C₀ (.whereRow (.whereRow SERVER ["internal"] internals) ["internal"]
  internals)).isNone

-- `row r = S` in a signature: a manifest row component
#guard check (.seal (.struct (binds [.row "r" internals])) (.decls (decls [.rowEq "r" internals]) none))
#guard fails (.seal (.struct (binds [.row "r" internals]))
  (.decls (decls [.rowEq "r" (.decls (decls [.val "metrics" .int]) none)]) none))

-- signature join with row sharing (C8): two views of the hidden row become one shared row
def VIEW (l : Label) : SigE2 := .decls (decls [.rowAbs "internal" ["serve"],
  .module "H" (withServe "internal"),
  .module l (.fct [] "X" (withServe "internal") (.decls .nil none))]) none
#guard (elabS2 C₀ (.join (VIEW "Register") (VIEW "Unregister"))).map (fun x => match x with
  | .ex ks _ => ks.length) == some 1
#guard check (.seal Impl (.join SERVER (VIEW "Register")))

-- removing components: a hidden row that no longer occurs is collected, one that still occurs
-- without a root is an error (C6)
def binders (M : ModE2) : Option Nat :=
  (elabM2 C₀ M).map fun (x, _) => match x with | .ex ks _ => ks.length
def S' : ModE2 := .seal Impl SERVER
-- − Register, − internal: ρ is still rooted at `H`
#guard check (.remove (.remove S' ["Register"]) ["internal"])
#guard binders (.remove (.remove S' ["Register"]) ["internal"]) == some 1
-- … − H: ρ no longer occurs, and its binder goes (the term is coerced)
#guard check (.remove (.remove (.remove S' ["Register"]) ["internal"]) ["H"])
#guard binders (.remove (.remove (.remove S' ["Register"]) ["internal"]) ["H"]) == some 0
-- − internal, − H: ρ still occurs in `Register`'s domain, without a root
#guard fails (.remove (.remove S' ["internal"]) ["H"])
-- the same on signatures
#guard (elabS2 C₀ (.remove (.remove (.remove SERVER ["Register"]) ["internal"]) ["H"])).map
  (fun x => match x with | .ex ks _ => ks.length) == some 0
#guard (elabS2 C₀ (.remove (.remove SERVER ["internal"]) ["H"])).isNone
-- override: the left operand's `H` hides the right's, and with it the right's hidden row
#guard check (.over (.struct (binds [.val "H" (.lit 0)])) (.remove (.remove S' ["Register"]) ["internal"]))
#guard binders (.over (.struct (binds [.val "H" (.lit 0)]))
  (.remove (.remove S' ["Register"]) ["internal"])) == some 0

-- generativity of abstract rows (C10): each application of a functor whose result hides a row
-- mints a fresh row. `Mk E` twice gives two hidden rows, and A's handlers are not B's.
def Mk : ModE2 := .fct [] "X" (.decls .nil none) (.seal Impl SERVER)
def two (rest : List BindE2) : ModE2 := .struct (binds ([.module "E" (.struct .nil),
  .module "Mk" Mk, .module "A" (.app ["Mk"] ["E"]), .module "B" (.app ["Mk"] ["E"])] ++ rest))
#guard check (two [])
#guard binders (two []) == some 2
#guard check (two [.module "U" (.app ["A", "Register"] ["A", "H"])])
#guard check (two [.module "U" (.app ["B", "Register"] ["B", "H"])])
#guard fails (two [.module "U" (.app ["A", "Register"] ["B", "H"])])

-- Undetermined applications are rejected (M1.3 step 1b). In `S − a`, the parameter `a` occurs
-- only in the domain of the nested functor `G`, so a polymorphic `G` fits every choice of `a`.
-- The codomain uses `a` (through `H = X.G`), so the application is rejected; with `val v : a`
-- in the domain it is determined and accepted.
def undetDom : SigE2 := .remove (.decls (decls [.typ "a",
  .module "G" (.fct [] "Y" (.decls (decls [.typEq "t" (.path ["a"])]) none) (.decls .nil none))]) none) ["a"]
def polyG : ModE2 := .struct (binds [.module "G" (.fct [] "Y" (.decls (decls [.typ "t"]) none)
  (.struct .nil))])
#guard check (.fct [] "X" undetDom (.struct (binds [.module "H" (.path ["X", "G"])])))
#guard fails (.struct (binds [.module "F" (.fct [] "X" undetDom
    (.struct (binds [.module "H" (.path ["X", "G"])]))),
  .module "A" polyG, .module "B" (.app ["F"] ["A"])]))
def detDom : SigE2 := .remove (.decls (decls [.typ "a", .val "v" (.path ["a"]),
  .module "G" (.fct [] "Y" (.decls (decls [.typEq "t" (.path ["a"])]) none) (.decls .nil none))]) none) ["a"]
#guard check (.struct (binds [.module "F" (.fct [] "X" detDom
    (.struct (binds [.module "H" (.path ["X", "G"])]))),
  .module "A" (.struct (binds [.val "v" (.lit 1), .module "G" (.fct [] "Y"
    (.decls (decls [.typ "t"]) none) (.struct .nil))])),
  .module "B" (.app ["F"] ["A"])]))
-- the codomain does not use `a`: accepted
#guard check (.struct (binds [.module "F" (.fct [] "X" undetDom (.struct .nil)),
  .module "A" polyG, .module "B" (.app ["F"] ["A"])]))

-- Shadowing collects unused binders (M1.3 step 3): the first `A`'s abstract row is dropped,
-- so the structure's signature is well-formed.
def rowSigA : SigE2 := .decls (decls [.rowAbs "r" ["a"]]) none
def rowModA : ModE2 := .struct (binds [.row "r" (.decls (decls [.val "b" .int]) none)])
def shadowA : ModE2 := .struct (binds [.module "A" (.seal rowModA rowSigA), .module "A" (.struct .nil)])
#guard check shadowA
#guard ((elabM2 C₀ shadowA).map fun (x, _) => x.wfB []) == some true
#guard ((elabM2 C₀ (.with_ (.seal rowModA (.decls (decls [.rowAbs "r" ["a"]]) none))
  (binds [.row "r" (.decls .nil none)]))).map fun (x, _) => x.wfB []) == some true

-- The reserved label `•` (nested tails in the translation) is rejected as a source label.
#guard fails (.struct (binds [.val "•" (.lit 1)]))
#guard (elabS2 C₀ (.decls (decls [.val "•" .int]) none)).isNone

-- Shadowing takes the later binding's value (fixed 2026-12-17: the record builder used to look
-- in the earlier structure first, so `struct val x = 1; val x = 2 end` had `x = 1`).
def lastBody : Tm → Tm
  | .unpack _ _ b => lastBody b
  | t => t
#guard match elabM2 C₀ (.struct (binds [.val "x" (.lit 1), .val "x" (.lit 2)])) with
  | some (_, e) => match lastBody e with
    | .pack _ (.rcons "x" (.proj (.var 0) "x") .rnil) _ => true
    | _ => false
  | none => false

end RowModules.Source2Tests
