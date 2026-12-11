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

def C₀ : Cx := ⟨[], [], []⟩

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

end RowModules.Source2Tests
