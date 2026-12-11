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
-- (including an open structure is E2b, so this functor body is rejected for now)
#guard fails addFlush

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

end RowModules.Source2Tests
