import OneML.Notation
import OneML.ML1Agree

/-! # OneML: the examples of `docs/1ml.md`, run through the checker

`ok`: accepted, and System F gives the generated term the translated type. `bad`: rejected.
The prototype's inference examples (`1ml/rows/cases.txt`) are not here, except annotated. -/

namespace OneML.Examples

open OneML OneML.Notation

/-! ## Modules as values -/

#guard Exp.ok oneml!{ x = 1; r = {a = x; b = true}; y = r.a }
#guard Exp.ok oneml!{ f = fun (x : int) => x; y : int = f 3 }
#guard Exp.ok oneml!{ M = {type t = int; v = 3} :> {type t; v : t}; w : M.t = M.v }
#guard Exp.bad oneml!{ M = {type t = int; v = 3} :> {type t; v : t}; w : int = M.v }
#guard Exp.bad oneml!{ x = y }
#guard Exp.bad oneml!{ f = fun (x : int) => x; y = f true }

/-- A module chosen at run time. -/
def choice := onemlB!{
  type S = {type t; v : t; out : t -> int};
  A = {type t = int; v = 3; out = fun (x : t) => x};
  B = {type t = bool; v = true; out = fun (x : t) => if x then 1 else 0 : int} }
#guard Exp.ok (.rcd (choice.append onemlB!{ M = if true then A else B : S; n : int = M.out M.v }))
#guard Exp.bad (.rcd (choice.append onemlB!{ M = if true then A else B : S; n : int = M.out A.v }))

/-- Modules in a record, and a functor passed as an argument. -/
def higher := onemlB!{
  type T = {type t; v : t};
  Id = fun (X : T) => X;
  Ap = fun (F : (X : T) -> T) => fun (X : T) => F X;
  M = Ap Id {type t = int; v = 1};
  r = {left = Id; right = M} }
#guard Exp.ok (.rcd higher)
#guard Exp.ok (.rcd (higher.append onemlB!{ N = r.left r.right }))

/-- Functions are generative: two calls give different types. -/
def fresh := onemlB!{
  F = fun (X : {}) => {type t = int; v = 1; eq = fun (x : t) => x} :> {type t; v : t; eq : t -> int};
  A = F {}; B = F {} }
#guard Exp.ok (.rcd (fresh.append onemlB!{ n = A.eq A.v }))
#guard Exp.bad (.rcd (fresh.append onemlB!{ n = A.eq B.v }))

-- The reserved label cannot be used, even in a program not written in this notation.
#guard Exp.bad (.rcd (.field "•" (.lit 1) .nil))

/-! ## Rests -/

#guard Exp.ok oneml!{
  F = fun (X : {type t; v : t; ...}) => {include X; v = X.v};
  M = F {type t = int; v = 1; extra = true}; n : bool = M.extra; k : int = M.v }

-- Without a rest the extra field is lost.
#guard Exp.bad oneml!{
  F = fun (X : {type t; v : t}) => X;
  M = F {type t = int; v = 1; extra = true}; n = M.extra }

/-- A rest may hold a functor or a polymorphic function. -/
def large := oneml!{
  F = fun (X : {v : int; ... \ mk}) => {include X; mk = 1};
  M = F {v = 1; make = fun (X : {type t; v : t}) => X.v};
  n : int = M.make {type t = int; v = 7} }
#guard large.ok

/-- Two rests, kept apart. -/
def two := oneml!{
  P = fun (X : {a : int; ...}) => fun (Y : {b : int; ...}) => {l = X; r = Y};
  Q = P {a = 1; x = 2}; m = Q {b = 3; y = true}; n : int = m.l.x; k : bool = m.r.y }
#guard two.ok

/-- A rest inside a component. -/
def inner := oneml!{
  F = fun (X : {A : {v : int; ...}; B : {v : int; ...}; ...}) => {include X; A = X.B};
  m = F {A = {v = 1; w = 2}; B = {v = 3; z = 4}; C = true}; n : int = m.A.z; k : bool = m.C }
#guard inner.ok

/-! ## Middleware -/

def mw := onemlB!{
  type SERVER = {serve : int -> int; ...};
  type MW = (X : {serve : int -> int; ...}) -> {serve : int -> int; ...X};
  Log : MW = fun (X : {serve : int -> int; ...}) => {include X; serve = fun (r : int) => X.serve (X.serve r)};
  Compose = fun (F : MW) => fun (G : MW) => fun (X : {serve : int -> int; ...}) =>
    let Y = G X in F Y;
  Http = {type conn = int; serve = fun (r : int) => r; metrics = 5; Fn = fun (X : {type t; v : t}) => X.v} }

#guard Exp.ok (.rcd mw)
#guard Exp.ok (.rcd (mw.append onemlB!{ S = Log (Log Http); b : S.conn = S.metrics }))
#guard Exp.ok (.rcd (mw.append onemlB!{
  C2 : MW -> MW -> MW = Compose; LL = C2 Log Log; S = LL Http;
  b : S.conn = S.metrics; c : int = S.Fn {type t = int; v = 1} }))
#guard Exp.ok (.rcd (mw.append onemlB!{ S : SERVER = Log Http; n = S.serve 1 }))

-- Losing the other components is not a middleware.
#guard Exp.bad (.rcd (mw.append onemlB!{
  Bad : MW = fun (X : {serve : int -> int; ...}) => {serve = X.serve} }))

/-- Nor is adding one, but that has a type of its own. -/
def counted := onemlB!{
  Counted : (X : {serve : int -> int; ... \ count}) -> {serve : int -> int; count : int; ...X} =
    fun (X : {serve : int -> int; ... \ count}) => {include X; count = 0} }
#guard Exp.ok (.rcd ((mw.append counted).append onemlB!{ S = Counted Http; T = Counted S; n : int = T.metrics }))
#guard Exp.bad (.rcd ((mw.append counted).append onemlB!{ C : MW = Counted }))

/-! ## The four rules of the note -/

-- 1. A field the rest must not contain is dropped.
#guard Exp.ok (.rcd (counted.append onemlB!{
  S = Counted {serve = fun (r : int) => r; count = true; z = 5}; n : int = S.count; k : int = S.z }))

-- 2. A functor whose signature has a rest cannot be part of a rest.
#guard Exp.bad oneml!{
  F = fun (X : {v : int; ...}) => X; M = F {v = 1; g = fun (X : {a : int; ...}) => X} }

-- 3. A type that mentions a rest is large, so `type u` cannot hide it.
#guard Exp.ok oneml!{ F = fun (X : {v : int; ...}) => {type u = {v : int; ...X}} }
#guard Exp.bad oneml!{ F = fun (X : {v : int; ...}) => {type u = {v : int; ...X}} :> {type u} }
#guard Exp.ok oneml!{ F = fun (X : {type t; v : t; ...}) => {type u = X.t; x = X.v} :> {type u; x : u} }

-- 4. `include` of something with a rest.
#guard Exp.ok oneml!{ F = fun (X : {v : int; ... \ w}) => {include X; w = X.v} }
#guard Exp.bad oneml!{ F = fun (X : {v : int; ...}) => {include X; w = 1} }
#guard Exp.bad oneml!{ F = fun (X : {v : int; ...}) => {w = 1; include X} }
#guard Exp.ok oneml!{ F = fun (X : {v : int; ... \ w}) => {w = 1; include X} }
#guard Exp.bad oneml!{
  F = fun (X : {a : int; ...}) => fun (Y : {b : int; ...}) => {include X; include Y} }

#guard Exp.ok oneml!{
  F = fun (X : {a : int; ... \ b}) => fun (Y : {b : int}) => {include X; include Y} }

/-! ## Limits -/

/-- One rest cannot stand for modules with different abstract types. -/
def twoTypes := onemlB!{
  type U = {type t; v : t; q : int};
  A = {type t = int; v = 3; q = 1} :> U;
  B = {type t = int; v = 4; q = 1} :> U;
  F = fun (X : {q : int; ...}) => fun (Y : {q : int; ...X}) => Y;
  G = F A }
#guard Exp.ok (.rcd (twoTypes.append onemlB!{ m = G A }))
#guard Exp.bad (.rcd (twoTypes.append onemlB!{ m = G B }))

/-- `A` can be used as `B`, and `B` as `C`, but the checker misses `A` as `C`: it takes everything
left over, although taking less would do. The rules allow it (`misses_AC`). -/
def misses := onemlB!{
  type A = (X : {...}) -> (Y : {...X}) -> int;
  type B = (X : {a : int}) -> (Y : {a : int}) -> int;
  type C = (X : {a : int; b : int}) -> (Y : {a : int}) -> int }
#guard Exp.ok (.rcd (misses.append onemlB!{ f = fun (g : A) => (g : B) }))
#guard Exp.ok (.rcd (misses.append onemlB!{ f = fun (g : B) => (g : C) }))
#guard Exp.ok (.rcd (misses.append onemlB!{ f = fun (g : A) => ((g : B) : C) }))
#guard Exp.bad (.rcd (misses.append onemlB!{ f = fun (g : A) => (g : C) }))

/-- `(= F)` is the type of `F` itself. If calling `F` hides a type that its result does not show, nothing says
what that type is when `F` is compared with it, and the checker does not guess. Such a type is not
explicit (`Expl` in `RestFree.lean`). -/
def hidden := onemlB!{ F = fun (x : {}) => let M = {type t = int; v = 1} :> {type t; v : int} in M.v }
#guard Exp.ok (.rcd (hidden.append onemlB!{ G : {} -> int = fun (x : {}) => 1 }))
#guard Exp.bad (.rcd (hidden.append onemlB!{ G : (= F) = F }))
#guard Exp.ok oneml!{ F = fun (x : {}) => {type t = int; v = 1} :> {type t; v : int}; G : (= F) = F }

/-! ## 1ML

`agrees_ml` applies to ordinary programs without rests: here, choosing a module at run time and passing
functors around. -/

example : (Exp.rcd (choice.append onemlB!{ M = if true then A else B : S; n : int = M.out M.v })).Simple := by
  simp [choice, Binds.append, Exp.let_, Exp.annot, Exp.app', Exp.ite', Exp.Simple, Binds.Simple, Ty.Simple,
    Decs.Simple, Exp.Static]
example : (Exp.rcd higher).Simple := by
  simp [higher, Binds.append, Exp.let_, Exp.app', Exp.Simple, Binds.Simple, Ty.Simple, Decs.Simple, Exp.Static]

/-- Not 1ML, but accepted here: a type taken from the result of a call. 1ML wants a pure expression. -/
def callType := onemlB!{ F = fun (x : int) => {type t = int}; one = 1 }
#guard Exp.ok (.rcd (callType.append
  (.field "y" (.annot (.lit 2) (.path (.dot (.app "F" "one") "t"))) .nil)))

/-- Not 1ML, but accepted here: `(= E)` for any expression. -/
def sameAs := oneml!{ x = 1; y : (= x) = 2 }
#guard sameAs.ok

/-! ## Why rests are plain

Lillibridge's loop, with a rest (as in `RowModules/TermLoop.lean`): `N ≤ M` leaves `{n : N}` for `ρ`, and
then asks `N ≤ M` again. Rule 2 stops it at the first step, because `N` binds a rest itself. -/

def _root_.OneML.STy.asRow : STy → Row
  | .str r => r
  | _ => .nil

def loopK : STy := .fn [] (.str (.cons "p" (.str (.tail (.var 0)))
  (.cons "q" (.str (.tail (.var 0))) .nil))) (.ex [] (.str .nil))
def loopN : STy := .fn [.row []] (.str (.cons "p" (.str (.tail (.var 0)))
  (.cons "q" (.str (.cons "n" loopK .nil)) .nil))) (.ex [] (.str .nil))
def loopW : Wits := ⟨fun _ => .int, fun _ => .nest (.cons "n" loopN .nil)⟩
def loopM : STy := loopK.subst (loopW.inst 1 0)

#guard (sub [] loopN loopM).isNone
-- the row that `N ≤ M` needs is found, and is not plain
#guard match loopM, loopN with
  | .fn _ d _, .fn _ d' _ => STy.findRow 0 [] d d' == some (loopW.row 0) && !(loopW.row 0).plain
  | _, _ => Bool.false
-- with that row filled in, the same question comes back
#guard match loopM, loopN with
  | .fn _ d _, .fn _ d' _ =>
      match d.asRow.access "q", (d'.subst (loopW.inst 1 0)).asRow.access "q" with
      | some (_, a), some (_, b) =>
          (a.asRow.access "n").map Prod.snd == some loopN && (b.asRow.access "n").map Prod.snd == some loopM
      | _, _ => Bool.false
  | _, _ => Bool.false

end OneML.Examples
