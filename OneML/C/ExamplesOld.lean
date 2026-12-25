import OneML.C.Notation

/-! # OneML: the examples of `docs/1ml.md`, run through the checker

`ok`: accepted, and System F gives the generated term the translated type. `bad`: rejected.
The prototype's inference examples (`1ml/rows/cases.txt`) are not here, except annotated. -/

namespace OneML.C.Examples

open OneML.C OneML.C.Notation

/-! ## Modules as values -/

#guard Exp.ok oc!{ x = 1; r = {a = x; b = true}; y = r.a }
#guard Exp.ok oc!{ f = fun (x : int) => x; y : int = f 3 }
#guard Exp.ok oc!{ M = {type t = int; v = 3} :> {type t; v : t}; w : M.t = M.v }
#guard Exp.bad oc!{ M = {type t = int; v = 3} :> {type t; v : t}; w : int = M.v }
#guard Exp.bad oc!{ x = y }
#guard Exp.bad oc!{ f = fun (x : int) => x; y = f true }

/-- A module chosen at run time. -/
def choice := ocB!{
  type S = {type t; v : t; out : t -> int};
  A = {type t = int; v = 3; out = fun (x : t) => x};
  B = {type t = bool; v = true; out = fun (x : t) => if x then 1 else 0 : int} }
#guard Exp.ok (.rcd (choice.append ocB!{ M = if true then A else B : S; n : int = M.out M.v }))
#guard Exp.bad (.rcd (choice.append ocB!{ M = if true then A else B : S; n : int = M.out A.v }))

/-- Modules in a record, and a functor passed as an argument. -/
def higher := ocB!{
  type T = {type t; v : t};
  Id = fun (X : T) => X;
  Ap = fun (F : (X : T) -> T) => fun (X : T) => F X;
  M = Ap Id {type t = int; v = 1};
  r = {left = Id; right = M} }
#guard Exp.ok (.rcd higher)
#guard Exp.ok (.rcd (higher.append ocB!{ N = r.left r.right }))

/-- Functions are generative: two calls give different types. -/
def fresh := ocB!{
  F = fun (X : {}) => {type t = int; v = 1; eq = fun (x : t) => x} :> {type t; v : t; eq : t -> int};
  A = F {}; B = F {} }
#guard Exp.ok (.rcd (fresh.append ocB!{ n = A.eq A.v }))
#guard Exp.bad (.rcd (fresh.append ocB!{ n = A.eq B.v }))

-- The reserved label cannot be used, even in a program not written in this notation.
#guard Exp.bad (.rcd (.field "•" (.lit 1) .nil))

/-! ## Rests -/

#guard Exp.ok oc!{
  F = fun (X : {type t; v : t; ...}) => {include X; v = X.v};
  M = F {type t = int; v = 1; extra = true}; n : bool = M.extra; k : int = M.v }

-- Without a rest the extra field is lost.
#guard Exp.bad oc!{
  F = fun (X : {type t; v : t}) => X;
  M = F {type t = int; v = 1; extra = true}; n = M.extra }

/-- A rest may hold a functor or a polymorphic function. -/
def large := oc!{
  F = fun (X : {v : int; ... \ mk}) => {include X; mk = 1};
  M = F {v = 1; make = fun (X : {type t; v : t}) => X.v};
  n : int = M.make {type t = int; v = 7} }
#guard large.ok

/-- Two rests, kept apart. -/
def two := oc!{
  P = fun (X : {a : int; ...}) => fun (Y : {b : int; ...}) => {l = X; r = Y};
  Q = P {a = 1; x = 2}; m = Q {b = 3; y = true}; n : int = m.l.x; k : bool = m.r.y }
#guard two.ok

/-- A rest inside a component. -/
def inner := oc!{
  F = fun (X : {A : {v : int; ...}; B : {v : int; ...}; ...}) => {include X; A = X.B};
  m = F {A = {v = 1; w = 2}; B = {v = 3; z = 4}; C = true}; n : int = m.A.z; k : bool = m.C }
#guard inner.ok

/-! ## Middleware -/

def mw := ocB!{
  type SERVER = {serve : int -> int; ...};
  type MW = (X : {serve : int -> int; ...}) -> {serve : int -> int; ...X};
  Log : MW = fun (X : {serve : int -> int; ...}) => {include X; serve = fun (r : int) => X.serve (X.serve r)};
  Compose = fun (F : MW) => fun (G : MW) => fun (X : {serve : int -> int; ...}) =>
    let Y = G X in F Y;
  Http = {type conn = int; serve = fun (r : int) => r; metrics = 5; Fn = fun (X : {type t; v : t}) => X.v} }

#guard Exp.ok (.rcd mw)
#guard Exp.ok (.rcd (mw.append ocB!{ S = Log (Log Http); b : S.conn = S.metrics }))
#guard Exp.ok (.rcd (mw.append ocB!{
  C2 : MW -> MW -> MW = Compose; LL = C2 Log Log; S = LL Http;
  b : S.conn = S.metrics; c : int = S.Fn {type t = int; v = 1} }))
#guard Exp.ok (.rcd (mw.append ocB!{ S : SERVER = Log Http; n = S.serve 1 }))

-- Losing the other components is not a middleware.
#guard Exp.bad (.rcd (mw.append ocB!{
  Bad : MW = fun (X : {serve : int -> int; ...}) => {serve = X.serve} }))

/-- Nor is adding one, but that has a type of its own. -/
def counted := ocB!{
  Counted : (X : {serve : int -> int; ... \ count}) -> {serve : int -> int; count : int; ...X} =
    fun (X : {serve : int -> int; ... \ count}) => {include X; count = 0} }
#guard Exp.ok (.rcd ((mw.append counted).append ocB!{ S = Counted Http; T = Counted S; n : int = T.metrics }))
#guard Exp.bad (.rcd ((mw.append counted).append ocB!{ C : MW = Counted }))

/-! ## The four rules of the note -/

-- 1. A field the rest must not contain is dropped.
#guard Exp.ok (.rcd (counted.append ocB!{
  S = Counted {serve = fun (r : int) => r; count = true; z = 5}; n : int = S.count; k : int = S.z }))

-- 2. A functor whose signature has a rest cannot be part of a rest.
#guard Exp.bad oc!{
  F = fun (X : {v : int; ...}) => X; M = F {v = 1; g = fun (X : {a : int; ...}) => X} }

-- 3. A type that mentions a rest is large, so `type u` cannot hide it.
#guard Exp.ok oc!{ F = fun (X : {v : int; ...}) => {type u = {v : int; ...X}} }
#guard Exp.bad oc!{ F = fun (X : {v : int; ...}) => {type u = {v : int; ...X}} :> {type u} }
#guard Exp.ok oc!{ F = fun (X : {type t; v : t; ...}) => {type u = X.t; x = X.v} :> {type u; x : u} }

-- 4. `include` of something with a rest.
#guard Exp.ok oc!{ F = fun (X : {v : int; ... \ w}) => {include X; w = X.v} }
#guard Exp.bad oc!{ F = fun (X : {v : int; ...}) => {include X; w = 1} }
#guard Exp.bad oc!{ F = fun (X : {v : int; ...}) => {w = 1; include X} }
#guard Exp.ok oc!{ F = fun (X : {v : int; ... \ w}) => {w = 1; include X} }
#guard Exp.bad oc!{
  F = fun (X : {a : int; ...}) => fun (Y : {b : int; ...}) => {include X; include Y} }

#guard Exp.ok oc!{
  F = fun (X : {a : int; ... \ b}) => fun (Y : {b : int}) => {include X; include Y} }

/-! ## Limits -/

/-- One rest cannot stand for modules with different abstract types. -/
def twoTypes := ocB!{
  type U = {type t; v : t; q : int};
  A = {type t = int; v = 3; q = 1} :> U;
  B = {type t = int; v = 4; q = 1} :> U;
  F = fun (X : {q : int; ...}) => fun (Y : {q : int; ...X}) => Y;
  G = F A }
#guard Exp.ok (.rcd (twoTypes.append ocB!{ m = G A }))
#guard Exp.bad (.rcd (twoTypes.append ocB!{ m = G B }))

/-- `A` can be used as `B`, and `B` as `C`, but the checker misses `A` as `C`: it takes everything
left over, although taking less would do. The rules allow it (`misses_AC`). -/
def misses := ocB!{
  type A = (X : {...}) -> (Y : {...X}) -> int;
  type B = (X : {a : int}) -> (Y : {a : int}) -> int;
  type C = (X : {a : int; b : int}) -> (Y : {a : int}) -> int }
#guard Exp.ok (.rcd (misses.append ocB!{ f = fun (g : A) => (g : B) }))
#guard Exp.ok (.rcd (misses.append ocB!{ f = fun (g : B) => (g : C) }))
#guard Exp.ok (.rcd (misses.append ocB!{ f = fun (g : A) => ((g : B) : C) }))
#guard Exp.bad (.rcd (misses.append ocB!{ f = fun (g : A) => (g : C) }))

/-- `(= F)` alone is not a type, as in 1ML: the type must be written down. If it could be left out, nothing
would say here what the type hidden by `F` is. -/
def hidden := ocB!{ F = fun (x : {}) => let M = {type t = int; v = 1} :> {type t; v : int} in M.v }
#guard Exp.ok (.rcd (hidden.append ocB!{ G : (= F : {} -> int) = F }))

end OneML.C.Examples
