import OneML.Notation
import OneML.ML1Agree

/-! # OneML: examples with type constructors and pure functions

`ok`: accepted, and the target gives the generated term the expected type. `bad`: rejected. -/

namespace OneML.Examples

open OneML OneML.Notation

/-! ## Constructors -/

/-- Church lists, hidden. -/
def lists := onemlB!{
  type LIST = {
    type list a;
    nil : (a : type) => list a;
    cons : (a : type) => a -> list a -> list a;
    fold : (a : type) => (b : type) => list a -> b -> (a -> b -> b) -> b };
  L = {
    type list a = (b : type) -> b -> (a -> b -> b) -> b;
    nil = fun (a : type) => fun (b : type) => fun (n : b) => fun (c : a -> b -> b) => n;
    cons = fun (a : type) => fun (x : a) => fun (xs : list a) =>
      fun (b : type) => fun (n : b) => fun (c : a -> b -> b) => let ys = xs b n c in c x ys;
    fold = fun (a : type) => fun (b : type) => fun (xs : list a) => fun (n : b) => fun (c : a -> b -> b) => xs b n c } }
-- polymorphic functions are large, so they cannot stand for a hidden type, as in 1ML
#guard Exp.ok (.rcd lists)
#guard Exp.bad (.rcd (lists.append onemlB!{ List = L :> LIST }))

/-- A small representation can be hidden. -/
def box := onemlB!{
  type BOX = {type box a; one : (a : type) => a -> box a; get : (a : type) => box a -> a};
  Box :> BOX = {type box a = {item : a}; one = fun (a : type) => fun (x : a) => {item = x};
    get = fun (a : type) => fun (b : box a) => b.item} }
#guard Exp.ok (.rcd (box.append onemlB!{ b : Box.box int = Box.one (type int) 3; n : int = Box.get (type int) b }))
#guard Exp.bad (.rcd (box.append onemlB!{ b = Box.one (type int) 3; n = b.item }))
#guard Exp.bad (.rcd (box.append onemlB!{ b : Box.box bool = Box.one (type int) 3 }))

-- several parameters, partial application, and the order of fields in an argument does not matter
#guard Exp.ok oneml!{
  M = {type map k v = {key : k; val : v}; mk = fun (k : type) => fun (v : type) => fun (x : k) => fun (y : v) => {key = x; val = y}}
    :> {type map k v; mk : (k : type) => (v : type) => k -> v -> map k v};
  type intmap v = M.map int v;
  m : intmap bool = M.mk (type int) (type bool) 1 true }
#guard Exp.ok (.rcd (box.append onemlB!{
  f = fun (x : Box.box {a : int; b : bool}) => x; g = fun (y : Box.box {b : bool; a : int}) => f y }))

/-! ## Functors over constructors -/

def monad := onemlB!{
  type MONAD = {type m a; ret : (a : type) => a -> m a; bind : (a : type) => (b : type) => m a -> (a -> m b) -> m b};
  Id : MONAD = {type m a = a; ret = fun (a : type) => fun (x : a) => x;
    bind = fun (a : type) => fun (b : type) => fun (x : a) => fun (f : a -> b) => f x};
  Twice = fun (M : MONAD) => {
    twice = fun (a : type) => fun (x : M.m a) => fun (f : a -> M.m a) =>
      M.bind a a x (fun (y : a) => let z = f y in M.bind a a z f) };
  T = Twice Id }
#guard Exp.ok (.rcd (monad.append onemlB!{ n : int = T.twice (type int) 1 (fun (x : int) => x) }))

/-! ## Applicative functors -/

/-- `Set` is pure: applied twice to modules with the same `t`, it gives the same `set`. -/
def set := onemlB!{
  type SET = (E : {type t; eq : t -> t -> bool; ... \ set, empty, add}) =>
    {type set; empty : set; add : E.t -> set -> set; ...E};
  Set :> SET = fun (E : {type t; eq : t -> t -> bool; ... \ set, empty, add}) =>
    {include E; type set = E.t -> bool; empty = fun (x : E.t) => false;
      add = fun (x : E.t) => fun (s : set) => fun (y : E.t) => if E.eq x y then true else s y : bool};
  I = {type t = int; eq = fun (x : int) => fun (y : int) => true; tag = 7};
  A = Set I; B = Set {include I; more = true} }
#guard Exp.ok (.rcd (set.append onemlB!{ s : A.set = B.add 3 A.empty; n : int = A.tag; b : bool = B.more }))
-- different element types give different sets
#guard Exp.bad (.rcd (set.append onemlB!{
  C = Set {type t = bool; eq = fun (x : bool) => fun (y : bool) => true}; s : A.set = C.empty }))
-- a pure functor's result may hold functors and polymorphic functions, through the rest
#guard Exp.ok (.rcd (set.append onemlB!{ D = Set {include I; id = fun (a : type) => fun (x : a) => x}; n : int = D.id (type int) 3 }))

/-- The same functor with an impure type gives a new `set` each time. -/
def freshSet := onemlB!{
  F = fun (X : {type t}) => {type set = X.t -> bool; empty = fun (x : X.t) => false} :> {type set; empty : set};
  A = F {type t = int}; B = F {type t = int} }
#guard Exp.ok (.rcd (freshSet.append onemlB!{ s : A.set = A.empty }))
#guard Exp.bad (.rcd (freshSet.append onemlB!{ s : A.set = B.empty }))

-- a pure function may be used as an impure one, not the other way round
#guard Exp.ok oneml!{ f = fun (x : int) => x; g : int -> int = f }
#guard Exp.ok oneml!{ f = fun (x : int) => x; g : int => int = f }
#guard Exp.bad oneml!{ f = fun (x : int) => ({type t = int; v = x} :> {type t; v : int}); g : int => {v : int} = f }

/-! ## What a pure functor can hide -/

-- the hidden type may use the argument's types, whatever its rest
#guard Exp.ok oneml!{
  F = (fun (X : {type t; v : t; ...}) => {type u = X.t; w = X.v}) :>
    ((X : {type t; v : t; ...}) => {type u; w : u});
  A = F {type t = int; v = 1; x = 1}; B = F {type t = int; v = 2; f = fun (a : type) => fun (y : a) => y};
  c : A.u = B.w }
-- but not the rest
#guard Exp.bad oneml!{
  F = (fun (X : {v : int; ...}) => {type u = {v : int; ...X}}) :> ((X : {v : int; ...}) => {type u}) }
-- nor a constructor the functor takes; an impure functor can do that
#guard Exp.bad oneml!{
  F = (fun (M : {type m a}) => {type t a = M.m (M.m a)}) :> ((M : {type m a}) => {type t a}) }
#guard Exp.ok oneml!{
  F = fun (M : {type m a}) => {type t a = M.m (M.m a)} :> {type t a} }
-- and a rest cannot be hidden
#guard Exp.bad oneml!{ type P = (X : {v : int; ...}) => {v : int; ...} }
#guard Exp.ok oneml!{ type P = (X : {v : int; ...}) => {v : int; ...X} }

/-! ## How hidden types are found -/

-- `s` depends on `u`, and its functor takes a value of the hidden `t`, found first
#guard Exp.ok oneml!{
  M = {type t = int; v = 1; F = fun (X : {type u; x : int}) => {type s = {a : X.u; b : int}}} :>
    {type t; v : t; F : (X : {type u; x : t}) => {type s}};
  A = M.F {type u = bool; x = M.v} }
-- nested pure functions: `s` depends on both arguments
#guard Exp.ok oneml!{
  M = {F = fun (a : type) => fun (b : type) => {type s = a -> b}} :> {F : (a : type) => (b : type) => {type s}};
  A = M.F (type int); B = A (type bool); C = A (type bool); f = fun (x : B.s) => x; g = fun (y : C.s) => f y }
#guard Exp.bad oneml!{
  M = {F = fun (a : type) => fun (b : type) => {type s = a -> b}} :> {F : (a : type) => (b : type) => {type s}};
  A = M.F (type int); B = A (type bool); C = A (type int); f = fun (x : B.s) => x; g = fun (y : C.s) => f y }
-- `s` is not a component of `F`'s result until its rest is filled in
#guard Exp.ok oneml!{
  F = fun (X : {type t; ...}) => X;
  G = F :> ((Y : {type t; type s; v : s}) => {type s}) }
-- two hidden types, the second a constructor over a type built from the first
#guard Exp.ok oneml!{
  M = {type t = int; type p a = {l : a; r : t}; mk = fun (a : type) => fun (x : a) => {l = x; r = 1}} :>
    {type t; type p a; mk : (a : type) => a -> p a};
  x : M.p (M.p bool) = M.mk (M.p (type bool)) (M.mk (type bool) true) }

-- a hidden type may be large and used often: the signature grows when it is filled in
#guard Exp.ok oneml!{
  type A = {a : int; b : int; c : int; d : int; e : int; f : int; g : int; h : int};
  M = {type a = A; f = fun (x : {}) => {type t = int}} :>
    {type a; f : (x : {p : a; q : a; r : a; s : a; u : a}) => {type t}} }
-- the two sides bind different variables (`e`, `d` and `t`), and `z` is outside both
#guard Exp.ok oneml!{
  f = fun (Z : {type z}) => {
    g = fun (X : {F : (p : {type q = Z.z}) => {type t}}) => 1;
    h : ({type e; type d; F : (p : {type q}) => {type t = {k : p.q}}}) -> int = g } }

/-- `f`'s result has a hidden type that nothing names. -/
def unnamed := onemlB!{
  M = {v = 1; f = fun (x : {}) => let P = {type t = int; w = 2} :> {type t; w : t} in P.w} }
-- it can still be part of a rest
#guard Exp.ok (.rcd (unnamed.append onemlB!{ F = fun (X : {v : int; ...}) => X.v; n = F M }))
#guard Exp.ok (.rcd (unnamed.append onemlB!{ N : {...M} = M }))

-- so a hidden type is the same whatever constructor is passed; in 1ML it depends on it (`Any` in `ML1.lean`)
#guard Exp.ok oneml!{
  F = (fun (M : {type m a}) => {type t = int; v = 1}) :> ((M : {type m a}) => {type t; v : t});
  A = F {type m a = a}; B = F {type m a = {x : a}}; s : A.t = B.v }
#guard Exp.bad oneml!{
  F = (fun (M : {type m}) => {type t = int; v = 1}) :> ((M : {type m}) => {type t; v : t});
  A = F {type m = int}; B = F {type m = bool}; s : A.t = B.v }

/-! ## Programs of 1ML

`agrees_ml` applies to every program without rests, such as these. -/

example {η x} : (∃ t, elabE {} (.rcd box) = some ⟨η, x, t⟩) ↔ ML.E ML.Any {} (.rcd box) η x :=
  agrees_ml (by simp [box, Exp.Plain, Binds.Plain, Ty.Plain, Decs.Plain, Exp.app', Exp.seal', Exp.let_, Binds.append])
example {η x} : (∃ t, elabE {} (.rcd monad) = some ⟨η, x, t⟩) ↔ ML.E ML.Any {} (.rcd monad) η x :=
  agrees_ml (by simp [monad, Exp.Plain, Binds.Plain, Ty.Plain, Decs.Plain, Exp.app', Exp.annot, Exp.let_, Binds.append])

/-! ## Types must be pure expressions, as in 1ML -/

#guard Exp.ok oneml!{ F = fun (a : type) => type {x : a}; y : F int = {x = 1} }
#guard Exp.bad (.rcd (onemlB!{ F = fun (x : int) => ({type t = int} :> {type t}); one = 1 }.append
  (.field "y" (.fn "z" (.path (.dot (.app "F" "one") "t")) (.var "z")) .nil)))

end OneML.Examples
