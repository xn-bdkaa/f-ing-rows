import OneML.Notation

/-! # OneML: examples with recursive types, sums and recursive functions

`ok`: accepted, and the target gives the generated term the expected type. `bad`: rejected. -/

namespace OneML.Examples

open OneML OneML.Notation

/-! ## Recursive types -/

#guard Exp.ok oneml!{ type rec s a = {head : a; tail : {} -> s a};
  x = fun (y : s int) => let u = unroll y in u.head; z : s int -> int = x }
-- the parameters may change on the way
def swap := onemlB!{ type rec t a b = {l : a; r : b; swap : {} -> t b a};
  mk = fun (a : type) => fun (b : type) => fun (x : a) => fun (y : b) => fun (sw : {} -> t b a) =>
    roll {l = x; r = y; swap = sw} : t a b;
  f = fun (x : t int bool) => let u = unroll x in u.l;
  g = fun (x : t int bool) => let u = unroll x; w = unroll (u.swap {}) in w.l }
#guard Exp.ok (.rcd (swap.append onemlB!{ h : t int bool -> bool = g; k : t int bool -> int = f }))
#guard Exp.bad (.rcd (swap.append onemlB!{ h : t int bool -> int = g }))
-- a recursive type is not its unfolding
#guard Exp.bad oneml!{ type rec s = {head : int; tail : {} -> s};
  f = fun (x : {head : int; tail : {} -> s}) => x; g = fun (y : s) => f y }
-- but the order of fields does not matter
#guard Exp.ok oneml!{ type rec s = {b : int; a : {} -> s}; type rec r = {a : {} -> r; b : int};
  f = fun (x : s) => x; g = fun (y : r) => f y }
-- recursion through another recursive type
#guard Exp.ok oneml!{ type rec st a = {head : a; tail : {} -> st a}; type rec rose = {v : int; kids : st rose};
  f = fun (r : rose) => let u = unroll r; k = unroll u.kids; h = unroll k.head in h.v; g : rose -> int = f }
-- the body must be small: nothing polymorphic, and no declared rest
#guard Exp.bad oneml!{ type rec s = {f : (a : type) -> s} }
#guard Exp.bad oneml!{ F = fun (X : {v : int; ...}) => {type rec s = {v : int; next : {} -> s; ...X}} }

/-! ## Hidden, also by pure functors -/

#guard Exp.ok oneml!{
  type rec s a = {head : a; tail : {} -> s a};
  M = {type st a = s a; hd = fun (a : type) => fun (x : st a) => let u = unroll x in u.head} :>
    {type st a; hd : (a : type) => st a -> a} }
def trees := onemlB!{
  F = (fun (E : {type t}) => {type rec tree = {v : E.t; l : {} -> tree; r : {} -> tree};
         root = fun (x : tree) => let u = unroll x in u.v}) :>
    ((E : {type t}) => {type tree; root : tree -> E.t});
  A = F {type t = int}; B = F {type t = int}; C = F {type t = bool} }
#guard Exp.ok (.rcd (trees.append onemlB!{ f = fun (x : A.tree) => B.root x }))
#guard Exp.bad (.rcd (trees.append onemlB!{ f = fun (x : A.tree) => C.root x }))

/-! ## Sums -/

-- fewer alternatives fit where more are expected, not the other way round
#guard Exp.ok oneml!{ type o = [none : {} | some : int]; x = inj some 3 : o;
  y : [some : int | none : {} | other : bool] = x }
#guard Exp.bad oneml!{ type o = [none : {} | some : int];
  f = fun (y : [some : int | none : {} | other : bool]) => let z : o = y in z }
#guard Exp.bad oneml!{ x = inj some 3 : [none : {}] }
-- every alternative needs a handler; others do no harm
#guard Exp.bad oneml!{ f = fun (x : [a : int | b : bool]) => case x of {a = fun (n : int) => n} : int }
#guard Exp.ok oneml!{ f = fun (x : [a : int | b : bool]) =>
  case x of {a = fun (n : int) => n; b = fun (c : bool) => 0; extra = 1} : int }
-- an alternative cannot hide a type
#guard Exp.bad oneml!{ type o = [a : {type t}] }

/-! ## Lists -/

def list := onemlB!{
  type rec list a = [nil : {} | cons : {head : a; tail : list a}];
  nil = fun (a : type) => roll (inj nil {} : [nil : {} | cons : {head : a; tail : list a}]) : list a;
  cons = fun (a : type) => fun (x : a) => fun (xs : list a) =>
    roll (inj cons {head = x; tail = xs} : [nil : {} | cons : {head : a; tail : list a}]) : list a;
  fold = fun (a : type) => fun (b : type) => fun (n : b) => fun (c : a -> b -> b) =>
    rec go (xs : list a) : b => case (unroll xs) of {nil = fun (u : {}) => n;
      cons = fun (p : {head : a; tail : list a}) => let r = go p.tail; k = c p.head in k r} : b }
#guard Exp.ok (.rcd list)
#guard Exp.ok (.rcd (list.append onemlB!{ xs = cons (type int) 1 (cons (type int) 2 (nil (type int)));
  n : int = fold (type int) (type int) 0 (fun (x : int) => fun (y : int) => y) xs }))
#guard Exp.bad (.rcd (list.append onemlB!{ xs : list bool = cons (type int) 1 (nil (type int)) }))

/-- The same, behind an interface that does not say how lists are made. -/
def lib := list.append onemlB!{
  type LIST = {type list a; nil : (a : type) => list a; cons : (a : type) => a -> list a -> list a;
    fold : (a : type) => (b : type) => b -> (a -> b -> b) -> list a -> b};
  List :> LIST = {type list a = list a; nil = nil; cons = cons; fold = fold} }
#guard Exp.ok (.rcd (lib.append onemlB!{ n : int = List.fold (type int) (type int) 0
  (fun (x : int) => fun (y : int) => x) (List.cons (type int) 7 (List.nil (type int))) }))
#guard Exp.bad (.rcd (lib.append onemlB!{ f = fun (xs : List.list int) => unroll xs }))

/-- A pure functor with a recursive type inside: its applications to one module agree. -/
def tset := onemlB!{
  Set = (fun (E : {type t; lt : t -> t -> bool}) => {
      type rec tree = [leaf : {} | node : {l : tree; v : E.t; r : tree}]; type set = tree;
      empty = roll (inj leaf {} : [leaf : {} | node : {l : tree; v : E.t; r : tree}]) : tree;
      mem = fun (x : E.t) => rec go (s : tree) : bool => case (unroll s) of {leaf = fun (u : {}) => false;
        node = fun (n : {l : tree; v : E.t; r : tree}) => let a = E.lt x n.v; b = E.lt n.v x in
          if a then go n.l else (if b then go n.r else true : bool) : bool} : bool}) :>
    ((E : {type t; lt : t -> t -> bool}) => {type set; empty : set; mem : E.t -> set -> bool});
  I = {type t = int; lt = fun (x : int) => fun (y : int) => true}; A = Set I; B = Set I }
#guard Exp.ok (.rcd (tset.append onemlB!{ b : bool = A.mem 3 B.empty }))

end OneML.Examples
