import OneML.Notation

/-! # OneML: examples with recursive types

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

end OneML.Examples
