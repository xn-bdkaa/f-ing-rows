import OneML.Notation

/-! # OneML: programs with two typings and no best one (`docs/inference.md`)

Each program is given twice, with the two types that inference could choose for `x`. Both are accepted, and neither
allows what the other does. -/

namespace OneML.Examples

open OneML OneML.Notation

/-! ## 1. A function on records, as an argument (`no_best_type`) -/

def viaH := onemlB!{ h = fun (k : {b : int} -> int) => k {b = 1};
  k0 = fun (r : {}) => 1; k1 = fun (r : {b : int}) => r.b }
def both0 := viaH.append onemlB!{ both = fun (x : {} -> int) => {y = h x; z = x} }
def both1 := viaH.append onemlB!{ both = fun (x : {b : int} -> int) => {y = h x; z = x} }
#guard Exp.ok (.rcd (both0.append onemlB!{ r = both k0; n : int = r.z {} }))
#guard Exp.bad (.rcd (both0.append onemlB!{ r = both k1 }))
#guard Exp.ok (.rcd (both1.append onemlB!{ r = both k1 }))
#guard Exp.bad (.rcd (both1.append onemlB!{ r = both k0; n : int = r.z {} }))

/-! ## 2. Adding a field that may be there already -/

#guard Exp.ok oneml!{ f = fun (x : {a : int; flush : bool}) => {new = {include x; flush = 1}; old = x};
  r = f {a = 1; flush = true}; b : bool = r.old.flush }
#guard Exp.ok oneml!{ f = fun (x : {a : int}) => {new = {include x; flush = 1}; old = x}; r = f {a = 1} }
#guard Exp.bad oneml!{ f = fun (x : {a : int}) => {new = {include x; flush = 1}; old = x};
  r = f {a = 1; flush = true}; b = r.old.flush }

/-! ## 3. `include` decides what a name means -/

#guard Exp.ok oneml!{ y = 1; g = fun (x : {}) => {include x; z = y}; r = g {}; n : int = r.z }
#guard Exp.ok oneml!{ y = 1; g = fun (x : {y : bool}) => {include x; z = y}; r = g {y = true}; n : bool = r.z }

/-! ## 4. Rests that need not be exact -/

def takes := onemlB!{ F = fun (X : {...}) => {f = fun (Y : {...X}) => 1; g = X} }
#guard Exp.ok (.rcd (takes.append onemlB!{ r = F {a = 1; b = 2}; n : int = r.g.b }))
#guard Exp.bad (.rcd (takes.append onemlB!{ r = F {a = 1; b = 2}; n : int = r.f {a = 1} }))
#guard Exp.ok (.rcd (takes.append onemlB!{ q : {a : int} = {a = 1; b = 2}; r = F q; n : int = r.f {a = 1} }))

/-! ## 5. A generative functor whose result is not fully determined (Dreyer and Blume) -/

def ident := onemlB!{ id2 = fun (a : type) => fun (x : a -> a) => x }
#guard Exp.ok (.rcd (ident.append onemlB!{
  G = fun (x : int) => {M = {type t = int; v = x} :> {type t; v : t}; f = id2 (type M.t) (fun (z : M.t) => z)};
  C = G 3; w = C.f C.M.v }))
#guard Exp.ok (.rcd (ident.append onemlB!{
  G = fun (x : int) => {M = {type t = int; v = x} :> {type t; v : t}; f = id2 (type int) (fun (z : int) => z)};
  C = G 3; w : int = C.f 4 }))

end OneML.Examples
