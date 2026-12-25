import OneML.C.Source

/-!
# OneML with type constructors: concrete syntax for examples

`T => U` is a pure function type. `type list a` declares a constructor, `type list a = T` defines one, and `list int`
applies it. `ocE!{ … }` is an expression and `ocT!{ … }` a type. A program is a sequence of bindings.
-/

namespace OneML.C

open Lean

declare_syntax_cat coty
declare_syntax_cat codec
declare_syntax_cat coexp
declare_syntax_cat cobind

namespace Notation

scoped syntax:max ident : coty
scoped syntax:max "int" : coty
scoped syntax:max "bool" : coty
scoped syntax:max "type" : coty
scoped syntax:max "(" coty ")" : coty
scoped syntax:max "(" "=" coexp ")" : coty
scoped syntax:max "{" sepBy(codec, ";", "; ", allowTrailingSep) "}" : coty
scoped syntax:max "{" sepBy(codec, ";", "; ", allowTrailingSep) "..." (ident)? ("\\" ident,+)? "}" : coty
scoped syntax:25 "(" ident ":" coty ")" "->" coty:25 : coty
scoped syntax:25 coty:26 "->" coty:25 : coty
scoped syntax:25 "(" ident ":" coty ")" "=>" coty:25 : coty
scoped syntax:25 coty:26 "=>" coty:25 : coty
scoped syntax:70 coty:70 coty:71 : coty

scoped syntax ident ":" coty : codec
scoped syntax "type" ident ident* : codec
scoped syntax "type" ident ident* "=" coty : codec
scoped syntax "include" coty : codec

scoped syntax:max ident : coexp
scoped syntax:max num : coexp
scoped syntax:max "true" : coexp
scoped syntax:max "false" : coexp
scoped syntax:max "(" coexp ")" : coexp
scoped syntax:max "{" sepBy(cobind, ";", "; ", allowTrailingSep) "}" : coexp
scoped syntax:70 coexp:70 coexp:71 : coexp
scoped syntax:50 coexp:50 ":>" coty : coexp
scoped syntax:50 coexp:50 ":" coty : coexp
scoped syntax:10 "type" coty : coexp
scoped syntax:10 "fun" "(" ident ":" coty ")" "=>" coexp:10 : coexp
scoped syntax:10 "if" coexp "then" coexp "else" coexp:51 ":" coty : coexp
scoped syntax:10 "let" sepBy(cobind, ";", "; ", allowTrailingSep) "in" coexp:10 : coexp

scoped syntax ident "=" coexp : cobind
scoped syntax ident ":" coty "=" coexp : cobind
scoped syntax ident ":>" coty "=" coexp : cobind
scoped syntax "type" ident ident* "=" coty : cobind
scoped syntax "include" coexp : cobind

syntax "ocE!{" coexp "}" : term
syntax "ocT!{" coty "}" : term
syntax "ocD!{" sepBy(codec, ";", "; ", allowTrailingSep) "}" : term
syntax "ocB!{" sepBy(cobind, ";", "; ", allowTrailingSep) "}" : term
/-- A whole program. -/
syntax "oc!{" sepBy(cobind, ";", "; ", allowTrailingSep) "}" : term

private def comps (x : Ident) : List String := x.getId.toString.splitOn "."

/-- `X.A.t` is one Lean identifier: a variable, then projections. -/
private def pathE (x : Ident) : MacroM Term := do
  match comps x with
  | [] => Macro.throwErrorAt x "name expected"
  | y :: p => p.foldlM (fun e l => `(Exp.dot $e $(quote l))) (← `(Exp.var $(quote y)))

private def str (x : Ident) : Term := quote x.getId.toString

/-- A type as an argument: a path is the value itself, anything else is `type T`. -/
private def argE (T : TSyntax `coty) : MacroM Term := do
  match T with
  | `(coty| $x:ident) => pathE x
  | _ => `(Exp.ty ocT!{ $T })

/-- `F T₁ … Tₙ`, where `F` is a path. -/
private partial def appE (T U : TSyntax `coty) : MacroM Term := do
  let f ← match T with
    | `(coty| $x:ident) => pathE x
    | `(coty| $T':coty $U':coty) => appE T' U'
    | _ => Macro.throwErrorAt T "only a named constructor can be applied"
  `(Exp.app' $f $(← argE U))

/-- `type => … => T`, one parameter for each name. -/
private def conT (as : Array Ident) (T : Term) : MacroM Term :=
  as.foldrM (init := T) fun a (T : Term) => `(Ty.pfn $(str a) Ty.type $T)
private def conE (as : Array Ident) (e : Term) : MacroM Term :=
  as.foldrM (init := e) fun a (e : Term) => `(Exp.fn $(str a) Ty.type $e)

macro_rules
  | `(ocT!{ $x:ident }) => do `(Ty.path $(← pathE x))
  | `(ocT!{ int }) => `(Ty.int)
  | `(ocT!{ bool }) => `(Ty.bool)
  | `(ocT!{ type }) => `(Ty.type)
  | `(ocT!{ ($T:coty) }) => `(ocT!{ $T })
  | `(ocT!{ (= $e:coexp) }) => match e with
      | `(coexp| type $T:coty) => `(Ty.eqTy ocT!{ $T })
      | `(coexp| $a:coexp : $T:coty) => `(Ty.eqAnn ocE!{ $a } ocT!{ $T })
      | _ => Macro.throwErrorAt e "`(= E)` needs a type: `(= E : T)` or `(= type T)`"
  | `(ocT!{ { $Ds;* } }) => `(Ty.rcd ocD!{ $Ds;* })
  | `(ocT!{ { $Ds;* ... $[$x:ident]? $[\ $ls,*]? } }) => do
      let ls : List Term := match ls with
        | some ls => ls.getElems.toList.map str
        | none => []
      let L ← `([$(ls.toArray),*])
      match x with
      | none => `(Ty.open_ ocD!{ $Ds;* } $L)
      | some x => `(Ty.openAs ocD!{ $Ds;* } $(← pathE x) $L)
  | `(ocT!{ ($x:ident : $T) -> $U }) => `(Ty.fn $(str x) ocT!{ $T } ocT!{ $U })
  | `(ocT!{ $T:coty -> $U }) => `(Ty.fn "_" ocT!{ $T } ocT!{ $U })
  | `(ocT!{ ($x:ident : $T) => $U }) => `(Ty.pfn $(str x) ocT!{ $T } ocT!{ $U })
  | `(ocT!{ $T:coty => $U }) => `(Ty.pfn "_" ocT!{ $T } ocT!{ $U })
  | `(ocT!{ $T:coty $U:coty }) => do `(Ty.path $(← appE T U))

macro_rules
  | `(ocD!{ $Ds;* }) => do
      let mut r : Term ← `(Decs.nil)
      for d in Ds.getElems.reverse do
        r ← match d with
          | `(codec| $x:ident : $T) => `(Decs.field $(str x) ocT!{ $T } $r)
          | `(codec| type $x:ident $as:ident*) => do `(Decs.field $(str x) $(← conT as (← `(Ty.type))) $r)
          | `(codec| type $x:ident $as:ident* = $T) => do
              `(Decs.field $(str x) $(← conT as (← `(Ty.eqTy ocT!{ $T }))) $r)
          | `(codec| include $T) => `(Decs.incl ocT!{ $T } $r)
          | _ => Macro.throwUnsupported
      return r

macro_rules
  | `(ocE!{ $x:ident }) => pathE x
  | `(ocE!{ $n:num }) => `(Exp.lit $n)
  | `(ocE!{ true }) => `(Exp.true)
  | `(ocE!{ false }) => `(Exp.false)
  | `(ocE!{ ($e:coexp) }) => `(ocE!{ $e })
  | `(ocE!{ { $Bs;* } }) => `(Exp.rcd ocB!{ $Bs;* })
  | `(ocE!{ $f:coexp $a:coexp }) => `(Exp.app' ocE!{ $f } ocE!{ $a })
  | `(ocE!{ $e:coexp :> $T }) => `(Exp.seal' ocE!{ $e } ocT!{ $T })
  | `(ocE!{ $e:coexp : $T }) => `(Exp.annot ocE!{ $e } ocT!{ $T })
  | `(ocE!{ type $T }) => `(Exp.ty ocT!{ $T })
  | `(ocE!{ fun ($x:ident : $T) => $e }) => `(Exp.fn $(str x) ocT!{ $T } ocE!{ $e })
  | `(ocE!{ if $c then $a else $b : $T }) =>
      `(Exp.ite' ocE!{ $c } ocE!{ $a } ocE!{ $b } ocT!{ $T })
  | `(ocE!{ let $Bs;* in $e }) => `(Exp.let_ ocB!{ $Bs;* } ocE!{ $e })

macro_rules
  | `(ocB!{ $Bs;* }) => do
      let mut r : Term ← `(Binds.nil)
      for b in Bs.getElems.reverse do
        r ← match b with
          | `(cobind| $x:ident = $e) => `(Binds.field $(str x) ocE!{ $e } $r)
          | `(cobind| $x:ident : $T = $e) => `(Binds.field $(str x) ocE!{ $e : $T } $r)
          | `(cobind| $x:ident :> $T = $e) => `(Binds.field $(str x) ocE!{ $e :> $T } $r)
          | `(cobind| type $x:ident $as:ident* = $T) => do
              `(Binds.field $(str x) $(← conE as (← `(Exp.ty ocT!{ $T }))) $r)
          | `(cobind| include $e) => `(Binds.incl ocE!{ $e } $r)
          | _ => Macro.throwUnsupported
      return r
  | `(oc!{ $Bs;* }) => `(Exp.rcd ocB!{ $Bs;* })

end Notation
end OneML.C
