import OneML.Source

/-!
# OneML: concrete syntax for examples

`T => U` is a pure function type. `type list a` declares a constructor, `type list a = T` defines one, and `list int`
applies it. `onemlE!{ … }` is an expression and `onemlT!{ … }` a type. A program is a sequence of bindings.
-/

namespace OneML

open Lean

declare_syntax_cat oty
declare_syntax_cat odec
declare_syntax_cat oexp
declare_syntax_cat obind

namespace Notation

scoped syntax:max ident : oty
scoped syntax:max "int" : oty
scoped syntax:max "bool" : oty
scoped syntax:max "type" : oty
scoped syntax:max "(" oty ")" : oty
scoped syntax:max "(" "=" oexp ")" : oty
scoped syntax:max "{" sepBy(odec, ";", "; ", allowTrailingSep) "}" : oty
scoped syntax:max "{" sepBy(odec, ";", "; ", allowTrailingSep) "..." (ident)? ("\\" ident,+)? "}" : oty
scoped syntax:25 "(" ident ":" oty ")" "->" oty:25 : oty
scoped syntax:25 oty:26 "->" oty:25 : oty
scoped syntax:25 "(" ident ":" oty ")" "=>" oty:25 : oty
scoped syntax:25 oty:26 "=>" oty:25 : oty
scoped syntax:70 oty:70 oty:71 : oty

scoped syntax ident ":" oty : odec
scoped syntax "type" ident ident* : odec
scoped syntax "type" ident ident* "=" oty : odec
scoped syntax "include" oty : odec
scoped syntax:max "[" sepBy1(odec, " | ") "]" : oty

scoped syntax:max ident : oexp
scoped syntax:max num : oexp
scoped syntax:max "true" : oexp
scoped syntax:max "false" : oexp
scoped syntax:max "(" oexp ")" : oexp
scoped syntax:max "{" sepBy(obind, ";", "; ", allowTrailingSep) "}" : oexp
scoped syntax:70 oexp:70 oexp:71 : oexp
scoped syntax:50 oexp:50 ":>" oty : oexp
scoped syntax:50 oexp:50 ":" oty : oexp
scoped syntax:10 "type" oty : oexp
scoped syntax:10 "roll" oexp:71 ":" oty : oexp
scoped syntax:70 "unroll" oexp:71 : oexp
scoped syntax:10 "inj" ident oexp:71 ":" oty : oexp
scoped syntax:10 "case" oexp:71 "of" oexp:71 ":" oty : oexp
scoped syntax:10 "rec" ident "(" ident ":" oty ")" ":" oty:26 "=>" oexp:10 : oexp
scoped syntax:10 "fun" "(" ident ":" oty ")" "=>" oexp:10 : oexp
scoped syntax:10 "if" oexp "then" oexp "else" oexp:51 ":" oty : oexp
scoped syntax:10 "let" sepBy(obind, ";", "; ", allowTrailingSep) "in" oexp:10 : oexp

scoped syntax ident "=" oexp : obind
scoped syntax ident ":" oty "=" oexp : obind
scoped syntax ident ":>" oty "=" oexp : obind
scoped syntax "type" ident ident* "=" oty : obind
scoped syntax "type" "rec" ident ident* "=" oty : obind
scoped syntax "include" oexp : obind

syntax "onemlE!{" oexp "}" : term
syntax "onemlT!{" oty "}" : term
syntax "onemlD!{" sepBy(odec, ";", "; ", allowTrailingSep) "}" : term
syntax "onemlB!{" sepBy(obind, ";", "; ", allowTrailingSep) "}" : term
/-- A whole program. -/
syntax "oneml!{" sepBy(obind, ";", "; ", allowTrailingSep) "}" : term

private def comps (x : Ident) : List String := x.getId.toString.splitOn "."

/-- `X.A.t` is one Lean identifier: a variable, then projections. -/
private def pathE (x : Ident) : MacroM Term := do
  match comps x with
  | [] => Macro.throwErrorAt x "name expected"
  | y :: p => p.foldlM (fun e l => `(Exp.dot $e $(quote l))) (← `(Exp.var $(quote y)))

private def str (x : Ident) : Term := quote x.getId.toString

/-- A type as an argument: a path is the value itself, anything else is `type T`. -/
private def argE (T : TSyntax `oty) : MacroM Term := do
  match T with
  | `(oty| $x:ident) => pathE x
  | _ => `(Exp.ty onemlT!{ $T })

/-- `F T₁ … Tₙ`, where `F` is a path. -/
private partial def appE (T U : TSyntax `oty) : MacroM Term := do
  let f ← match T with
    | `(oty| $x:ident) => pathE x
    | `(oty| $T':oty $U':oty) => appE T' U'
    | _ => Macro.throwErrorAt T "only a named constructor can be applied"
  `(Exp.app' $f $(← argE U))

/-- `type => … => T`, one parameter for each name. -/
private def conT (as : Array Ident) (T : Term) : MacroM Term :=
  as.foldrM (init := T) fun a (T : Term) => `(Ty.pfn $(str a) Ty.type $T)
private def conE (as : Array Ident) (e : Term) : MacroM Term :=
  as.foldrM (init := e) fun a (e : Term) => `(Exp.fn $(str a) Ty.type $e)

macro_rules
  | `(onemlT!{ $x:ident }) => do `(Ty.path $(← pathE x))
  | `(onemlT!{ int }) => `(Ty.int)
  | `(onemlT!{ bool }) => `(Ty.bool)
  | `(onemlT!{ type }) => `(Ty.type)
  | `(onemlT!{ ($T:oty) }) => `(onemlT!{ $T })
  | `(onemlT!{ (= $e:oexp) }) => match e with
      | `(oexp| type $T:oty) => `(Ty.eqTy onemlT!{ $T })
      | `(oexp| $a:oexp : $T:oty) => `(Ty.eqAnn onemlE!{ $a } onemlT!{ $T })
      | _ => Macro.throwErrorAt e "`(= E)` needs a type: `(= E : T)` or `(= type T)`"
  | `(onemlT!{ { $Ds;* } }) => `(Ty.rcd onemlD!{ $Ds;* })
  | `(onemlT!{ { $Ds;* ... $[$x:ident]? $[\ $ls,*]? } }) => do
      let ls : List Term := match ls with
        | some ls => ls.getElems.toList.map str
        | none => []
      let L ← `([$(ls.toArray),*])
      match x with
      | none => `(Ty.open_ onemlD!{ $Ds;* } $L)
      | some x => `(Ty.openAs onemlD!{ $Ds;* } $(← pathE x) $L)
  | `(onemlT!{ ($x:ident : $T) -> $U }) => `(Ty.fn $(str x) onemlT!{ $T } onemlT!{ $U })
  | `(onemlT!{ $T:oty -> $U }) => `(Ty.fn "_" onemlT!{ $T } onemlT!{ $U })
  | `(onemlT!{ ($x:ident : $T) => $U }) => `(Ty.pfn $(str x) onemlT!{ $T } onemlT!{ $U })
  | `(onemlT!{ $T:oty => $U }) => `(Ty.pfn "_" onemlT!{ $T } onemlT!{ $U })
  | `(onemlT!{ [ $Ds|* ] }) => do
      let ds := Ds.getElems
      `(Ty.sum onemlD!{ $ds;* })
  | `(onemlT!{ $T:oty $U:oty }) => do `(Ty.path $(← appE T U))

macro_rules
  | `(onemlD!{ $Ds;* }) => do
      let mut r : Term ← `(Decs.nil)
      for d in Ds.getElems.reverse do
        r ← match d with
          | `(odec| $x:ident : $T) => `(Decs.field $(str x) onemlT!{ $T } $r)
          | `(odec| type $x:ident $as:ident*) => do `(Decs.field $(str x) $(← conT as (← `(Ty.type))) $r)
          | `(odec| type $x:ident $as:ident* = $T) => do
              `(Decs.field $(str x) $(← conT as (← `(Ty.eqTy onemlT!{ $T }))) $r)
          | `(odec| include $T) => `(Decs.incl onemlT!{ $T } $r)
          | _ => Macro.throwUnsupported
      return r

macro_rules
  | `(onemlE!{ $x:ident }) => pathE x
  | `(onemlE!{ $n:num }) => `(Exp.lit $n)
  | `(onemlE!{ true }) => `(Exp.true)
  | `(onemlE!{ false }) => `(Exp.false)
  | `(onemlE!{ ($e:oexp) }) => `(onemlE!{ $e })
  | `(onemlE!{ { $Bs;* } }) => `(Exp.rcd onemlB!{ $Bs;* })
  | `(onemlE!{ $f:oexp $a:oexp }) => `(Exp.app' onemlE!{ $f } onemlE!{ $a })
  | `(onemlE!{ $e:oexp :> $T }) => `(Exp.seal' onemlE!{ $e } onemlT!{ $T })
  | `(onemlE!{ $e:oexp : $T }) => `(Exp.annot onemlE!{ $e } onemlT!{ $T })
  | `(onemlE!{ type $T }) => `(Exp.ty onemlT!{ $T })
  | `(onemlE!{ roll $e : $T }) => `(Exp.roll' onemlE!{ $e } onemlT!{ $T })
  | `(onemlE!{ unroll $e }) => `(Exp.unroll' onemlE!{ $e })
  | `(onemlE!{ inj $l:ident $e : $T }) => `(Exp.inj' $(str l) onemlE!{ $e } onemlT!{ $T })
  | `(onemlE!{ case $e of $h : $T }) => `(Exp.case' onemlE!{ $e } onemlE!{ $h } onemlT!{ $T })
  | `(onemlE!{ rec $f:ident ($x:ident : $T) : $U:oty => $e }) =>
      `(Exp.fix $(str f) $(str x) onemlT!{ $T } onemlT!{ $U } onemlE!{ $e })
  | `(onemlE!{ fun ($x:ident : $T) => $e }) => `(Exp.fn $(str x) onemlT!{ $T } onemlE!{ $e })
  | `(onemlE!{ if $c then $a else $b : $T }) =>
      `(Exp.ite' onemlE!{ $c } onemlE!{ $a } onemlE!{ $b } onemlT!{ $T })
  | `(onemlE!{ let $Bs;* in $e }) => `(Exp.let_ onemlB!{ $Bs;* } onemlE!{ $e })

macro_rules
  | `(onemlB!{ $Bs;* }) => do
      let mut r : Term ← `(Binds.nil)
      for b in Bs.getElems.reverse do
        r ← match b with
          | `(obind| $x:ident = $e) => `(Binds.field $(str x) onemlE!{ $e } $r)
          | `(obind| $x:ident : $T = $e) => `(Binds.field $(str x) onemlE!{ $e : $T } $r)
          | `(obind| $x:ident :> $T = $e) => `(Binds.field $(str x) onemlE!{ $e :> $T } $r)
          | `(obind| type $x:ident $as:ident* = $T) => do
              `(Binds.field $(str x) $(← conE as (← `(Exp.ty onemlT!{ $T }))) $r)
          | `(obind| type rec $x:ident $as:ident* = $T) =>
              `(Binds.field $(str x) (Exp.rec_ $(str x) [$(as.map str),*] onemlT!{ $T }) $r)
          | `(obind| include $e) => `(Binds.incl onemlE!{ $e } $r)
          | _ => Macro.throwUnsupported
      return r
  | `(oneml!{ $Bs;* }) => `(Exp.rcd onemlB!{ $Bs;* })

end Notation
end OneML
