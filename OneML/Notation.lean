import OneML.Source

/-!
# OneML: concrete syntax for examples

`onemlE!{ … }` is an expression and `onemlT!{ … }` a type. A program is a sequence of bindings.
-/

namespace OneML

open Lean

declare_syntax_cat oty
declare_syntax_cat odec
declare_syntax_cat oexp
declare_syntax_cat obind

namespace Notation

scoped syntax ident : oty
scoped syntax "int" : oty
scoped syntax "bool" : oty
scoped syntax "type" : oty
scoped syntax "(" oty ")" : oty
scoped syntax "(" "=" oexp ")" : oty
scoped syntax "{" sepBy(odec, ";", "; ", allowTrailingSep) "}" : oty
scoped syntax "{" sepBy(odec, ";", "; ", allowTrailingSep) "..." (ident)? ("\\" ident,+)? "}" : oty
scoped syntax:25 "(" ident ":" oty ")" "->" oty:25 : oty
scoped syntax:25 oty:26 "->" oty:25 : oty

scoped syntax ident ":" oty : odec
scoped syntax "type" ident : odec
scoped syntax "type" ident "=" oty : odec
scoped syntax "include" oty : odec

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
scoped syntax:10 "fun" "(" ident ":" oty ")" "=>" oexp:10 : oexp
scoped syntax:10 "if" oexp "then" oexp "else" oexp:51 ":" oty : oexp
scoped syntax:10 "let" sepBy(obind, ";", "; ", allowTrailingSep) "in" oexp:10 : oexp

scoped syntax ident "=" oexp : obind
scoped syntax ident ":" oty "=" oexp : obind
scoped syntax ident ":>" oty "=" oexp : obind
scoped syntax "type" ident "=" oty : obind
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

macro_rules
  | `(onemlD!{ $Ds;* }) => do
      let mut r : Term ← `(Decs.nil)
      for d in Ds.getElems.reverse do
        r ← match d with
          | `(odec| $x:ident : $T) => `(Decs.field $(str x) onemlT!{ $T } $r)
          | `(odec| type $x:ident) => `(Decs.field $(str x) Ty.type $r)
          | `(odec| type $x:ident = $T) => `(Decs.field $(str x) (Ty.eqTy onemlT!{ $T }) $r)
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
          | `(obind| type $x:ident = $T) => `(Binds.field $(str x) (Exp.ty onemlT!{ $T }) $r)
          | `(obind| include $e) => `(Binds.incl onemlE!{ $e } $r)
          | _ => Macro.throwUnsupported
      return r
  | `(oneml!{ $Bs;* }) => `(Exp.rcd onemlB!{ $Bs;* })

end Notation
end OneML
