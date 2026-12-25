import OneML.Checker

/-!
# OneML: programs, and their elaboration into System F

    T ::= E | int | bool | type | {D̄} | {D̄; ... \ L} | {D̄; ...E \ L} | (x : T) → T
      | (= type T) | (= E : T)
    D ::= l : T | include T
    E ::= x | k | true | false | if x then E else E : T | type T | {B̄} | E.l
        | fun (x : T) ⇒ E | x x | x :> T
    B ::= l = E | include E

As in 1ML, application and sealing take variables; `Exp.app'`, `Exp.seal'` and `Exp.annot` are the
general forms, written with `let`. Functions are generative: calling one gives fresh abstract types.
-/

namespace OneML

open RowModules (Label FTy Tm)

mutual
  inductive Ty where
    | path : Exp → Ty
    | int : Ty
    | bool : Ty
    | type : Ty
    /-- `{D̄}` -/
    | rcd : Decs → Ty
    /-- `{D̄; ... \ L}`: an unknown rest without `L`. -/
    | open_ : Decs → List Label → Ty
    /-- `{D̄; ...E \ L}`: and the other fields of `E`, except `L`. -/
    | openAs : Decs → Exp → List Label → Ty
    | fn : String → Ty → Ty → Ty
    /-- `(= type T)`: the type of `type T` itself. -/
    | eqTy : Ty → Ty
    /-- `(= E : T)`: the type `T`, with its abstract types known to be `E`'s. As in 1ML, `(= E)` alone is not
    a type: the type must be written down. -/
    | eqAnn : Exp → Ty → Ty
  inductive Decs where
    | nil : Decs
    | field : Label → Ty → Decs → Decs
    | incl : Ty → Decs → Decs
  inductive Exp where
    | var : String → Exp
    | lit : Int → Exp
    | true : Exp
    | false : Exp
    | ite : String → Exp → Exp → Ty → Exp
    | ty : Ty → Exp
    | rcd : Binds → Exp
    | dot : Exp → Label → Exp
    | fn : String → Ty → Exp → Exp
    | app : String → String → Exp
    | seal : String → Ty → Exp
  inductive Binds where
    | nil : Binds
    | field : Label → Exp → Binds → Binds
    | incl : Exp → Binds → Binds
end

/-! ### Derived forms. Names starting with `$` cannot be written in programs. -/

def Binds.append : Binds → Binds → Binds
  | .nil, b => b
  | .field l e r, b => .field l e (r.append b)
  | .incl e r, b => .incl e (r.append b)

def Exp.let_ (b : Binds) (e : Exp) : Exp := .dot (.rcd (b.append (.field "$" e .nil))) "$"
def Exp.app' (f a : Exp) : Exp := .let_ (.field "$f" f (.field "$x" a .nil)) (.app "$f" "$x")
def Exp.seal' (e : Exp) (T : Ty) : Exp := .let_ (.field "$x" e .nil) (.seal "$x" T)
def Exp.annot (e : Exp) (T : Ty) : Exp := .app' (.fn "$y" T (.var "$y")) e
def Exp.ite' (c a b : Exp) (T : Ty) : Exp := .let_ (.field "$c" c .nil) (.ite "$c" a b T)

/-! ## Contexts -/

/-- A term variable. The fields of an unnamed record are in scope by name. -/
structure Entry where
  name : Option String
  sig : STy

structure Ctx where
  kinds : KCtx := []
  env : List Entry := []

/-- Under `∃ks` or `∀ks`. -/
def Ctx.bind (C : Ctx) (ks : List Kind) : Ctx where
  kinds := ks ++ C.kinds
  env := C.env.map fun e => { e with sig := e.sig.rename (· + ks.length) }

def Ctx.push (C : Ctx) (x : Option String) (s : STy) : Ctx := { C with env := ⟨x, s⟩ :: C.env }

def findVar (x : String) : List Entry → Nat → Option (STy × Tm)
  | [], _ => none
  | e :: E, k =>
    match e.name with
    | some y => if y = x then some (e.sig, .var k) else findVar x E (k + 1)
    | none =>
      match e.sig with
      | .str r =>
        match r.access x with
        | some (p, s) => some (s, projs (.var k) p)
        | none => findVar x E (k + 1)
      | _ => findVar x E (k + 1)

/-! ## Helpers -/

/-- Move out of `n` binders, if none of their variables is used. -/
def STy.unshift (n : Nat) (s : STy) : Option STy :=
  let s' := s.rename (· - n)
  if s'.rename (· + n) = s then some s' else none

def ATy.unshift (n : Nat) (x : ATy) : Option ATy :=
  let x' := x.rename (· - n)
  if x'.rename (· + n) = x then some x' else none

/-- Pack `e : Σ`, whose `n` innermost type variables become the abstract ones. -/
def packVars (n : Nat) (e : Tm) (s : STy) : Tm :=
  .pack ((List.range n).map .var) e (s.tr.subst ((RowModules.Subst.shiftBy n).lift n))

/-- A value with no abstract types of its own. -/
def ret (s : STy) (e : Tm) : ATy × Tm := (.ex [] s, packVars 0 e s)

/-- `{r₁; r₂}`: `r₂` is later. In a record of values (`ovr`) its fields replace those of `r₁`; in a
record type the fields must differ. At most one side has a rest, and it must not contain the other
side's fields: an unknown field may neither be replaced silently nor replace a known one (rule 4). The
reserved label is refused. -/
def seqRow (Γ : KCtx) (ovr : Bool) (r₁ r₂ : Row) : Option Row :=
  let fs := r₁.fields.filter fun f => !r₂.labels.contains f.1
  if (ovr || fs.length = r₁.fields.length) && !(r₁.labels ++ r₂.labels).contains restLabel then
    match r₁.rest, r₂.rest with
    | none, none => some (.ofFlat (fs ++ r₂.fields) none)
    | some j, none =>
        if Γ.lacksB j r₂.labels then some (.ofFlat (fs ++ r₂.fields) (some j)) else none
    | none, some j =>
        if Γ.lacksB j (fs.map Prod.fst) then some (.ofFlat (fs ++ r₂.fields) (some j)) else none
    | some _, some _ => none
  else none

/-- Build the record of type `r`, taking each part from the first source that has it. -/
def buildRow (srcs : List (Tm × Row)) : Row → Option Tm
  | .nil => some .rnil
  | .cons l s rest =>
    match srcs.findSome? (fun (e, r) => match r.access l with
        | some (p, s') => if s' = s then some (projs e p) else none
        | none => none), buildRow srcs rest with
    | some e, some e' => some (.rcons l e e')
    | _, _ => none
  | .tail (.var j) => srcs.findSome? fun (e, r) => match r.restAccess with
    | some (p, j') => if j' = j then some (.rcons restLabel (projs e p) .rnil) else none
    | none => none
  | .tail (.nest _) => none

/-! ## Elaboration -/

mutual
  def elabT (C : Ctx) : Ty → Option ATy
    | .path e =>
        match elabE C e with
        | some (.ex ks (.typ x), _) => x.unshift ks.length
        | _ => none
    | .int => some (.ex [] .int)
    | .bool => some (.ex [] .bool)
    | .type => some (.ex [.ty] (.typ (.ex [] (.var 0))))
    | .rcd Ds => (elabDs C [] .nil Ds).map fun (ks, r) => .ex ks (.str r)
    | .open_ Ds L =>
        match elabDs C [] .nil Ds with
        | some (ks, r) =>
            if r.rest.isSome then none else
            some (.ex (.row (r.labels ++ L) :: ks)
              (.str (.ofFlat (r.rename (· + 1)).fields (some 0))))
        | none => none
    | .openAs Ds e L =>
        match elabDs C [] .nil Ds with
        | some (ks, r) =>
            let C' := (C.bind ks).push none (.str r)
            if r.rest.isSome then none else
            match elabE C' e with
            | some (.ex ks' s, _) =>
                match s.unshift ks'.length with
                | some (.str r') =>
                    let L' := r.labels ++ L
                    let fs := r'.fields.filter fun f => !L'.contains f.1
                    if (r'.rest.map fun j => C'.kinds.lacksB j L').getD Bool.true then
                      some (.ex ks (.str (.ofFlat (r.fields ++ fs) r'.rest)))
                    else none
                | _ => none
            | none => none
        | none => none
    | .fn x T₁ T₂ =>
        match elabT C T₁ with
        | some (.ex ks s) => (elabT ((C.bind ks).push (some x) s) T₂).map fun y => .ex [] (.fn ks s y)
        | none => none
    | .eqTy T => (elabT C T).map fun x => .ex [] (.typ x)
    | .eqAnn e T =>
        match elabE C e, elabT C T with
        | some (.ex ks' s', _), some (.ex ks s) =>
            match s'.unshift ks'.length with
            | some s₁ =>
              match wits C.kinds ks s₁ s with
              | some w =>
                let t := s.subst (w.inst ks.length 0)
                (sub C.kinds s₁ t).map fun _ => .ex [] t
              | none => none
            | none => none
        | _, _ => none
  /-- Declarations after `∃ks. {r}`, whose fields are in scope. -/
  def elabDs (C : Ctx) (ks : List Kind) (r : Row) : Decs → Option (List Kind × Row)
    | .nil => some (ks, r)
    | .field l T Ds =>
        match elabT ((C.bind ks).push none (.str r)) T with
        | some (.ex k s) =>
            match seqRow (k ++ ks ++ C.kinds) Bool.false (r.rename (· + k.length)) (.cons l s .nil) with
            | some r' => elabDs C (k ++ ks) r' Ds
            | none => none
        | none => none
    | .incl T Ds =>
        match elabT ((C.bind ks).push none (.str r)) T with
        | some (.ex k (.str r₂)) =>
            match seqRow (k ++ ks ++ C.kinds) Bool.false (r.rename (· + k.length)) r₂ with
            | some r' => elabDs C (k ++ ks) r' Ds
            | none => none
        | _ => none
  def elabE (C : Ctx) : Exp → Option (ATy × Tm)
    | .var x => (findVar x C.env 0).map fun (s, e) => ret s e
    | .lit k => some (ret .int (.lit k))
    | .true => some (ret .bool (.tlam 1 (.lam (.var 0) (.lam (.var 0) (.var 1)))))
    | .false => some (ret .bool (.tlam 1 (.lam (.var 0) (.lam (.var 0) (.var 0)))))
    | .ite x e₁ e₂ T =>
        match findVar x C.env 0, elabT C T, elabE (C.push none (.str .nil)) e₁, elabE (C.push none (.str .nil)) e₂ with
        | some (.bool, c), some y, some (y₁, t₁), some (y₂, t₂) =>
            match subA C.kinds y₁ y, subA C.kinds y₂ y with
            | some c₁, some c₂ => some (y, .app (.app (.app (.tapp c [.arr .rnil y.tr])
                (.lam .rnil (.app c₁ t₁))) (.lam .rnil (.app c₂ t₂))) .rnil)
            | _, _ => none
        | _, _, _, _ => none
    | .ty T => (elabT C T).map fun x => ret (.typ x) (.lam x.tr .rnil)
    | .rcd Bs => elabBs C Bs
    | .dot e l =>
        match elabE C e with
        | some (.ex ks (.str r), t) =>
            match r.access l with
            | some (p, s) => some (.ex ks s, .unpack ks.length t (packVars ks.length (projs (.var 0) p) s))
            | none => none
        | _ => none
    | .fn x T e =>
        match elabT C T with
        | some (.ex ks s) => (elabE ((C.bind ks).push (some x) s) e).map fun (y, t) =>
            ret (.fn ks s y) (.tlam ks.length (.lam s.tr t))
        | none => none
    | .app f x =>
        match findVar f C.env 0, findVar x C.env 0 with
        | some (.fn ks s y, tf), some (s', tx) =>
            match wits C.kinds ks s' s with
            | some w =>
              let σ := w.inst ks.length 0
              (sub C.kinds s' (s.subst σ)).map fun c =>
                (y.subst σ, .app (.tapp tf (w.trs ks)) (.app c tx))
            | none => none
        | _, _ => none
    | .seal x T =>
        match findVar x C.env 0, elabT C T with
        | some (s, t), some y => (subA C.kinds (.ex [] s) y).map fun c =>
            (y, .app c (packVars 0 t s))
        | _, _ => none
  def elabBs (C : Ctx) : Binds → Option (ATy × Tm)
    | .nil => some (ret (.str .nil) .rnil)
    | .field l e Bs =>
        match elabE C e with
        | some (.ex ks s, t) => seqBs C ks (.cons l s .nil) (.rcons l · .rnil) t
            (elabBs ((C.bind ks).push (some l) s) Bs)
        | none => none
    | .incl e Bs =>
        match elabE C e with
        | some (.ex ks (.str r), t) => seqBs C ks r id t (elabBs ((C.bind ks).push none (.str r)) Bs)
        | _ => none
  /-- `{B₁; B₂}`: `t` is the package of `B₁`'s value and `mk` makes its record from the contents; the
  last argument is the elaboration of `B₂` with the contents in scope. -/
  def seqBs (C : Ctx) (ks : List Kind) (r : Row) (mk : Tm → Tm) (t : Tm) : Option (ATy × Tm) → Option (ATy × Tm)
    | some (.ex ks₂ (.str r₂), t₂) =>
        let n := ks₂.length
        let r₁ := r.rename (· + n)
        match seqRow (ks₂ ++ ks ++ C.kinds) Bool.true r₁ r₂ with
        | some r' =>
          match buildRow [(.var 0, r₂), (mk (.var 1), r₁)] r' with
          | some b => some (.ex (ks₂ ++ ks) (.str r'),
              .unpack ks.length t (.unpack n t₂ (packVars (n + ks.length) b (.str r'))))
          | none => none
        | none => none
    | _ => none
end

/-- The type of a whole program, if it is accepted. -/
def Exp.type? (e : Exp) : Option ATy := (elabE {} e).map Prod.fst

/-- Accepted, and System F gives the generated term the expected type. -/
def Exp.ok (e : Exp) : Bool :=
  match elabE {} e with
  | some (x, t) => Tm.infer [] t == some x.tr
  | none => Bool.false

/-- Rejected by the elaborator (not merely ill-typed output). -/
def Exp.bad (e : Exp) : Bool := (elabE {} e).isNone

end OneML
