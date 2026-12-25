import OneML.Checker

/-!
# OneML: programs, and their elaboration

    T ::= E | int | bool | type | {D} | {D; ... \ L} | {D; ...E \ L} | (x : T) → T | (x : T) ⇒ T | (= type T) | (= E : T)
    D ::= l : T | include T | D; D | ε
    E ::= x | k | true | false | if x then E else E : T | type T | {B} | E.l | fun (x : T) ⇒ E | x x | x :> T
    B ::= l = E | include E | B; B | ε

* An expression is pure if it calls no impure function and makes no abstract type. A function with a pure body is
  pure; calling it is pure.
* An expression used as a type must be pure, as in 1ML. A call of a pure function may be: `list int`.
* The hidden types of a pure function type are chosen once, outside it, as constructors over the type parameters of
  the function (`liftPure`). It cannot hide a rest.
-/

namespace OneML

open Fw (FTy Tm)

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
    /-- `(x : T) ⇒ T`, pure. -/
    | pfn : String → Ty → Ty → Ty
    /-- `(= type T)`: the type of `type T` itself. -/
    | eqTy : Ty → Ty
    /-- `(= E : T)`: the type `T`, with its abstract types known to be `E`'s. As in 1ML, `(= E)` alone is not
    a type: the type must be written down. -/
    | eqAnn : Exp → Ty → Ty
    /-- `[l₁ : T₁ | …]`, a sum. Its alternatives make no abstract types. -/
    | sum : Decs → Ty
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
    /-- `rec t a₁ … aₙ. T`: the recursive type constructor `t` with these parameters. -/
    | rec_ : String → List String → Ty → Exp
    /-- `roll x : T`, where `T` is a recursive type and `x` fits its unfolding. -/
    | roll : String → Ty → Exp
    | unroll : String → Exp
    /-- `l x : T`, where `T` is a sum. -/
    | inj : Label → String → Ty → Exp
    /-- `case x of h : T`, where `h` is a record with a function for each alternative. -/
    | case_ : String → String → Ty → Exp
    /-- `rec f (x : T) : U ⇒ E`, a recursive function. -/
    | fix : String → String → Ty → Ty → Exp → Exp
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
def Exp.roll' (e : Exp) (T : Ty) : Exp := .let_ (.field "$x" e .nil) (.roll "$x" T)
def Exp.unroll' (e : Exp) : Exp := .let_ (.field "$x" e .nil) (.unroll "$x")
def Exp.inj' (l : Label) (e : Exp) (T : Ty) : Exp := .let_ (.field "$x" e .nil) (.inj l "$x" T)
def Exp.case' (e h : Exp) (T : Ty) : Exp := .let_ (.field "$x" e (.field "$h" h .nil)) (.case_ "$x" "$h" T)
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

/-! ## Recursive types -/

/-- `[= α_i]`. -/
abbrev tyVal (i : Nat) : STy := .typ (.ex [] (.var i .nil))

/-- `∀α₁. [= α₁] ⇒ … ∀αₙ. [= αₙ] ⇒ Σ`; in `Σ` the last parameter is `0`. -/
def curry : Nat → STy → STy
  | 0, s => s
  | n + 1, s => curry n (.pfn [.ty 0] (tyVal 0) s)

/-- A value of such a type, from one of `Σ`. -/
def curryTm : Nat → Tm → Tm
  | 0, e => e
  | n + 1, e => curryTm n (.tlam 1 (.lam (tyVal 0).tr e))

/-- The parameters of `curry n`, the first one first. -/
def curryArgs (n : Nat) : STys := varArgs (List.range n).reverse

/-- The type of `t` inside its definition: `β`, as a function on types. -/
def recSelf (n : Nat) : STy := curry n (.typ (.ex [] (.var (n + n) (curryArgs n))))

/-- `μβ. λᾱ. b`, applied to the parameters of `curry n`. -/
def recBody (n : Nat) (b : STy) : STy := .mu n (b.rename (liftR (muK n).length (· + n))) (curryArgs n)

/-- The type of `rec t ᾱ. b`. -/
def recTy (n : Nat) (b : STy) : STy := curry n (.typ (.ex [] (recBody n b)))

/-- Parameters `p₁ … pₙ` with types `0, 1, …`. -/
def Ctx.params (C : Ctx) : Nat → List String → Ctx
  | _, [] => C
  | i, p :: ps => (C.push (some p) (tyVal i)).params (i + 1) ps

/-- Where the body of `rec t p₁ … pₙ. T` is checked. -/
def Ctx.recCtx (C : Ctx) (t : String) (ps : List String) : Ctx :=
  ((C.bind (muK ps.length)).push (some t) (recSelf ps.length)).params 0 ps

/-- A body of a recursive type: small, canonical and well-formed. -/
def recOk (Γ : KCtx) (n : Nat) (b : STy) : Bool := b.small && b.canon == b && b.fine (muK n ++ Γ)

/-- What the variables of `(μβ. λᾱ. b) σ̄` stand for in its unfolding. -/
def muW (n : Nat) (b : STy) (as : STys) : Wits where
  ty i := if i < n then ⟨0, as.get i⟩
    else ⟨n, .mu n (b.rename (liftR (muK n).length (· + n))) (varArgs (List.range n))⟩
  row _ := .nest .nil

/-- The unfolding `b[σ̄/ᾱ, μβ. λᾱ. b/β]`. -/
def STy.unfold (n : Nat) (b : STy) (as : STys) : STy := b.subst ((muW n b as).inst (muK n).length 0)

/-! ## Sums -/

/-- `{l : Σ_l → Ξ, …}`, what handles the alternatives of `⟨r⟩` with result `Ξ`. -/
def Row.handlers : Row → ATy → Row
  | .cons l s r, y => .cons l (.fn [] s y) (r.handlers y)
  | _, _ => .nil

/-! ## Helpers -/

/-- The variables `ks`, as choices for themselves. -/
def varCons (ks : List Kind) : List Fw.Con :=
  (List.range ks.length).map fun i =>
    match ks[i]? with
    | some (Kind.ty n) => ⟨n, .var (i + n) ((List.range n).foldr (fun k as => .cons (.var k .nil) as) .nil)⟩
    | _ => ⟨0, .var i .nil⟩

/-- Pack `e : Σ`, whose innermost type variables `ks` become the abstract ones. -/
def packVars (ks : List Kind) (e : Tm) (s : STy) : Tm :=
  let n := ks.length
  .pack (varCons ks) e (s.tr.rename (Fw.liftR n (· + n)))

/-- What elaboration gives an expression: whether it is pure, its type, and its term. -/
structure Res where
  pure : Bool
  ty : ATy
  tm : Tm

/-- A pure value. -/
def ret (s : STy) (e : Tm) : Res := ⟨Bool.true, .ex [] s, packVars [] e s⟩

/-- Making abstract types is impure. -/
def ATy.eff : ATy → Bool
  | .ex ks _ => ks.isEmpty

/-- The number of parameters of variable `i`. -/
def arityAt (ks : List Kind) (i : Nat) : Nat := match ks[i]? with
  | some (.ty a) => a
  | _ => 0

/-- Each hidden type `ks₂` of a pure function of `ks` becomes a constructor, outside the function, over the type
parameters of the function followed by its own. -/
def liftSub (ks ks₂ : List Kind) : Subst where
  ty i :=
    if i < ks₂.length then
      let a := arityAt ks₂ i
      .con ⟨a, .var (i + ks.length + a) (varArgs ((params ks).map (· + a) ++ List.range a))⟩
    else if i < ks₂.length + ks.length then .ren (i - ks₂.length) else .ren i
  row i := if i < ks₂.length then .nest .nil else if i < ks₂.length + ks.length then .var (i - ks₂.length) else .var i

/-- `∃ks₂. Σ'`, the result of a pure function of `ks`, hidden types moved outside it. The result lives under `ks` and
then the new `∃`. -/
def liftPure (ks ks₂ : List Kind) (t : STy) : List Kind × STy :=
  (ks₂.map fun | .ty a => .ty ((params ks).length + a) | k => k, t.subst (liftSub ks ks₂))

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
        | some ⟨true, .ex [] (.typ x), _⟩ => some x
        | _ => none
    | .int => some (.ex [] .int)
    | .bool => some (.ex [] .bool)
    | .type => some (.ex [.ty 0] (.typ (.ex [] (.var 0 .nil))))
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
            | some ⟨true, .ex [] (.str r'), _⟩ =>
                let L' := r.labels ++ L
                let fs := r'.fields.filter fun f => !L'.contains f.1
                if (r'.rest.map fun j => C'.kinds.lacksB j L').getD Bool.true then
                  some (.ex ks (.str (.ofFlat (r.fields ++ fs) r'.rest)))
                else none
            | _ => none
        | none => none
    | .fn x T₁ T₂ =>
        match elabT C T₁ with
        | some (.ex ks s) => (elabT ((C.bind ks).push (some x) s) T₂).map fun y => .ex [] (.fn ks s y)
        | none => none
    | .pfn x T₁ T₂ =>
        match elabT C T₁ with
        | some (.ex ks s) =>
            match elabT ((C.bind ks).push (some x) s) T₂ with
            | some (.ex ks₂ t) =>
                if ks₂.any Kind.isRow then none else
                let (ks', t') := liftPure ks ks₂ t
                some (.ex ks' (.pfn ks (s.rename (liftR ks.length (· + ks₂.length))) t'))
            | none => none
        | none => none
    | .eqTy T => (elabT C T).map fun x => .ex [] (.typ x)
    | .sum Ds =>
        match elabDs C [] .nil Ds with
        | some ([], r) => if r.closed then some (.ex [] (.sum r)) else none
        | _ => none
    | .eqAnn e T =>
        match elabE C e, elabT C T with
        | some ⟨true, .ex [] s₁, _⟩, some (.ex ks s) =>
            match choose C.kinds ks s₁ s with
            | some w =>
              let t := s.subst (w.inst ks.length 0)
              (sub C.kinds s₁ t).map fun _ => .ex [] t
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
  def elabE (C : Ctx) : Exp → Option Res
    | .var x => (findVar x C.env 0).map fun (s, e) => ret s e
    | .lit k => some (ret .int (.lit k))
    | .true => some (ret .bool (.tlam 1 (.lam (.var 0 .nil) (.lam (.var 0 .nil) (.var 1)))))
    | .false => some (ret .bool (.tlam 1 (.lam (.var 0 .nil) (.lam (.var 0 .nil) (.var 0)))))
    | .ite x e₁ e₂ T =>
        match findVar x C.env 0, elabT C T, elabE (C.push none (.str .nil)) e₁, elabE (C.push none (.str .nil)) e₂ with
        | some (.bool, c), some y, some r₁, some r₂ =>
            match subA C.kinds r₁.ty y, subA C.kinds r₂.ty y with
            | some c₁, some c₂ => some ⟨r₁.pure && r₂.pure && y.eff, y,
                .app (.app (.app (.tapp c [⟨0, .arr .rnil y.tr⟩])
                  (.lam .rnil (.app c₁ r₁.tm))) (.lam .rnil (.app c₂ r₂.tm))) .rnil⟩
            | _, _ => none
        | _, _, _, _ => none
    | .ty T => (elabT C T).map fun x => ret (.typ x) (.lam x.tr .rnil)
    | .rcd Bs => elabBs C Bs
    | .dot e l =>
        match elabE C e with
        | some ⟨η, .ex ks (.str r), t⟩ =>
            match r.access l with
            | some (p, s) => some ⟨η, .ex ks s, .unpack ks.length t (packVars ks (projs (.var 0) p) s)⟩
            | none => none
        | _ => none
    | .fn x T e =>
        match elabT C T with
        | some (.ex ks s) =>
            match elabE ((C.bind ks).push (some x) s) e with
            | some ⟨true, .ex [] s', t⟩ =>
                some (ret (.pfn ks s s') (.tlam ks.length (.lam s.tr (.unpack 0 t (.var 0)))))
            | some ⟨_, y, t⟩ => some (ret (.fn ks s y) (.tlam ks.length (.lam s.tr t)))
            | none => none
        | none => none
    | .app f x =>
        match findVar f C.env 0, findVar x C.env 0 with
        | some (.fn ks s y, tf), some (s', tx) =>
            match choose C.kinds ks s' s with
            | some w =>
              let σ := w.inst ks.length 0
              (sub C.kinds s' (s.subst σ)).map fun c =>
                ⟨Bool.false, y.subst σ, .app (.tapp tf (w.trs ks)) (.app c tx)⟩
            | none => none
        | some (.pfn ks s t, tf), some (s', tx) =>
            match choose C.kinds ks s' s with
            | some w =>
              let σ := w.inst ks.length 0
              (sub C.kinds s' (s.subst σ)).map fun c =>
                ret (t.subst σ) (.app (.tapp tf (w.trs ks)) (.app c tx))
            | none => none
        | _, _ => none
    | .seal x T =>
        match findVar x C.env 0, elabT C T with
        | some (s, t), some y => (subA C.kinds (.ex [] s) y).map fun c =>
            ⟨y.eff, y, .app c (packVars [] t s)⟩
        | _, _ => none
    | .rec_ t ps T =>
        match elabT (C.recCtx t ps) T with
        | some (.ex [] b) =>
            let b := b.canon
            if recOk C.kinds ps.length b then
              some (ret (recTy ps.length b) (curryTm ps.length (.lam (ATy.ex [] (recBody ps.length b)).tr .rnil)))
            else none
        | _ => none
    | .roll x T =>
        match findVar x C.env 0, elabT C T with
        | some (s, t), some (.ex [] (.mu n b as)) =>
            (sub C.kinds s (.unfold n b as)).map fun c => ret (.mu n b as) (.roll n b.tr as.tr (.app c t))
        | _, _ => none
    | .unroll x =>
        match findVar x C.env 0 with
        | some (.mu n b as, t) => some (ret (.unfold n b as) (.unroll t))
        | _ => none
    | .inj l x T =>
        match findVar x C.env 0, elabT C T with
        | some (s, t), some (.ex [] (.sum r)) =>
            match r.access l with
            | some (_, s') => (sub C.kinds s s').map fun c => ret (.sum r) (.inj l (.app c t) r.tr)
            | none => none
        | _, _ => none
    | .case_ x h T =>
        match findVar x C.env 0, findVar h C.env 0, elabT C T with
        | some (.sum r, tx), some (s, th), some y =>
            (sub C.kinds s (.str (r.handlers y))).map fun c => ⟨Bool.false, y, .case_ tx (.app c th) y.tr⟩
        | _, _, _ => none
    | .fix f x T U e =>
        match elabT C T with
        | some (.ex ks s) =>
            match elabT ((C.bind ks).push (some x) s) U with
            | some y =>
                match elabE (((C.push (some f) (.fn ks s y)).bind ks).push (some x) s) e with
                | some r =>
                    (subA (ks ++ C.kinds) r.ty y).map fun c =>
                      ret (.fn ks s y) (.fix (STy.fn ks s y).tr (.tlam ks.length (.lam s.tr (.app c r.tm))))
                | none => none
            | none => none
        | none => none
  def elabBs (C : Ctx) : Binds → Option Res
    | .nil => some (ret (.str .nil) .rnil)
    | .field l e Bs =>
        match elabE C e with
        | some ⟨η, .ex ks s, t⟩ => seqBs C η ks (.cons l s .nil) (.rcons l · .rnil) t
            (elabBs ((C.bind ks).push (some l) s) Bs)
        | none => none
    | .incl e Bs =>
        match elabE C e with
        | some ⟨η, .ex ks (.str r), t⟩ =>
            seqBs C η ks r id t (elabBs ((C.bind ks).push none (.str r)) Bs)
        | _ => none
  /-- `{B₁; B₂}`: `t` is the package of `B₁`'s value and `mk` makes its record from the contents; the
  last argument is the elaboration of `B₂` with the contents in scope. -/
  def seqBs (C : Ctx) (η : Bool) (ks : List Kind) (r : Row) (mk : Tm → Tm) (t : Tm) : Option Res → Option Res
    | some ⟨η₂, .ex ks₂ (.str r₂), t₂⟩ =>
        let n := ks₂.length
        let r₁ := r.rename (· + n)
        match seqRow (ks₂ ++ ks ++ C.kinds) Bool.true r₁ r₂ with
        | some r' =>
          match buildRow [(.var 0, r₂), (mk (.var 1), r₁)] r' with
          | some b => some ⟨η && η₂, .ex (ks₂ ++ ks) (.str r'),
              .unpack ks.length t (.unpack n t₂ (packVars (ks₂ ++ ks) b (.str r')))⟩
          | none => none
        | none => none
    | _ => none
end

/-- The type of a whole program, if it is accepted. -/
def Exp.type? (e : Exp) : Option ATy := (elabE {} e).map (·.ty)

/-- Accepted, and the target gives the generated term the expected type. -/
def Exp.ok (e : Exp) : Bool :=
  match elabE {} e with
  | some r => Tm.infer [] r.tm == some r.ty.tr
  | none => Bool.false

/-- Rejected by the elaborator (not merely ill-typed output). -/
def Exp.bad (e : Exp) : Bool := (elabE {} e).isNone

end OneML
