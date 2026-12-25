import OneML.Syntax

/-!
# OneML: the subtyping checker

`sub Γ Σ Σ'` decides `Σ ≤ Σ'` and returns the coercion, a System F function. The choices for bound
variables are read off the other side first (`wits`): a type variable from the matching `type`
component, a row variable as **exactly the fields left over**. Then everything is checked with the
choices filled in. The rules (`OneML/Rules.lean`) allow any valid choice, so this checker can miss
some valid pairs; see `Examples.lean`.

Recursion is on fuel for now; termination without it is a theorem to prove.
-/

namespace OneML

open RowModules (Label FTy Tm)

def projs (e : Tm) : List Label → Tm
  | [] => e
  | l :: p => projs (.proj e l) p

/-! ## Reading off the choices -/

/-- The fields of `r` that are neither in `r'` nor excluded by `L`. -/
def Row.leftover (r r' : Row) (L : List Label) : Tail :=
  let fs := r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1)
  match fs, r.rest with
  | [], some j => .var j
  | _, t => .nest (Row.ofFlat fs t)

mutual
  /-- The choice for type variable `i` of the right side: where it is a `type` component. -/
  def STy.findTy (i : Nat) : STy → STy → Option STy
    | s, .typ (.ex [] (.var j)) =>
        match s with
        | .typ (.ex [] a) => if j = i then some a else none
        | _ => none
    | .str r, .str r' => Row.findTy i r r'
    | _, _ => none
  def Row.findTy (i : Nat) (r : Row) : Row → Option STy
    | .nil => none
    | .cons l s' rest =>
        (match r.access l with
          | some (_, s) => STy.findTy i s s'
          | none => none) <|> Row.findTy i r rest
    | .tail t => Tail.findTy i r t
  def Tail.findTy (i : Nat) (r : Row) : Tail → Option STy
    | .var _ => none
    | .nest r' => Row.findTy i r r'
end

mutual
  /-- The choice for row variable `i` of the right side: the fields left over where it is a rest. -/
  def STy.findRow (i : Nat) (L : List Label) : STy → STy → Option Tail
    | .str r, .str r' =>
        if r'.rest = some i then some (r.leftover r' L) else Row.findRow i L r r'
    | _, _ => none
  def Row.findRow (i : Nat) (L : List Label) (r : Row) : Row → Option Tail
    | .nil => none
    | .cons l s' rest =>
        (match r.access l with
          | some (_, s) => STy.findRow i L s s'
          | none => none) <|> Row.findRow i L r rest
    | .tail t => Tail.findRow i L r t
  def Tail.findRow (i : Nat) (L : List Label) (r : Row) : Tail → Option Tail
    | .var _ => none
    | .nest r' => Row.findRow i L r r'
end

/-- Is this a valid choice for a variable of this kind? -/
def Wits.okAt (Γ : KCtx) (w : Wits) (i : Nat) : Kind → Bool
  | .ty => (w.ty i).small
  | .row L => (w.row i).plain && (Row.tail (w.row i)).lacksB Γ L

def Wits.ok (Γ : KCtx) (w : Wits) (ks : List Kind) : Bool :=
  (List.range ks.length).all fun i => match ks[i]? with
    | some k => w.okAt Γ i k
    | none => false

/-- The choices for the variables `ks` bound on the right, if all are determined and valid. -/
def wits (Γ : KCtx) (ks : List Kind) (s s' : STy) : Option Wits :=
  let found := (List.range ks.length).all fun i => match ks[i]? with
    | some .ty => (STy.findTy i s s').isSome
    | some (.row L) => (STy.findRow i L s s').isSome
    | none => false
  let w : Wits :=
    { ty := fun i => (STy.findTy i s s').getD .int
      row := fun i => match ks[i]? with
        | some (.row L) => (STy.findRow i L s s').getD (.nest .nil)
        | _ => .nest .nil }
  if found && w.ok Γ ks then some w else none

/-! ## The checker -/

mutual
  def sub : Nat → KCtx → STy → STy → Option Tm
    | 0, _, _, _ => none
    | f + 1, Γ, s, t =>
      match s, t with
      | .var i, .var j => if i = j then some (.lam (.var i) (.var 0)) else none
      | .int, .int => some (.lam .int (.var 0))
      | .bool, .bool => some (.lam boolF (.var 0))
      | .typ x, .typ y =>
          match subA f Γ x y, subA f Γ y x with
          | some _, some _ => some (.lam (STy.typ x).tr (.lam y.tr .rnil))
          | _, _ => none
      | .str r, .str r' => (subR f Γ r r').map (.lam r.tr)
      | .fn ks s₀ x, .fn ks' s' x' =>
          match wits (ks' ++ Γ) ks s' s₀ with
          | none => none
          | some w =>
            let σ := w.inst ks.length ks'.length
            match sub f (ks' ++ Γ) s' (s₀.subst σ), subA f (ks' ++ Γ) (x.subst σ) x' with
            | some cd, some cc => some (.lam (STy.fn ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
                (.app cc (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0)))))))
            | _, _ => none
      | _, _ => none
  termination_by f => (f, 0, 0)
  /-- The record of type `r'` built from the one of type `r` in term variable 0. -/
  def subR : Nat → KCtx → Row → Row → Option Tm
    | _, _, _, .nil => some .rnil
    | f, Γ, r, .cons l t rest =>
        match r.access l with
        | none => none
        | some (p, s) =>
          match sub f Γ s t, subR f Γ r rest with
          | some c, some e => some (.rcons l (.app c (projs (.var 0) p)) e)
          | _, _ => none
    | _, _, r, .tail (.var j) =>
        match r.restAccess with
        | some (p, j') => if j' = j then some (.rcons restLabel (projs (.var 0) p) .rnil) else none
        | none => none
    | f, Γ, r, .tail (.nest r') => (subR f Γ r r').map fun e => .rcons restLabel e .rnil
  termination_by f _ _ r' => (f, 1, sizeOf r')
  def subA : Nat → KCtx → ATy → ATy → Option Tm
    | 0, _, _, _ => none
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      match wits (ks ++ Γ) ks' s s' with
      | none => none
      | some w =>
        match sub f (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length)) with
        | some c => some (.lam (ATy.ex ks s).tr (.unpack ks.length (.var 0)
            (.pack (w.trs ks') (.app c (.var 0))
              (s'.tr.subst ((RowModules.Subst.shiftBy ks.length).lift ks'.length)))))
        | none => none
  termination_by f => (f, 0, 0)
end

end OneML
