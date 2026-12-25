import RowModules.Target

/-!
# OneML: semantic types (`docs/1ml.md`)

    Σ ::= α | int | bool | [= Ξ] | {r} | ∀ks. Σ → Ξ
    r ::= ∅ | l : Σ, r | ..ρ | ..(r)
    Ξ ::= ∃ks. Σ

One syntax for values and modules. Type variables `α` and row variables `ρ` share one de Bruijn
index space; a binder lists the kinds of its variables. A row variable's kind is the set of labels
the row must not contain. Nested rows `..(r)` come only from filling in a rest; the target keeps
them as nested records, so filling in is a plain substitution there (as in `RowModules`).
-/

namespace OneML

open RowModules (Label FTy Tm)

/-- The label under which the target keeps a rest. Programs cannot use it. -/
def restLabel : Label := "•"

inductive Kind where
  | ty : Kind
  | row : List Label → Kind
  deriving Repr, DecidableEq, Inhabited

mutual
  inductive STy where
    | var : Nat → STy
    | int : STy
    | bool : STy
    /-- `[= Ξ]`: the type of `type T`. -/
    | typ : ATy → STy
    | str : Row → STy
    /-- `∀ks. Σ → Ξ` -/
    | fn : List Kind → STy → ATy → STy
  inductive ATy where
    /-- `∃ks. Σ` -/
    | ex : List Kind → STy → ATy
  inductive Row where
    | nil : Row
    | cons : Label → STy → Row → Row
    | tail : Tail → Row
  inductive Tail where
    | var : Nat → Tail
    | nest : Row → Tail
end

deriving instance Repr for STy, ATy, Row, Tail
deriving instance DecidableEq for STy, ATy, Row, Tail
instance : Inhabited STy := ⟨.int⟩
instance : Inhabited ATy := ⟨.ex [] .int⟩
instance : Inhabited Row := ⟨.nil⟩

/-! ## Rows, seen flat -/

mutual
  def Row.fields : Row → List (Label × STy)
    | .nil => []
    | .cons l s r => (l, s) :: r.fields
    | .tail t => t.fields
  def Tail.fields : Tail → List (Label × STy)
    | .var _ => []
    | .nest r => r.fields
end

mutual
  /-- The row variable a row ends in. -/
  def Row.rest : Row → Option Nat
    | .nil => none
    | .cons _ _ r => r.rest
    | .tail t => t.rest
  def Tail.rest : Tail → Option Nat
    | .var j => some j
    | .nest r => r.rest
end

def Row.labels (r : Row) : List Label := r.fields.map Prod.fst

def Row.ofFlat : List (Label × STy) → Option Nat → Row
  | [], none => .nil
  | [], some j => .tail (.var j)
  | (l, s) :: fs, t => .cons l s (Row.ofFlat fs t)

mutual
  /-- Where the target keeps field `l`: the path through nested rests, and the field's type. A field
  labelled `•` would hide the rest, so lookup stops there. -/
  def Row.access (l : Label) : Row → Option (List Label × STy)
    | .nil => none
    | .cons k s r =>
        if k = restLabel then none else if l = k then some ([l], s) else r.access l
    | .tail t => t.access l
  def Tail.access (l : Label) : Tail → Option (List Label × STy)
    | .var _ => none
    | .nest r => (r.access l).map fun (p, s) => (restLabel :: p, s)
end

mutual
  /-- Where the target keeps the final row variable. -/
  def Row.restAccess : Row → Option (List Label × Nat)
    | .nil => none
    | .cons k _ r => if k = restLabel then none else r.restAccess
    | .tail t => t.restAccess
  def Tail.restAccess : Tail → Option (List Label × Nat)
    | .var j => some ([restLabel], j)
    | .nest r => r.restAccess.map fun (p, j) => (restLabel :: p, j)
end

/-! ## Renaming and substitution -/

def liftRen (n : Nat) (f : Nat → Nat) : Nat → Nat := fun i => if i < n then i else f (i - n) + n

mutual
  def STy.rename (f : Nat → Nat) : STy → STy
    | .var i => .var (f i)
    | .int => .int
    | .bool => .bool
    | .typ x => .typ (x.rename f)
    | .str r => .str (r.rename f)
    | .fn ks s x => .fn ks (s.rename (liftRen ks.length f)) (x.rename (liftRen ks.length f))
  def ATy.rename (f : Nat → Nat) : ATy → ATy
    | .ex ks s => .ex ks (s.rename (liftRen ks.length f))
  def Row.rename (f : Nat → Nat) : Row → Row
    | .nil => .nil
    | .cons l s r => .cons l (s.rename f) (r.rename f)
    | .tail t => .tail (t.rename f)
  def Tail.rename (f : Nat → Nat) : Tail → Tail
    | .var j => .var (f j)
    | .nest r => .nest (r.rename f)
end

/-- What each variable stands for, read according to its kind. -/
structure Subst where
  ty : Nat → STy
  row : Nat → Tail

def Subst.lift (σ : Subst) (n : Nat) : Subst where
  ty i := if i < n then .var i else (σ.ty (i - n)).rename (· + n)
  row i := if i < n then .var i else (σ.row (i - n)).rename (· + n)

mutual
  def STy.subst (σ : Subst) : STy → STy
    | .var i => σ.ty i
    | .int => .int
    | .bool => .bool
    | .typ x => .typ (x.subst σ)
    | .str r => .str (r.subst σ)
    | .fn ks s x => .fn ks (s.subst (σ.lift ks.length)) (x.subst (σ.lift ks.length))
  def ATy.subst (σ : Subst) : ATy → ATy
    | .ex ks s => .ex ks (s.subst (σ.lift ks.length))
  def Row.subst (σ : Subst) : Row → Row
    | .nil => .nil
    | .cons l s r => .cons l (s.subst σ) (r.subst σ)
    | .tail t => .tail (t.subst σ)
  def Tail.subst (σ : Subst) : Tail → Tail
    | .var j => σ.row j
    | .nest r => .nest (r.subst σ)
end

/-- What the variables of a binder are chosen to be. -/
structure Wits where
  ty : Nat → STy
  row : Nat → Tail

/-- Fill in the `n` innermost variables and move the others under `m` new binders. -/
def Wits.inst (w : Wits) (n m : Nat) : Subst where
  ty i := if i < n then w.ty i else .var (i - n + m)
  row i := if i < n then w.row i else .var (i - n + m)

/-! ## Contexts and kinds -/

/-- Kinds of the variables in scope, innermost first. -/
abbrev KCtx := List Kind

/-- `Γ ⊢ ρ_j` contains none of `L`. -/
def KCtx.lacksB (Γ : KCtx) (j : Nat) (L : List Label) : Bool :=
  match Γ[j]? with
  | some (.row L') => L.all (L'.contains ·)
  | _ => false

/-- `r` contains none of `L`. -/
def Row.lacksB (Γ : KCtx) (r : Row) (L : List Label) : Bool :=
  r.labels.all (fun l => !L.contains l) &&
    match r.rest with
    | none => true
    | some j => Γ.lacksB j L

def Kind.isRow : Kind → Bool
  | .ty => false
  | .row _ => true

/-! ## Small types, and plain types

*Small* types bind nothing and mention no rest declared by a signature (rule 3 of the note); a
type variable stands only for a small type. *Plain* types bind no row variable; a row variable
stands only for plain fields (rule 2). -/

mutual
  def STy.small : STy → Bool
    | .var _ | .int | .bool => true
    | .typ x => x.small
    | .str r => r.small
    | .fn ks s x => ks.isEmpty && s.small && x.small
  def ATy.small : ATy → Bool
    | .ex ks s => ks.isEmpty && s.small
  def Row.small : Row → Bool
    | .nil => true
    | .cons _ s r => s.small && r.small
    | .tail t => t.small
  def Tail.small : Tail → Bool
    | .var _ => false
    | .nest r => r.small
end

mutual
  def STy.plain : STy → Bool
    | .var _ | .int | .bool => true
    | .typ x => x.plain
    | .str r => r.plain
    | .fn ks s x => ks.all (!·.isRow) && s.plain && x.plain
  def ATy.plain : ATy → Bool
    | .ex ks s => ks.all (!·.isRow) && s.plain
  def Row.plain : Row → Bool
    | .nil => true
    | .cons _ s r => s.plain && r.plain
    | .tail t => t.plain
  def Tail.plain : Tail → Bool
    | .var _ => true
    | .nest r => r.plain
end

/-! ## Translation to System F

Booleans are Church-encoded, so that `if` needs nothing new in the target. -/

def boolF : FTy := .all 1 (.arr (.var 0) (.arr (.var 0) (.var 0)))

mutual
  def STy.tr : STy → FTy
    | .var i => .var i
    | .int => .int
    | .bool => boolF
    | .typ x => .arr x.tr .rnil
    | .str r => r.tr
    | .fn ks s x => .all ks.length (.arr s.tr x.tr)
  def ATy.tr : ATy → FTy
    | .ex ks s => .ex ks.length s.tr
  def Row.tr : Row → FTy
    | .nil => .rnil
    | .cons l s r => .rcons l s.tr r.tr
    | .tail t => .rcons restLabel t.tr .rnil
  def Tail.tr : Tail → FTy
    | .var j => .var j
    | .nest r => r.tr
end

def Wits.trs (w : Wits) (ks : List Kind) : List FTy :=
  (List.range ks.length).map fun i =>
    match ks[i]? with
    | some (Kind.row _) => (w.row i).tr
    | _ => (w.ty i).tr

end OneML
