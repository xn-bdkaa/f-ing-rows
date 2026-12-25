import OneML.FwTerms

/-!
# OneML: semantic types

    Σ ::= α σ̄ | int | bool | [= Ξ] | {r} | ∀ks. Σ → Ξ | ∀ks. Σ ⇒ Σ
    r ::= ∅ | l : Σ, r | ..ρ | ..(r)
    Ξ ::= ∃ks. Σ

These are 1ML's semantic types with rests `ρ` (`docs/1ml.md`):

* a type variable has a number of parameters (`Kind.ty n`) and is applied to that many small types;
* pure functions `⇒` make no abstract types when called.

As in the target, a constructor `λᾱ. σ` is applied when it is filled in (`STy.gs`).
-/

namespace OneML

open Fw (FTy FTys Tm)

abbrev Label := String

/-- The label under which the target keeps a rest. Programs cannot use it. -/
def restLabel : Label := "•"

inductive Kind where
  /-- A type constructor with `n` parameters; a type for `n = 0`. -/
  | ty : Nat → Kind
  | row : List Label → Kind
  deriving Repr, DecidableEq, Inhabited

/-- What `μβ. λᾱ` binds, with `n` parameters: the parameters `0 … n-1`, and `β = n`. -/
def muK (n : Nat) : List Kind := List.replicate n (.ty 0) ++ [.ty n]

theorem muK_length (n : Nat) : (muK n).length = n + 1 := by simp [muK]

mutual
  inductive STy where
    | var : Nat → STys → STy
    | int : STy
    | bool : STy
    /-- `[= Ξ]`: the type of `type T`. -/
    | typ : ATy → STy
    | str : Row → STy
    /-- `∀ks. Σ → Ξ`, impure. -/
    | fn : List Kind → STy → ATy → STy
    /-- `∀ks. Σ ⇒ Σ'`, pure. -/
    | pfn : List Kind → STy → STy → STy
    /-- `(μβ. λᾱ. σ) σ̄`, a recursive type with `n` parameters. It equals only itself, not its unfolding. -/
    | mu : Nat → STy → STys → STy
    /-- `⟨l₁ : Σ₁, …⟩`, one of these alternatives. It has no rest. -/
    | sum : Row → STy
  inductive STys where
    | nil : STys
    | cons : STy → STys → STys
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

deriving instance Repr for STy, STys, ATy, Row, Tail
deriving instance DecidableEq for STy, STys, ATy, Row, Tail
instance : Inhabited STy := ⟨.int⟩
instance : Inhabited ATy := ⟨.ex [] .int⟩
instance : Inhabited Row := ⟨.nil⟩

def STys.length : STys → Nat
  | .nil => 0
  | .cons _ as => as.length + 1

/-- The `i`-th argument; `int` if there is none. -/
def STys.get : STys → Nat → STy
  | .nil, _ => .int
  | .cons a _, 0 => a
  | .cons _ as, i + 1 => as.get i

def STys.ofList : List STy → STys
  | [] => .nil
  | a :: as => .cons a (.ofList as)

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

/-- A record written out, without a rest. -/
def Row.closed : Row → Bool
  | .nil => true
  | .cons _ _ r => r.closed
  | .tail _ => false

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

/-! ## Renaming -/

def liftR (n : Nat) (f : Nat → Nat) : Nat → Nat := fun i => if i < n then i else f (i - n) + n

mutual
  def STy.rename (f : Nat → Nat) : STy → STy
    | .var i as => .var (f i) (as.rename f)
    | .int => .int
    | .bool => .bool
    | .typ x => .typ (x.rename f)
    | .str r => .str (r.rename f)
    | .fn ks s x => .fn ks (s.rename (liftR ks.length f)) (x.rename (liftR ks.length f))
    | .mu n b as => .mu n (b.rename (liftR (muK n).length f)) (as.rename f)
    | .sum r => .sum (r.rename f)
    | .pfn ks s t => .pfn ks (s.rename (liftR ks.length f)) (t.rename (liftR ks.length f))
  def STys.rename (f : Nat → Nat) : STys → STys
    | .nil => .nil
    | .cons a as => .cons (a.rename f) (as.rename f)
  def ATy.rename (f : Nat → Nat) : ATy → ATy
    | .ex ks s => .ex ks (s.rename (liftR ks.length f))
  def Row.rename (f : Nat → Nat) : Row → Row
    | .nil => .nil
    | .cons l s r => .cons l (s.rename f) (r.rename f)
    | .tail t => .tail (t.rename f)
  def Tail.rename (f : Nat → Nat) : Tail → Tail
    | .var j => .var (f j)
    | .nest r => .nest (r.rename f)
end

/-! ## Ground substitution: types for variables without parameters -/

inductive GImg where
  | ren : Nat → GImg
  | gnd : STy → GImg

/-- What each variable becomes. Row variables are only renamed; one that has nowhere to go (which happens
in no well-formed type) becomes the empty row. -/
structure GSub where
  ty : Nat → GImg
  row : Nat → Option Nat

def GImg.rename (f : Nat → Nat) : GImg → GImg
  | .ren j => .ren (f j)
  | .gnd t => .gnd (t.rename f)

def GSub.lift (g : GSub) (n : Nat) : GSub where
  ty i := if i < n then .ren i else (g.ty (i - n)).rename (· + n)
  row i := if i < n then some i else (g.row (i - n)).map (· + n)

mutual
  def STy.gs (g : GSub) : STy → STy
    | .var i as => match g.ty i with
      | .ren j => .var j (as.gs g)
      | .gnd t => t
    | .int => .int
    | .bool => .bool
    | .typ x => .typ (x.gs g)
    | .str r => .str (r.gs g)
    | .fn ks s x => .fn ks (s.gs (g.lift ks.length)) (x.gs (g.lift ks.length))
    | .mu n b as => .mu n (b.gs (g.lift (muK n).length)) (as.gs g)
    | .sum r => .sum (r.gs g)
    | .pfn ks s t => .pfn ks (s.gs (g.lift ks.length)) (t.gs (g.lift ks.length))
  def STys.gs (g : GSub) : STys → STys
    | .nil => .nil
    | .cons a as => .cons (a.gs g) (as.gs g)
  def ATy.gs (g : GSub) : ATy → ATy
    | .ex ks s => .ex ks (s.gs (g.lift ks.length))
  def Row.gs (g : GSub) : Row → Row
    | .nil => .nil
    | .cons l s r => .cons l (s.gs g) (r.gs g)
    | .tail t => .tail (t.gs g)
  def Tail.gs (g : GSub) : Tail → Tail
    | .var j => match g.row j with
      | some k => .var k
      | none => .nest .nil
    | .nest r => .nest (r.gs g)
end

/-- The arguments of a constructor with `n` parameters. -/
def argG (n : Nat) (as : STys) : GSub where
  ty i := if i < n then .gnd (as.get i) else .ren (i - n)
  row i := if i < n then none else some (i - n)

/-! ## Substitution -/

/-- `λ n. body`; the parameters are `0 … n-1`. For `n = 0` a type. -/
structure Con where
  arity : Nat
  body : STy
  deriving Repr, DecidableEq, Inhabited

def Con.rename (f : Nat → Nat) (c : Con) : Con := ⟨c.arity, c.body.rename (liftR c.arity f)⟩

inductive Img where
  | ren : Nat → Img
  | con : Con → Img

/-- What each variable becomes, read according to its kind. -/
structure Subst where
  ty : Nat → Img
  row : Nat → Tail

def Img.rename (f : Nat → Nat) : Img → Img
  | .ren j => .ren (f j)
  | .con c => .con (c.rename f)

def Subst.lift (σ : Subst) (n : Nat) : Subst where
  ty i := if i < n then .ren i else (σ.ty (i - n)).rename (· + n)
  row i := if i < n then .var i else (σ.row (i - n)).rename (· + n)

mutual
  def STy.subst (σ : Subst) : STy → STy
    | .var i as => match σ.ty i with
      | .ren j => .var j (as.subst σ)
      | .con c => c.body.gs (argG c.arity (as.subst σ))
    | .int => .int
    | .bool => .bool
    | .typ x => .typ (x.subst σ)
    | .str r => .str (r.subst σ)
    | .fn ks s x => .fn ks (s.subst (σ.lift ks.length)) (x.subst (σ.lift ks.length))
    | .mu n b as => .mu n (b.subst (σ.lift (muK n).length)) (as.subst σ)
    | .sum r => .sum (r.subst σ)
    | .pfn ks s t => .pfn ks (s.subst (σ.lift ks.length)) (t.subst (σ.lift ks.length))
  def STys.subst (σ : Subst) : STys → STys
    | .nil => .nil
    | .cons a as => .cons (a.subst σ) (as.subst σ)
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
  ty : Nat → Con
  row : Nat → Tail

/-- Fill in the `n` innermost variables and move the others under `m` new binders. -/
def Wits.inst (w : Wits) (n m : Nat) : Subst where
  ty i := if i < n then .con (w.ty i) else .ren (i - n + m)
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
  | .ty _ => false
  | .row _ => true

/-! ## Small, plain and canonical types -/

mutual
  /-- Binds nothing, mentions no declared rest, and has no pure function. A type variable stands only for a
  small type, or a constructor with a small body. -/
  def STy.small : STy → Bool
    | .var _ as => as.small
    | .int | .bool => true
    | .typ x => x.small
    | .str r => r.small
    | .fn ks s x => ks.isEmpty && s.small && x.small
    | .mu _ b as => b.small && as.small
    | .sum r => r.small
    | .pfn _ _ _ => false
  def STys.small : STys → Bool
    | .nil => true
    | .cons a as => a.small && as.small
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
  /-- Binds no row variable. A row variable stands only for plain fields. -/
  def STy.plain : STy → Bool
    | .var _ _ | .int | .bool => true
    | .typ x => x.plain
    | .str r => r.plain
    | .fn ks s x => ks.all (!·.isRow) && s.plain && x.plain
    | .mu _ _ _ => true
    | .sum r => r.plain
    | .pfn ks s t => ks.all (!·.isRow) && s.plain && t.plain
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

/-- Insert a field, keeping the labels sorted. -/
def insertField (f : Label × STy) : List (Label × STy) → List (Label × STy)
  | [] => [f]
  | g :: gs => if f.1 ≤ g.1 then f :: g :: gs else g :: insertField f gs

mutual
  /-- The same type with every record flat and its labels sorted. -/
  def STy.canon : STy → STy
    | .var i as => .var i as.canon
    | .int => .int
    | .bool => .bool
    | .typ x => .typ x.canon
    | .str r => .str (.ofFlat r.canon r.rest)
    | .fn ks s x => .fn ks s.canon x.canon
    | .mu n b as => .mu n b.canon as.canon
    | .sum r => .sum (.ofFlat r.canon r.rest)
    | .pfn ks s t => .pfn ks s.canon t.canon
  def STys.canon : STys → STys
    | .nil => .nil
    | .cons a as => .cons a.canon as.canon
  def ATy.canon : ATy → ATy
    | .ex ks s => .ex ks s.canon
  def Row.canon : Row → List (Label × STy)
    | .nil => []
    | .cons l s r => insertField (l, s.canon) r.canon
    | .tail t => t.canon
  def Tail.canon : Tail → List (Label × STy)
    | .var _ => []
    | .nest r => r.canon
end

/-! ## Well-formed types -/

/-- The labels of a record, and its rest, fit together: labels are distinct, none is `•`, and the rest
contains none of them. -/
def Row.okB (Γ : KCtx) (r : Row) : Bool :=
  decide r.labels.Nodup && !r.labels.contains restLabel &&
    match r.rest with
    | none => true
    | some j => Γ.lacksB j r.labels

mutual
  /-- Every variable is used at its kind, a constructor with the right number of arguments, each small and
  canonical; and the labels of records fit together. -/
  def STy.fine (Γ : KCtx) : STy → Bool
    | .var i as => (match Γ[i]? with
        | some (.ty n) => as.length == n
        | _ => false) && as.fine Γ
    | .int | .bool => true
    | .typ x => x.fine Γ
    | .str r => r.okB Γ && r.fine Γ
    | .fn ks s x => s.fine (ks ++ Γ) && x.fine (ks ++ Γ)
    | .mu n b as => b.fine (muK n ++ Γ) && b.small && b.canon == b && as.length == n && as.fine Γ
    | .sum r => r.closed && (r.okB Γ && r.fine Γ)
    | .pfn ks s t => s.fine (ks ++ Γ) && t.fine (ks ++ Γ)
  def STys.fine (Γ : KCtx) : STys → Bool
    | .nil => true
    | .cons a as => a.fine Γ && a.small && a.canon == a && as.fine Γ
  def ATy.fine (Γ : KCtx) : ATy → Bool
    | .ex ks s => s.fine (ks ++ Γ)
  def Row.fine (Γ : KCtx) : Row → Bool
    | .nil => true
    | .cons _ s r => s.fine Γ && r.fine Γ
    | .tail t => t.fine Γ
  def Tail.fine (Γ : KCtx) : Tail → Bool
    | .var j => match Γ[j]? with
        | some (.row _) => true
        | _ => false
    | .nest r => r.fine Γ
end

/-- `n` type variables. -/
def tyKinds (n : Nat) : KCtx := List.replicate n (.ty 0)

/-- A valid choice for a constructor with `n` parameters: a small, canonical, well-formed body. -/
def Con.okAt (Γ : KCtx) (n : Nat) (c : Con) : Bool :=
  c.arity == n && c.body.small && c.body.canon == c.body && c.body.fine (tyKinds n ++ Γ)

/-- A valid choice for a rest without `L`: plain and well-formed. -/
def Tail.okAt (Γ : KCtx) (L : List Label) (t : Tail) : Bool :=
  t.plain && (STy.str (.tail t)).fine Γ && (Row.tail t).lacksB Γ L

def Wits.okAt (Γ : KCtx) (w : Wits) (i : Nat) : Kind → Bool
  | .ty n => (w.ty i).okAt Γ n
  | .row L => (w.row i).okAt Γ L

def Wits.ok (Γ : KCtx) (w : Wits) (ks : List Kind) : Bool :=
  (List.range ks.length).all fun i => match ks[i]? with
    | some k => w.okAt Γ i k
    | none => false

/-! ## Translation to the target

Booleans are Church-encoded, so that `if` needs nothing new there. -/

def boolF : FTy := .all 1 (.arr (.var 0 .nil) (.arr (.var 0 .nil) (.var 0 .nil)))

mutual
  def STy.tr : STy → FTy
    | .var i as => .var i as.tr
    | .int => .int
    | .bool => boolF
    | .typ x => .arr x.tr .rnil
    | .str r => r.tr
    | .fn ks s x => .all ks.length (.arr s.tr x.tr)
    | .mu n b as => .mu n b.tr as.tr
    | .sum r => .sum r.tr
    | .pfn ks s t => .all ks.length (.arr s.tr t.tr)
  def STys.tr : STys → FTys
    | .nil => .nil
    | .cons a as => .cons a.tr as.tr
  def ATy.tr : ATy → FTy
    | .ex ks s => .ex ks.length s.tr
  def Row.tr : Row → FTy
    | .nil => .rnil
    | .cons l s r => .rcons l s.tr r.tr
    | .tail t => .rcons restLabel t.tr .rnil
  def Tail.tr : Tail → FTy
    | .var j => .var j .nil
    | .nest r => r.tr
end

def Con.tr (c : Con) : Fw.Con := ⟨c.arity, c.body.tr⟩

def Wits.trs (w : Wits) (ks : List Kind) : List Fw.Con :=
  (List.range ks.length).map fun i =>
    match ks[i]? with
    | some (Kind.row _) => ⟨0, (w.row i).tr⟩
    | _ => (w.ty i).tr

end OneML
