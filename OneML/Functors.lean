import OneML.PrincipalProof

/-!
# Principal types with functors as values: rules and claim (`docs/inference.md`)

The language of `OneML/Principal.lean`, where functors are values: they can be parameters, fields of modules, and results of functors. Signatures may have
functor fields, and type constructors `type t a`. Unannotated parameters still have small types, without functors.

A functor stands for its definition: signature, body and environment. A call finds a type of the body again, as for a functor with a name before; so
its open types may differ from call to call and may mention the types that the call makes. The functor type `(X : S) -> T` is the functor whose body is some
module of signature `T` (`Exp.any`).
-/

namespace OneML.Principal

/-- A signature with functor fields `l : (X : arg) -> res`. In `arg`, name 0 stands for the abstract types of the signature itself; in `res`, name 0 is `X`
and name 1 stands for them. -/
inductive SigF where
  | base (s : Sig)
  /-- a signature whose rest may also hold large fields: polymorphic values, type constructors, functors -/
  | large (types : List String) (fields : WTy) (rest : List String)
  | func (l : String) (arg res rest : SigF)
  /-- `type l a`: a type constructor. These are the last abstract types of the signature, in order. -/
  | con (l : String) (m : Nat) (rest : SigF)
  /-- `l : 'a₁ … 'aₙ => w`: a polymorphic value. In `w`, `own i` is `'aᵢ`, and name 0 stands for the abstract types of the signature. -/
  | val (l : String) (n : Nat) (w : WTy) (rest : SigF)
deriving Repr

inductive ExpF where
  | var (x : Nat)
  | int
  | bool
  | lam (e : ExpF)
  | app (f e : ExpF)
  | emp
  | ext (e : ExpF) (l : String) (e' : ExpF)
  | drop (e : ExpF) (l : String)
  | dot (e : ExpF) (l : String)
  | typ (t : WTy)
  | seal (e : ExpF) (s : SigF)
  | let_ (e e' : ExpF)
  /-- `fun (X : S) => e` -/
  | fn (s : SigF) (e : ExpF)
  /-- some module with this signature -/
  | any (s : SigF)
  /-- a new reference: a record of the functions that read and write it (`refT`) -/
  | ref (e : ExpF)
  /-- `type a₀ … aₘ => t` -/
  | tcon (m : Nat) (t : WTy)
  /-- `{include e; val l = e'}`, where `e'` is a value: the field has its most general type (rule G) -/
  | extP (e : ExpF) (l : String) (e' : ExpF)
  /-- a module with polymorphic fields where a small type is needed: an instance of each -/
  | low (e : ExpF)
  /-- some value of type `'a₁ … 'aₙ => w` -/
  | anyV (n : Nat) (w : WTy)
deriving Repr

def ExpF.isValue : ExpF → Bool
  | var _ | int | bool | lam _ | emp | typ _ | fn _ _ | tcon _ _ => true
  | ext e _ e' | extP e _ e' => e.isValue && e'.isValue
  | drop e _ | dot e _ | low e => e.isValue
  | _ => false

/-- References to `a`: `{get : {} -> a; set : a -> {}}` -/
def refT (a : Ty) : Ty := .rcd (.cons "get" (.arr (.rcd .nil) a) (.cons "set" (.arr a (.rcd .nil)) .nil))

namespace SigF

def sig : SigF → Sig
  | base s => s
  | large ts w ls => ⟨ts, w, some ls⟩
  | func _ _ _ s => s.sig
  | con _ _ s => s.sig
  | val _ _ _ s => s.sig

def funLabels : SigF → List String
  | base _ | large _ _ _ => []
  | func l _ _ s => l :: s.funLabels
  | con l _ s => l :: s.funLabels
  | val l _ _ s => l :: s.funLabels

/-- One for each type constructor -/
def conKinds : SigF → List Kind
  | base _ | large _ _ _ => []
  | func _ _ _ s => s.conKinds
  | con _ m s => .con m :: s.conKinds
  | val _ _ _ s => s.conKinds

def kinds (s : SigF) : List Kind := s.sig.kinds ++ s.conKinds

/-- May the rest hold large fields? -/
def isLarge : SigF → Bool
  | base _ => false
  | large _ _ _ => true
  | func _ _ _ s | con _ _ s | val _ _ _ s => s.isLarge

/-- The rest does not have the labels `ls` either. -/
def wide (ls : List String) : SigF → SigF
  | base s => base s
  | large ts w ls₀ => large ts w (ls₀ ++ ls)
  | func l a b s => func l a b (s.wide ls)
  | con l m s => con l m (s.wide ls)
  | val l n w s => val l n w (s.wide ls)

/-- The signature has a field `l`. -/
def names (s : SigF) (l : String) : Bool := s.funLabels.contains l || s.sig.labels.contains l

/-- Labels differ, and a rest does not have those of functor fields and type constructors. -/
def WF (s : SigF) : Prop :=
  s.sig.WF ∧ s.funLabels.Nodup ∧ (∀ l ∈ s.funLabels, l ∉ s.sig.labels) ∧ ∀ ls, s.sig.rest = some ls → ∀ l ∈ s.funLabels, l ∈ ls

end SigF

/-- What an expression or a name stands for. -/
inductive Den where
  /-- a small type -/
  | sm (t : Ty)
  /-- a module with functors in it: the small fields and the others -/
  | mod (r : Ty) (big : Den)
  /-- a type constructor with `m + 1` parameters: its body, with `bv m i` for the parameters -/
  | tc (m : Nat) (b : Ty)
  /-- a functor: signature, body, environment -/
  | fct (s : SigF) (e : ExpF) (Γ : Den)
  /-- a name bound to a value: typed again at each use; `a` is one of its types, for paths `x.t` -/
  | poly (e : ExpF) (Γ a : Den)
  | nil
  /-- in modules, after the large fields that are known: there are no others (`true`), or there may be others (`false`) -/
  | tail (known : Bool)
  /-- in environments -/
  | bind (d Γ : Den)
  /-- in modules -/
  | field (l : String) (d big : Den)

namespace Den

def subst (s : Nat → Ty) : Den → Den
  | sm t => sm (t.subst s)
  | tc m b => tc m (b.subst s)
  | mod r b => mod (r.subst s) (b.subst s)
  | fct g e Γ => fct g e (Γ.subst s)
  | poly e Γ a => poly e (Γ.subst s) (a.subst s)
  | nil => nil
  | tail k => tail k
  | bind d Γ => bind (d.subst s) (Γ.subst s)
  | field l d b => field l (d.subst s) (b.subst s)

def fillIn (s : Nat → Ty) : Den → Den
  | sm t => sm (t.fillIn s)
  | tc m b => tc m (b.fillIn s)
  | mod r b => mod (r.fillIn s) (b.fillIn s)
  | fct g e Γ => fct g e (Γ.fillIn s)
  | poly e Γ a => poly e (Γ.fillIn s) (a.fillIn s)
  | nil => nil
  | tail k => tail k
  | bind d Γ => bind (d.fillIn s) (Γ.fillIn s)
  | field l d b => field l (d.fillIn s) (b.fillIn s)

def labels : Den → List String
  | field l _ b => l :: b.labels
  | _ => []

def look (l : String) : Den → Option Den
  | field l' d b => if l = l' then some d else look l b
  | _ => none

def without (l : String) : Den → Den
  | field l' d b => if l = l' then b else field l' d (without l b)
  | b => b

def get : Den → Nat → Option Den
  | bind d _, 0 => some d
  | bind _ Γ, x + 1 => Γ.get x
  | _, _ => none

def WF (K : List Kind) : Den → Prop
  | sm t => t.WF K .ty
  | tc m b => b.WF K .ty (some m)
  | mod r b => r.WF K (.row b.labels) ∧ b.WF K
  | fct s _ Γ => s.WF ∧ Γ.WF K
  | poly _ Γ a => Γ.WF K ∧ a.WF K
  | nil | tail _ => True
  | bind d Γ => d.WF K ∧ Γ.WF K
  | field l d b => l ∉ b.labels ∧ d.WF K ∧ b.WF K

/-- A module with small fields `r` and others `b` -/
def IsMod (d : Den) (r : Ty) (b : Den) : Prop := (d = sm (.rcd r) ∧ b = nil) ∨ (d = mod r b ∧ b ≠ nil)

/-- The small part, which is where paths `x.t` lead -/
def small : Den → Option Ty
  | sm t => some t
  | mod r _ => some (.rcd r)
  | _ => none

/-- What paths see of a name -/
def view : Den → Option Ty
  | poly _ _ a => a.small
  | d => d.small

/-- The fields that are not small -/
def bigOf : Den → Den
  | mod _ b => b
  | _ => nil

/-- The type constructor at a path -/
def conAt : List String → Den → Option Ty
  | [], tc m b => some (.lam m b)
  | l :: ls, mod _ big => (big.look l).bind (conAt ls)
  | _, _ => none

/-- What paths to type constructors see of a name -/
def conV (ls : List String) : Den → Option Ty
  | poly _ _ a => a.conAt ls
  | d => d.conAt ls

def IsSmall : Den → Prop
  | sm _ => True
  | _ => False

end Den

/-- A module with small fields `r` and others `b` -/
def mkMod (r : Ty) : Den → Den
  | .nil => .sm (.rcd r)
  | b => .mod r b

namespace SigF

/-- The functor fields and type constructors of a module of the signature. `β` is what a large rest holds. `Γ` has the abstract types of the signature as name 0; the constructors are `own n`, …. -/
def funs (own : Nat → Ty) (Γ : Den) (β : Den := .tail false) : SigF → Nat → Den
  | base _, _ => .nil
  | large _ _ _, _ => β
  | func l a b s, n => .field l (.fct a (.any b) Γ) (s.funs own Γ β n)
  | con l m s, n => .field l (.tc m ((own n).body m)) (s.funs own Γ β (n + 1))
  | val l m w s, n => .field l (.poly (.anyV m w) Γ .nil) (s.funs own Γ β n)

/-- The type constructors only -/
def consOf (own : Nat → Ty) : SigF → Nat → Den
  | base _, _ | large _ _ _, _ => .nil
  | func _ _ _ s, n => s.consOf own n
  | con l m s, n => .field l (.tc m ((own n).body m)) (s.consOf own (n + 1))
  | val _ _ _ s, n => s.consOf own n

/-- The large fields that go into the rest. If all are known, that is noted, so that the module does not count as small. -/
def others (s : SigF) : Den → Den
  | .field l d b => if s.names l then s.others b else .field l d (s.others b)
  | .tail k => .tail k
  | _ => .tail true

/-- The rest does not have the labels that it must not have. -/
def Ok (s : SigF) (big : Den) : Prop := s.isLarge → ∀ l ∈ (s.others big).labels, ∀ ls, s.sig.rest = some ls → l ∉ ls

/-- The signature for a call: it is known which large fields the rest has. -/
def «at» (s : SigF) (big : Den) : SigF := s.wide (s.others big).labels

end SigF

/-- New constants, numbered from `k` -/
def news (k n : Nat) : Nat → Ty := fun i => if i < n then .con (k + i) else .nil

/-- `{type t₁ = own 0; …}` -/
def typesOf (s : SigF) (own : Nat → Ty) : Den := mkMod (Sig.typeFields own s.sig.types 0 .nil) (s.consOf own s.sig.kinds.length)

/-- Typing and matching -/
structure Rel where
  has : ExpF → List Kind → Den → List Kind → Den → Prop
  mat : SigF → List Kind → Den → Den → (Nat → Ty) → Prop

def Rel.Le (R R' : Rel) : Prop :=
  (∀ e K Γ ns d, R.has e K Γ ns d → R'.has e K Γ ns d) ∧ ∀ s K Γ d own, R.mat s K Γ d own → R'.mat s K Γ d own

/-- The environment as written types see it -/
def envOf : Den → Env
  | .bind d Γ => .val (fun _ t => d.view = some t) (fun ls h => d.conV ls = some h) :: envOf Γ
  | _ => []

/-- `d` is what a parameter of signature `s` stands for, with abstract types numbered from `K.length`. -/
def SelfF (s : SigF) (K : List Kind) (Γ : Den) (d : Den) (β : Den := .tail false) : Prop :=
  let own := fun i => Ty.con (K.length + i)
  ∃ r, s.sig.Self K (envOf Γ) own (.rcd r) (K ++ s.kinds) ∧ d.IsMod r (s.funs own (.bind (typesOf s own) Γ) β s.sig.kinds.length) ∧ d.WF (K ++ s.kinds)

section
variable (R : Rel)

/-- Calling a functor: the argument matches, and the body has a type; the parameters are filled in there. The large fields in the rest are known now. -/
def Call (F : Den) (K : List Kind) (a : Den) (ns : List Kind) (d : Den) : Prop :=
  ∃ s e Γ, F = .fct s e Γ ∧ s.Ok a.bigOf ∧ ∃ own p b, R.mat (s.at a.bigOf) K Γ a own ∧ SelfF (s.at a.bigOf) K Γ p (s.others a.bigOf) ∧
    R.has e (K ++ (s.at a.bigOf).kinds) (.bind p Γ) ns b ∧ d = b.subst (fill K.length (s.at a.bigOf).kinds.length own)

/-- `r'` has the fields `r`, and an instance of each polymorphic field that `p` chooses. If `p none`, there must not be fields that are not known. -/
def LowAt (K : List Kind) (p : Option String → Bool) (r : Ty) : Den → Ty → Prop
  | .nil, r' | .tail true, r' => r' = r
  | .tail false, r' => p none = false ∧ r' = r
  | .field l d b, r' => if p (some l) then ∃ t r₁, R.has (.low (.var 0)) K (.bind d .nil) [] (.sm t) ∧ LowAt K p r b r₁ ∧ r' = r₁.insert l t else LowAt K p r b r'
  | _, _ => False

/-- The fields that are matched as small fields: those that the signature names, and all others if there is a rest of small types -/
def SigF.lows (s : SigF) : Option String → Bool
  | none => s.sig.rest.isSome && !s.isLarge
  | some l => !s.funLabels.contains l && ((s.sig.rest.isSome && !s.isLarge) || s.sig.labels.contains l)

/-- Functor fields match if they can be called with any argument of the expected signature, and the result matches. A type constructor is given by its field.
A polymorphic value must have the type for new constants `'aᵢ`. -/
def MatFuns (K : List Kind) (Γ m big : Den) (own : Nat → Ty) : SigF → Nat → Prop
  | .base _, _ | .large _ _ _, _ => True
  | .func l a b s, n => (∃ F p ms d own, big.look l = some F ∧ a.WF ∧ b.WF ∧ SelfF a K Γ p ∧ Call R F (K ++ a.kinds) p ms d ∧ b.Ok d.bigOf ∧
      R.mat b (K ++ a.kinds ++ ms) (.bind p Γ) d own) ∧ MatFuns K Γ m big own s n
  | .con l j s, n => (∃ b, big.look l = some (.tc j b) ∧ own n = .lam j b) ∧ MatFuns K Γ m big own s (n + 1)
  | .val l j w s, n => (∃ t, R.has (.low (.dot (.var 0) l)) (K ++ List.replicate j .ty) (.bind m .nil) [] (.sm t) ∧
      w.Is (K ++ List.replicate j .ty) (envOf Γ) (news K.length j) t) ∧ MatFuns K Γ m big own s n

def Step : Rel where
  mat s K Γ d own := ∃ r big r', d.IsMod r big ∧ LowAt R K s.lows r big r' ∧ s.sig.Match K (envOf Γ) (.rcd r') own ∧
    MatFuns R K (.bind (typesOf s own) Γ) d big own s s.sig.kinds.length ∧
    ∀ j, s.kinds.length ≤ j → own j = .nil
  has e K Γ ns d :=
    match e with
    | .var x => ns = [] ∧ ∃ E, Γ.get x = some E ∧ ((∃ e Γ₀ a, E = .poly e Γ₀ a ∧ R.has e K Γ₀ [] d) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d = E))
    | .int => ns = [] ∧ d = .sm .int
    | .bool => ns = [] ∧ d = .sm .bool
    | .lam e => ns = [] ∧ ∃ a b ms, d = .sm (.arr a b) ∧ a.WF K .ty ∧ R.has e K (.bind (.sm a) Γ) ms (.sm b) ∧ b.WF K .ty
    | .app f e => (ns = [] ∧ ∃ a b ms ms', d = .sm b ∧ R.has f K Γ ms (.sm (.arr a b)) ∧ (Ty.arr a b).WF K .ty ∧ R.has e K Γ ms' (.sm a)) ∨
        (∃ F a ms ms', R.has f K Γ ms F ∧ F.WF K ∧ R.has e K Γ ms' a ∧ a.WF K ∧ Call R F K a ns d)
    | .emp => ns = [] ∧ d = .sm (.rcd .nil)
    | .ext e l e' => ns = [] ∧ ∃ m r big a ms ms', R.has e K Γ ms m ∧ m.IsMod r big ∧ m.WF K ∧ r.WF K (.row (l :: big.labels)) ∧ l ∉ big.labels ∧
        R.has e' K Γ ms' a ∧ a.WF K ∧ ((∃ t, a = .sm t ∧ d.IsMod (r.insert l t) big) ∨ (¬ a.IsSmall ∧ d.IsMod r (.field l a big)))
    | .drop e l => ns = [] ∧ ∃ m r big ms, R.has e K Γ ms m ∧ m.IsMod r big ∧ m.WF K ∧
        ((∃ t r', r = r'.insert l t ∧ r'.WF K (.row (l :: big.labels)) ∧ t.WF K .ty ∧ d.IsMod r' big) ∨
          ((big.look l).isSome ∧ d.IsMod r (big.without l)))
    | .dot e l => ns = [] ∧ ∃ m r big ms, R.has e K Γ ms m ∧ m.IsMod r big ∧ m.WF K ∧ ((∃ t, r.look l = some t ∧ d = .sm t) ∨
        ∃ E, big.look l = some E ∧ ((∃ e Γ₀ a, E = .poly e Γ₀ a ∧ R.has e K Γ₀ [] d) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d = E)))
    | .typ w => ns = [] ∧ ∃ a, d = .sm (.typ a) ∧ w.Is K (envOf Γ) (fun _ => .nil) a ∧ a.WF K .ty
    | .seal e s => ns = s.kinds ∧ s.WF ∧ ∃ a own ms, R.has e K Γ ms a ∧ a.WF K ∧ s.Ok a.bigOf ∧ R.mat s K Γ a own ∧ SelfF s K Γ d
    | .any s => ns = s.kinds ∧ s.WF ∧ SelfF s K Γ d
    | .ref e => ns = [] ∧ ∃ a ms, d = .sm (refT a) ∧ R.has e K Γ ms (.sm a) ∧ a.WF K .ty
    | .tcon m w => ns = [] ∧ ∃ b, d = .tc m b ∧ w.Is K (envOf Γ) (fun _ => .nil) b K (some m) ∧ b.WF K .ty (some m)
    | .extP e l e' => ns = [] ∧ e'.isValue ∧ ∃ m r big a ms, R.has e K Γ ms m ∧ m.IsMod r big ∧ m.WF K ∧ r.WF K (.row (l :: big.labels)) ∧ l ∉ big.labels ∧
        R.has e' K Γ [] a ∧ d.IsMod r (.field l (.poly e' Γ a) big)
    | .low e => ns = [] ∧ ∃ m ms t, R.has e K Γ ms m ∧ m.WF K ∧ d = .sm t ∧ (m = .sm t ∨ ∃ r big r', m = .mod r big ∧ LowAt R K (fun _ => true) r big r' ∧ t = .rcd r')
    | .anyV n w => ns = [] ∧ ∃ us t, (∀ i, i < n → (us i).WF K .ty) ∧ (∀ i, n ≤ i → us i = .nil) ∧ d = .sm t ∧ w.Is K (envOf Γ) us t ∧ t.WF K .ty
    | .fn s e => ns = [] ∧ d = .fct s e Γ ∧ s.WF ∧ ∃ p ms b, SelfF s K Γ p ∧ R.has e (K ++ s.kinds) (.bind p Γ) ms b
    | .let_ e e' =>
      if e.isValue then ∃ a, R.has e K Γ [] a ∧ R.has e' K (.bind (.poly e Γ a) Γ) ns d
      else ∃ ms a ns', ns = ms ++ ns' ∧ R.has e K Γ ms a ∧ R.has e' (K ++ ms) (.bind a Γ) ns' d

end

/-- The least relation closed under the rules -/
def Typing : Rel where
  has e K Γ ns d := ∀ R : Rel, (Step R).Le R → R.has e K Γ ns d
  mat s K Γ d own := ∀ R : Rel, (Step R).Le R → R.mat s K Γ d own

/-- `e` makes the abstract types `ns` and stands for `d`. -/
def HasDen (e : ExpF) (K : List Kind) (Γ : Den) (ns : List Kind) (d : Den) : Prop := Typing.has e K Γ ns d

structure SchemeF where
  news : List Kind
  us : List (Nat × Kind)
  den : Den

def SchemeF.Inst (σ : SchemeF) (ns : List Kind) (d : Den) : Prop :=
  ns = σ.news ∧ ∃ s : Nat → Ty, (∀ i n k, σ.us[i]? = some (n, k) → (s i).WF ns k ∧ (s i).Below n) ∧ d = σ.den.fillIn s

def PrincipalTypesF : Prop :=
  ∀ e, (∃ ns d, HasDen e [] .nil ns d) → ∃ σ : SchemeF, ∀ ns d, HasDen e [] .nil ns d ↔ σ.Inst ns d

/-! ## The type of references -/

theorem refT_subst (s : Nat → Ty) (a : Ty) : (refT a).subst s = refT (a.subst s) := by
  simp [refT, Ty.subst, Ty.insert, show ("get" : String) < "set" by decide]

theorem refT_fillIn (s : Nat → Ty) (a : Ty) : (refT a).fillIn s = refT (a.fillIn s) := by
  simp [refT, Ty.fillIn, Ty.insert, show ("get" : String) < "set" by decide]

theorem refT_WF {K : List Kind} {a : Ty} (h : a.WF K .ty) : (refT a).WF K .ty := by
  simp [refT, Ty.WF, h, Ty.Above, show ("get" : String) < "set" by decide]

/-! ## The rules are monotone, so `Typing` is a fixed point -/

section
variable {R R' : Rel} (h : R.Le R')
include h

theorem Call_mono {F : Den} {K : List Kind} {a : Den} {ns : List Kind} {d : Den} : Call R F K a ns d → Call R' F K a ns d :=
  fun ⟨s, e, Γ, e₁, ho, own, p, b, h₁, h₂, h₃, h₄⟩ => ⟨s, e, Γ, e₁, ho, own, p, b, h.2 _ _ _ _ _ h₁, h₂, h.1 _ _ _ _ _ h₃, h₄⟩

theorem LowAt_mono {K : List Kind} {p : Option String → Bool} {r : Ty} : ∀ {b : Den} {r' : Ty}, LowAt R K p r b r' → LowAt R' K p r b r'
  | .nil, _, h' | .tail true, _, h' | .tail false, _, h' => h'
  | .field l d b, r', h' => by
    unfold LowAt at h' ⊢
    split
    · next hp => rw [ite_eq_left hp] at h'; obtain ⟨t, r₁, h₁, h₂, h₃⟩ := h'; exact ⟨t, r₁, h.1 _ _ _ _ _ h₁, LowAt_mono h₂, h₃⟩
    · next hp => rw [ite_eq_right hp] at h'; exact LowAt_mono h'
  | .sm _, _, h' | .tc _ _, _, h' | .mod _ _, _, h' | .fct _ _ _, _, h' | .poly _ _ _, _, h' | .bind _ _, _, h' => h'

theorem MatFuns_mono {K : List Kind} {Γ m big : Den} {own : Nat → Ty} : ∀ {s : SigF} {n : Nat}, MatFuns R K Γ m big own s n → MatFuns R' K Γ m big own s n
  | .base _, _, _ | .large _ _ _, _, _ => trivial
  | .func _ _ _ _, _, ⟨⟨F, p, ms, d, own, h₁, h₂, h₂', h₃, h₄, ho, h₅⟩, h₆⟩ =>
    ⟨⟨F, p, ms, d, own, h₁, h₂, h₂', h₃, Call_mono h h₄, ho, h.2 _ _ _ _ _ h₅⟩, MatFuns_mono h₆⟩
  | .con _ _ _, _, ⟨h₁, h₂⟩ => ⟨h₁, MatFuns_mono h₂⟩
  | .val _ _ _ _, _, ⟨⟨t, h₁, h₁'⟩, h₂⟩ => ⟨⟨t, h.1 _ _ _ _ _ h₁, h₁'⟩, MatFuns_mono h₂⟩

theorem Step_mono : (Step R).Le (Step R') := by
  constructor
  · intro e K Γ ns d hd
    cases e with
    | var x =>
      obtain ⟨h₁, E, h₂, h₃⟩ := hd
      exact ⟨h₁, E, h₂, h₃.imp (fun ⟨e, Γ₀, a, h₄, h₅⟩ => ⟨e, Γ₀, a, h₄, h.1 _ _ _ _ _ h₅⟩) id⟩
    | int => exact hd
    | bool => exact hd
    | emp => exact hd
    | lam e => obtain ⟨h₁, a, b, ms, h₂, h₃, h₄, h₅⟩ := hd; exact ⟨h₁, a, b, ms, h₂, h₃, h.1 _ _ _ _ _ h₄, h₅⟩
    | app f e =>
      rcases hd with ⟨h₁, a, b, ms, ms', h₂, h₃, h₄, h₅⟩ | ⟨F, a, ms, ms', h₁, h₂, h₃, h₄, h₅⟩
      · exact .inl ⟨h₁, a, b, ms, ms', h₂, h.1 _ _ _ _ _ h₃, h₄, h.1 _ _ _ _ _ h₅⟩
      · exact .inr ⟨F, a, ms, ms', h.1 _ _ _ _ _ h₁, h₂, h.1 _ _ _ _ _ h₃, h₄, Call_mono h h₅⟩
    | ext e l e' =>
      obtain ⟨h₁, m, r, big, a, ms, ms', h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hd
      exact ⟨h₁, m, r, big, a, ms, ms', h.1 _ _ _ _ _ h₂, h₃, h₄, h₅, h₆, h.1 _ _ _ _ _ h₇, h₈⟩
    | drop e l => obtain ⟨h₁, m, r, big, ms, h₂, h₃⟩ := hd; exact ⟨h₁, m, r, big, ms, h.1 _ _ _ _ _ h₂, h₃⟩
    | dot e l =>
      obtain ⟨h₁, m, r, big, ms, h₂, h₃, h₄, h₅⟩ := hd
      exact ⟨h₁, m, r, big, ms, h.1 _ _ _ _ _ h₂, h₃, h₄, h₅.imp id fun ⟨E, h₆, h₇⟩ => ⟨E, h₆, h₇.imp (fun ⟨e, Γ₀, a, h₈, h₉⟩ => ⟨e, Γ₀, a, h₈, h.1 _ _ _ _ _ h₉⟩) id⟩⟩
    | extP e l e' =>
      obtain ⟨h₁, hv, m, r, big, a, ms, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hd
      exact ⟨h₁, hv, m, r, big, a, ms, h.1 _ _ _ _ _ h₂, h₃, h₄, h₅, h₆, h.1 _ _ _ _ _ h₇, h₈⟩
    | low e =>
      obtain ⟨h₁, m, ms, t, h₂, h₃, h₄, h₅⟩ := hd
      exact ⟨h₁, m, ms, t, h.1 _ _ _ _ _ h₂, h₃, h₄, h₅.imp id fun ⟨r, big, r', h₆, h₇, h₈⟩ => ⟨r, big, r', h₆, LowAt_mono h h₇, h₈⟩⟩
    | anyV n w => exact hd
    | typ w => obtain ⟨h₁, a, h₂, h₃, h₄⟩ := hd; exact ⟨h₁, a, h₂, h₃, h₄⟩
    | tcon m w => obtain ⟨h₁, a, h₂, h₃, h₄⟩ := hd; exact ⟨h₁, a, h₂, h₃, h₄⟩
    | «seal» e s =>
      obtain ⟨h₁, h₂, a, own, ms, h₃, h₄, ho, h₅, h₆⟩ := hd
      exact ⟨h₁, h₂, a, own, ms, h.1 _ _ _ _ _ h₃, h₄, ho, h.2 _ _ _ _ _ h₅, h₆⟩
    | any s => exact ⟨hd.1, hd.2.1, hd.2.2⟩
    | ref e => obtain ⟨h₁, a, ms, h₂, h₃, h₄⟩ := hd; exact ⟨h₁, a, ms, h₂, h.1 _ _ _ _ _ h₃, h₄⟩
    | fn s e => obtain ⟨h₁, h₂, h₃, p, ms, b, h₄, h₅⟩ := hd; exact ⟨h₁, h₂, h₃, p, ms, b, h₄, h.1 _ _ _ _ _ h₅⟩
    | let_ e e' =>
      simp only [Step] at hd ⊢
      split at hd
      · next hv => rw [ite_eq_left hv]; obtain ⟨a, h₁, h₂⟩ := hd; exact ⟨a, h.1 _ _ _ _ _ h₁, h.1 _ _ _ _ _ h₂⟩
      · next hv => rw [ite_eq_right hv]; obtain ⟨ms, a, ns', h₁, h₂, h₃⟩ := hd; exact ⟨ms, a, ns', h₁, h.1 _ _ _ _ _ h₂, h.1 _ _ _ _ _ h₃⟩
  · intro s K Γ d own ⟨r, big, r', h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨r, big, r', h₁, LowAt_mono h h₂, h₃, MatFuns_mono h h₄, h₅⟩

end

theorem typing_le {R : Rel} (h : (Step R).Le R) : Typing.Le R := ⟨fun _ _ _ _ _ hd => hd R h, fun _ _ _ _ _ hd => hd R h⟩

theorem typing_intro : (Step Typing).Le Typing :=
  ⟨fun _ _ _ _ _ hd R h => h.1 _ _ _ _ _ ((Step_mono (typing_le h)).1 _ _ _ _ _ hd),
    fun _ _ _ _ _ hd R h => h.2 _ _ _ _ _ ((Step_mono (typing_le h)).2 _ _ _ _ _ hd)⟩

theorem typing_elim : Typing.Le (Step Typing) := typing_le (Step_mono typing_intro)

end OneML.Principal
