/-!
# Principal types for modules as records: rules and claim (`docs/inference.md`)

A small language with an unannotated `fun x => e`, records as modules, type fields, signatures with abstract types and a rest, sealing, and named
functors that may make new abstract types. This file has the rules without any algorithm, and the claim, `PrincipalTypes`. The proof is in
`OneML/PrincipalProof.lean`.

* All types are ground. Abstract types and rests are constants, numbered in the order in which they come into scope: with `K` in scope, the next one
  has number `K.length`. So no type ever has to be shifted.
* A name bound to a value stands for *all* types of the value, found again at each use. This replaces type schemes. The same holds for functors: each
  application may use another type of the body, which may mention the abstract types that this application makes. Such a functor has the type
  `∀ α : Ωⁿ → Ω. S → ∃ β₁ … βₙ. … α β₁ … βₙ …` in System Fω.
* Typing is defined by recursion on the expression.
-/

namespace OneML.Principal

/-- Kinds: types, and rows without the given labels. -/
inductive Kind where
  | ty
  | row (lacks : List String)
  /-- type constructors with `m + 1` parameters -/
  | con (m : Nat)
deriving DecidableEq, Repr

/-- Types and rows. A row is `nil`, a constant, or a field in front of a row; the labels are in order. -/
inductive Ty where
  | int
  | bool
  | con (i : Nat)
  /-- an unknown; only in schemes, never well-formed -/
  | unk (i : Nat)
  | arr (a b : Ty)
  | typ (a : Ty)
  | rcd (r : Ty)
  | nil
  | cons (l : String) (a r : Ty)
  /-- the constant `c`, a type constructor, applied. Several arguments `a₀, …, aₘ` are written as one type, `a₀ → … → aₘ`. -/
  | app (c : Nat) (a : Ty)
  /-- `λa₀ … aₘ. b`, a type constructor that is known; the parameter `aᵢ` is `bv m i` in `b`. It is not itself a type. -/
  | lam (m : Nat) (b : Ty)
  | bv (m i : Nat)
deriving DecidableEq, Repr

namespace Ty

/-- Add a field, in order. -/
def insert : Ty → String → Ty → Ty
  | cons l' b r, l, a => if l < l' then cons l a (cons l' b r) else cons l' b (insert r l a)
  | r, l, a => cons l a r

def look (l : String) : Ty → Option Ty
  | cons l' a r => if l = l' then some a else look l r
  | _ => none

/-- The row without some fields. -/
def without (ls : List String) : Ty → Ty
  | cons l a r => if l ∈ ls then without ls r else cons l a (without ls r)
  | r => r

/-- Follow labels through records. -/
def follow : List String → Ty → Option Ty
  | [], t => some t
  | l :: ls, rcd r => (r.look l).bind (follow ls)
  | _ :: _, _ => none

/-- `a₀ → … → aₘ`: arguments for a type constructor with `m + 1` parameters -/
def Shape : Nat → Ty → Prop
  | 0, _ => True
  | m + 1, arr _ b => b.Shape m
  | _ + 1, _ => False

/-- The argument `aᵢ` of `a₀ → … → aₘ` -/
def nth : Nat → Nat → Ty → Ty
  | m + 1, i, arr a b => match i with | 0 => a | i + 1 => b.nth m i
  | _, _, a => a

/-- The parameters `aᵢ → … → aₘ`, where `n = m - i` -/
def idsFrom (m i : Nat) : Nat → Ty
  | 0 => bv m i
  | n + 1 => arr (bv m i) (idsFrom m (i + 1) n)

/-- All parameters, as arguments -/
def ids (m : Nat) : Ty := idsFrom m 0 m

/-- Put the arguments `a` for the parameters. -/
def inst : Ty → Ty → Ty
  | arr b c, a => arr (b.inst a) (c.inst a)
  | typ b, a => typ (b.inst a)
  | rcd r, a => rcd (r.inst a)
  | cons l b r, a => cons l (b.inst a) (r.inst a)
  | app c b, a => app c (b.inst a)
  | bv m i, a => a.nth m i
  | t, _ => t

/-- Apply a type constructor. If it is not one, the result is ill-kinded. -/
def appTy : Ty → Ty → Ty
  | lam _ b, a => b.inst a
  | con c, a => app c a
  | _, _ => lam 0 nil

/-- The body of a type constructor with `m + 1` parameters -/
def body (m : Nat) : Ty → Ty
  | lam _ b => b
  | h => h.appTy (ids m)

/-- Replace the constants. -/
def subst (s : Nat → Ty) : Ty → Ty
  | int => int
  | bool => bool
  | con i => s i
  | unk i => unk i
  | arr a b => arr (a.subst s) (b.subst s)
  | typ a => typ (a.subst s)
  | rcd r => rcd (r.subst s)
  | nil => nil
  | cons l a r => (r.subst s).insert l (a.subst s)
  | app c a => appTy (s c) (a.subst s)
  | lam m b => lam m (b.subst s)
  | bv m i => bv m i

/-- Fill in the unknowns. -/
def fillIn (s : Nat → Ty) : Ty → Ty
  | int => int
  | bool => bool
  | con i => con i
  | unk i => s i
  | arr a b => arr (a.fillIn s) (b.fillIn s)
  | typ a => typ (a.fillIn s)
  | rcd r => rcd (r.fillIn s)
  | nil => nil
  | cons l a r => insert (r.fillIn s) l (a.fillIn s)
  | app c a => app c (a.fillIn s)
  | lam m b => lam m (b.fillIn s)
  | bv m i => bv m i

/-- Mentions only the first `n` constants. -/
def Below (n : Nat) : Ty → Prop
  | con i => i < n
  | arr a b => a.Below n ∧ b.Below n
  | typ a => a.Below n
  | rcd r => r.Below n
  | cons _ a r => a.Below n ∧ r.Below n
  | app c a => c < n ∧ a.Below n
  | lam _ b => b.Below n
  | _ => True

/-- The labels are in order: `l` comes before the first one. -/
def Above (l : String) : Ty → Prop
  | cons l' _ _ => l < l'
  | _ => True

/-- The constant `c` is a type constructor, and `a` has as many arguments as it takes. -/
def Takes (K : List Kind) (c : Nat) (a : Ty) : Prop := ∃ m, K[c]? = some (.con m) ∧ a.Shape m

/-- Well-formed at a kind. With `o = some m`, the type may mention the parameters `bv m i` of a type constructor. -/
def WF (K : List Kind) (t : Ty) (k : Kind) (o : Option Nat := none) : Prop :=
  match t, k with
  | int, .ty => True
  | bool, .ty => True
  | con i, .ty => K[i]? = some .ty
  | con i, .row ls => ∃ ls', K[i]? = some (.row ls') ∧ ∀ l ∈ ls, l ∈ ls'
  | con i, .con m => K[i]? = some (.con m)
  | arr a b, .ty => a.WF K .ty o ∧ b.WF K .ty o
  | typ a, .ty => a.WF K .ty o
  | rcd r, .ty => r.WF K (.row []) o
  | nil, .row _ => True
  | cons l a r, .row ls => l ∉ ls ∧ a.WF K .ty o ∧ r.WF K (.row (l :: ls)) o ∧ r.Above l
  | app c a, .ty => Takes K c a ∧ a.WF K .ty o
  | lam m b, .con m' => m = m' ∧ b.WF K .ty (some m)
  | bv m i, .ty => o = some m ∧ i ≤ m
  | _, _ => False

end Ty

/-- Written types. `own i`: the `i`-th abstract type of the signature; `path x ls`: the type field `x.l₁.….lₙ`. -/
inductive WTy where
  | int
  | bool
  | own (i : Nat)
  | path (x : Nat) (ls : List String)
  | arr (a b : WTy)
  | typ (a : WTy)
  | rcd (r : WTy)
  | nil
  | cons (l : String) (a r : WTy)
  /-- the `i`-th abstract type of the signature, a type constructor, applied -/
  | ownA (i : Nat) (a : WTy)
  /-- the type constructor `x.l₁.….lₙ`, applied -/
  | pathA (x : Nat) (ls : List String) (a : WTy)
  /-- the parameter `i` of the type constructor with `m + 1` parameters that is being written -/
  | bv (m i : Nat)
  /-- `...x`, at the end of a row: the fields of the module `x` without `ls`, which it has. If the signature of a parameter `x` names `ls`, these are the fields in its rest. -/
  | same (x : Nat) (ls : List String)
deriving Repr

namespace WTy
def labels : WTy → List String
  | cons l _ r => l :: r.labels
  | _ => []

/-- `a₀ → … → aₘ`, as it is written: arguments for a type constructor with `m + 1` parameters. A name for a function type is one argument. -/
def Shape : Nat → WTy → Prop
  | 0, _ => True
  | m + 1, arr _ b => b.Shape m
  | _ + 1, _ => False
end WTy

/-- `{type t₁; …; type tₙ; l₁ : T₁; …; lₘ : Tₘ; ... \ lacks}`, with or without the rest. -/
structure Sig where
  types : List String
  fields : WTy
  rest : Option (List String)
deriving Repr

inductive Exp where
  | var (x : Nat)
  | int
  | bool
  | lam (e : Exp)
  | app (f e : Exp)
  /-- `{}` -/
  | emp
  /-- `{include e; l = e'}`; `e` has no `l` -/
  | ext (e : Exp) (l : String) (e' : Exp)
  /-- `include e without l`; `e` has `l` -/
  | drop (e : Exp) (l : String)
  | dot (e : Exp) (l : String)
  /-- a type as a value -/
  | typ (t : WTy)
  /-- `e :> S` -/
  | seal (e : Exp) (s : Sig)
  | let_ (e e' : Exp)
  /-- `let F (X : S) = e in e'` -/
  | letF (s : Sig) (e e' : Exp)
  /-- `F e` for a functor `F` with a name -/
  | appF (f : Nat) (e : Exp)
deriving Repr

def Exp.isValue : Exp → Bool
  | var _ | int | bool | lam _ | emp | typ _ => true
  | ext e _ e' => e.isValue && e'.isValue
  | drop e _ | dot e _ => e.isValue
  | _ => false

/-- What a name stands for, given the abstract types in scope where it is used. `cons ls h`: the path `ls` leads to the type constructor `h`. -/
inductive Entry where
  | val (types : List Kind → Ty → Prop) (cons : List String → Ty → Prop)
  /-- `arg K t s`: the argument type `t` fits, with abstract types `s`. `body K ns t`: the result, before `s` is filled in. -/
  | fct (arg : List Kind → Ty → (Nat → Ty) → Prop) (body : List Kind → List Kind → Ty → Prop) (arity : Nat)

abbrev Env := List Entry

/-- A parameter: one type. -/
def Entry.mono (t : Ty) : Entry := .val (fun _ t' => t' = t) fun _ _ => False

/-- `t` has the fields of the module `x` without `ls`. -/
def RestIs (K : List Kind) (Γ : Env) (x : Nat) (ls : List String) (t : Ty) : Prop :=
  ls.Nodup ∧ ∃ S C r, Γ[x]? = some (.val S C) ∧ S K (.rcd r) ∧ (∀ l ∈ ls, (r.look l).isSome) ∧ t = r.without ls

/-- What a written type means. `N`: the constants that it may mention; more than `K` in signatures, which have their own. `p`: the parameters that it may mention, as in `Ty.WF`. -/
def WTy.Is (K : List Kind) (Γ : Env) (own : Nat → Ty) (w : WTy) (t : Ty) (N : List Kind := K) (p : Option Nat := none) : Prop :=
  match w with
  | int => t = .int
  | bool => t = .bool
  | .own i => t = own i
  | path x ls => ∃ S C u, Γ[x]? = some (.val S C) ∧ S K u ∧ u.follow ls = some (.typ t)
  | arr a b => ∃ t₁ t₂, t = .arr t₁ t₂ ∧ a.Is K Γ own t₁ N p ∧ b.Is K Γ own t₂ N p
  | typ a => ∃ t₁, t = .typ t₁ ∧ a.Is K Γ own t₁ N p
  | rcd r => ∃ t₁, t = .rcd t₁ ∧ r.Is K Γ own t₁ N p
  | nil => t = .nil
  | cons l a r => ∃ t₁ t₂, t = t₂.insert l t₁ ∧ a.Is K Γ own t₁ N p ∧ r.Is K Γ own t₂ N p
  | ownA i a => ∃ t₁, t = (own i).appTy t₁ ∧ (∃ m, (own i).WF N (.con m) ∧ a.Shape m) ∧ t₁.WF N .ty p ∧ a.Is K Γ own t₁ N p
  | pathA x ls a => ∃ S C m b t₁, Γ[x]? = some (.val S C) ∧ C ls (.lam m b) ∧ t = b.inst t₁ ∧ a.Shape m ∧ t₁.WF N .ty p ∧ a.Is K Γ own t₁ N p
  | bv m i => t = .bv m i
  | same x ls => RestIs K Γ x ls t

/-- As many arguments are meant as are written. -/
theorem WTy.Is_shape {K N : List Kind} {Γ : Env} {own : Nat → Ty} {p : Option Nat} : ∀ {m : Nat} {w : WTy} {t : Ty}, w.Shape m → w.Is K Γ own t N p → t.Shape m
  | 0, _, _, _, _ => trivial
  | m + 1, .arr _ b, _, h, ⟨_, _, e, _, h'⟩ => by subst e; exact Is_shape (m := m) (w := b) h h'

/-- The fields of a written type in front of a row. -/
def WTy.Row (K : List Kind) (Γ : Env) (own : Nat → Ty) (tail : Ty) (w : WTy) (t : Ty) (N : List Kind := K) : Prop :=
  match w with
  | cons l a r => ∃ t₁ t₂, t = t₂.insert l t₁ ∧ a.Is K Γ own t₁ N ∧ r.Row K Γ own tail t₂ N
  | same x ls => tail = .nil ∧ RestIs K Γ x ls t
  | _ => t = tail

/-- `...x` at the end of a row -/
def WTy.same? : WTy → Option (Nat × List String)
  | cons _ _ r => r.same?
  | same x ls => some (x, ls)
  | _ => none

/-- If the written row ends in `...x`, then `t` has exactly these fields beside `ls₀`. No field may be dropped here: a row that ends in an unknown rest could have any others, and then there is no best type. -/
def WTy.Ends (K : List Kind) (Γ : Env) (w : WTy) (ls₀ : List String) (t : Ty) : Prop :=
  ∀ x ls, w.same? = some (x, ls) → ls₀.Nodup ∧ RestIs K Γ x ls (t.without ls₀)

/-- A type fits a written type (rule A): fields may be dropped in records and in results, not in what a function takes, and not where the
signature has a name for a type. For a row: it has the fields. -/
def WTy.Fits (K : List Kind) (Γ : Env) (own : Nat → Ty) : WTy → Ty → Prop
  | arr a b, t => ∃ t₁ t₂, t = .arr t₁ t₂ ∧ a.Is K Γ own t₁ ∧ b.Fits K Γ own t₂
  | rcd r, t => ∃ t₁, t = .rcd t₁ ∧ r.Fits K Γ own t₁ ∧ r.Ends K Γ r.labels t₁
  | nil, _ | same _ _, _ => True
  | cons l a r, t => (∃ t₁, t.look l = some t₁ ∧ a.Fits K Γ own t₁) ∧ r.Fits K Γ own t
  | w, t => w.Is K Γ own t

namespace Sig

def labels (s : Sig) : List String := s.types ++ s.fields.labels

/-- The abstract types, and last the rest. -/
def kinds (s : Sig) : List Kind :=
  s.types.map (fun _ => .ty) ++ (match s.rest with | none => [] | some ls => [.row (s.labels ++ ls)])

/-- The labels differ, and are not listed again as lacking types. -/
def WF (s : Sig) : Prop := s.labels.Nodup

instance (s : Sig) : Decidable s.WF := inferInstanceAs (Decidable s.labels.Nodup)

/-- Type fields for the abstract types `i, i + 1, …`, in front of a row. -/
def typeFields (own : Nat → Ty) : List String → Nat → Ty → Ty
  | [], _, r => r
  | l :: ls, i, r => (typeFields own ls (i + 1) r).insert l (.typ (own i))

/-- The type of a module that has the signature, with constants `N`. -/
def Self (s : Sig) (K : List Kind) (Γ : Env) (own : Nat → Ty) (t : Ty) (N : List Kind := K) : Prop :=
  ∃ r, s.fields.Row K Γ own (if s.rest.isSome then own s.types.length else .nil) r N ∧ t = .rcd (typeFields own s.types 0 r)

/-- A module type matches (rules A, D, F): each abstract type is given by its field, and the rest is exactly what is left over. It must not have the
labels that the rest is said to lack. -/
def Match (s : Sig) (K : List Kind) (Γ : Env) (t : Ty) (own : Nat → Ty) : Prop :=
  ∃ r, t = .rcd r ∧ (∀ i l, s.types[i]? = some l → r.look l = some (.typ (own i))) ∧ s.fields.Fits K Γ own r ∧
    (∀ ls, s.rest = some ls → own s.types.length = r.without s.labels ∧ (r.without s.labels).WF K (.row (s.labels ++ ls))) ∧ s.fields.Ends K Γ s.labels r

/-- Nothing beyond the abstract types -/
def Cut (s : Sig) (own : Nat → Ty) : Prop := ∀ j, s.kinds.length ≤ j → own j = .nil

end Sig

/-- Fill in the parameters of a functor, `m` of them after the `k` constants in scope. The types it makes follow. -/
def fill (k m : Nat) (own : Nat → Ty) (i : Nat) : Ty :=
  if i < k then .con i else if i < k + m then own (i - k) else .con (i - m)

/-- `HasTy e K Γ ns t`: with abstract types `K` in scope, `e` makes the abstract types `ns` and has type `t`, which may mention them. -/
def HasTy : Exp → List Kind → Env → List Kind → Ty → Prop
  | .var x, K, Γ, ns, t => ns = [] ∧ ∃ S C, Γ[x]? = some (.val S C) ∧ S K t
  | .int, _, _, ns, t => ns = [] ∧ t = .int
  | .bool, _, _, ns, t => ns = [] ∧ t = .bool
  | .lam e, K, Γ, ns, t => ns = [] ∧ ∃ a b ms, t = .arr a b ∧ a.WF K .ty ∧ HasTy e K (.mono a :: Γ) ms b ∧ b.WF K .ty
  | .app f e, K, Γ, ns, t => ns = [] ∧ ∃ a ms ms', HasTy f K Γ ms (.arr a t) ∧ (Ty.arr a t).WF K .ty ∧ HasTy e K Γ ms' a
  | .emp, _, _, ns, t => ns = [] ∧ t = .rcd .nil
  | .ext e l e', K, Γ, ns, t => ns = [] ∧ ∃ r a ms ms', t = .rcd (r.insert l a) ∧ HasTy e K Γ ms (.rcd r) ∧ r.WF K (.row [l]) ∧
      HasTy e' K Γ ms' a ∧ a.WF K .ty
  | .drop e l, K, Γ, ns, t => ns = [] ∧ ∃ r a ms, t = .rcd r ∧ HasTy e K Γ ms (.rcd (r.insert l a)) ∧ r.WF K (.row [l]) ∧ a.WF K .ty
  | .dot e l, K, Γ, ns, t => ns = [] ∧ ∃ r ms, HasTy e K Γ ms (.rcd r) ∧ r.WF K (.row []) ∧ r.look l = some t
  | .typ w, K, Γ, ns, t => ns = [] ∧ ∃ a, t = .typ a ∧ w.Is K Γ (fun _ => .nil) a ∧ a.WF K .ty
  | .seal e s, K, Γ, ns, t => ns = s.kinds ∧ s.WF ∧ ∃ a own ms, HasTy e K Γ ms a ∧ a.WF K .ty ∧ (s.Match K Γ a own ∧ s.Cut own) ∧
      s.Self K Γ (fun i => .con (K.length + i)) t (K ++ ns) ∧ t.WF (K ++ ns) .ty
  | .let_ e e', K, Γ, ns, t =>
      if e.isValue then (∃ a, HasTy e K Γ [] a) ∧ HasTy e' K (.val (fun K' a => HasTy e K' Γ [] a) (fun _ _ => False) :: Γ) ns t
      else ∃ ms a ns', ns = ms ++ ns' ∧ HasTy e K Γ ms a ∧ HasTy e' (K ++ ms) (.mono a :: Γ) ns' t
  | .letF s e e', K, Γ, ns, t =>
      let body := fun K' ms b => ∃ p, s.Self K' Γ (fun i => .con (K'.length + i)) p (K' ++ s.kinds) ∧ p.WF (K' ++ s.kinds) .ty ∧
        HasTy e (K' ++ s.kinds) (.mono p :: Γ) ms b
      s.WF ∧ (∃ ms b, body K ms b) ∧ HasTy e' K (.fct (fun K' a own => s.Match K' Γ a own ∧ s.Cut own) body s.kinds.length :: Γ) ns t
  | .appF f e, K, Γ, ns, t => ∃ arg body m, Γ[f]? = some (.fct arg body m) ∧ ∃ a own ms b, HasTy e K Γ ms a ∧ a.WF K .ty ∧ arg K a own ∧
      body K ns b ∧ t = b.subst (fill K.length m own)

/-- A type with unknowns. Unknown `i` has a kind, `us[i].2`, and may mention the first `us[i].1` constants in scope. -/
structure Scheme where
  news : List Kind
  us : List (Nat × Kind)
  ty : Ty
deriving Repr

def Scheme.Inst (σ : Scheme) (ns : List Kind) (t : Ty) : Prop :=
  ns = σ.news ∧ ∃ s : Nat → Ty, (∀ i n k, σ.us[i]? = some (n, k) → (s i).WF ns k ∧ (s i).Below n) ∧ t = σ.ty.fillIn s

/-- **The claim** (proved: `principalTypes`): the types of a program are the instances of one scheme. -/
def PrincipalTypes : Prop :=
  ∀ e, (∃ ns t, HasTy e [] [] ns t) → ∃ σ : Scheme, ∀ ns t, HasTy e [] [] ns t ↔ σ.Inst ns t

/-! ## The rules at work -/

theorem below_of_WF {K : List Kind} : ∀ {t : Ty} {k : Kind} {o : Option Nat}, t.WF K k o → t.Below K.length
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ => trivial
  | .con i, .ty, _, h | .con i, .con _, _, h => (List.getElem?_eq_some_iff.mp h).1
  | .con i, .row _, _, ⟨_, h, _⟩ => (List.getElem?_eq_some_iff.mp h).1
  | .arr _ _, .ty, _, h => ⟨below_of_WF h.1, below_of_WF h.2⟩
  | .typ a, .ty, _, h => below_of_WF (t := a) h
  | .rcd r, .ty, _, h => below_of_WF (t := r) h
  | .cons _ _ _, .row _, _, h => ⟨below_of_WF h.2.1, below_of_WF h.2.2.1⟩
  | .app i _, .ty, _, h => ⟨h.1.elim fun _ h => (List.getElem?_eq_some_iff.mp h.1).1, below_of_WF h.2⟩
  | .lam _ b, .con _, _, h => below_of_WF (t := b) h.2

theorem below_nil {t : Ty} {k : Kind} (h : t.WF [] k) : t.Below 0 := below_of_WF h

/-- `fun x => x` has the scheme `α -> α`. -/
example : ∀ ns t, HasTy (.lam (.var 0)) [] [] ns t ↔ (Scheme.mk [] [(0, .ty)] (.arr (.unk 0) (.unk 0))).Inst ns t := by
  intro ns t
  constructor
  · rintro ⟨rfl, a, b, ms, rfl, ha, ⟨-, S, _, hS, hb⟩, -⟩
    simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.mono, Entry.val.injEq] at hS
    obtain ⟨hS, -⟩ := hS; subst hS; subst hb
    refine ⟨rfl, fun _ => b, ?_, rfl⟩
    intro i n k h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, below_nil ha⟩
    | succ i => simp at h
  · rintro ⟨rfl, s, hs, rfl⟩
    have h : (s 0).WF [] .ty := (hs 0 0 .ty rfl).1
    exact ⟨rfl, s 0, s 0, [], rfl, h, ⟨rfl, _, _, rfl, rfl⟩, h⟩

/-- `{type t; v : t}` -/
def sigT : Sig := ⟨["t"], .cons "v" (.own 0) .nil, none⟩
/-- `(fun x => x) (fun x => x)`: not a value, and of no particular type -/
def idid : Exp := .app (.lam (.var 0)) (.lam (.var 0))
/-- `G () = {M = {type t = int; v = 3} :> {type t; v : t}; f = id id}` followed by `C = G (); C.f C.M.v` (Dreyer and Blume) -/
def dreyerBlume : Exp :=
  .letF ⟨[], .nil, none⟩
    (.let_ (.seal (.ext (.ext .emp "t" (.typ .int)) "v" .int) sigT) (.ext (.ext .emp "M" (.var 0)) "f" idid))
    (.let_ (.appF 0 .emp) (.app (.dot (.var 0) "f") (.dot (.dot (.var 0) "M") "v")))

/-- `idid : a -> a` for every `a`. -/
theorem idid_ty {K : List Kind} {Γ : Env} {a : Ty} (h : a.WF K .ty) : HasTy idid K Γ [] (.arr a a) :=
  ⟨rfl, .arr a a, [], [], ⟨rfl, _, _, [], rfl, ⟨h, h⟩, ⟨rfl, _, _, rfl, rfl⟩, ⟨h, h⟩⟩, ⟨⟨h, h⟩, ⟨h, h⟩⟩, ⟨rfl, _, _, [], rfl, h, ⟨rfl, _, _, rfl, rfl⟩, h⟩⟩

private def bodyDB : Exp := .let_ (.seal (.ext (.ext .emp "t" (.typ .int)) "v" .int) sigT) (.ext (.ext .emp "M" (.var 0)) "f" idid)
private def tyM (n : Nat) : Ty := .rcd (.cons "t" (.typ (.con n)) (.cons "v" (.con n) .nil))
private def tyDB (n : Nat) (a : Ty) : Ty := .rcd (.cons "M" (tyM n) (.cons "f" (.arr a a) .nil))

private theorem lt_tv : "t" < "v" := by decide
private theorem lt_Mf : "M" < "f" := by decide
private theorem vt : ¬ "v" < "t" := by decide
private theorem fM : ¬ "f" < "M" := by decide

private theorem new_con (K : List Kind) : (Ty.con K.length).WF (K ++ [.ty]) .ty := by simp [Ty.WF]
private theorem tyM_wf (K : List Kind) : (tyM K.length).WF (K ++ [.ty]) .ty :=
  ⟨by simp, new_con K, ⟨by decide, new_con K, trivial, trivial⟩, lt_tv⟩

/-- The body of the functor: `f` may take any type, also the one that the body makes. -/
private theorem bodyDB_ty {K : List Kind} {Γ : Env} {a : Ty} (h : a.WF (K ++ [.ty]) .ty) : HasTy bodyDB K Γ [.ty] (tyDB K.length a) := by
  refine ⟨[.ty], tyM K.length, [], rfl, ?_, ?_⟩
  · refine ⟨rfl, by decide, .rcd (.cons "t" (.typ .int) (.cons "v" .int .nil)), fun j => if j = 0 then .int else .nil, [], ?_, ?_, ⟨?_, ?_⟩, ?_, tyM_wf K⟩
    · refine ⟨rfl, .cons "t" (.typ .int) .nil, .int, [], [], by simp [Ty.insert, vt], ?_, ?_, ⟨rfl, rfl⟩, trivial⟩
      · exact ⟨rfl, .nil, .typ .int, [], [], rfl, ⟨rfl, rfl⟩, trivial, ⟨rfl, .int, rfl, rfl, trivial⟩, trivial⟩
      · exact ⟨by decide, trivial, trivial, trivial⟩
    · exact ⟨by simp, trivial, ⟨by decide, trivial, trivial, trivial⟩, lt_tv⟩
    · refine ⟨_, rfl, ?_, ⟨⟨.int, by simp [Ty.look], rfl⟩, trivial⟩, (fun ls h => by cases h), fun _ _ h => by cases h⟩
      intro i l h
      cases i with
      | zero => simp only [sigT, List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [Ty.look]
      | succ i => simp [sigT] at h
    · intro j hj; have : j ≠ 0 := by rintro rfl; simp [sigT, Sig.kinds] at hj
      simp [this]
    · exact ⟨.cons "v" (.con K.length) .nil, ⟨_, .nil, rfl, rfl, rfl⟩, by simp [sigT, tyM, Ty.insert, Sig.typeFields, lt_tv]⟩
  · refine ⟨rfl, .cons "M" (tyM K.length) .nil, .arr a a, [], [], ?_, ?_, ⟨by decide, tyM_wf K, trivial, trivial⟩, idid_ty h, ⟨h, h⟩⟩
    · simp [Ty.insert, tyDB, fM]
    · exact ⟨rfl, .nil, tyM K.length, [], [], rfl, ⟨rfl, rfl⟩, trivial, ⟨rfl, _, _, rfl, rfl⟩, tyM_wf K⟩

/-- The program of Dreyer and Blume has a type. -/
theorem dreyerBlume_ty : HasTy dreyerBlume [] [] [.ty] (.con 0) := by
  have new : (Ty.con 0).WF [.ty] .ty := new_con []
  have wM : (tyM 0).WF [.ty] .ty := tyM_wf []
  have wR : (Ty.cons "M" (tyM 0) (.cons "f" (.arr (.con 0) (.con 0)) .nil)).WF [.ty] (.row []) :=
    ⟨by simp, wM, ⟨by decide, ⟨new, new⟩, trivial, trivial⟩, lt_Mf⟩
  have self : ∀ K Γ N, (Sig.mk [] .nil none).Self K Γ (fun i => .con (K.length + i)) (.rcd .nil) N := fun _ _ _ => ⟨.nil, rfl, rfl⟩
  refine ⟨by decide, ⟨_, _, .rcd .nil, self _ _ _, trivial, bodyDB_ty (a := .int) trivial⟩, ?_⟩
  refine ⟨[.ty], tyDB 0 (.con 0), [], rfl, ?_, ?_⟩
  · refine ⟨_, _, _, rfl, .rcd .nil, fun _ => .nil, [], tyDB 0 (.con 0), ⟨rfl, rfl⟩, trivial, ?_, ⟨.rcd .nil, self _ _ _, trivial, bodyDB_ty new⟩, ?_⟩
    · exact ⟨⟨.nil, rfl, fun i l h => by simp at h, trivial, (fun ls h => by cases h), fun _ _ h => by cases h⟩, fun _ _ => rfl⟩
    · simp [tyDB, tyM, Ty.subst, fill, Ty.insert, lt_tv, lt_Mf, Sig.kinds]
  · refine ⟨rfl, .con 0, [], [], ?_, ⟨new, new⟩, ?_⟩
    · exact ⟨rfl, _, [], ⟨rfl, _, _, rfl, rfl⟩, wR, by simp [Ty.look]⟩
    · refine ⟨rfl, _, [], ⟨rfl, _, [], ⟨rfl, _, _, rfl, rfl⟩, wR, by simp [Ty.look, tyM]⟩, wM, by simp [Ty.look]⟩

end OneML.Principal
