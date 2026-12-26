import OneML.PrincipalProof

/-!
# Principal types with functors as values: rules and claim (`docs/inference.md`)

The language of `OneML/Principal.lean`, where functors are values: they can be parameters, fields of modules, and results of functors. Signatures may have
functor fields. Unannotated parameters still have small types, without functors.

A functor stands for its definition: signature, body and environment. A call finds a type of the body again, as for a functor with a name before; so
its open types may differ from call to call and may mention the types that the call makes. The functor type `(X : S) -> T` is the functor whose body is some
module of signature `T` (`Exp.any`).
-/

namespace OneML.Principal

/-- A signature with functor fields `l : (X : arg) -> res`. In `arg`, name 0 stands for the abstract types of the signature itself; in `res`, name 0 is `X`
and name 1 stands for them. -/
inductive SigF where
  | base (s : Sig)
  | func (l : String) (arg res rest : SigF)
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
deriving Repr

def ExpF.isValue : ExpF → Bool
  | var _ | int | bool | lam _ | emp | typ _ | fn _ _ => true
  | ext e _ e' => e.isValue && e'.isValue
  | drop e _ | dot e _ => e.isValue
  | _ => false

namespace SigF

def sig : SigF → Sig
  | base s => s
  | func _ _ _ s => s.sig

def funLabels : SigF → List String
  | base _ => []
  | func l _ _ s => l :: s.funLabels

def kinds (s : SigF) : List Kind := s.sig.kinds

/-- Labels differ, and a rest does not have those of functor fields. -/
def WF (s : SigF) : Prop :=
  s.sig.WF ∧ s.funLabels.Nodup ∧ (∀ l ∈ s.funLabels, l ∉ s.sig.labels) ∧ ∀ ls, s.sig.rest = some ls → ∀ l ∈ s.funLabels, l ∈ ls

end SigF

/-- What an expression or a name stands for. -/
inductive Den where
  /-- a small type -/
  | sm (t : Ty)
  /-- a module with functors in it: the small fields and the others -/
  | mod (r : Ty) (big : Den)
  /-- a functor: signature, body, environment -/
  | fct (s : SigF) (e : ExpF) (Γ : Den)
  /-- a name bound to a value: typed again at each use -/
  | poly (e : ExpF) (Γ : Den)
  | nil
  /-- in environments -/
  | bind (d Γ : Den)
  /-- in modules -/
  | field (l : String) (d big : Den)

namespace Den

def subst (s : Nat → Ty) : Den → Den
  | sm t => sm (t.subst s)
  | mod r b => mod (r.subst s) (b.subst s)
  | fct g e Γ => fct g e (Γ.subst s)
  | poly e Γ => poly e (Γ.subst s)
  | nil => nil
  | bind d Γ => bind (d.subst s) (Γ.subst s)
  | field l d b => field l (d.subst s) (b.subst s)

def fillIn (s : Nat → Ty) : Den → Den
  | sm t => sm (t.fillIn s)
  | mod r b => mod (r.fillIn s) (b.fillIn s)
  | fct g e Γ => fct g e (Γ.fillIn s)
  | poly e Γ => poly e (Γ.fillIn s)
  | nil => nil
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
  | mod r b => r.WF K (.row b.labels) ∧ b.WF K
  | fct s _ Γ => s.WF ∧ Γ.WF K
  | poly _ Γ => Γ.WF K
  | nil => True
  | bind d Γ => d.WF K ∧ Γ.WF K
  | field l d b => l ∉ b.labels ∧ d.WF K ∧ b.WF K

/-- A module with small fields `r` and others `b` -/
def IsMod (d : Den) (r : Ty) (b : Den) : Prop := (d = sm (.rcd r) ∧ b = nil) ∨ (d = mod r b ∧ b ≠ nil)

/-- The small part, which is where paths `x.t` lead -/
def small : Den → Option Ty
  | sm t => some t
  | mod r _ => some (.rcd r)
  | _ => none

def IsSmall : Den → Prop
  | sm _ => True
  | _ => False

end Den

namespace SigF

/-- The functor fields of a module of the signature. `Γ` has the abstract types of the signature as name 0. -/
def funs (Γ : Den) : SigF → Den
  | base _ => .nil
  | func l a b s => .field l (.fct a (.any b) Γ) (s.funs Γ)

end SigF

/-- `{type t₁ = own 0; …}` -/
def typesOf (s : Sig) (own : Nat → Ty) : Den := .sm (.rcd (Sig.typeFields own s.types 0 .nil))

/-- Typing and matching -/
structure Rel where
  has : ExpF → List Kind → Den → List Kind → Den → Prop
  mat : SigF → List Kind → Den → Den → (Nat → Ty) → Prop

def Rel.Le (R R' : Rel) : Prop :=
  (∀ e K Γ ns d, R.has e K Γ ns d → R'.has e K Γ ns d) ∧ ∀ s K Γ d own, R.mat s K Γ d own → R'.mat s K Γ d own

section
variable (R : Rel)

/-- The small types that a name can have -/
def entryOf : Den → Entry
  | .poly e Γ => .val fun K t => ∃ d, R.has e K Γ [] d ∧ d.small = some t
  | d => .val fun _ t => d.small = some t

def envOf : Den → Env
  | .bind d Γ => entryOf R d :: envOf Γ
  | _ => []

/-- `d` is what a parameter of signature `s` stands for, with abstract types numbered from `K.length`. -/
def SelfF (s : SigF) (K : List Kind) (Γ : Den) (d : Den) : Prop :=
  let own := fun i => Ty.con (K.length + i)
  ∃ r, s.sig.Self K (envOf R Γ) own (.rcd r) ∧ d.IsMod r (s.funs (.bind (typesOf s.sig own) Γ)) ∧ d.WF (K ++ s.kinds)

/-- Calling a functor: the argument matches, and the body has a type; the parameters are filled in there. -/
def Call (F : Den) (K : List Kind) (a : Den) (ns : List Kind) (d : Den) : Prop :=
  ∃ s e Γ, F = .fct s e Γ ∧ ∃ own p b, R.mat s K Γ a own ∧ SelfF R s K Γ p ∧ R.has e (K ++ s.kinds) (.bind p Γ) ns b ∧
    d = b.subst (fill K.length s.kinds.length own)

/-- Functor fields match if they can be called with any argument of the expected signature, and the result matches. -/
def MatFuns (K : List Kind) (Γ big : Den) : SigF → Prop
  | .base _ => True
  | .func l a b s => (∃ F p ms d own, big.look l = some F ∧ a.WF ∧ b.WF ∧ SelfF R a K Γ p ∧ Call R F (K ++ a.kinds) p ms d ∧
      R.mat b (K ++ a.kinds ++ ms) (.bind p Γ) d own) ∧ MatFuns K Γ big s

def Step : Rel where
  mat s K Γ d own := ∃ r big, d.IsMod r big ∧ s.sig.Match K (envOf R Γ) (.rcd r) own ∧
    (s.sig.rest.isSome → ∀ l ∈ big.labels, l ∈ s.funLabels) ∧ MatFuns R K (.bind (typesOf s.sig own) Γ) big s
  has e K Γ ns d :=
    match e with
    | .var x => ns = [] ∧ ∃ E, Γ.get x = some E ∧ ((∃ e Γ₀, E = .poly e Γ₀ ∧ R.has e K Γ₀ [] d) ∨ ((∀ e Γ₀, E ≠ .poly e Γ₀) ∧ d = E))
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
    | .dot e l => ns = [] ∧ ∃ m r big ms, R.has e K Γ ms m ∧ m.IsMod r big ∧ m.WF K ∧ ((∃ t, r.look l = some t ∧ d = .sm t) ∨ big.look l = some d)
    | .typ w => ns = [] ∧ ∃ a, d = .sm (.typ a) ∧ w.Is K (envOf R Γ) (fun _ => .nil) a ∧ a.WF K .ty
    | .seal e s => ns = s.kinds ∧ s.WF ∧ ∃ a own ms, R.has e K Γ ms a ∧ a.WF K ∧ R.mat s K Γ a own ∧ SelfF R s K Γ d
    | .any s => ns = s.kinds ∧ s.WF ∧ SelfF R s K Γ d
    | .fn s e => ns = [] ∧ d = .fct s e Γ ∧ s.WF ∧ ∃ p ms b, SelfF R s K Γ p ∧ R.has e (K ++ s.kinds) (.bind p Γ) ms b
    | .let_ e e' =>
      if e.isValue then (∃ a, R.has e K Γ [] a) ∧ R.has e' K (.bind (.poly e Γ) Γ) ns d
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

/-! ## The rules are monotone, so `Typing` is a fixed point -/

def Env.Le (Γ Γ' : Env) : Prop := ∀ (x : Nat) (S : List Kind → Ty → Prop), Γ[x]? = some (Entry.val S) → ∃ S', Γ'[x]? = some (Entry.val S') ∧ ∀ K t, S K t → S' K t

theorem Is_mono {Γ Γ' : Env} (h : Env.Le Γ Γ') {K : List Kind} {own : Nat → Ty} : ∀ (w : WTy) {t : Ty}, w.Is K Γ own t → w.Is K Γ' own t
  | .int, _, h' | .bool, _, h' | .own _, _, h' | .nil, _, h' => h'
  | .path x _, _, ⟨S, u, h₁, h₂, h₃⟩ => by obtain ⟨S', h₄, h₅⟩ := h x S h₁; exact ⟨S', u, h₄, h₅ _ _ h₂, h₃⟩
  | .arr a b, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_mono h a h₁, Is_mono h b h₂⟩
  | .typ a, _, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_mono h a h₁⟩
  | .rcd a, _, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_mono h a h₁⟩
  | .cons _ a b, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_mono h a h₁, Is_mono h b h₂⟩

theorem Row_mono {Γ Γ' : Env} (h : Env.Le Γ Γ') {K : List Kind} {own : Nat → Ty} {tail : Ty} : ∀ (w : WTy) {t : Ty}, w.Row K Γ own tail t → w.Row K Γ' own tail t
  | .cons _ a b, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_mono h a h₁, Row_mono h b h₂⟩
  | .int, _, h' | .bool, _, h' | .own _, _, h' | .nil, _, h' | .path _ _, _, h' | .arr _ _, _, h' | .typ _, _, h' | .rcd _, _, h' => h'

theorem Fits_mono {Γ Γ' : Env} (h : Env.Le Γ Γ') {K : List Kind} {own : Nat → Ty} : ∀ (w : WTy) {t : Ty}, w.Fits K Γ own t → w.Fits K Γ' own t
  | .arr a b, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_mono h a h₁, Fits_mono h b h₂⟩
  | .rcd a, _, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Fits_mono h a h₁⟩
  | .cons _ a b, _, ⟨⟨t₁, e, h₁⟩, h₂⟩ => ⟨⟨t₁, e, Fits_mono h a h₁⟩, Fits_mono h b h₂⟩
  | .nil, _, _ => trivial
  | .int, _, h' => Is_mono h .int h'
  | .bool, _, h' => Is_mono h .bool h'
  | .own i, _, h' => Is_mono h (.own i) h'
  | .path x ls, _, h' => Is_mono h (.path x ls) h'
  | .typ a, _, h' => Is_mono h (.typ a) h'

theorem Match_mono {Γ Γ' : Env} (h : Env.Le Γ Γ') {K : List Kind} {s : Sig} {t : Ty} {own : Nat → Ty} : s.Match K Γ t own → s.Match K Γ' t own :=
  fun ⟨r, h₁, h₂, h₃, h₄⟩ => ⟨r, h₁, h₂, Fits_mono h _ h₃, h₄⟩

theorem Self_mono {Γ Γ' : Env} (h : Env.Le Γ Γ') {K : List Kind} {s : Sig} {t : Ty} {own : Nat → Ty} : s.Self K Γ own t → s.Self K Γ' own t :=
  fun ⟨r, h₁, h₂⟩ => ⟨r, Row_mono h _ h₁, h₂⟩

section
variable {R R' : Rel} (h : R.Le R')
include h

theorem envOf_mono : ∀ Γ : Den, Env.Le (envOf R Γ) (envOf R' Γ)
  | .bind d Γ => fun x S hS => by
    cases x with
    | zero =>
      simp only [envOf, List.getElem?_cons_zero, Option.some.injEq] at hS ⊢
      cases d with
      | poly e Γ₀ =>
        simp only [entryOf, Entry.val.injEq] at hS ⊢; subst hS
        exact ⟨_, rfl, fun K t ⟨d, hd, hs⟩ => ⟨d, h.1 _ _ _ _ _ hd, hs⟩⟩
      | _ => simp only [entryOf, Entry.val.injEq] at hS ⊢; subst hS; exact ⟨_, rfl, fun K t h => h⟩
    | succ x => exact envOf_mono Γ x S hS
  | .sm _ | .mod _ _ | .fct _ _ _ | .poly _ _ | .nil | .field _ _ _ => fun x S hS => by simp [envOf] at hS

theorem SelfF_mono {s : SigF} {K : List Kind} {Γ d : Den} : SelfF R s K Γ d → SelfF R' s K Γ d :=
  fun ⟨r, h₁, h₂, h₃⟩ => ⟨r, Self_mono (envOf_mono h Γ) h₁, h₂, h₃⟩

theorem Call_mono {F : Den} {K : List Kind} {a : Den} {ns : List Kind} {d : Den} : Call R F K a ns d → Call R' F K a ns d :=
  fun ⟨s, e, Γ, e₁, own, p, b, h₁, h₂, h₃, h₄⟩ => ⟨s, e, Γ, e₁, own, p, b, h.2 _ _ _ _ _ h₁, SelfF_mono h h₂, h.1 _ _ _ _ _ h₃, h₄⟩

theorem MatFuns_mono {K : List Kind} {Γ big : Den} : ∀ {s : SigF}, MatFuns R K Γ big s → MatFuns R' K Γ big s
  | .base _, _ => trivial
  | .func _ _ _ _, ⟨⟨F, p, ms, d, own, h₁, h₂, h₂', h₃, h₄, h₅⟩, h₆⟩ =>
    ⟨⟨F, p, ms, d, own, h₁, h₂, h₂', SelfF_mono h h₃, Call_mono h h₄, h.2 _ _ _ _ _ h₅⟩, MatFuns_mono h₆⟩

theorem Step_mono : (Step R).Le (Step R') := by
  constructor
  · intro e K Γ ns d hd
    cases e with
    | var x =>
      obtain ⟨h₁, E, h₂, h₃⟩ := hd
      exact ⟨h₁, E, h₂, h₃.imp (fun ⟨e, Γ₀, h₄, h₅⟩ => ⟨e, Γ₀, h₄, h.1 _ _ _ _ _ h₅⟩) id⟩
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
    | dot e l => obtain ⟨h₁, m, r, big, ms, h₂, h₃⟩ := hd; exact ⟨h₁, m, r, big, ms, h.1 _ _ _ _ _ h₂, h₃⟩
    | typ w => obtain ⟨h₁, a, h₂, h₃, h₄⟩ := hd; exact ⟨h₁, a, h₂, Is_mono (envOf_mono h Γ) w h₃, h₄⟩
    | «seal» e s =>
      obtain ⟨h₁, h₂, a, own, ms, h₃, h₄, h₅, h₆⟩ := hd
      exact ⟨h₁, h₂, a, own, ms, h.1 _ _ _ _ _ h₃, h₄, h.2 _ _ _ _ _ h₅, SelfF_mono h h₆⟩
    | any s => exact ⟨hd.1, hd.2.1, SelfF_mono h hd.2.2⟩
    | fn s e => obtain ⟨h₁, h₂, h₃, p, ms, b, h₄, h₅⟩ := hd; exact ⟨h₁, h₂, h₃, p, ms, b, SelfF_mono h h₄, h.1 _ _ _ _ _ h₅⟩
    | let_ e e' =>
      simp only [Step] at hd ⊢
      split at hd
      · next hv => rw [ite_eq_left hv]; exact ⟨hd.1.imp fun a => h.1 _ _ _ _ _, h.1 _ _ _ _ _ hd.2⟩
      · next hv => rw [ite_eq_right hv]; obtain ⟨ms, a, ns', h₁, h₂, h₃⟩ := hd; exact ⟨ms, a, ns', h₁, h.1 _ _ _ _ _ h₂, h.1 _ _ _ _ _ h₃⟩
  · intro s K Γ d own ⟨r, big, h₁, h₂, h₃, h₄⟩
    exact ⟨r, big, h₁, Match_mono (envOf_mono h Γ) h₂, h₃, MatFuns_mono h h₄⟩

end

theorem typing_le {R : Rel} (h : (Step R).Le R) : Typing.Le R := ⟨fun _ _ _ _ _ hd => hd R h, fun _ _ _ _ _ hd => hd R h⟩

theorem typing_intro : (Step Typing).Le Typing :=
  ⟨fun _ _ _ _ _ hd R h => h.1 _ _ _ _ _ ((Step_mono (typing_le h)).1 _ _ _ _ _ hd),
    fun _ _ _ _ _ hd R h => h.2 _ _ _ _ _ ((Step_mono (typing_le h)).2 _ _ _ _ _ hd)⟩

theorem typing_elim : Typing.Le (Step Typing) := typing_le (Step_mono typing_intro)

end OneML.Principal
