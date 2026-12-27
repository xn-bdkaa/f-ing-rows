import OneML.FunctorsProof

/-!
# Well-typed programs do not go wrong (`docs/inference.md`)

Programs run without types: `eval`. Sealing does nothing at run time, dropping fields neither. A run can go wrong: calling something that is not a function,
or taking a field that is not there. `safe` shows that typable programs do not.

The proof gives every type a meaning, a set of values (`mean`), and every functor field of a signature as well (`SigF.Mean`). An abstract type may mean *any* set of values,
which is why a client cannot depend on it.
-/

set_option linter.unusedSimpArgs false

namespace OneML.Principal

/-! ## Running -/

inductive Val where
  | int
  | bool
  /-- a type as a value -/
  | tyv
  /-- a function or a functor -/
  | clo (env : List Val) (e : ExpF)
  /-- records -/
  | rnil
  | rcons (l : String) (v r : Val)

inductive Res where
  | val (v : Val)
  | wrong
  /-- out of steps; `any` and `ref` never end -/
  | more

namespace Val

def look (l : String) : Val → Option Val
  | rcons l' v r => if l = l' then some v else look l r
  | _ => none

def remove (l : String) : Val → Val
  | rcons l' v r => if l = l' then remove l r else rcons l' v (remove l r)
  | r => r

def IsRec : Val → Prop
  | rnil => True
  | rcons _ _ r => r.IsRec
  | _ => False

end Val

def eval : Nat → List Val → ExpF → Res
  | 0, _, _ => .more
  | n + 1, env, e =>
    match e with
    | .var x => match env[x]? with | some v => .val v | none => .wrong
    | .int => .val .int
    | .bool => .val .bool
    | .lam e => .val (.clo env e)
    | .fn _ e => .val (.clo env e)
    | .app f a =>
      match eval n env f with
      | .val u => match eval n env a with | .val v => (match u with | .clo env' b => eval n (v :: env') b | _ => .wrong) | r => r
      | r => r
    | .emp => .val .rnil
    | .ext e l e' | .extP e l e' =>
      match eval n env e with
      | .val u => match eval n env e' with | .val v => (match u with | .rnil | .rcons _ _ _ => .val (.rcons l v u) | _ => .wrong) | r => r
      | r => r
    | .drop e l => match eval n env e with | .val v => (match v with | .rnil | .rcons _ _ _ => .val (v.remove l) | _ => .wrong) | r => r
    | .dot e l => match eval n env e with | .val v => (match v.look l with | some w => .val w | none => .wrong) | r => r
    | .typ _ | .tcon _ _ => .val .tyv
    | .seal e _ => eval n env e
    | .let_ e e' => match eval n env e with | .val v => eval n (v :: env) e' | r => r
    | .low e => eval n env e
    | .any _ | .anyV _ _ => .more
    -- there is no store here; see `OneML/References.lean`
    | .ref _ => .more

/-- Does not go wrong, and a value is in the set -/
def Res.In (S : Val → Prop) : Res → Prop
  | .val v => S v
  | .wrong => False
  | .more => True

/-! ## What types mean -/

/-- Fields of a record -/
abbrev Flds := String → Option Val

/-- `rows ls` is the meaning of the row without the fields `ls`. -/
structure Bare where
  ty : Val → Prop
  rows : List String → Flds → Prop

/-- The meaning of a type, or of a row. `S []` is its own. `S (ls :: q)` is the meaning at `q` of the type that the path `ls` leads to in it. -/
abbrev Sem := List (List String) → Bare

/-- The meanings of the arguments of a type constructor: `A m i` is that of argument `i`, if there are `m + 1`. -/
abbrev SemA := Nat → Nat → Sem

def Sem.ty (S : Sem) : Val → Prop := (S []).ty
def Sem.row (S : Sem) : Flds → Prop := (S []).rows []

/-- The meaning of a name or of a constant: as a type, and for the type constructor that a path leads to, what it does with the meaning of a type. The
constructor itself is at the empty path. -/
structure Mng where
  sem : Sem
  con : List String → SemA → Sem

def flds (v : Val) : Flds := fun l => v.look l

/-- Running a function value on an argument -/
def Applies (v a : Val) (S : Val → Prop) : Prop := ∃ env b, v = .clo env b ∧ ∀ n, (eval n (a :: env) b).In S

def bot : Bare := ⟨fun _ => False, fun _ _ => False⟩

def sBase (v₀ : Val) : Sem | [] => ⟨fun v => v = v₀, fun _ _ => False⟩ | _ => bot
def sArr (a b : Sem) : Sem | [] => ⟨fun v => ∀ w, a.ty w → Applies v w b.ty, fun _ _ => False⟩ | _ => bot
def sTyp (a : Sem) : Sem | [] => ⟨fun _ => True, fun _ _ => False⟩ | [] :: q => a q | _ => bot
/-- At `[] :: q`: the row itself -/
def sRcd (r : Sem) : Sem | [] => ⟨fun v => v.IsRec ∧ r.row (flds v), fun _ _ => False⟩ | (l :: ls) :: q => r ((l :: ls) :: q) | [] :: q => r q
def sNil : Sem | [] => ⟨fun _ => True, fun _ _ => True⟩ | _ => bot
def sCons (l : String) (a r : Sem) : Sem
  | [] => ⟨fun _ => True, fun ls m => bif ls.contains l then (r []).rows ls m else (∃ v, m l = some v ∧ a.ty v) ∧ (r []).rows ls m⟩
  | (l' :: ls) :: q => if l' = l then a (ls :: q) else r ((l' :: ls) :: q)
  | _ => bot

/-- The row without the fields `ls` -/
def dropS (ls : List String) (S : Sem) : Sem
  | [] => ⟨fun _ => True, fun ls' => (S []).rows (ls ++ ls')⟩
  | (l :: p) :: q => bif ls.contains l then bot else S ((l :: p) :: q)
  | [] :: _ => bot

/-- The row of a record -/
def unS (S : Sem) : Sem := fun q => S ([] :: q)

def noSem : Sem := fun _ => bot

def noSemA : SemA := fun _ _ => noSem

/-- The meaning of a type, and of its parts if it is a list of arguments. `β` is the meaning of the parameters, in the body of a type constructor. -/
def args (ρ : Nat → Mng) (t : Ty) (β : SemA) : SemA :=
  match t with
  | .int => fun _ _ => sBase .int
  | .bool => fun _ _ => sBase .bool
  | .con i => fun _ _ => (ρ i).sem
  | .unk _ => fun _ _ => noSem
  | .arr a b => fun m i => match m, i with
    | 0, _ => sArr (args ρ a β 0 0) (args ρ b β 0 0)
    | _ + 1, 0 => args ρ a β 0 0
    | m + 1, i + 1 => args ρ b β m i
  | .typ a => fun _ _ => sTyp (args ρ a β 0 0)
  | .rcd r => fun _ _ => sRcd (args ρ r β 0 0)
  | .nil => fun _ _ => sNil
  | .cons l a r => fun _ _ => sCons l (args ρ a β 0 0) (args ρ r β 0 0)
  | .app c a => fun _ _ => (ρ c).con [] (args ρ a β)
  | .lam _ _ => fun _ _ => noSem
  | .bv m i => fun _ _ => β m i

/-- The meaning of a type -/
def mean (ρ : Nat → Mng) (t : Ty) (β : SemA := noSemA) : Sem := args ρ t β 0 0

section
variable (ρ : Nat → Mng) (β : SemA)
theorem mean_int : mean ρ .int β = sBase .int := rfl
theorem mean_bool : mean ρ .bool β = sBase .bool := rfl
theorem mean_nil : mean ρ .nil β = sNil := rfl
theorem mean_con (i : Nat) : mean ρ (.con i) β = (ρ i).sem := rfl
theorem mean_arr (a b : Ty) : mean ρ (.arr a b) β = sArr (mean ρ a β) (mean ρ b β) := rfl
theorem mean_typ (a : Ty) : mean ρ (.typ a) β = sTyp (mean ρ a β) := rfl
theorem mean_rcd (a : Ty) : mean ρ (.rcd a) β = sRcd (mean ρ a β) := rfl
theorem mean_cons (l : String) (a r : Ty) : mean ρ (.cons l a r) β = sCons l (mean ρ a β) (mean ρ r β) := rfl
theorem mean_app (c : Nat) (a : Ty) : mean ρ (.app c a) β = (ρ c).con [] (args ρ a β) := rfl

theorem args_zero (i : Nat) (t : Ty) : args ρ t β 0 i = mean ρ t β := by cases t <;> rfl

theorem args_nth : ∀ (m i : Nat) (t : Ty), args ρ t β m i = mean ρ (t.nth m i) β
  | 0, i, t => by rw [args_zero, Ty.nth_zero]
  | _ + 1, 0, .arr _ _ => rfl
  | m + 1, i + 1, .arr _ b => args_nth m i b
  | _ + 1, _, .int | _ + 1, _, .bool | _ + 1, _, .con _ | _ + 1, _, .unk _ | _ + 1, _, .typ _ | _ + 1, _, .rcd _ | _ + 1, _, .nil | _ + 1, _, .cons _ _ _ | _ + 1, _, .app _ _ | _ + 1, _, .lam _ _
  | _ + 1, _, .bv _ _ => rfl
end

/-- What a type, a row or a constructor means, for a constant that stands for it -/
def mng (ρ : Nat → Mng) (t : Ty) : Mng := ⟨mean ρ t, match t with | .con i => (ρ i).con | .lam _ b => fun _ S => mean ρ b S | _ => fun _ _ => noSem⟩

theorem mng_con (ρ : Nat → Mng) (i : Nat) : mng ρ (.con i) = ρ i := rfl

/-- A meaning without constructors -/
def Sem.only (S : Sem) : Mng := ⟨S, fun _ _ => noSem⟩

/-- What a constructor does with the meanings of its arguments -/
def bodyMean (ρ : Nat → Mng) : Option Ty → SemA → Sem
  | some h => (mng ρ h).con []
  | none => fun _ => noSem

/-- The meaning of a constant that is not there -/
def nilMng : Mng := ⟨sNil, fun _ _ => noSem⟩

/-- Written types: `η` for names, `θ` for the abstract types of the signature, `β` for the parameter of the constructor that is written -/
def WTy.args (η θ : Nat → Mng) (w : WTy) (β : SemA) : SemA :=
  match w with
  | int => fun _ _ => sBase .int
  | bool => fun _ _ => sBase .bool
  | own i => fun _ _ => (θ i).sem
  | path x ls => fun _ _ q => (η x).sem (ls :: q)
  | arr a b => fun m i => match m, i with
    | 0, _ => sArr (a.args η θ β 0 0) (b.args η θ β 0 0)
    | _ + 1, 0 => a.args η θ β 0 0
    | m + 1, i + 1 => b.args η θ β m i
  | typ a => fun _ _ => sTyp (a.args η θ β 0 0)
  | rcd r => fun _ _ => sRcd (r.args η θ β 0 0)
  | nil => fun _ _ => sNil
  | cons l a r => fun _ _ => sCons l (a.args η θ β 0 0) (r.args η θ β 0 0)
  | ownA i a => fun _ _ => (θ i).con [] (a.args η θ β)
  | pathA x ls a => fun _ _ => (η x).con ls (a.args η θ β)
  | bv m i => fun _ _ => β m i
  | same x ls => fun _ _ => dropS ls (unS (η x).sem)

def WTy.mean (η θ : Nat → Mng) (w : WTy) (β : SemA := noSemA) : Sem := w.args η θ β 0 0

section
variable (η θ : Nat → Mng) (β : SemA)
theorem WTy.mean_arr (a b : WTy) : (WTy.arr a b).mean η θ β = sArr (a.mean η θ β) (b.mean η θ β) := rfl
theorem WTy.mean_typ (a : WTy) : (WTy.typ a).mean η θ β = sTyp (a.mean η θ β) := rfl
theorem WTy.mean_rcd (a : WTy) : (WTy.rcd a).mean η θ β = sRcd (a.mean η θ β) := rfl
theorem WTy.mean_cons (l : String) (a r : WTy) : (WTy.cons l a r).mean η θ β = sCons l (a.mean η θ β) (r.mean η θ β) := rfl
theorem WTy.args_zero (i : Nat) (w : WTy) : w.args η θ β 0 i = w.mean η θ β := by cases w <;> rfl
end

def WTy.rowMean (η θ : Nat → Mng) (tail : Sem) : WTy → Sem
  | cons l a r => sCons l (a.mean η θ) (r.rowMean η θ tail)
  | same x ls => dropS ls (unS (η x).sem)
  | _ => tail

/-- A row that lacks `ls` does not care about these fields. -/
def Indep (ls : List String) (S : Flds → Prop) : Prop := ∀ l ∈ ls, ∀ m m' : Flds, (∀ l', l' ≠ l → m l' = m' l') → S m → S m'

/-- It has none of the fields `ls`. -/
def Lacks (ls : List String) (S : Sem) : Prop := ∀ ls₁ : List String, (∀ l ∈ ls₁, l ∈ ls) → dropS ls₁ S = S

/-- Meanings fit the kinds. -/
def Rows (K : List Kind) (ρ : Nat → Mng) : Prop := ∀ (i : Nat) (ls : List String), K[i]? = some (.row ls) → Indep ls (ρ i).sem.row ∧ Lacks ls (ρ i).sem

/-- A constructor with `m + 1` parameters looks only at `m + 1` arguments. -/
def Dep (m : Nat) (f : SemA → Sem) : Prop := ∀ A A' : SemA, (∀ i, i ≤ m → A m i = A' m i) → f A = f A'

def Deps (K : List Kind) (ρ : Nat → Mng) : Prop := ∀ (i m : Nat), K[i]? = some (.con m) → Dep m ((ρ i).con [])

def Fit (K : List Kind) (ρ : Nat → Mng) : Prop := Rows K ρ ∧ Deps K ρ

def typesMean (θ : Nat → Mng) : List String → Nat → Sem → Sem
  | [], _, r => r
  | l :: ls, i, r => sCons l (sTyp (θ i).sem) (typesMean θ ls (i + 1) r)

/-- The small fields of modules of a signature -/
def Sig.mean (η θ : Nat → Mng) (s : Sig) : Sem :=
  sRcd (typesMean θ s.types 0 (s.fields.rowMean η θ (if s.rest.isSome then (θ s.types.length).sem else sNil)))

/-- Put a name in front. -/
def push (S : Mng) (η : Nat → Mng) : Nat → Mng
  | 0 => S
  | x + 1 => η x

/-- The abstract types of a signature, as name 0 of its functor fields -/
def ownMean (θ : Nat → Mng) (s : Sig) : Sem := sRcd (typesMean θ s.types 0 sNil)

/-- The constructors of a module of a signature; with `f`, functor fields hide later fields of the same name. -/
def SigF.conM (f : Bool) (θ : Nat → Mng) : SigF → Nat → List String → SemA → Sem
  | base _, _, _ | large _ _ _, _, _ => fun _ => noSem
  | func l _ _ s, n, ls => if f = true ∧ ls.head? = some l then fun _ => noSem else s.conM f θ n ls
  | val l _ _ s, n, ls => if f = true ∧ ls.head? = some l then fun _ => noSem else s.conM f θ n ls
  | con l _ s, n, ls => if ls.head? = some l then (if ls.tail = [] then (θ n).con [] else fun _ => noSem) else s.conM f θ (n + 1) ls

/-- Modules of a signature, for paths -/
def SigF.mng (η θ : Nat → Mng) (s : SigF) : Mng := ⟨s.sig.mean η θ, s.conM true θ s.sig.kinds.length⟩

/-- The abstract types of a signature, as name 0 of its functor fields -/
def SigF.ownMng (θ : Nat → Mng) (s : SigF) : Mng := ⟨ownMean θ s.sig, s.conM false θ s.sig.kinds.length⟩

/-- Functor fields: for any meaning of the abstract types of the argument, a call gives a module of the result's signature, for some meaning of
its abstract types. -/
def SigF.Funs (η : Nat → Mng) : SigF → Flds → Prop
  | base _, _ | large _ _ _, _ => True
  | func l a b s, m => (∃ f, m l = some f ∧ ∀ θ, Fit a.kinds θ → ∀ w, (a.sig.mean η θ).ty w → a.Funs (push (a.ownMng θ) η) (flds w) →
      Applies f w fun v => ∃ θ', Fit b.kinds θ' ∧ (b.sig.mean (push (a.mng η θ) η) θ').ty v ∧
        b.Funs (push (b.ownMng θ') (push (a.mng η θ) η)) (flds v)) ∧ s.Funs η m
  | con l _ s, m => (∃ v, m l = some v) ∧ s.Funs η m
  | val l n w s, m => (∃ v, m l = some v ∧ ∀ θ, (∀ i, n ≤ i → θ i = nilMng) → (w.mean η θ).ty v) ∧ s.Funs η m

/-- Modules of a signature -/
def SigF.Mem (η θ : Nat → Mng) (s : SigF) (v : Val) : Prop := (s.sig.mean η θ).ty v ∧ s.Funs (push (s.ownMng θ) η) (flds v)

/-- Names of an environment, as paths see them -/
def names (ρ : Nat → Mng) (Γ : Den) (x : Nat) : Mng where
  sem := match (Γ.get x).bind Den.view with | some t => mean ρ t | none => noSem
  con ls := bodyMean ρ ((Γ.get x).bind (Den.conV ls))

structure DSem where
  val : Val → Prop
  env : List Val → Prop
  big : Flds → Prop

/-- The meaning of what an expression stands for -/
def den (ρ : Nat → Mng) : Den → DSem
  | .sm t => ⟨(mean ρ t).ty, fun _ => False, fun _ => False⟩
  | .tc _ _ => ⟨fun _ => True, fun _ => False, fun _ => False⟩
  | .mod r b => ⟨fun v => v.IsRec ∧ (mean ρ r).row (flds v) ∧ (den ρ b).big (flds v), fun _ => False, fun _ => False⟩
  | .fct s e Γ => ⟨fun v => (∃ vs, v = .clo vs e ∧ (den ρ Γ).env vs) ∨
      ∃ r, e = .any r ∧ ∀ θ, Fit s.kinds θ → ∀ w, s.Mem (names ρ Γ) θ w →
        Applies v w fun v => ∃ θ', Fit r.kinds θ' ∧ r.Mem (push (s.mng (names ρ Γ) θ) (names ρ Γ)) θ' v, fun _ => False, fun _ => False⟩
  | .poly e Γ _ => ⟨fun v => (∃ vs n, (den ρ Γ).env vs ∧ eval n vs e = .val v) ∨
      ∃ n w, e = .anyV n w ∧ ∀ θ, (∀ i, n ≤ i → θ i = nilMng) → (w.mean (names ρ Γ) θ).ty v, fun _ => False, fun _ => False⟩
  | .nil => ⟨fun _ => False, fun l => l = [], fun _ => True⟩
  | .tail _ => ⟨fun _ => False, fun _ => False, fun _ => True⟩
  | .bind d Γ => ⟨fun _ => False, fun l => ∃ v l', l = v :: l' ∧ (den ρ d).val v ∧ (den ρ Γ).env l', fun _ => False⟩
  | .field l d b => ⟨fun _ => False, fun _ => False, fun m => (∃ v, m l = some v ∧ (den ρ d).val v) ∧ (den ρ b).big m⟩

open Ty

/-! ## Laws of meanings -/

theorem sCons_comm {l l' : String} (h : l ≠ l') (a b r : Sem) : sCons l a (sCons l' b r) = sCons l' b (sCons l a r) := by
  funext q
  cases q with
  | nil =>
    simp only [sCons, Bare.mk.injEq, true_and]
    funext ls m
    cases ls.contains l <;> cases ls.contains l' <;> simp only [cond_true, cond_false]
    exact propext ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩
  | cons ls q =>
    cases ls with
    | nil => rfl
    | cons m ls =>
      simp only [sCons]
      by_cases h₁ : m = l
      · subst h₁; simp [h]
      · simp [h₁]

theorem mean_insert (ρ : Nat → Mng) {l : String} {a : Ty} {β : SemA} : ∀ {r : Ty}, r.look l = none → mean ρ (r.insert l a) β = sCons l (mean ρ a β) (mean ρ r β) := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₁ : l = m
    · subst h₁; simp [look] at h
    · by_cases h₂ : l < m
      · simp [Ty.insert, h₂, mean_int, mean_bool, mean_nil, mean_con, mean_arr, mean_typ, mean_rcd, mean_cons, mean_app]
      · simp only [Ty.insert, h₂, ite_false, mean_int, mean_bool, mean_nil, mean_con, mean_arr, mean_typ, mean_rcd, mean_cons, mean_app]; rw [ih (by simpa [look, h₁] using h), sCons_comm h₁]
  | _ => intro _; simp [Ty.insert, mean_int, mean_bool, mean_nil, mean_con, mean_arr, mean_typ, mean_rcd, mean_cons, mean_app]

theorem mean_look (ρ : Nat → Mng) {l : String} {a : Ty} {ls : List String} {q : List (List String)} : ∀ {r : Ty}, r.look l = some a →
    (mean ρ r) ((l :: ls) :: q) = (mean ρ a) (ls :: q)
  | .cons m c r, h => by
    by_cases h₁ : l = m
    · simp only [look, h₁, ite_true, Option.some.injEq] at h; subst h; simp [mean_int, mean_bool, mean_nil, mean_con, mean_arr, mean_typ, mean_rcd, mean_cons, mean_app, sCons, h₁]
    · simp only [look, h₁, ite_false] at h; simp only [mean_int, mean_bool, mean_nil, mean_con, mean_arr, mean_typ, mean_rcd, mean_cons, mean_app, sCons, h₁, ite_false]; exact mean_look ρ h

theorem mean_follow (ρ : Nat → Mng) {t : Ty} : ∀ (ls : List String) {u : Ty}, u.follow ls = some (.typ t) → mean ρ t = fun q => (mean ρ u) (ls :: q)
  | [], u, h => by simp only [follow, Option.some.injEq] at h; subst h; rfl
  | l :: ls, u, h => by
    cases u with
    | rcd r =>
      simp only [follow, Option.bind_eq_some_iff] at h
      obtain ⟨a, h₁, h₂⟩ := h
      rw [mean_follow ρ ls h₂]; funext q; simp only [mean_int, mean_bool, mean_nil, mean_con, mean_arr, mean_typ, mean_rcd, mean_cons, mean_app, sRcd]; exact (mean_look ρ h₁).symm
    | _ => simp [follow] at h

theorem args_congr {ρ ρ' : Nat → Mng} {n : Nat} (h : ∀ i, i < n → ρ' i = ρ i) {β : SemA} : ∀ {t : Ty}, t.Below n → args ρ' t β = args ρ t β
  | .con i, h' => by simp only [args, h i h']
  | .arr _ _, h' => by simp only [args, args_congr h h'.1, args_congr h h'.2]
  | .typ a, h' => by simp only [args, args_congr (t := a) h h']
  | .rcd a, h' => by simp only [args, args_congr (t := a) h h']
  | .cons _ _ _, h' => by simp only [args, args_congr h h'.1, args_congr h h'.2]
  | .app c _, h' => by simp only [args, args_congr h h'.2, h c h'.1]
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .lam _ _, _ | .bv _ _, _ => rfl

theorem mean_congr {ρ ρ' : Nat → Mng} {n : Nat} (h : ∀ i, i < n → ρ' i = ρ i) {β : SemA} {t : Ty} (h' : t.Below n) : mean ρ' t β = mean ρ t β := by unfold mean; rw [args_congr h h']

theorem mng_congr {ρ ρ' : Nat → Mng} {n : Nat} (h : ∀ i, i < n → ρ' i = ρ i) {t : Ty} (h' : t.Below n) : mng ρ' t = mng ρ t := by
  cases t with
  | con i => exact h i h'
  | lam m b => simp only [mng, mean_congr h h', funext fun S => mean_congr (β := S) (t := b) h h']
  | _ => simp only [mng, mean_congr h h']

/-- Only the parameters that a type may mention matter. -/
theorem args_dep (ρ : Nat → Mng) {K : List Kind} {o : Option Nat} {β β' : SemA} (h : ∀ m i, o = some m → i ≤ m → β m i = β' m i) : ∀ {t : Ty} {k : Kind}, t.WF K k o → args ρ t β = args ρ t β'
  | .int, _, _ | .bool, _, _ | .nil, _, _ | .con _, _, _ | .lam _ _, _, _ => rfl
  | .arr _ _, .ty, h' => by simp only [args, args_dep ρ h h'.1, args_dep ρ h h'.2]
  | .typ a, .ty, h' => by simp only [args, args_dep (t := a) (k := .ty) ρ h h']
  | .rcd a, .ty, h' => by simp only [args, args_dep (t := a) (k := .row []) ρ h h']
  | .cons _ _ _, .row _, h' => by simp only [args, args_dep ρ h h'.2.1, args_dep ρ h h'.2.2.1]
  | .app _ _, .ty, h' => by simp only [args, args_dep ρ h h'.2]
  | .bv m i, .ty, h' => by simp only [args, h m i h'.1 h'.2]

/-- The parameters do not matter for a type without them. -/
theorem mean_closed (ρ : Nat → Mng) {K : List Kind} (β : SemA) {t : Ty} {k : Kind} (h : t.WF K k) : mean ρ t β = mean ρ t := by
  unfold mean; rw [args_dep ρ (fun _ _ e => by cases e) h]

theorem args_uses (ρ : Nat → Mng) (β β' : SemA) : ∀ {t : Ty}, ¬ t.Uses → args ρ t β = args ρ t β'
  | .int, _ | .bool, _ | .nil, _ | .con _, _ | .lam _ _, _ | .unk _, _ => rfl
  | .arr _ _, h | .cons _ _ _, h => by simp only [args, args_uses ρ β β' fun h' => h (.inl h'), args_uses ρ β β' fun h' => h (.inr h')]
  | .typ a, h | .rcd a, h | .app _ a, h => by simp only [args, args_uses ρ β β' (t := a) h]
  | .bv _ _, h => absurd trivial h

theorem mean_uses (ρ : Nat → Mng) (β β' : SemA) {t : Ty} (h : ¬ t.Uses) : mean ρ t β = mean ρ t β' := by unfold mean; rw [args_uses ρ β β' h]

/-- What a constructor means looks only at its arguments. -/
theorem mng_dep {ρ : Nat → Mng} {K : List Kind} (hρ : Deps K ρ) {m : Nat} {h : Ty} (hh : h.WF K (.con m)) : Dep m ((mng ρ h).con []) := by
  cases h with
  | con i => exact hρ i m hh
  | lam m' b =>
    obtain ⟨rfl, hh⟩ := hh
    intro A A' e
    show mean ρ b A = mean ρ b A'
    unfold mean; rw [args_dep ρ (fun m i e' hi => by cases e'; exact e i hi) hh]
  | _ => exact hh.elim

theorem deps_mean {ρ : Nat → Mng} {K ks : List Kind} (hρ : Deps K ρ) {own : Nat → Ty} (h : ∀ (j : Nat) (k : Kind), ks[j]? = some k → (own j).WF K k) : Deps ks fun j => mng ρ (own j) :=
  fun j _ hj => mng_dep hρ (h j _ hj)

/-- Meanings that agree also agree on the arguments, for what is not a list of arguments. -/
theorem args_one {A A' : SemA} {S S' : Sem} {t : Ty} (h₀ : ∀ i, A 0 i = S) (h₀' : ∀ i, A' 0 i = S') (h : S = S') (hn : ∀ x y, t ≠ .arr x y) : ∀ m, t.Shape m → ∀ i, A m i = A' m i := fun m hs i => by
  cases m with
  | zero => rw [h₀, h₀', h]
  | succ m => cases t <;> first | exact absurd rfl (hn _ _) | exact hs.elim

/-- Putting arguments into a body: the parameters mean what the arguments mean. -/
theorem args_inst {ρ : Nat → Mng} {K : List Kind} (hρ : Deps K ρ) {n : Nat} {a : Ty} (β : SemA) : ∀ {b : Ty} {k : Kind}, b.WF K k (some n) → mean ρ (b.inst a) β = mean ρ b (args ρ a β) ∧
    ∀ m, b.Shape m → ∀ i, args ρ (b.inst a) β m i = args ρ b (args ρ a β) m i
  | .arr b c, .ty, h => by
    have hb := args_inst hρ (a := a) β h.1
    have hc := args_inst hρ (a := a) β h.2
    have e : mean ρ ((Ty.arr b c).inst a) β = mean ρ (.arr b c) (args ρ a β) := by simp only [inst, mean_arr, hb.1, hc.1]
    refine ⟨e, fun m hs i => ?_⟩
    cases m with
    | zero => rw [args_zero, args_zero, e]
    | succ m => cases i with
      | zero => exact hb.1
      | succ i => exact hc.2 m hs i
  | .typ b, .ty, h => one (by simp only [inst, mean_typ, (args_inst hρ (a := a) β (b := b) (k := .ty) h).1]) fun _ _ h => by cases h
  | .rcd b, .ty, h => one (by simp only [inst, mean_rcd, (args_inst hρ (a := a) β (b := b) (k := .row []) h).1]) fun _ _ h => by cases h
  | .cons _ b c, .row _, h => one (by simp only [inst, mean_cons, (args_inst hρ (a := a) β h.2.1).1, (args_inst hρ (a := a) β h.2.2.1).1]) fun _ _ h => by cases h
  | .app c b, .ty, h => one (by
      obtain ⟨⟨m, h₁, h₂⟩, h⟩ := h
      exact hρ c m h₁ _ _ fun i _ => (args_inst hρ (a := a) β h).2 m h₂ i) fun _ _ h => by cases h
  | .bv m i, .ty, _ => one (args_nth ρ β m i a).symm fun _ _ h => by cases h
  | .int, _, _ | .bool, _, _ | .con _, _, _ | .nil, _, _ | .lam _ _, _, _ => one rfl fun _ _ h => by cases h
where
  one {t t' : Ty} {β β' : SemA} (h : mean ρ t' β = mean ρ t β') (hn : ∀ x y, t ≠ .arr x y) : mean ρ t' β = mean ρ t β' ∧ ∀ m, t.Shape m → ∀ i, args ρ t' β m i = args ρ t β' m i :=
    ⟨h, args_one (fun i => args_zero ρ β i t') (fun i => args_zero ρ β' i t) h hn⟩

theorem mean_appTy {ρ : Nat → Mng} {K : List Kind} (hρ : Deps K ρ) {m : Nat} {c a : Ty} (hc : c.WF K (.con m)) (β : SemA) : mean ρ (appTy c a) β = (mng ρ c).con [] (args ρ a β) := by
  cases c with
  | con i => rfl
  | lam m' b => obtain ⟨rfl, hc⟩ := hc; exact (args_inst hρ β hc).1
  | _ => exact hc.elim

theorem args_subst {ρ : Nat → Mng} {K K' : List Kind} (hρ : Deps K' ρ) {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {β : SemA} :
    ∀ {t : Ty} {k : Kind} {o : Option Nat}, t.WF K k o → mean ρ (t.subst s) β = mean (fun i => mng ρ (s i)) t β ∧ ∀ m, t.Shape m → ∀ i, args ρ (t.subst s) β m i = args (fun i => mng ρ (s i)) t β m i
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ | .lam _ _, _, _, _ => one rfl fun _ _ h => by cases h
  | .con i, .ty, _, h | .con i, .con _, _, h => one (mean_closed ρ β (hs i _ h)) fun _ _ h => by cases h
  | .con i, .row _, _, ⟨_, h, _⟩ => one (mean_closed ρ β (hs i _ h)) fun _ _ h => by cases h
  | .arr a b, .ty, _, h => by
    have ha := args_subst hρ hs (β := β) h.1
    have hb := args_subst hρ hs (β := β) h.2
    have e : mean ρ ((Ty.arr a b).subst s) β = mean (fun i => mng ρ (s i)) (.arr a b) β := by simp only [subst, mean_arr, ha.1, hb.1]
    refine ⟨e, fun m hs' i => ?_⟩
    cases m with
    | zero => rw [args_zero, args_zero, e]
    | succ m => cases i with
      | zero => exact ha.1
      | succ i => exact hb.2 m hs' i
  | .typ a, .ty, _, h => one (by simp only [subst, mean_typ, (args_subst (t := a) hρ hs h).1]) fun _ _ h => by cases h
  | .rcd a, .ty, _, h => one (by simp only [subst, mean_rcd, (args_subst (t := a) hρ hs h).1]) fun _ _ h => by cases h
  | .app i a, .ty, _, h => one (by
      obtain ⟨⟨m, h₁, h₂⟩, h⟩ := h
      rw [subst, mean_appTy hρ (hs i _ h₁)]
      exact mng_dep hρ (hs i _ h₁) _ _ fun j _ => (args_subst hρ hs h).2 m h₂ j) fun _ _ h => by cases h
  | .cons l a r, .row ls, _, h => one (by
      rw [subst, mean_insert ρ (look_of_WF (subst_WF hs h.2.2.1) List.mem_cons_self), mean_cons, (args_subst hρ hs h.2.1).1, (args_subst hρ hs h.2.2.1).1]) fun _ _ h => by cases h
where
  one {ρ ρ' : Nat → Mng} {t t' : Ty} {β : SemA} (h : mean ρ t' β = mean ρ' t β) (hn : ∀ x y, t ≠ .arr x y) : mean ρ t' β = mean ρ' t β ∧ ∀ m, t.Shape m → ∀ i, args ρ t' β m i = args ρ' t β m i :=
    ⟨h, args_one (fun i => args_zero ρ β i t') (fun i => args_zero ρ' β i t) h hn⟩

theorem mean_subst {ρ : Nat → Mng} {K K' : List Kind} (hρ : Deps K' ρ) {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {β : SemA} {t : Ty} {k : Kind} {o : Option Nat} (h : t.WF K k o) :
    mean ρ (t.subst s) β = mean (fun i => mng ρ (s i)) t β := (args_subst hρ hs h).1

theorem mng_subst {ρ : Nat → Mng} {K K' : List Kind} (hρ : Deps K' ρ) {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {m : Nat} {h : Ty} (hh : h.WF K (.con m)) :
    (mng ρ (h.subst s)).con [] = (mng (fun i => mng ρ (s i)) h).con [] := by
  cases h with
  | con i => rfl
  | lam m' b => obtain ⟨rfl, hh⟩ := hh; exact funext fun S => mean_subst hρ hs hh
  | _ => exact hh.elim

theorem row_indep {K : List Kind} {ρ : Nat → Mng} (hρ : Fit K ρ) : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) → Indep ls (mean ρ r).row
  | .nil, _, _ => fun _ _ _ _ _ _ => trivial
  | .con i, _, ⟨ls', h, h'⟩ => fun l hl => (hρ.1 i ls' h).1 l (h' l hl)
  | .cons l a r, ls, ⟨h₁, _, h₃, _⟩ => fun l' hl' m m' hm ⟨⟨v, h₅, h₆⟩, h₇⟩ =>
    ⟨⟨v, by rw [← hm l fun e => h₁ (e ▸ hl')]; exact h₅, h₆⟩, row_indep hρ h₃ l' (List.mem_cons_of_mem _ hl') m m' hm h₇⟩

theorem mean_without {K : List Kind} {ρ : Nat → Mng} (hρ : Rows K ρ) {ls : List String} : ∀ {r : Ty} {ls₀ : List String}, r.WF K (.row ls₀) → (∀ l ∈ ls, l ∈ ls₀ ∨ (r.look l).isSome) →
    mean ρ (r.without ls) = dropS ls (mean ρ r)
  | .nil, _, _, _ => by
    funext q
    match q with
    | [] => rfl
    | [] :: _ => rfl
    | (l :: p) :: q => simp only [without, mean_nil, dropS, sNil]; cases ls.contains l <;> rfl
  | .con i, _, ⟨ls', h, h'⟩, hl => ((hρ i ls' h).2 ls fun l h => (hl l h).elim (h' l) fun h => by cases h).symm
  | .cons l a r, ls₀, ⟨_, _, h₃, _⟩, hl => by
    have ih := mean_without hρ (ls := ls) h₃ fun l' h => by
      by_cases e : l' = l
      · exact .inl (by rw [e]; exact List.mem_cons_self)
      · exact (hl l' h).imp (List.mem_cons_of_mem _) fun h => by simpa [look, e] using h
    by_cases e : l ∈ ls
    · have e' : ls.contains l = true := by simpa using e
      simp only [without, e, ite_true]; rw [ih, mean_cons]
      funext q
      match q with
      | [] =>
        simp only [dropS, sCons, Bare.mk.injEq, true_and]; funext ls' m
        rw [show (ls ++ ls').contains l = true by simp [e]]; rfl
      | [] :: _ => rfl
      | (l' :: p) :: q =>
        simp only [dropS, sCons]
        by_cases e₂ : l' = l
        · rw [e₂, e']; rfl
        · simp only [e₂, ite_false]
    · have e' : ls.contains l = false := by simpa using e
      simp only [without, e, ite_false]; rw [mean_cons, ih, mean_cons]
      funext q
      match q with
      | [] =>
        simp only [dropS, sCons, Bare.mk.injEq, true_and]; funext ls' m
        rw [show (ls ++ ls').contains l = ls'.contains l by simp [e]]
      | [] :: _ => rfl
      | (l' :: p) :: q =>
        simp only [dropS, sCons]
        by_cases e₂ : l' = l
        · rw [e₂, e']; simp
        · simp only [e₂, ite_false]

theorem without_lacks {K : List Kind} {ls : List String} : ∀ {r : Ty} {ls₀ : List String}, r.WF K (.row ls₀) → (∀ l ∈ ls, l ∈ ls₀) → r.without ls = r
  | .nil, _, _, _ | .con _, _, _, _ => rfl
  | .cons l a r, ls₀, ⟨h₁, _, h₃, _⟩, hl => by
    simp only [without, show l ∉ ls from fun h => h₁ (hl l h), ite_false]
    rw [without_lacks h₃ fun l' h => List.mem_cons_of_mem _ (hl l' h)]

theorem row_lacks {K : List Kind} {ρ : Nat → Mng} (hρ : Fit K ρ) {r : Ty} {ls : List String} (h : r.WF K (.row ls)) : Lacks ls (mean ρ r) := fun ls₁ hl => by
  rw [← mean_without hρ.1 h fun l h => .inl (hl l h), without_lacks h hl]

theorem row_look {ρ : Nat → Mng} {m : Flds} {l : String} {a : Ty} : ∀ {r : Ty}, (mean ρ r).row m → r.look l = some a → ∃ v, m l = some v ∧ (mean ρ a).ty v
  | .cons l' c r, h, h' => by
    by_cases e : l = l'
    · simp only [look, e, ite_true, Option.some.injEq] at h'; subst h'; subst e; exact h.1
    · simp only [look, e, ite_false] at h'; exact row_look h.2 h'

theorem row_without {ρ : Nat → Mng} {m : Flds} {ls : List String} : ∀ {r : Ty}, (mean ρ r).row m → (mean ρ (r.without ls)).row m
  | .cons l c r, h => by
    by_cases e : l ∈ ls
    · simp only [without, e, ite_true]; exact row_without h.2
    · simp only [without, e, ite_false]; exact ⟨h.1, row_without h.2⟩
  | .int, h | .bool, h | .con _, h | .unk _, h | .arr _ _, h | .typ _, h | .rcd _, h | .nil, h | .app _ _, h | .lam _ _, h | .bv _ _, h => h

/-- Constants from `K.length` on mean `θ`. -/
def ext (n : Nat) (ρ θ : Nat → Mng) (i : Nat) : Mng := if i < n then ρ i else θ (i - n)

theorem ext_old {n : Nat} {ρ θ : Nat → Mng} : ∀ i, i < n → ext n ρ θ i = ρ i := fun i h => by simp [ext, h]
theorem ext_new {n : Nat} {ρ θ : Nat → Mng} (j : Nat) : ext n ρ θ (n + j) = θ j := by simp [ext, show ¬ n + j < n by omega]

theorem fit_ext {K ks : List Kind} {ρ θ : Nat → Mng} (h : Fit K ρ) (h' : Fit ks θ) : Fit (K ++ ks) (ext K.length ρ θ) := by
  refine ⟨fun i ls hi => ?_, fun i m hi => ?_⟩ <;>
  · by_cases hlt : i < K.length
    · rw [List.getElem?_append_left hlt] at hi; rw [ext_old i hlt]; first | exact h.1 i ls hi | exact h.2 i m hi
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; simp only [ext, hlt, ite_false]; first | exact h'.1 _ ls hi | exact h'.2 _ m hi

/-! ## Environments and definitions -/

theorem envOf_get : ∀ {Γ : Den} {x : Nat} {S : List Kind → Ty → Prop} {C : List String → Ty → Prop} {K : List Kind} {u : Ty}, (envOf Γ)[x]? = some (.val S C) → S K u →
    (Γ.get x).bind Den.view = some u
  | .bind d Γ, 0, S, C, K, u, h, h' => by
    simp only [envOf, List.getElem?_cons_zero, Option.some.injEq, Entry.val.injEq] at h; obtain ⟨h, -⟩ := h; subst h; exact h'
  | .bind d Γ, x + 1, S, C, K, u, h, h' => by simp only [envOf, List.getElem?_cons_succ] at h; exact envOf_get (Γ := Γ) h h'
  | .sm _, _, _, _, _, _, h, _ | .tc _ _, _, _, _, _, _, h, _ | .mod _ _, _, _, _, _, _, h, _ | .fct _ _ _, _, _, _, _, _, h, _ | .poly _ _ _, _, _, _, _, _, h, _
  | .nil, _, _, _, _, _, h, _ | .tail _, _, _, _, _, _, h, _ | .field _ _ _, _, _, _, _, _, h, _ => by simp [envOf] at h

theorem envOf_con : ∀ {Γ : Den} {x : Nat} {S : List Kind → Ty → Prop} {C : List String → Ty → Prop} {ls : List String} {b : Ty}, (envOf Γ)[x]? = some (.val S C) → C ls b →
    (Γ.get x).bind (Den.conV ls) = some b
  | .bind d Γ, 0, S, C, ls, b, h, h' => by
    simp only [envOf, List.getElem?_cons_zero, Option.some.injEq, Entry.val.injEq] at h; obtain ⟨-, h⟩ := h; subst h; exact h'
  | .bind d Γ, x + 1, S, C, ls, b, h, h' => by simp only [envOf, List.getElem?_cons_succ] at h; exact envOf_con (Γ := Γ) h h'
  | .sm _, _, _, _, _, _, h, _ | .tc _ _, _, _, _, _, _, h, _ | .mod _ _, _, _, _, _, _, h, _ | .fct _ _ _, _, _, _, _, _, h, _ | .poly _ _ _, _, _, _, _, _, h, _
  | .nil, _, _, _, _, _, h, _ | .tail _, _, _, _, _, _, h, _ | .field _ _ _, _, _, _, _, _, h, _ => by simp [envOf] at h

theorem names_congr {K : List Kind} {ρ ρ' : Nat → Mng} (h : ∀ i, i < K.length → ρ' i = ρ i) {Γ : Den} (hw : Γ.WF K) : names ρ' Γ = names ρ Γ := by
  funext x; unfold names; congr 1
  · cases h₁ : (Γ.get x).bind Den.view with
    | none => rfl
    | some t =>
      obtain ⟨E, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h₁
      exact mean_congr h (below_of_WF (Den.view_WF (Den.get_WF hw h₂) h₃))
  · funext ls
    cases h₁ : (Γ.get x).bind (Den.conV ls) with
    | none => rfl
    | some t =>
      obtain ⟨E, h₂, h₃⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨_, h₄⟩ := Den.conV_WF (Den.get_WF hw h₂) h₃
      exact congrArg (fun S : Mng => S.con []) (mng_congr h (below_of_WF h₄))

theorem names_bind (ρ : Nat → Mng) {d Γ : Den} {t : Ty} (h : d.view = some t) : names ρ (.bind d Γ) = push ⟨mean ρ t, fun ls => bodyMean ρ (d.conV ls)⟩ (names ρ Γ) := by
  funext x
  cases x with
  | zero => simp [names, Den.get, h, push]
  | succ x => rfl

theorem den_congr {K : List Kind} {ρ ρ' : Nat → Mng} (h : ∀ i, i < K.length → ρ' i = ρ i) : ∀ {d : Den}, d.WF K → den ρ' d = den ρ d
  | .sm t, hw => by simp only [den, mean_congr h (below_of_WF hw)]
  | .tc _ _, _ => rfl
  | .mod r b, hw => by simp only [den, mean_congr h (below_of_WF hw.1), den_congr h hw.2]
  | .fct s e Γ, hw => by simp only [den, den_congr h hw.2, names_congr h hw.2]
  | .poly e Γ a, hw => by simp only [den, den_congr h hw.1, names_congr h hw.1]
  | .nil, _ | .tail _, _ => rfl
  | .bind d Γ, hw => by simp only [den, den_congr h hw.1, den_congr h hw.2]
  | .field l d b, hw => by simp only [den, den_congr h hw.2.1, den_congr h hw.2.2]

theorem get_subst (s : Nat → Ty) : ∀ (Γ : Den) (x : Nat), (Γ.subst s).get x = (Γ.get x).map (Den.subst s)
  | .bind _ _, 0 => rfl
  | .bind _ Γ, x + 1 => get_subst s Γ x
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .field _ _ _, _ => by simp [Den.subst, Den.get]

theorem view_subst (s : Nat → Ty) : ∀ (d : Den), (d.subst s).view = d.view.map (Ty.subst s)
  | .poly _ _ a => by cases a <;> rfl
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .nil | .tail _ | .bind _ _ | .field _ _ _ => rfl

theorem look_substD (s : Nat → Ty) {l : String} : ∀ (b : Den), (b.subst s).look l = (b.look l).map (Den.subst s)
  | .field l' d b => by by_cases e : l = l' <;> simp [Den.subst, Den.look, e, look_substD s b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem conAt_subst (s : Nat → Ty) : ∀ (ls : List String) (d : Den), (d.subst s).conAt ls = (d.conAt ls).map (Ty.subst s)
  | [], d => by cases d <;> rfl
  | l :: ls, d => by
    cases d with
    | mod r b =>
      show ((b.subst s).look l).bind _ = ((b.look l).bind _).map _
      rw [look_substD]
      cases b.look l with
      | none => rfl
      | some g => exact conAt_subst s ls g
    | _ => rfl

theorem conV_subst (s : Nat → Ty) (ls : List String) (d : Den) : (d.subst s).conV ls = (d.conV ls).map (Ty.subst s) := by
  cases d with
  | poly _ _ a => exact conAt_subst s ls a
  | sm t => exact conAt_subst s ls (.sm t)
  | tc m t => exact conAt_subst s ls (.tc m t)
  | mod r b => exact conAt_subst s ls (.mod r b)
  | fct g e Γ => exact conAt_subst s ls (.fct g e Γ)
  | tail k => exact conAt_subst s ls (.tail k)
  | nil => exact conAt_subst s ls .nil
  | bind d Γ => exact conAt_subst s ls (.bind d Γ)
  | field l d b => exact conAt_subst s ls (.field l d b)

theorem names_subst {ρ : Nat → Mng} {K K' : List Kind} (hρ : Deps K' ρ) {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) {Γ : Den} (hw : Γ.WF K) :
    names ρ (Γ.subst s) = names (fun i => mng ρ (s i)) Γ := by
  funext x; unfold names; rw [get_subst]
  cases h : Γ.get x with
  | none => rfl
  | some E =>
    simp only [Option.map_some, Option.bind_some, view_subst]
    congr 1
    · cases h' : E.view with
      | none => rfl
      | some t => exact mean_subst hρ hs (Den.view_WF (Den.get_WF hw h) h')
    · funext ls
      rw [conV_subst]
      cases h' : E.conV ls with
      | none => rfl
      | some b => obtain ⟨_, h₁⟩ := Den.conV_WF (Den.get_WF hw h) h'; exact mng_subst hρ hs h₁

theorem den_subst {ρ : Nat → Mng} {K K' : List Kind} (hρ : Deps K' ρ) {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) :
    ∀ {d : Den}, d.WF K → den ρ (d.subst s) = den (fun i => mng ρ (s i)) d
  | .sm t, hw => by simp only [Den.subst, den, mean_subst (t := t) hρ hs hw]
  | .tc _ _, _ => rfl
  | .mod r b, hw => by simp only [Den.subst, den, mean_subst hρ hs hw.1, den_subst hρ hs hw.2]
  | .fct s e Γ, hw => by simp only [Den.subst, den, den_subst hρ hs hw.2, names_subst hρ hs hw.2]
  | .poly e Γ a, hw => by simp only [Den.subst, den, den_subst hρ hs hw.1, names_subst hρ hs hw.1]
  | .nil, _ | .tail _, _ => rfl
  | .bind d Γ, hw => by simp only [Den.subst, den, den_subst hρ hs hw.1, den_subst hρ hs hw.2]
  | .field l d b, hw => by simp only [Den.subst, den, den_subst hρ hs hw.2.1, den_subst hρ hs hw.2.2]

theorem env_get {ρ : Nat → Mng} : ∀ {Γ : Den} {env : List Val} {x : Nat} {E : Den}, (den ρ Γ).env env → Γ.get x = some E → ∃ v : Val, env[x]? = some v ∧ (den ρ E).val v
  | .bind d Γ, _, 0, E, ⟨v, l', h₁, h₂, _⟩, h => by cases h; subst h₁; exact ⟨v, rfl, h₂⟩
  | .bind d Γ, _, x + 1, E, ⟨v, l', h₁, _, h₃⟩, h => by subst h₁; exact env_get (Γ := Γ) (env := l') (x := x) h₃ h
  | .sm _, _, _, _, _, h | .tc _ _, _, _, _, _, h | .mod _ _, _, _, _, _, h | .fct _ _ _, _, _, _, _, h | .poly _ _ _, _, _, _, _, h | .nil, _, _, _, _, h | .tail _, _, _, _, _, h
  | .field _ _ _, _, _, _, _, h => by cases h

theorem big_look {ρ : Nat → Mng} {m : Flds} {l : String} {d : Den} : ∀ {b : Den}, (den ρ b).big m → b.look l = some d → ∃ v, m l = some v ∧ (den ρ d).val v
  | .field l' c b, h, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; subst h'; subst e; exact h.1
    · simp only [Den.look, e, ite_false] at h'; exact big_look h.2 h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem big_congr {ρ : Nat → Mng} {m m' : Flds} : ∀ {b : Den}, (∀ l ∈ b.labels, m l = m' l) → (den ρ b).big m → (den ρ b).big m'
  | .field l c b, h, ⟨⟨v, h₁, h₂⟩, h₃⟩ => ⟨⟨v, by rw [← h l List.mem_cons_self]; exact h₁, h₂⟩, big_congr (fun l' h' => h l' (List.mem_cons_of_mem _ h')) h₃⟩
  | .nil, _, h | .tail _, _, h | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .bind _ _, _, h => h

theorem big_without {ρ : Nat → Mng} {m : Flds} {l : String} : ∀ {b : Den}, (den ρ b).big m → (den ρ (b.without l)).big m
  | .field l' c b, h => by
    by_cases e : l = l'
    · simp only [Den.without, e, ite_true]; exact h.2
    · simp only [Den.without, e, ite_false]; exact ⟨h.1, big_without h.2⟩
  | .nil, h | .tail _, h | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .bind _ _, h => h

theorem den_mod {ρ : Nat → Mng} {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) (v : Val) :
    (den ρ d).val v ↔ v.IsRec ∧ (mean ρ r).row (flds v) ∧ (den ρ b).big (flds v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact ⟨fun h => ⟨h.1, h.2, trivial⟩, fun h => ⟨h.1, h.2.1⟩⟩
  · exact Iff.rfl

/-! ## Signatures -/

section
variable {K : List Kind} {ρ : Nat → Mng} {Γ : Den}

theorem follow_WF {K : List Kind} : ∀ (ls : List String) {u t : Ty}, u.WF K .ty → u.follow ls = some t → t.WF K .ty
  | [], u, t, h, h' => by simp only [follow, Option.some.injEq] at h'; exact h' ▸ h
  | l :: ls, u, t, h, h' => by
    cases u with
    | rcd r =>
      simp only [follow, Option.bind_eq_some_iff] at h'
      obtain ⟨a, h₁, h₂⟩ := h'
      exact follow_WF ls (WF_look (ls := []) h h₁).2.1 h₂
    | _ => simp [follow] at h'

theorem envOf_WF {x : Nat} {S : List Kind → Ty → Prop} {C : List String → Ty → Prop} {u : Ty} (hΓ : Γ.WF K) (h : (envOf Γ)[x]? = some (.val S C)) (h' : S K u) : u.WF K .ty := by
  obtain ⟨E, h₁, h₂⟩ := Option.bind_eq_some_iff.mp (envOf_get h h')
  exact Den.view_WF (Den.get_WF hΓ h₁) h₂

theorem RestIs_mean (hΓ : Γ.WF K) (hK : Fit K ρ) {x : Nat} {ls : List String} {t : Ty} {β : SemA} : RestIs K (envOf Γ) x ls t → mean ρ t β = dropS ls (unS (names ρ Γ x).sem)
  | ⟨hn, S, C, r, h₁, h₂, h₃, e⟩ => by
    subst e
    have hr : r.WF K (.row []) := envOf_WF hΓ h₁ h₂
    rw [mean_closed ρ β (WF_without ls hn hr h₃), mean_without hK.1 hr fun l h => .inr (h₃ l h)]
    simp only [names, envOf_get h₁ h₂]; rfl

theorem Ends_mean (hΓ : Γ.WF K) (hK : Fit K ρ) {x : Nat} {ls ls₀ : List String} {t : Ty} (h : (WTy.same x ls).Ends K (envOf Γ) ls₀ t) {m : Flds} (hm : (mean ρ t).row m) :
    (dropS ls (unS (names ρ Γ x).sem)).row m := by
  rw [← RestIs_mean (β := noSemA) hΓ hK (h x ls rfl).2]; exact row_without hm

theorem Is_args (hΓ : Γ.WF K) {own : Nat → Ty} (ho : ∀ j, ¬ (own j).Uses) {N : List Kind} (hK : Fit K ρ) (hN : Deps N ρ) {β : SemA} {p : Option Nat} : ∀ (w : WTy) {t : Ty} {k : Kind} {o : Option Nat}, t.WF N k o →
    w.Is K (envOf Γ) own t N p → mean ρ t β = w.mean (names ρ Γ) (fun j => mng ρ (own j)) β ∧ ∀ m, w.Shape m → ∀ i, args ρ t β m i = w.args (names ρ Γ) (fun j => mng ρ (own j)) β m i
  | .int, t, _, _, _, h | .bool, t, _, _, _, h | .nil, t, _, _, _, h | .bv _ _, t, _, _, _, h => by rw [show t = _ from h]; exact one rfl fun _ _ h => by cases h
  | .own j, t, _, _, _, h => by rw [show t = _ from h]; exact one (mean_uses ρ _ _ (ho j)) fun _ _ h => by cases h
  | .path x ls, t, _, _, _, ⟨S, C, u, h₁, h₂, h₃⟩ => one (by
    have hw := envOf_WF hΓ h₁ h₂
    have ht : t.WF K .ty := follow_WF ls (t := .typ t) hw h₃
    rw [mean_closed ρ β ht, mean_follow ρ ls h₃]; simp only [WTy.mean, WTy.args, names, envOf_get h₁ h₂]) fun _ _ h => by cases h
  | .same x ls, t, _, _, _, h => by
    exact one (RestIs_mean hΓ hK h) fun _ _ h => by cases h
  | .ownA i a, _, _, _, _, ⟨u, rfl, ⟨m, hm, hs⟩, hu, h⟩ => one (by
    rw [mean_appTy hN hm]; exact mng_dep hN hm _ _ fun j _ => (Is_args hΓ ho hK hN a hu h).2 m hs j) fun _ _ h => by cases h
  | .pathA x ls a, _, _, _, _, ⟨S, C, m, b, u, h₁, h₂, rfl, hs, hu, h⟩ => one (by
    have h₃ := envOf_con h₁ h₂
    obtain ⟨E, h₄, h₅⟩ := Option.bind_eq_some_iff.mp h₃
    obtain ⟨_, rfl, hb⟩ := Den.conV_WF (Den.get_WF hΓ h₄) h₅
    rw [(args_inst hK.2 β hb).1]
    show _ = (names ρ Γ x).con ls _
    simp only [names, h₃]
    exact mng_dep hK.2 (h := .lam _ b) ⟨rfl, hb⟩ _ _ fun j _ => (Is_args hΓ ho hK hN a hu h).2 _ hs j) fun _ _ h => by cases h
  | .arr a b, t, .ty, _, hw, ⟨t₁, t₂, e₀, h₁, h₂⟩ => by
    subst e₀
    have ha := Is_args hΓ ho hK hN a (β := β) hw.1 h₁
    have hb := Is_args hΓ ho hK hN b (β := β) hw.2 h₂
    have e : mean ρ (.arr t₁ t₂) β = (WTy.arr a b).mean (names ρ Γ) (fun j => mng ρ (own j)) β := by rw [mean_arr, WTy.mean_arr, ha.1, hb.1]
    refine ⟨e, fun m hs i => ?_⟩
    cases m with
    | zero => rw [args_zero, WTy.args_zero, e]
    | succ m => cases i with
      | zero => exact ha.1
      | succ i => exact hb.2 m hs i
  | .typ a, t, .ty, _, hw, ⟨t₁, e, h₁⟩ => by subst e; exact one (by rw [mean_typ, WTy.mean_typ, (Is_args hΓ ho hK hN a (t := t₁) (k := .ty) hw h₁).1]) fun _ _ h => by cases h
  | .rcd a, t, .ty, _, hw, ⟨t₁, e, h₁⟩ => by subst e; exact one (by rw [mean_rcd, WTy.mean_rcd, (Is_args hΓ ho hK hN a (t := t₁) (k := .row []) hw h₁).1]) fun _ _ h => by cases h
  | .cons l a r, t, .row ls, _, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by
    subst e
    have hi := WF_of_insert hw
    exact one (by rw [mean_insert ρ (look_of_WF hi.2.2 List.mem_cons_self), WTy.mean_cons, (Is_args hΓ ho hK hN a hi.2.1 h₁).1, (Is_args hΓ ho hK hN r hi.2.2 h₂).1]) fun _ _ h => by cases h
  | .cons l a r, t, .ty, _, hw, ⟨t₁, t₂, e, h₁, h₂⟩ | .cons l a r, t, .con _, _, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by
    subst e; exfalso; cases t₂ with
    | cons m c r => by_cases h : l < m <;> simp [Ty.insert, h, WF] at hw
    | _ => simp [Ty.insert, WF] at hw
where
  one {η θ : Nat → Mng} {t : Ty} {w : WTy} {β : SemA} (h : mean ρ t β = w.mean η θ β) (hn : ∀ x y, w ≠ .arr x y) : mean ρ t β = w.mean η θ β ∧ ∀ m, w.Shape m → ∀ i, args ρ t β m i = w.args η θ β m i :=
    ⟨h, fun m hs i => by cases m with
      | zero => rw [args_zero, WTy.args_zero, h]
      | succ m => cases w <;> first | exact absurd rfl (hn _ _) | exact hs.elim⟩

theorem Is_mean (hΓ : Γ.WF K) {own : Nat → Ty} (ho : ∀ j, ¬ (own j).Uses) {N : List Kind} (hK : Fit K ρ) (hN : Deps N ρ) {β : SemA} {p : Option Nat} (w : WTy) {t : Ty} {k : Kind} {o : Option Nat} (hw : t.WF N k o)
    (h : w.Is K (envOf Γ) own t N p) : mean ρ t β = w.mean (names ρ Γ) (fun j => mng ρ (own j)) β := (Is_args hΓ ho hK hN w hw h).1

theorem Row_mean (hΓ : Γ.WF K) {own : Nat → Ty} (ho : ∀ j, ¬ (own j).Uses) {ps : List Kind} (hK : Fit K ρ) (hN : Deps ps ρ) {tail : Ty} : ∀ (w : WTy) {t : Ty} {ls : List String}, t.WF ps (.row ls) → w.Row K (envOf Γ) own tail t ps →
    mean ρ t = w.rowMean (names ρ Γ) (fun j => mng ρ (own j)) (mean ρ tail)
  | .cons l a r, t, ls, hw, ⟨t₁, t₂, e, h₁, h₂⟩ => by
    subst e
    have hi := WF_of_insert hw
    rw [mean_insert ρ (look_of_WF hi.2.2 List.mem_cons_self), WTy.rowMean, Is_mean hΓ ho hK hN a hi.2.1 h₁, Row_mean hΓ ho hK hN r hi.2.2 h₂]
  | .same x ls, t, _, _, ⟨_, h⟩ => RestIs_mean hΓ hK h
  | .int, t, _, _, h | .bool, t, _, _, h | .own _, t, _, _, h | .path _ _, t, _, _, h | .arr _ _, t, _, _, h | .typ _, t, _, _, h | .rcd _, t, _, _, h
  | .nil, t, _, _, h | .ownA _ _, t, _, _, h | .pathA _ _ _, t, _, _, h | .bv _ _, t, _, _, h => by rw [show t = _ from h]; rfl

/-- A type that fits a written type has its meaning, or a smaller one: as a type, as a row, and as the fields in front of a rest. -/
theorem Fits_mean (hΓ : Γ.WF K) {own : Nat → Ty} (ho : ∀ j, ¬ (own j).Uses) (hK : Fit K ρ) : ∀ (w : WTy) {t : Ty} {k : Kind}, t.WF K k → w.Fits K (envOf Γ) own t →
    (∀ v, (mean ρ t).ty v → (w.mean (names ρ Γ) fun j => mng ρ (own j)).ty v) ∧
    (∀ ls₀, w.Ends K (envOf Γ) ls₀ t → ∀ m, (mean ρ t).row m → (w.mean (names ρ Γ) fun j => mng ρ (own j)).row m) ∧
    ∀ ls₀, w.Ends K (envOf Γ) ls₀ t → ∀ (tail : Sem) m, (mean ρ t).row m → tail.row m → (w.rowMean (names ρ Γ) (fun j => mng ρ (own j)) tail).row m
  | .arr a b, _, .ty, hw, ⟨_, _, rfl, h₁, h₂⟩ => ⟨fun v h x hx => by
      have hx : (a.mean (names ρ Γ) fun j => mng ρ (own j)).ty x := hx
      rw [← Is_mean hΓ ho hK hK.2 a hw.1 h₁] at hx
      obtain ⟨vs, e, h₃, h₄⟩ := h x hx
      exact ⟨vs, e, h₃, fun n => In_mono (Fits_mean hΓ ho hK b hw.2 h₂).1 (h₄ n)⟩, fun _ _ _ h => h.elim, fun _ _ _ _ h _ => h.elim⟩
  | .rcd r, t, .ty, hw, ⟨t₁, e, h₁, h₄⟩ => by subst e; exact ⟨fun v ⟨h₂, h₃⟩ => ⟨h₂, (Fits_mean hΓ ho hK r (t := t₁) (k := .row []) hw h₁).2.1 _ h₄ _ h₃⟩, fun _ _ _ h => h.elim, fun _ _ _ _ h _ => h.elim⟩
  | .nil, _, _, _, _ => ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ h => h⟩
  | .same x ls, _, _, _, _ => ⟨fun _ _ => trivial, fun _ h _ hm => Ends_mean hΓ hK h hm, fun _ h _ _ hm _ => Ends_mean hΓ hK h hm⟩
  | .cons l a r, t, k, hw, ⟨⟨t₁, h₁, h₂⟩, h₃⟩ => by
    obtain ⟨ls, rfl⟩ := kind_of_look hw (by rw [h₁]; rfl)
    have ha := Fits_mean hΓ ho hK a (WF_look hw h₁).2.1 h₂
    have hr := Fits_mean hΓ ho hK r hw h₃
    refine ⟨fun v h => trivial, fun ls₀ he m h => ?_, fun ls₀ he tail m h h' => ?_⟩
    · obtain ⟨v, h₄, h₅⟩ := row_look h h₁; exact ⟨⟨v, h₄, ha.1 v h₅⟩, hr.2.1 ls₀ he m h⟩
    · obtain ⟨v, h₄, h₅⟩ := row_look h h₁; exact ⟨⟨v, h₄, ha.1 v h₅⟩, hr.2.2 ls₀ he tail m h h'⟩
  | .int, _, _, hw, h => same .int (fun _ => rfl) hw h
  | .bool, _, _, hw, h => same .bool (fun _ => rfl) hw h
  | .own j, _, _, hw, h => same (.own j) (fun _ => rfl) hw h
  | .path x ls, _, _, hw, h => same (.path x ls) (fun _ => rfl) hw h
  | .typ a, _, _, hw, h => same (.typ a) (fun _ => rfl) hw h
  | .ownA i a, _, _, hw, h => same (.ownA i a) (fun _ => rfl) hw h
  | .pathA x ls a, _, _, hw, h => same (.pathA x ls a) (fun _ => rfl) hw h
  | .bv m i, _, _, hw, h => same (.bv m i) (fun _ => rfl) hw h
where
  In_mono {S S' : Val → Prop} (h : ∀ v, S v → S' v) : ∀ {r : Res}, r.In S → r.In S'
    | .val v, h' => h v h'
    | .more, _ => trivial
  same (w : WTy) (hw' : ∀ tail, w.rowMean (names ρ Γ) (fun j => mng ρ (own j)) tail = tail) {t : Ty} {k : Kind} (hw : t.WF K k) (h : w.Is K (envOf Γ) own t) :
      (∀ v, (mean ρ t).ty v → (w.mean (names ρ Γ) fun j => mng ρ (own j)).ty v) ∧
      (∀ ls₀, w.Ends K (envOf Γ) ls₀ t → ∀ m, (mean ρ t).row m → (w.mean (names ρ Γ) fun j => mng ρ (own j)).row m) ∧
      ∀ ls₀, w.Ends K (envOf Γ) ls₀ t → ∀ (tail : Sem) m, (mean ρ t).row m → tail.row m → (w.rowMean (names ρ Γ) (fun j => mng ρ (own j)) tail).row m := by
    rw [Is_mean hΓ ho hK hK.2 w hw h]; exact ⟨fun _ h => h, fun _ _ _ h => h, fun _ _ tail m _ h => by rw [hw']; exact h⟩

theorem Res.In.mono {S S' : Val → Prop} (h : ∀ v, S v → S' v) : ∀ {r : Res}, r.In S → r.In S'
  | .val v, h' => h v h'
  | .more, _ => trivial

theorem Applies.mono {S S' : Val → Prop} (h : ∀ v, S v → S' v) {v w : Val} : Applies v w S → Applies v w S' :=
  fun ⟨vs, e, h₁, h₂⟩ => ⟨vs, e, h₁, fun n => (h₂ n).mono h⟩

theorem typeFields_mean {own : Nat → Ty} {ps : List Kind} : ∀ (ts : List String) (n : Nat) {r : Ty} {ls : List String},
    (Sig.typeFields own ts n r).WF ps (.row ls) → mean ρ (Sig.typeFields own ts n r) = typesMean (fun j => mng ρ (own j)) ts n (mean ρ r) ∧ ∃ ls', r.WF ps (.row ls')
  | [], _, _, ls, h => ⟨rfl, ls, h⟩
  | l :: ts, n, r, ls, h => by
    have hi := WF_of_insert h
    obtain ⟨h₁, h₂⟩ := typeFields_mean ts (n + 1) hi.2.2
    exact ⟨by rw [Sig.typeFields, mean_insert ρ (look_of_WF hi.2.2 List.mem_cons_self), h₁]; rfl, h₂⟩

/-- What a parameter stands for means the signature. -/
theorem Self_mean (hΓ : Γ.WF K) {s : Sig} {own : Nat → Ty} (ho : ∀ j, ¬ (own j).Uses) {ps : List Kind} (hK : Fit K ρ) (hN : Deps ps ρ) {t : Ty} (hw : t.WF ps .ty) (h : s.Self K (envOf Γ) own t ps) :
    mean ρ t = s.mean (names ρ Γ) fun j => mng ρ (own j) := by
  obtain ⟨r, h₁, rfl⟩ := h
  obtain ⟨h₂, ls, h₃⟩ := typeFields_mean (ρ := ρ) s.types 0 (ls := []) hw
  rw [mean_rcd, h₂, Row_mean hΓ ho hK hN s.fields h₃ h₁, Sig.mean]
  cases s.rest <;> rfl

theorem ownMean_eq {s : Sig} (hs : s.WF) {own : Nat → Ty} {ps : List Kind} (ho : ∀ j, j < s.types.length → (own j).WF ps .ty) :
    mean ρ (.rcd (Sig.typeFields own s.types 0 .nil)) = ownMean (fun j => mng ρ (own j)) s := by
  rw [mean_rcd, (typeFields_mean s.types 0 (ls := []) (typeFields_WF s.types 0 [] (types_nodup hs) (by simp) fun j hj => by rw [Nat.zero_add]; exact ho j hj)).1]; rfl

/-- A module that matches is in the meaning of the signature. -/
theorem Match_mean (hΓ : Γ.WF K) {s : Sig} {own : Nat → Ty} (ho : ∀ j, ¬ (own j).Uses) (hK : Fit K ρ) {r : Ty} (hw : r.WF K (.row [])) (h : s.Match K (envOf Γ) (.rcd r) own) {v : Val} (hv : v.IsRec)
    (hr : (mean ρ r).row (flds v)) : (s.mean (names ρ Γ) fun j => mng ρ (own j)).ty v := by
  obtain ⟨r', h₀, h₁, h₂, h₃, h₆⟩ := h
  cases h₀
  refine ⟨hv, ?_⟩
  have tail : (if s.rest.isSome then mean ρ (own s.types.length) else sNil : Sem).row (flds v) := by
    cases hrest : s.rest with
    | none => trivial
    | some ls => simp only [Option.isSome_some, ite_true]; rw [(h₃ ls hrest).1]; exact row_without hr
  have fields := (Fits_mean hΓ ho hK s.fields hw h₂).2.2 _ h₆ _ _ hr tail
  have : ∀ (ts : List String) (n : Nat) (R : Sem), (∀ i l, ts[i]? = some l → r.look l = some (.typ (own (n + i)))) → R.row (flds v) →
      (typesMean (fun j => mng ρ (own j)) ts n R).row (flds v) := by
    intro ts
    induction ts with
    | nil => intro n R _ h; exact h
    | cons l ts ih =>
      intro n R h h'
      obtain ⟨x, h₄, _⟩ := row_look hr (h 0 l rfl)
      exact ⟨⟨x, h₄, trivial⟩, ih (n + 1) R (fun i l' hi => by rw [show n + 1 + i = n + (i + 1) by omega]; exact h (i + 1) l' hi) h'⟩
  exact this s.types 0 _ (fun i l hi => by rw [Nat.zero_add]; exact h₁ i l hi) fields

theorem Match_fit {s : Sig} {own : Nat → Ty} {r : Ty} (hw : r.WF K (.row [])) (h : s.Match K (envOf Γ) (.rcd r) own) :
    ∀ (j : Nat) (k : Kind), s.kinds[j]? = some k → (own j).WF K k := by
  obtain ⟨r', h₀, h₁, _, h₃, _⟩ := h
  cases h₀
  intro j k hj
  by_cases hlt : j < s.types.length
  · rw [kinds_types hlt] at hj; cases hj
    exact (WF_look hw (h₁ j _ (List.getElem?_eq_getElem hlt))).2.1
  · unfold Sig.kinds at hj
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt hlt)] at hj
    cases hrest : s.rest with
    | none => simp [hrest] at hj
    | some ls =>
      simp only [hrest, List.length_map] at hj
      have hj₀ : j - s.types.length = 0 := by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
      rw [hj₀] at hj; simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
      obtain rfl : j = s.types.length := by omega
      obtain ⟨h₄, h₅⟩ := h₃ ls hrest
      rw [h₄]; exact h₅

theorem fit_mean (hρ : Fit K ρ) {ks : List Kind} {own : Nat → Ty} (h : ∀ (j : Nat) (k : Kind), ks[j]? = some k → (own j).WF K k) : Fit ks fun j => mng ρ (own j) :=
  ⟨fun j ls hj => ⟨row_indep hρ (h j _ hj), row_lacks hρ (h j _ hj)⟩, deps_mean hρ.2 h⟩

/-! ## Programs without large rests

The meanings below are for these. (`OneML/References.lean` proves safety for all programs, without meanings.) -/

def SigF.NL : SigF → Prop
  | .base _ => True
  | .large _ _ _ => False
  | .func _ a b s => a.NL ∧ b.NL ∧ s.NL
  | .con _ _ s | .val _ _ _ s => s.NL

def ExpF.NL : ExpF → Prop
  | .lam e | .drop e _ | .dot e _ | .ref e | .low e => e.NL
  | .app e e' | .ext e _ e' | .extP e _ e' | .let_ e e' => e.NL ∧ e'.NL
  | .seal e s | .fn s e => s.NL ∧ e.NL
  | .any s => s.NL
  | .var _ | .int | .bool | .emp | .typ _ | .tcon _ _ | .anyV _ _ => True

def Den.NL : Den → Prop
  | .sm _ | .tc _ _ | .nil => True
  | .tail _ => False
  | .mod _ b => b.NL
  | .fct s e Γ => s.NL ∧ e.NL ∧ Γ.NL
  | .poly e Γ a => e.NL ∧ Γ.NL ∧ a.NL
  | .bind d Γ => d.NL ∧ Γ.NL
  | .field _ d b => d.NL ∧ b.NL

theorem subst_NL {s : Nat → Ty} : ∀ {d : Den}, d.NL → (d.subst s).NL
  | .sm _, _ | .tc _ _, _ | .nil, _ => trivial
  | .mod _ b, h => subst_NL (d := b) h
  | .fct _ _ Γ, h => ⟨h.1, h.2.1, subst_NL (d := Γ) h.2.2⟩
  | .poly _ _ _, h => ⟨h.1, subst_NL h.2.1, subst_NL h.2.2⟩
  | .bind _ _, h | .field _ _ _, h => ⟨subst_NL h.1, subst_NL h.2⟩

theorem look_NL {l : String} {F : Den} : ∀ {b : Den}, b.NL → b.look l = some F → F.NL
  | .field l' d b, h, h' => by
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.1
    · simp only [Den.look, e, ite_false] at h'; exact look_NL h.2 h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem without_NL {l : String} : ∀ {b : Den}, b.NL → (b.without l).NL
  | .field l' d b, h => by
    by_cases e : l = l'
    · simp only [Den.without, e, ite_true]; exact h.2
    · simp only [Den.without, e, ite_false]; exact ⟨h.1, without_NL h.2⟩
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

theorem get_NL {F : Den} : ∀ {Γ : Den} {x : Nat}, Γ.NL → Γ.get x = some F → F.NL
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => get_NL (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .tc _ _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem isMod_NL {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) : d.NL ↔ b.NL := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> exact Iff.rfl

theorem at_NL {s : SigF} (h : s.NL) (b : Den) : s.at b = s := by
  unfold SigF.at
  generalize (s.others b).labels = ls
  induction s with
  | base _ => rfl
  | large _ _ _ => exact h.elim
  | func l a b s _ _ ih => simp only [SigF.wide, ih h.2.2]
  | con l _ s ih => simp only [SigF.wide, ih h]
  | val l n w s ih => simp only [SigF.wide, ih h]

theorem consOf_NL {own : Nat → Ty} : ∀ {s : SigF} {n : Nat}, (s.consOf own n).NL
  | .base _, _ | .large _ _ _, _ => trivial
  | .func _ _ _ s, _ | .val _ _ _ s, _ => consOf_NL (s := s)
  | .con _ _ s, _ => ⟨trivial, consOf_NL (s := s)⟩

theorem typesOf_NL {s : SigF} {own : Nat → Ty} : (typesOf s own).NL := (isMod_NL (isMod_iff.mpr rfl)).mpr consOf_NL

theorem funs_NL {own : Nat → Ty} {Γ β β' : Den} (hΓ : Γ.NL) : ∀ {s : SigF} {n : Nat}, s.NL → (s.funs own Γ β n).NL ∧ s.funs own Γ β n = s.funs own Γ β' n
  | .base _, _, _ => ⟨trivial, rfl⟩
  | .func _ _ _ s, n, h => by have := funs_NL (own := own) (β := β) (β' := β') hΓ (s := s) (n := n) h.2.2; exact ⟨⟨⟨h.1, h.2.1, hΓ⟩, this.1⟩, by simp only [SigF.funs, this.2]⟩
  | .con _ _ s, n, h => by have := funs_NL (own := own) (β := β) (β' := β') hΓ (s := s) (n := n + 1) h; exact ⟨⟨trivial, this.1⟩, by simp only [SigF.funs, this.2]⟩
  | .val _ _ _ s, n, h => by have := funs_NL (own := own) (β := β) (β' := β') hΓ (s := s) (n := n) h; exact ⟨⟨⟨trivial, hΓ, trivial⟩, this.1⟩, by simp only [SigF.funs, this.2]⟩

theorem self_NL {s : SigF} {K : List Kind} {Γ p β : Den} (hs : s.NL) (hΓ : Γ.NL) (h : SelfF s K Γ p β) : p.NL ∧ SelfF s K Γ p := by
  obtain ⟨r, h₁, h₂, h₃⟩ := h
  have := funs_NL (own := fun i => .con (K.length + i)) (Γ := .bind (typesOf s fun i => .con (K.length + i)) Γ) (β := β) (β' := .tail false) ⟨typesOf_NL, hΓ⟩ (s := s) (n := s.sig.kinds.length) hs
  exact ⟨(isMod_NL h₂).mpr this.1, r, h₁, by rw [this.2] at h₂; exact h₂, h₃⟩

/-- What a program without large rests stands for has none. -/
def NLR : Rel where
  has e K Γ ns d := e.NL → Γ.NL → d.NL
  mat _ _ _ _ _ := True

theorem typing_NL {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den} (h : Typing.has e K Γ ns d) : e.NL → Γ.NL → d.NL := by
  refine h NLR ⟨fun e K Γ ns d h he hΓ => ?_, fun _ _ _ _ _ _ => trivial⟩
  have used : ∀ {E : Den}, E.NL → ((∃ e Γ₀ a, E = .poly e Γ₀ a ∧ NLR.has e K Γ₀ [] d) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d = E)) → d.NL := fun hE h => by
    rcases h with ⟨_, _, _, rfl, h⟩ | ⟨_, rfl⟩
    · exact h hE.1 hE.2.1
    · exact hE
  cases e with
  | var x => obtain ⟨_, E, h₁, h₂⟩ := h; exact used (get_NL hΓ h₁) h₂
  | int | bool | emp => rw [h.2]; trivial
  | lam e => obtain ⟨_, _, _, _, rfl, _⟩ := h; trivial
  | typ w | tcon _ w => obtain ⟨_, _, rfl, _⟩ := h; trivial
  | ref e => obtain ⟨_, _, _, rfl, _⟩ := h; trivial
  | low e => obtain ⟨_, _, _, _, _, _, rfl, _⟩ := h; trivial
  | anyV n w => obtain ⟨_, _, _, _, _, rfl, _⟩ := h; trivial
  | app f e =>
    rcases h with ⟨_, _, _, _, _, rfl, _⟩ | ⟨F, a, _, _, h₁, _, h₂, _, s, e₀, Γ₀, rfl, _, own, p, b, _, hp, h₃, rfl⟩
    · trivial
    · have hF : s.NL ∧ e₀.NL ∧ Γ₀.NL := h₁ he.1 hΓ
      rw [at_NL hF.1] at hp h₃ ⊢
      exact subst_NL (h₃ hF.2.1 ⟨(self_NL hF.1 hF.2.2 hp).1, hF.2.2⟩)
  | ext e l e' =>
    obtain ⟨_, m, r, big, a, _, _, h₁, hm, _, _, _, h₂, _, hd⟩ := h
    have hb := (isMod_NL hm).mp (h₁ he.1 hΓ)
    rcases hd with ⟨_, _, hd⟩ | ⟨_, hd⟩
    · exact (isMod_NL hd).mpr hb
    · exact (isMod_NL hd).mpr ⟨h₂ he.2 hΓ, hb⟩
  | extP e l e' =>
    obtain ⟨_, _, m, r, big, a, _, h₁, hm, _, _, _, h₂, hd⟩ := h
    exact (isMod_NL hd).mpr ⟨⟨he.2, hΓ, h₂ he.2 hΓ⟩, (isMod_NL hm).mp (h₁ he.1 hΓ)⟩
  | drop e l =>
    obtain ⟨_, m, r, big, _, h₁, hm, _, hd⟩ := h
    have hb := (isMod_NL hm).mp (h₁ he hΓ)
    rcases hd with ⟨_, _, _, _, _, hd⟩ | ⟨_, hd⟩
    · exact (isMod_NL hd).mpr hb
    · exact (isMod_NL hd).mpr (without_NL hb)
  | dot e l =>
    obtain ⟨_, m, r, big, _, h₁, hm, _, hd⟩ := h
    have hb := (isMod_NL hm).mp (h₁ he hΓ)
    rcases hd with ⟨_, _, rfl⟩ | ⟨E, h₂, h₃⟩
    · trivial
    · exact used (look_NL hb h₂) h₃
  | «seal» e s => obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h; exact (self_NL he.1 hΓ hd).1
  | any s => exact (self_NL he hΓ h.2.2).1
  | fn s e => rw [h.2.1]; exact ⟨he.1, he.2, hΓ⟩
  | let_ e e' =>
    simp only [Step] at h
    split at h
    · obtain ⟨a, h₁, h₂⟩ := h; exact h₂ he.2 ⟨⟨he.1, hΓ, h₁ he.1 hΓ⟩, hΓ⟩
    · obtain ⟨_, a, _, _, h₁, h₂⟩ := h; exact h₂ he.2 ⟨h₁ he.1 hΓ, hΓ⟩

/-! ## Functor fields -/

theorem funs_mean {own : Nat → Ty} {Γ₁ : Den} : ∀ (s : SigF) (n : Nat) (m : Flds), (den ρ (s.funs own Γ₁ (.tail false) n)).big m ↔ s.Funs (names ρ Γ₁) m
  | .base _, _, _ | .large _ _ _, _, _ => Iff.rfl
  | .con l _ s, n, m => and_congr (exists_congr fun f => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩) (funs_mean s (n + 1) m)
  | .val l j w s, n, m => by
    refine and_congr (exists_congr fun f => and_congr Iff.rfl ⟨fun h => ?_, fun h => .inr ⟨j, w, rfl, h⟩⟩) (funs_mean s n m)
    rcases h with ⟨vs, n, _, h⟩ | ⟨_, _, h, h'⟩
    · cases n <;> cases h
    · cases h; exact h'
  | .func l a b s, n, m => by
    refine and_congr (exists_congr fun f => and_congr Iff.rfl ⟨fun h θ hθ w h₁ h₂ => ?_, fun h => .inr ⟨b, rfl, fun θ hθ w h₁ => h θ hθ w h₁.1 h₁.2⟩⟩) (funs_mean s n m)
    rcases h with ⟨vs, rfl, _⟩ | ⟨r, hr, h⟩
    · exact ⟨vs, _, rfl, fun n => by cases n <;> trivial⟩
    · cases hr; exact h θ hθ w ⟨h₁, h₂⟩

theorem conAt_mod {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) (l : String) (ls : List String) : d.conAt (l :: ls) = (b.look l).bind (Den.conAt ls) ∧ d.conAt [] = none := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> exact ⟨rfl, rfl⟩

theorem conV_mod {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) (ls : List String) : d.conV ls = d.conAt ls := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rfl

/-- What a path through a constructor of a signature means -/
theorem body_app {ps : List Kind} (hρ : Deps ps ρ) {m : Nat} {c : Ty} (hc : c.WF ps (.con m)) (ls : List String) :
    bodyMean ρ ((Den.tc m (c.body m)).conAt ls) = if ls = [] then (mng ρ c).con [] else fun _ => noSem := by
  cases ls with
  | nil =>
    simp only [Den.conAt, bodyMean, ite_true]
    funext S
    cases c with
    | con i =>
      show (ρ i).con [] (args ρ (ids m) S) = (ρ i).con [] S
      exact hρ i m hc _ _ fun j hj => by rw [args_nth, ids_nth hj]; rfl
    | lam m' b => obtain ⟨rfl, _⟩ := hc; rfl
    | _ => exact hc.elim
  | cons _ _ => simp [Den.conAt, bodyMean]

theorem funs_con {ps : List Kind} (hρ : Deps ps ρ) {own : Nat → Ty} {Γ₁ : Den} (l : String) (ls : List String) : ∀ (s : SigF) (n : Nat), (∀ j m, s.conKinds[j]? = some (.con m) → (own (n + j)).WF ps (.con m)) →
    bodyMean ρ (((s.funs own Γ₁ (.tail false) n).look l).bind (Den.conAt ls)) = s.conM true (fun j => mng ρ (own j)) n (l :: ls)
  | .base _, _, _ | .large _ _ _, _, _ => rfl
  | .func l' _ _ s, n, ho | .val l' _ _ s, n, ho => by
    by_cases e : l = l'
    · subst e; cases ls <;> simp [SigF.funs, Den.look, SigF.conM, Den.conAt, bodyMean]
    · simp only [SigF.funs, Den.look, e, ite_false, SigF.conM, List.head?_cons, Option.some.injEq, and_false]; exact funs_con hρ l ls s n ho
  | .con l' m s, n, ho => by
    obtain ⟨h₀, ho⟩ := con_next (P := fun m j => (own j).WF ps (.con m)) ho
    by_cases e : l = l'
    · subst e; simp only [SigF.funs, Den.look, ite_true, SigF.conM, List.head?_cons, List.tail_cons, Option.bind_some]; exact body_app hρ h₀ ls
    · simp only [SigF.funs, Den.look, e, ite_false, SigF.conM, List.head?_cons, Option.some.injEq]; exact funs_con hρ l ls s (n + 1) ho

theorem consOf_con {ps : List Kind} (hρ : Deps ps ρ) {own : Nat → Ty} (l : String) (ls : List String) : ∀ (s : SigF) (n : Nat), (∀ j m, s.conKinds[j]? = some (.con m) → (own (n + j)).WF ps (.con m)) →
    bodyMean ρ (((s.consOf own n).look l).bind (Den.conAt ls)) = s.conM false (fun j => mng ρ (own j)) n (l :: ls)
  | .base _, _, _ | .large _ _ _, _, _ => rfl
  | .func l' _ _ s, n, ho | .val l' _ _ s, n, ho => by simp only [SigF.consOf, SigF.conM, Bool.false_eq_true, false_and, ite_false]; exact consOf_con hρ l ls s n ho
  | .con l' m s, n, ho => by
    obtain ⟨h₀, ho⟩ := con_next (P := fun m j => (own j).WF ps (.con m)) ho
    by_cases e : l = l'
    · subst e; simp only [SigF.consOf, Den.look, ite_true, SigF.conM, List.head?_cons, List.tail_cons, Option.bind_some]; exact body_app hρ h₀ ls
    · simp only [SigF.consOf, Den.look, e, ite_false, SigF.conM, List.head?_cons, Option.some.injEq]; exact consOf_con hρ l ls s (n + 1) ho

theorem conM_nil {f : Bool} {θ : Nat → Mng} : ∀ (s : SigF) (n : Nat), s.conM f θ n [] = fun _ => noSem
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, n | .val _ _ _ s, n => by simp only [SigF.conM, List.head?_nil, reduceCtorEq, and_false, ite_false]; exact conM_nil s n
  | .con _ _ s, n => by simp only [SigF.conM, List.head?_nil, reduceCtorEq, ite_false]; exact conM_nil s (n + 1)

/-- The module of the abstract types, as a name -/
theorem typesOf_mean {s : SigF} (hs : s.WF) {own : Nat → Ty} {ps : List Kind} (hρ : Deps ps ρ) (ho : ∀ j k, s.kinds[j]? = some k → (own j).WF ps k) (Γ : Den) :
    names ρ (.bind (typesOf s own) Γ) = push (s.ownMng fun j => mng ρ (own j)) (names ρ Γ) := by
  have hm : (typesOf s own).IsMod (Sig.typeFields own s.sig.types 0 .nil) (s.consOf own s.sig.kinds.length) := isMod_iff.mpr rfl
  rw [names_bind ρ (t := .rcd (Sig.typeFields own s.sig.types 0 .nil)) (by rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl),
    ownMean_eq hs.1 fun j hj => ho j _ (kinds_small (kinds_types hj))]
  unfold SigF.ownMng; congr 2
  funext ls
  rw [conV_mod hm]
  cases ls with
  | nil => rw [(conAt_mod hm "" []).2, conM_nil]; rfl
  | cons l ls => rw [(conAt_mod hm l ls).1]; exact consOf_con hρ l ls s _ fun j m hj => ho _ _ (kinds_con hj)

theorem own_wf (s : SigF) (K : List Kind) : ∀ j k, s.kinds[j]? = some k → (Ty.con (K.length + j)).WF (K ++ s.kinds) k := fun j k hj =>
  con_WF' (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hj)

/-- What a parameter stands for has the modules of the signature, whatever its abstract types mean. -/
theorem SelfF_mean {s : SigF} (hs : s.WF) (hΓ : Γ.WF K) {p : Den} (h : SelfF s K Γ p) (hρ : Fit K ρ) {θ : Nat → Mng} (hθ : Fit s.kinds θ) (v : Val) :
    (den (ext K.length ρ θ) p).val v ↔ s.Mem (names ρ Γ) θ v := by
  obtain ⟨r, h₁, h₂, h₃⟩ := h
  have hN := (fit_ext hρ hθ).2
  have hK : Fit K (ext K.length ρ θ) := ⟨fun i ls hi => by rw [ext_old i (List.getElem?_eq_some_iff.mp hi).1]; exact hρ.1 i ls hi, fun i m hi => by rw [ext_old i (List.getElem?_eq_some_iff.mp hi).1]; exact hρ.2 i m hi⟩
  have hw := h₂.wf.mp h₃
  have eo : (fun j => mng (ext K.length ρ θ) (.con (K.length + j))) = θ := funext fun j => ext_new j
  have en : names (ext K.length ρ θ) Γ = names ρ Γ := names_congr ext_old hΓ
  have e₁ := Self_mean (ρ := ext K.length ρ θ) hΓ (own := fun j => .con (K.length + j)) (t := .rcd r) (fun _ h => h) hK hN (hw.1.mono_row (by simp)) h₁
  rw [eo, en] at e₁
  rw [den_mod h₂, funs_mean, typesOf_mean hs hN (own_wf s K), eo, en]
  unfold SigF.Mem
  rw [← e₁]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

theorem SelfF_view {s : SigF} (hΓ : Γ.WF K) {p : Den} (h : SelfF s K Γ p) (hρ : Fit K ρ) {θ : Nat → Mng} (hθ : Fit s.kinds θ) :
    names (ext K.length ρ θ) (.bind p Γ) = push (s.mng (names ρ Γ) θ) (names ρ Γ) := by
  obtain ⟨r, h₁, h₂, h₃⟩ := h
  have hN := (fit_ext hρ hθ).2
  have hK : Fit K (ext K.length ρ θ) := ⟨fun i ls hi => by rw [ext_old i (List.getElem?_eq_some_iff.mp hi).1]; exact hρ.1 i ls hi, fun i m hi => by rw [ext_old i (List.getElem?_eq_some_iff.mp hi).1]; exact hρ.2 i m hi⟩
  have hw := h₂.wf.mp h₃
  have eo : (fun j => mng (ext K.length ρ θ) (.con (K.length + j))) = θ := funext fun j => ext_new j
  have e₁ := Self_mean (ρ := ext K.length ρ θ) hΓ (own := fun j => .con (K.length + j)) (t := .rcd r) (fun _ h => h) hK hN (hw.1.mono_row (by simp)) h₁
  rw [eo, names_congr ext_old hΓ] at e₁
  rw [names_bind _ (t := .rcd r) (by rcases h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl), e₁, names_congr ext_old hΓ]
  unfold SigF.mng; congr 2
  funext ls
  rw [conV_mod h₂]
  cases ls with
  | nil => rw [(conAt_mod h₂ "" []).2, conM_nil]; rfl
  | cons l ls => rw [(conAt_mod h₂ l ls).1, funs_con hN (own := fun i => .con (K.length + i)) l ls s _ fun j m hj => own_wf s K _ _ (kinds_con hj), eo]

end

/-! ## Scopes of typings -/

/-- All labels in what an expression stands for -/
def Den.collect : Den → List String
  | .sm _ => []
  | .tc _ b => b.labs
  | .mod _ b => b.collect
  | .fct s e Γ => s.collect ++ (e.collect ++ Γ.collect)
  | .poly e Γ a => e.collect ++ (Γ.collect ++ a.collect)
  | .nil | .tail _ => []
  | .bind d Γ => d.collect ++ Γ.collect
  | .field l d b => l :: (d.collect ++ b.collect)

theorem over_const {I : Type} [Nonempty I] {L : List String} {K : List Kind} (φ : (I → Ty) → Ty) : ∀ {d : Den}, d.WF K → (∀ l ∈ d.collect, l ∈ L) → ∃ d', Over L φ (fun _ => d) d'
  | .sm t, _, _ => ⟨_, .sm (fun _ => t) fun _ => rfl⟩
  | .tc m b, hw, h => ⟨_, .tc m (fun _ => b) K (fun _ => rfl) (Uni.const trivial hw (labIn_of h))⟩
  | .mod r b, hw, h => by obtain ⟨_, h₁⟩ := over_const φ (d := b) hw.2 h; exact ⟨_, .mod (fun _ => r) _ (fun _ => rfl) h₁⟩
  | .fct s e Γ, hw, h => by
    obtain ⟨_, h₁⟩ := over_const φ (d := Γ) hw.2 fun l hl => h l (List.mem_append_right _ (List.mem_append_right _ hl))
    exact ⟨_, .fct s e _ (SigF.all_of fun l hl => h l (List.mem_append_left _ hl))
      (ExpF.all_of fun l hl => h l (List.mem_append_right _ (List.mem_append_left _ hl))) (fun _ => rfl) h₁⟩
  | .poly e Γ a, hw, h => by
    obtain ⟨_, h₁⟩ := over_const φ (d := Γ) hw.1 fun l hl => h l (List.mem_append_right _ (List.mem_append_left _ hl))
    obtain ⟨_, h₂⟩ := over_const φ (d := a) hw.2 fun l hl => h l (List.mem_append_right _ (List.mem_append_right _ hl))
    exact ⟨_, .poly e _ _ (ExpF.all_of fun l hl => h l (List.mem_append_left _ hl)) (fun _ => rfl) h₁ h₂⟩
  | .nil, _, _ => ⟨_, .nil fun _ => rfl⟩
  | .tail k, _, _ => ⟨_, .tail k fun _ => rfl⟩
  | .bind d Γ, hw, h => by
    obtain ⟨_, h₁⟩ := over_const φ (d := d) hw.1 fun l hl => h l (List.mem_append_left _ hl)
    obtain ⟨_, h₂⟩ := over_const φ (d := Γ) hw.2 fun l hl => h l (List.mem_append_right _ hl)
    exact ⟨_, .bind _ _ (fun _ => rfl) h₁ h₂⟩
  | .field l d b, hw, h => by
    obtain ⟨_, h₁⟩ := over_const φ (d := d) hw.2.1 fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
    obtain ⟨_, h₂⟩ := over_const φ (d := b) hw.2.2 fun l' hl => h l' (List.mem_cons_of_mem _ (List.mem_append_right _ hl))
    exact ⟨_, .field l _ _ (h l List.mem_cons_self) (fun _ => rfl) h₁ h₂⟩

theorem typing_WF {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den} (h : Typing.has e K Γ ns d) (hΓ : Γ.WF K) : d.WF (K ++ ns) := by
  let L := e.collect ++ Γ.collect
  let φ : (Unit → Ty) → Ty := fun f => f ()
  have hv : Valid L φ K := ⟨by simp, fun f k _ h => h (), fun f n _ h => h ()⟩
  obtain ⟨Γ', h₁⟩ := over_const (I := Unit) (L := L) φ (d := Γ) hΓ fun l hl => List.mem_append_right _ hl
  obtain ⟨n, hn, hw, _⟩ := typing_merges L Unit e K φ (fun _ => Γ) Γ' 0 (ExpF.all_of fun l hl => List.mem_append_left _ hl) hv h₁ (fun _ => hΓ)
    (fun _ => ns) (fun _ => d) fun _ => h
  rw [show ns = n from hn ()]; exact hw ()

/-! ## Safety -/

/-- What is to be shown of a typing: runs do not go wrong, and values are in the meaning, for some meaning of the new abstract types. -/
def Good₂ (K ns : List Kind) (ρ : Nat → Mng) (d : Den) (v : Val) : Prop :=
  ∃ ρ', (∀ i, i < K.length → ρ' i = ρ i) ∧ Fit (K ++ ns) ρ' ∧ (den ρ' d).val v

def Sound : Rel where
  has e K Γ ns d := Typing.has e K Γ ns d ∧ (e.NL → Γ.NL → ∀ (ρ : Nat → Mng) (vs : List Val), Γ.WF K → Fit K ρ → (den ρ Γ).env vs → ∀ n, (eval n vs e).In (Good₂ K ns ρ d))
  mat s K Γ a own := Typing.mat s K Γ a own ∧ (s.NL → Γ.NL → a.NL → ∀ (ρ : Nat → Mng) (v : Val), s.WF → Γ.WF K → a.WF K → Fit K ρ → (den ρ a).val v → s.Mem (names ρ Γ) (fun j => mng ρ (own j)) v)

theorem sound_le : Sound.Le Typing := ⟨fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1⟩

section
variable {K : List Kind} {ρ : Nat → Mng} {Γ : Den}

theorem fit_prefix {ns : List Kind} (h : Fit (K ++ ns) ρ) : Fit K ρ := ⟨fun i ls hi =>
  h.1 i ls (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi), fun i m hi => h.2 i m (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)⟩

theorem fit_congr {ρ' : Nat → Mng} (he : ∀ i, i < K.length → ρ' i = ρ i) (h : Fit K ρ) : Fit K ρ' := ⟨fun i ls hi => by
  rw [he i (List.getElem?_eq_some_iff.mp hi).1]; exact h.1 i ls hi, fun i m hi => by rw [he i (List.getElem?_eq_some_iff.mp hi).1]; exact h.2 i m hi⟩

theorem Good₂.here {d : Den} {v : Val} (h : Fit K ρ) (h' : (den ρ d).val v) : Good₂ K [] ρ d v := ⟨ρ, fun _ _ => rfl, by simpa using h, h'⟩

/-- If the new abstract types do not occur -/
theorem Good₂.old {ns : List Kind} {d : Den} {v : Val} (hw : d.WF K) : Good₂ K ns ρ d v → (den ρ d).val v := fun ⟨ρ', h₁, _, h₃⟩ => by
  rwa [den_congr h₁ hw] at h₃

/-- A value stays a value when it is typed again. -/
theorem use_sound {e : ExpF} {Γ₀ a d : Den} (h : Sound.has e K Γ₀ [] d) (he : e.NL) (hN : Γ₀.NL) (hΓ : Γ₀.WF K) (hρ : Fit K ρ) {v : Val} (hv : (den ρ (.poly e Γ₀ a)).val v) : Good₂ K [] ρ d v := by
  rcases hv with ⟨vs₀, n₀, h₆, h₇⟩ | ⟨n, w, rfl, h₁⟩
  · have := h.2 he hN ρ vs₀ hΓ hρ h₆ n₀
    rw [h₇] at this; exact this
  · obtain ⟨_, us, t, h₂, h₃, rfl, h₄, h₅⟩ := typing_elim.1 _ _ _ _ _ h.1
    have hno : ∀ j, ¬ (us j).Uses := fun j => by
      by_cases hj : j < n
      · exact (h₂ j hj).not_uses
      · rw [h₃ j (Nat.le_of_not_lt hj)]; exact id
    refine .here hρ ?_
    show (mean ρ t).ty v
    rw [Is_mean hΓ hno hρ hρ.2 w h₅ h₄]
    exact h₁ _ fun i hi => by rw [h₃ i hi]; rfl

/-- An instance of a field -/
theorem inst_sound {d : Den} {t : Ty} (h : Sound.has (.low (.var 0)) K (.bind d .nil) [] (.sm t)) (hN : d.NL) (hd : d.WF K) (hρ : Fit K ρ) {v : Val} (hv : (den ρ d).val v) : (mean ρ t).ty v := by
  have h₁ := h.2 trivial ⟨hN, trivial⟩ ρ [v] ⟨hd, trivial⟩ hρ ⟨v, [], rfl, hv, rfl⟩ 2
  have h₂ := typing_WF h.1 (show (Den.bind d .nil).WF K from ⟨hd, trivial⟩)
  rw [List.append_nil] at h₂
  exact Good₂.old (d := .sm t) h₂ h₁

theorem low_WF {p : Option String → Bool} {r : Ty} : ∀ {b : Den} {ls : List String} {r' : Ty}, b.WF K → (∀ l ∈ b.labels, l ∉ ls) → r.WF K (.row (b.labels ++ ls)) → LowAt Typing K p r b r' → r'.WF K (.row ls)
  | .nil, _, _, _, _, hr, h | .tail true, _, _, _, _, hr, h => by rw [show _ = _ from h]; exact hr
  | .tail false, _, _, _, _, hr, h => by rw [h.2]; exact hr
  | .field l d b, ls, r', hw, hls, hr, h => by
    unfold LowAt at h; split at h
    · obtain ⟨t, r₁, h₁, h₂, rfl⟩ := h
      have h₃ := typing_WF h₁ (show (Den.bind d .nil).WF K from ⟨hw.2.1, trivial⟩)
      rw [List.append_nil] at h₃
      exact WF_insert (hls l List.mem_cons_self) h₃ (low_WF (ls := l :: ls) hw.2.2 (fun l' h' h => (List.mem_cons.mp h).elim (fun e => hw.1 (e ▸ h')) (hls l' (List.mem_cons_of_mem _ h')))
        (hr.mono_row fun l' h => by simp only [Den.labels, List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h | h <;> simp [h]) h₂)
    · exact low_WF hw.2.2 (fun l' h' => hls l' (List.mem_cons_of_mem _ h')) (hr.mono_row fun l' h => List.mem_cons_of_mem _ h) h
  | .sm _, _, _, _, _, _, h | .tc _ _, _, _, _, _, _, h | .mod _ _, _, _, _, _, _, h | .fct _ _ _, _, _, _, _, _, h | .poly _ _ _, _, _, _, _, _, h | .bind _ _, _, _, _, _, _, h => h.elim

theorem low_WF' {p : Option String → Bool} {r : Ty} {b : Den} {r' : Ty} (hb : b.WF K) (hr : r.WF K (.row b.labels)) (h : LowAt Typing K p r b r') : r'.WF K (.row []) :=
  low_WF hb (by simp) (by rwa [List.append_nil]) h

/-- What a constructor is given is one. -/
theorem cons_fit {R : Rel} {m₀ big : Den} (hb : big.WF K) {own : Nat → Ty} : ∀ {s : SigF} {n : Nat}, MatFuns R K Γ m₀ big own s n → ∀ j m, s.conKinds[j]? = some (.con m) → (own (n + j)).WF K (.con m)
  | .base _, _, _, _, m, hm | .large _ _ _, _, _, _, m, hm => by simp [SigF.conKinds] at hm
  | .func _ _ _ s, _, h, j, m, hm | .val _ _ _ s, _, h, j, m, hm => cons_fit hb (s := s) h.2 j m hm
  | .con _ m₀ s, _, ⟨⟨b, h₁, h₂⟩, _⟩, 0, m, hm => by
      obtain rfl : m₀ = m := by simpa [SigF.conKinds] using hm
      rw [Nat.add_zero, h₂]; exact ⟨rfl, Den.look_WF hb h₁⟩
  | .con _ _ s, n, h, j + 1, m, hm => by rw [show n + (j + 1) = n + 1 + j by omega]; exact cons_fit hb (s := s) h.2 j m (by simpa [SigF.conKinds] using hm)

/-- What is found for the abstract types fits their kinds. -/
theorem mat_fit {s : SigF} {a : Den} {own : Nat → Ty} (h : Typing.mat s K Γ a own) (ha : a.WF K) : ∀ (j : Nat) (k : Kind), s.kinds[j]? = some k → (own j).WF K k := fun j k hj => by
  obtain ⟨r, big, r', h₁, hlow, h₂, h₃, h₃'⟩ := typing_elim.2 _ _ _ _ _ h
  rcases kinds_cases hj with h | ⟨i, m, hm, rfl, rfl⟩
  · exact Match_fit (low_WF' (h₁.wf.mp ha).2 (h₁.wf.mp ha).1 hlow) h₂ j k h
  · exact cons_fit (h₁.wf.mp ha).2 h₃ i m hm

/-- Instances of the fields of a module are types of it. -/
theorem low_sound {p : Option String → Bool} {r : Ty} (hρ : Fit K ρ) {m : Flds} : ∀ {b : Den} {ls : List String} {r' : Ty}, b.NL → b.WF K → (∀ l ∈ b.labels, l ∉ ls) → r.WF K (.row (b.labels ++ ls)) →
    LowAt Sound K p r b r' → (mean ρ r).row m → (den ρ b).big m → (mean ρ r').row m
  | .nil, _, _, _, _, _, _, h, h', _ | .tail true, _, _, _, _, _, _, h, h', _ => by rw [show _ = _ from h]; exact h'
  | .tail false, _, _, _, _, _, _, h, h', _ => by rw [h.2]; exact h'
  | .field l d b, ls, r', hN, hw, hls, hr, h, hm, hb => by
    unfold LowAt at h; split at h
    · obtain ⟨t, r₁, h₁, h₂, rfl⟩ := h
      have hls' : ∀ l' ∈ b.labels, l' ∉ l :: ls := fun l' h' h => (List.mem_cons.mp h).elim (fun e => hw.1 (e ▸ h')) (hls l' (List.mem_cons_of_mem _ h'))
      have hr' : r.WF K (.row (b.labels ++ l :: ls)) := hr.mono_row fun l' h => by simp only [Den.labels, List.mem_append, List.mem_cons] at h ⊢; rcases h with h | h | h <;> simp [h]
      have h₃ := low_WF hw.2.2 hls' hr' (LowAt_mono sound_le h₂)
      rw [mean_insert ρ (look_of_WF h₃ List.mem_cons_self)]
      obtain ⟨⟨v, h₄, h₅⟩, h₆⟩ := hb
      exact ⟨⟨v, h₄, inst_sound h₁ hN.1 hw.2.1 hρ h₅⟩, low_sound hρ hN.2 hw.2.2 hls' hr' h₂ hm h₆⟩
    · exact low_sound hρ hN.2 hw.2.2 (fun l' h' => hls l' (List.mem_cons_of_mem _ h')) (hr.mono_row fun l' h => List.mem_cons_of_mem _ h) h hm hb.2
  | .sm _, _, _, _, _, _, _, h, _, _ | .tc _ _, _, _, _, _, _, _, h, _, _ | .mod _ _, _, _, _, _, _, _, h, _, _ | .fct _ _ _, _, _, _, _, _, _, h, _, _ | .poly _ _ _, _, _, _, _, _, _, h, _, _
  | .bind _ _, _, _, _, _, _, _, h, _, _ => h.elim

theorem call_sound {F a : Den} {ns : List Kind} {d : Den} (h : Call Sound F K a ns d) (hFN : F.NL) (haN : a.NL) (hF : F.WF K) (ha : a.WF K) (hρ : Fit K ρ) {f w : Val}
    (hf : (den ρ F).val f) (hw : (den ρ a).val w) : Applies f w (Good₂ K ns ρ d) := by
  obtain ⟨s, e, Γ₀, rfl, _, own, p, b, h₁, h₂, h₃, rfl⟩ := h
  have hsN : s.NL := hFN.1
  rw [at_NL hsN] at h₁ h₂ h₃ ⊢
  obtain ⟨hpN, h₂⟩ := self_NL hsN hFN.2.2 h₂
  have hΓ := hF.2
  have hs := hF.1
  have ho := mat_fit h₁.1 ha
  have hm := h₁.2 hsN hFN.2.2 haN ρ w hs hΓ ha hρ hw
  have hθ := fit_mean hρ ho
  have hp : p.WF (K ++ s.kinds) := h₂.choose_spec.2.2
  have hwb : b.WF (K ++ s.kinds ++ ns) := typing_WF h₃.1 ⟨hp, hΓ.weaken _⟩
  have hρ₁ := fit_ext hρ hθ
  -- from a meaning for the body to one for the result
  have back : ∀ v, Good₂ (K ++ s.kinds) ns (ext K.length ρ fun j => mng ρ (own j)) b v → Good₂ K ns ρ (b.subst (fill K.length s.kinds.length own)) v := by
    rintro v ⟨ρ₂, h₄, h₅, h₆⟩
    let ρ' : Nat → Mng := fun i => if i < K.length then ρ i else ρ₂ (i + s.kinds.length)
    have hold : ∀ i, i < K.length → ρ' i = ρ i := fun i hi => by simp [ρ', hi]
    have hfit : Fit (K ++ ns) ρ' := by
      have old : ∀ {i : Nat} {k : Kind}, (K ++ ns)[i]? = some k → ¬ i < K.length → (K ++ s.kinds ++ ns)[i + s.kinds.length]? = some k := fun {i k} hi hlt => by
        rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        rw [List.getElem?_append_right (by simp; omega), ← hi]; congr 1; simp; omega
      refine ⟨fun i ls hi => ?_, fun i m hi => ?_⟩
      · by_cases hlt : i < K.length
        · rw [List.getElem?_append_left hlt] at hi; rw [hold i hlt]; exact hρ.1 i ls hi
        · show Indep ls (ρ' i).sem.row ∧ Lacks ls (ρ' i).sem
          simp only [ρ', hlt, ite_false]; exact h₅.1 _ ls (old hi hlt)
      · by_cases hlt : i < K.length
        · rw [List.getElem?_append_left hlt] at hi; rw [hold i hlt]; exact hρ.2 i m hi
        · show Dep m ((ρ' i).con [])
          simp only [ρ', hlt, ite_false]; exact h₅.2 _ m (old hi hlt)
    refine ⟨ρ', hold, hfit, ?_⟩
    · rw [den_subst hfit.2 (fill_WF (ns := ns) ho) hwb]
      rw [den_congr (K := K ++ s.kinds ++ ns) (ρ := ρ₂) (fun i hi => ?_) hwb]; exact h₆
      by_cases h₇ : i < K.length
      · have : ρ₂ i = ρ i := by rw [h₄ i (by simp; omega), ext_old i h₇]
        simp only [fill, h₇, ite_true, mng_con, hold i h₇, this]
      · by_cases h₈ : i < K.length + s.kinds.length
        · simp only [fill, h₇, h₈, ite_true, ite_false]
          rw [mng_congr hold (below_of_WF (ho (i - K.length) _ (List.getElem?_eq_getElem (by omega)))), h₄ i (by simpa using h₈)]
          simp [ext, h₇]
        · simp only [fill, h₇, h₈, ite_false, mng_con, ρ', show ¬ i - s.kinds.length < K.length by omega]
          rw [Nat.sub_add_cancel (by omega)]
  rcases hf with ⟨vs, rfl, hvs⟩ | ⟨r, rfl, hr⟩
  · refine ⟨vs, e, rfl, fun n => ?_⟩
    refine (h₃.2 hFN.2.1 ⟨hpN, hFN.2.2⟩ _ (w :: vs) ⟨hp, hΓ.weaken _⟩ hρ₁ ⟨w, vs, rfl, (SelfF_mean hs hΓ h₂ hρ hθ w).mpr hm, ?_⟩ n).mono back
    rw [den_congr ext_old hΓ]; exact hvs
  · refine (hr _ hθ w hm).mono fun v ⟨θ', h₄, h₅⟩ => back v ?_
    obtain ⟨rfl, hr', hself⟩ := typing_elim.1 _ _ _ _ _ h₃.1
    refine ⟨ext (K ++ s.kinds).length _ θ', ext_old, fit_ext hρ₁ h₄, ?_⟩
    rw [SelfF_mean (K := K ++ s.kinds) (Γ := .bind p Γ₀) hr' ⟨hp, hΓ.weaken _⟩ hself hρ₁ h₄, SelfF_view hΓ h₂ hρ hθ]; exact h₅

theorem ty_fit (j : Nat) (θ : Nat → Mng) : Fit (List.replicate j .ty) θ :=
  ⟨fun i ls h => by { have := List.eq_of_mem_replicate (List.mem_of_getElem? h); cases this }, fun i m h => by have := List.eq_of_mem_replicate (List.mem_of_getElem? h); cases this⟩

theorem funs_sound {m₀ big : Den} {v : Val} (hN : Γ.NL ∧ m₀.NL ∧ big.NL) (hρ : Fit K ρ) (hΓ : Γ.WF K) (hm₀ : m₀.WF K) (hv₀ : (den ρ m₀).val v) (hb : big.WF K) (hv : (den ρ big).big (flds v)) :
    ∀ {own : Nat → Ty} {s : SigF} {n : Nat}, s.NL → MatFuns Sound K Γ m₀ big own s n → s.Funs (names ρ Γ) (flds v)
  | _, .base _, _, _, _ => trivial
  | _, .con l _ s, n, hs, ⟨⟨b, h₁, _⟩, h₂⟩ => ⟨by obtain ⟨f, h₃, _⟩ := big_look hv h₁; exact ⟨f, h₃⟩, funs_sound hN hρ hΓ hm₀ hv₀ hb hv hs h₂⟩
  | _, .val l j w s, n, hs, ⟨⟨t, h₁, h₂⟩, h₃⟩ => by
    refine ⟨?_, funs_sound hN hρ hΓ hm₀ hv₀ hb hv hs h₃⟩
    have hwt := typing_WF h₁.1 (show (Den.bind m₀ .nil).WF _ from ⟨hm₀.weaken _, trivial⟩)
    rw [List.append_nil] at hwt
    -- the value of the field has the type for all meanings of the new constants
    have key : ∀ θ : Nat → Mng, ∃ x, flds v l = some x ∧ (mean (ext K.length ρ θ) t).ty x := fun θ => by
      have hθ := ty_fit j θ
      have h₄ := h₁.2 trivial ⟨hN.2.1, trivial⟩ (ext K.length ρ θ) [v] ⟨hm₀.weaken _, trivial⟩ (fit_ext hρ hθ) ⟨v, [], rfl, by rw [den_congr ext_old hm₀]; exact hv₀, rfl⟩ 3
      simp only [eval, List.getElem?_cons_zero] at h₄
      cases h₅ : v.look l with
      | none => rw [h₅] at h₄; exact h₄.elim
      | some x => rw [h₅] at h₄; exact ⟨x, h₅, Good₂.old (d := .sm t) hwt h₄⟩
    obtain ⟨x, hx, _⟩ := key fun _ => nilMng
    refine ⟨x, hx, fun θ hθ => ?_⟩
    obtain ⟨x', hx', h₆⟩ := key θ
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    have hno : ∀ i, ¬ (news K.length j i).Uses := fun i => by unfold news; split <;> exact id
    rw [Is_mean (K := K ++ List.replicate j .ty) (hΓ.weaken _) hno (fit_ext hρ (ty_fit j θ)) (fit_ext hρ (ty_fit j θ)).2 w hwt h₂, names_congr ext_old hΓ] at h₆
    rwa [show (fun i => mng (ext K.length ρ θ) (news K.length j i)) = θ from funext fun i => by
      unfold news; split
      · exact ext_new i
      · next h => exact (hθ i (Nat.le_of_not_lt h)).symm] at h₆
  | _, .func l a b s, n, hs, ⟨⟨F, p, ms, d, own, h₁, ha, hb', h₂, h₃, _, h₄⟩, h₅⟩ => by
    refine ⟨?_, funs_sound hN hρ hΓ hm₀ hv₀ hb hv hs.2.2 h₅⟩
    obtain ⟨f, h₆, h₇⟩ := big_look hv h₁
    have hF := Den.look_WF hb h₁
    refine ⟨f, h₆, fun θ hθ w hw₁ hw₂ => ?_⟩
    have hp : p.WF (K ++ a.kinds) := h₂.choose_spec.2.2
    have hwΓ : (Den.bind p Γ).WF (K ++ a.kinds) := ⟨hp, hΓ.weaken _⟩
    have hpN := (self_NL hs.1 hN.1 h₂).1
    have hFN := look_NL hN.2.2 h₁
    have hd : d.WF (K ++ a.kinds ++ ms) ∧ d.NL := by
      obtain ⟨s₀, e₀, Γ₀, rfl, _, own₀, p₀, b₀, h₈, h₉, h₁₀, rfl⟩ := h₃
      refine ⟨Den.subst_WF (fill_WF (mat_fit h₈.1 hp)) (typing_WF h₁₀.1 ⟨h₉.choose_spec.2.2, (hF.2.weaken _).weaken _⟩), subst_NL (typing_NL h₁₀.1 hFN.2.1 ⟨?_, hFN.2.2⟩)⟩
      rw [at_NL hFN.1] at h₉; exact (self_NL hFN.1 hFN.2.2 h₉).1
    refine (call_sound h₃ hFN hpN (hF.weaken _) hp (fit_ext hρ hθ) (f := f) (w := w) (by rw [den_congr ext_old hF]; exact h₇)
      ((SelfF_mean ha hΓ h₂ hρ hθ w).mpr ⟨hw₁, hw₂⟩)).mono fun v ⟨ρ₂, h₈, h₉, h₁₀⟩ => ?_
    have := h₄.2 hs.2.1 ⟨hpN, hN.1⟩ hd.2 ρ₂ v hb' (hwΓ.weaken _) hd.1 h₉ h₁₀
    rw [names_congr h₈ hwΓ, SelfF_view hΓ h₂ hρ hθ] at this
    exact ⟨_, fit_mean h₉ (mat_fit h₄.1 hd.1), this.1, this.2⟩

theorem mat_sound {s : SigF} {a : Den} {own : Nat → Ty} (h : (Step Sound).mat s K Γ a own) : Sound.mat s K Γ a own := by
  refine ⟨typing_intro.2 _ _ _ _ _ ((Step_mono sound_le).2 _ _ _ _ _ h), ?_⟩
  intro hsN hΓN haN ρ v hs hΓ ha hρ hv
  have fits := fun ha => mat_fit (typing_intro.2 _ _ _ _ _ ((Step_mono sound_le).2 _ _ _ _ _ h)) (a := a) ha
  obtain ⟨r, big, r', h₁, hlow, h₂, h₃, h₃'⟩ := h
  have hw := h₁.wf.mp ha
  obtain ⟨h₄, h₅, h₆⟩ := (den_mod h₁ v).mp hv
  have hno : ∀ j, ¬ (own j).Uses := fun j => by
    cases hj : s.kinds[j]? with
    | none => rw [h₃' j (List.getElem?_eq_none_iff.mp hj)]; exact id
    | some k => exact (fits ha j k hj).not_uses
  refine ⟨Match_mean hΓ hno hρ (low_WF' hw.2 hw.1 (LowAt_mono sound_le hlow)) h₂ h₄ (low_sound hρ ((isMod_NL h₁).mp haN) hw.2 (ls := []) (by simp) (by rw [List.append_nil]; exact hw.1) hlow h₅ h₆), ?_⟩
  have := funs_sound (Γ := .bind (typesOf s own) Γ) ⟨⟨typesOf_NL, hΓN⟩, haN, (isMod_NL h₁).mp haN⟩ hρ ⟨typesOf_WF hs (fits ha), hΓ⟩ ha hv hw.2 h₆ hsN h₃
  rwa [typesOf_mean hs hρ.2 (fits ha)] at this

/-- Sealing: the value stays, the abstract types mean what they were. -/
theorem seal_good {s : SigF} (hs : s.WF) (hΓ : Γ.WF K) {d : Den} (h : SelfF s K Γ d) (hρ : Fit K ρ) {θ : Nat → Mng} (hθ : Fit s.kinds θ) {v : Val}
    (hv : s.Mem (names ρ Γ) θ v) : Good₂ K s.kinds ρ d v :=
  ⟨ext K.length ρ θ, ext_old, fit_ext hρ hθ, (SelfF_mean hs hΓ h hρ hθ v).mpr hv⟩

theorem flds_rcons_ne {l l' : String} (h : l' ≠ l) (v r : Val) : flds r l' = flds (.rcons l v r) l' := by simp [flds, Val.look, h]
theorem flds_remove_ne {l l' : String} (h : l' ≠ l) : ∀ r : Val, flds r l' = flds (r.remove l) l'
  | .rcons m v r => by
    have ih := flds_remove_ne h r
    by_cases e : l = m
    · subst e; simp only [Val.remove, ite_true]; rw [← ih]; simp [flds, Val.look, h]
    · by_cases e' : l' = m
      · simp [flds, Val.remove, e, Val.look, e']
      · simp only [flds] at ih; simp [flds, Val.remove, e, Val.look, e', ih]
  | .int | .bool | .tyv | .clo _ _ | .rnil => rfl

theorem isRec_remove {l : String} : ∀ {v : Val}, v.IsRec → (v.remove l).IsRec
  | .rnil, _ => trivial
  | .rcons m v r, h => by
    by_cases e : l = m
    · simp only [Val.remove, e, ite_true]; rw [← e]; exact isRec_remove (v := r) h
    · simp only [Val.remove, e, ite_false]; exact isRec_remove (v := r) h

theorem has_sound {e : ExpF} {ns : List Kind} {d : Den} (h : (Step Sound).has e K Γ ns d) (he : e.NL) (hN : Γ.NL) (hΓ : Γ.WF K) (hρ : Fit K ρ) {vs : List Val}
    (hvs : (den ρ Γ).env vs) : ∀ n, (eval n vs e).In (Good₂ K ns ρ d) := by
  intro n
  cases n with
  | zero => trivial
  | succ n =>
  cases e with
  | var x =>
    obtain ⟨rfl, E, h₁, h₂⟩ := h
    obtain ⟨v, h₃, h₄⟩ := env_get hvs h₁
    simp only [eval, h₃]
    rcases h₂ with ⟨e, Γ₀, a, rfl, h₅⟩ | ⟨h₅, rfl⟩
    · exact use_sound h₅ (get_NL hN h₁).1 (get_NL hN h₁).2.1 (Den.get_WF hΓ h₁).1 hρ h₄
    · exact .here hρ h₄
  | int => obtain ⟨rfl, rfl⟩ := h; exact .here hρ rfl
  | bool => obtain ⟨rfl, rfl⟩ := h; exact .here hρ rfl
  | emp => obtain ⟨rfl, rfl⟩ := h; exact .here hρ ⟨trivial, trivial⟩
  | typ w => obtain ⟨rfl, a, rfl, _⟩ := h; exact .here hρ trivial
  | tcon m w => obtain ⟨rfl, a, rfl, _⟩ := h; exact .here hρ trivial
  | any s => trivial
  | anyV n w => trivial
  | low e =>
    obtain ⟨rfl, m, ms, t, h₁, hwm, rfl, h₂⟩ := h
    simp only [eval]
    refine (h₁.2 he hN ρ vs hΓ hρ hvs n).mono fun v hv => .here hρ ?_
    have hv := Good₂.old hwm hv
    rcases h₂ with rfl | ⟨r, big, r', rfl, h₃, rfl⟩
    · exact hv
    · exact ⟨hv.1, low_sound hρ (b := big) (show (Den.mod r big).NL from typing_NL h₁.1 he hN) hwm.2 (ls := []) (by simp) (by rw [List.append_nil]; exact hwm.1) h₃ hv.2.1 hv.2.2⟩
  | ref e => trivial
  | lam e =>
    obtain ⟨rfl, a, b, ms, rfl, ha, h₁, hb⟩ := h
    refine .here hρ fun w hw => ⟨vs, e, rfl, fun n => ?_⟩
    exact (h₁.2 he ⟨trivial, hN⟩ ρ (w :: vs) ⟨ha, hΓ⟩ hρ ⟨w, vs, rfl, hw, hvs⟩ n).mono fun v hv => Good₂.old (d := .sm b) hb hv
  | fn s e => obtain ⟨rfl, rfl, _⟩ := h; exact .here hρ (.inl ⟨vs, rfl, hvs⟩)
  | app f e =>
    have run : ∀ {F a : Den} {ms ms' : List Kind} {S : Val → Prop}, Sound.has f K Γ ms F → Sound.has e K Γ ms' a → F.WF K → a.WF K →
        (∀ v w, (den ρ F).val v → (den ρ a).val w → Applies v w S) → (eval (n + 1) vs (.app f e)).In S := fun {F a ms ms' S} hf ha hwF hwa H => by
      have h₁ := hf.2 he.1 hN ρ vs hΓ hρ hvs n
      have h₂ := ha.2 he.2 hN ρ vs hΓ hρ hvs n
      simp only [eval]
      cases h₃ : eval n vs f with
      | wrong => rw [h₃] at h₁; exact h₁
      | more => trivial
      | val v =>
        rw [h₃] at h₁
        have hv := Good₂.old hwF h₁
        cases h₄ : eval n vs e with
        | wrong => rw [h₄] at h₂; exact h₂.elim
        | more => trivial
        | val w =>
          rw [h₄] at h₂
          obtain ⟨vs', b, rfl, h₅⟩ := H v w hv (Good₂.old hwa h₂)
          exact h₅ n
    rcases h with ⟨rfl, a, b, ms, ms', rfl, h₁, hw, h₂⟩ | ⟨F, a, ms, ms', h₁, hF, h₂, ha, h₃⟩
    · refine run h₁ h₂ hw hw.1 fun v w hv hw' => (hv w hw').mono fun x hx => .here hρ hx
    · exact run h₁ h₂ hF ha fun v w hv hw => call_sound h₃ (typing_NL h₁.1 he.1 hN) (typing_NL h₂.1 he.2 hN) hF ha hρ hv hw
  | ext e l e' =>
    obtain ⟨rfl, m, r, big, a, ms, ms', h₁, hm, hwm, hr, hl, h₂, ha, hd⟩ := h
    have h₃ := h₁.2 he.1 hN ρ vs hΓ hρ hvs n
    have h₄ := h₂.2 he.2 hN ρ vs hΓ hρ hvs n
    simp only [eval]
    cases h₅ : eval n vs e with
    | wrong => rw [h₅] at h₃; exact h₃
    | more => trivial
    | val u =>
      rw [h₅] at h₃
      obtain ⟨hu, hu₁, hu₂⟩ := (den_mod hm u).mp (Good₂.old hwm h₃)
      cases h₆ : eval n vs e' with
      | wrong => rw [h₆] at h₄; exact h₄
      | more => trivial
      | val v =>
        rw [h₆] at h₄
        have hv := Good₂.old ha h₄
        -- the other fields are as before
        have hrow : (mean ρ r).row (flds (.rcons l v u)) := row_indep hρ hr l List.mem_cons_self _ _ (fun l' h => flds_rcons_ne h v u) hu₁
        have hbig : (den ρ big).big (flds (.rcons l v u)) := big_congr (fun l' h => flds_rcons_ne (fun e => hl (by rw [← e]; exact h)) v u) hu₂
        have hnew : flds (.rcons l v u) l = some v := by simp [flds, Val.look]
        have good : Good₂ K [] ρ d (.rcons l v u) := by
          rcases hd with ⟨t, rfl, hd⟩ | ⟨_, hd⟩
          · refine .here hρ ((den_mod hd _).mpr ⟨hu, ?_, hbig⟩)
            rw [mean_insert ρ (look_of_WF hr List.mem_cons_self)]; exact ⟨⟨v, hnew, hv⟩, hrow⟩
          · exact .here hρ ((den_mod hd _).mpr ⟨hu, hrow, ⟨v, hnew, hv⟩, hbig⟩)
        cases u with
        | rnil => exact good
        | rcons _ _ _ => exact good
        | _ => exact hu.elim
  | extP e l e' =>
    obtain ⟨rfl, _, m, r, big, a, ms, h₁, hm, hwm, hr, hl, h₂, hd⟩ := h
    have h₃ := h₁.2 he.1 hN ρ vs hΓ hρ hvs n
    have h₄ := h₂.2 he.2 hN ρ vs hΓ hρ hvs n
    simp only [eval]
    cases h₅ : eval n vs e with
    | wrong => rw [h₅] at h₃; exact h₃
    | more => trivial
    | val u =>
      rw [h₅] at h₃
      obtain ⟨hu, hu₁, hu₂⟩ := (den_mod hm u).mp (Good₂.old hwm h₃)
      cases h₆ : eval n vs e' with
      | wrong => rw [h₆] at h₄; exact h₄
      | more => trivial
      | val v =>
        rw [h₆] at h₄
        -- the other fields are as before
        have hrow : (mean ρ r).row (flds (.rcons l v u)) := row_indep hρ hr l List.mem_cons_self _ _ (fun l' h => flds_rcons_ne h v u) hu₁
        have hbig : (den ρ big).big (flds (.rcons l v u)) := big_congr (fun l' h => flds_rcons_ne (fun e => hl (by rw [← e]; exact h)) v u) hu₂
        have hnew : flds (.rcons l v u) l = some v := by simp [flds, Val.look]
        have good : Good₂ K [] ρ d (.rcons l v u) := .here hρ ((den_mod hd _).mpr ⟨hu, hrow, ⟨v, hnew, .inl ⟨vs, n, hvs, h₆⟩⟩, hbig⟩)
        cases u with
        | rnil => exact good
        | rcons _ _ _ => exact good
        | _ => exact hu.elim
  | drop e l =>
    obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
    have h₃ := h₁.2 he hN ρ vs hΓ hρ hvs n
    simp only [eval]
    cases h₅ : eval n vs e with
    | wrong => rw [h₅] at h₃; exact h₃
    | more => trivial
    | val u =>
      rw [h₅] at h₃
      obtain ⟨hu, hu₁, hu₂⟩ := (den_mod hm u).mp (Good₂.old hwm h₃)
      have hw := hm.wf.mp hwm
      have good : Good₂ K [] ρ d (u.remove l) := by
        rcases hd with ⟨t, r', rfl, hr, ht, hd⟩ | ⟨hl, hd⟩
        · rw [mean_insert ρ (look_of_WF hr List.mem_cons_self)] at hu₁
          have hl : l ∉ big.labels := (WF_of_insert hw.1).1
          exact .here hρ ((den_mod hd _).mpr ⟨isRec_remove hu, row_indep hρ hr l List.mem_cons_self _ _ (fun l' h => flds_remove_ne h u) hu₁.2,
            big_congr (fun l' h => flds_remove_ne (fun e => hl (by rw [← e]; exact h)) u) hu₂⟩)
        · have hl := Den.mem_labels.mp hl
          refine .here hρ ((den_mod hd _).mpr ⟨isRec_remove hu, row_indep hρ hw.1 l hl _ _ (fun l' h => flds_remove_ne h u) hu₁,
            big_congr (fun l' h => flds_remove_ne (fun e => ?_) u) (big_without hu₂)⟩)
          subst e; exact without_self hw.2 h
      cases u with
      | rnil => exact good
      | rcons _ _ _ => exact good
      | _ => exact hu.elim
  | dot e l =>
    obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
    have h₃ := h₁.2 he hN ρ vs hΓ hρ hvs n
    simp only [eval]
    cases h₅ : eval n vs e with
    | wrong => rw [h₅] at h₃; exact h₃
    | more => trivial
    | val u =>
      rw [h₅] at h₃
      obtain ⟨hu, hu₁, hu₂⟩ := (den_mod hm u).mp (Good₂.old hwm h₃)
      have : ∃ v, u.look l = some v ∧ Good₂ K [] ρ d v := by
        rcases hd with ⟨t, h₆, rfl⟩ | ⟨E, h₆, h₇⟩
        · obtain ⟨v, h₇, h₈⟩ := row_look hu₁ h₆; exact ⟨v, h₇, .here hρ h₈⟩
        · obtain ⟨v, h₈, h₉⟩ := big_look hu₂ h₆
          refine ⟨v, h₈, ?_⟩
          rcases h₇ with ⟨e₀, Γ₀, a₀, rfl, h₇⟩ | ⟨_, rfl⟩
          · exact use_sound h₇ (look_NL ((isMod_NL hm).mp (typing_NL h₁.1 he hN)) h₆).1 (look_NL ((isMod_NL hm).mp (typing_NL h₁.1 he hN)) h₆).2.1 (Den.look_WF (hm.wf.mp hwm).2 h₆).1 hρ h₉
          · exact .here hρ h₉
      obtain ⟨v, h₆, h₇⟩ := this
      simp only [h₆]; exact h₇
  | «seal» e s =>
    obtain ⟨rfl, hs, a, own, ms, h₁, ha, _, h₂, h₃⟩ := h
    simp only [eval]
    exact (h₁.2 he.2 hN ρ vs hΓ hρ hvs n).mono fun v hv =>
      seal_good hs hΓ h₃ hρ (fit_mean hρ (mat_fit h₂.1 ha)) (h₂.2 he.1 hN (typing_NL h₁.1 he.2 hN) ρ v hs hΓ ha hρ (Good₂.old ha hv))
  | let_ e e' =>
    simp only [Step] at h
    simp only [eval]
    split at h
    · obtain ⟨a, h₁, h₂⟩ := h
      have h₃ := h₁.2 he.1 hN ρ vs hΓ hρ hvs n
      have hwa : a.WF K := by have := typing_WF h₁.1 hΓ; simpa using this
      cases h₅ : eval n vs e with
      | wrong => rw [h₅] at h₃; exact h₃
      | more => trivial
      | val v => exact h₂.2 he.2 ⟨⟨he.1, hN, typing_NL h₁.1 he.1 hN⟩, hN⟩ ρ (v :: vs) ⟨⟨hΓ, hwa⟩, hΓ⟩ hρ ⟨v, vs, rfl, .inl ⟨vs, n, hvs, h₅⟩, hvs⟩ n
    · obtain ⟨ms, a, ns', rfl, h₁, h₂⟩ := h
      have h₃ := h₁.2 he.1 hN ρ vs hΓ hρ hvs n
      have hwa := typing_WF h₁.1 hΓ
      cases h₅ : eval n vs e with
      | wrong => rw [h₅] at h₃; exact h₃
      | more => trivial
      | val v =>
        rw [h₅] at h₃
        obtain ⟨ρ₁, h₆, h₇, h₈⟩ := h₃
        refine (h₂.2 he.2 ⟨typing_NL h₁.1 he.1 hN, hN⟩ ρ₁ (v :: vs) ⟨hwa, hΓ.weaken _⟩ h₇ ⟨v, vs, rfl, h₈, by rw [den_congr h₆ hΓ]; exact hvs⟩ n).mono ?_
        rintro w ⟨ρ₂, h₉, h₁₀, h₁₁⟩
        exact ⟨ρ₂, fun i hi => (h₉ i (by simp; omega)).trans (h₆ i hi), by rw [← List.append_assoc]; exact h₁₀, h₁₁⟩
where
  without_self {K : List Kind} {l : String} : ∀ {b : Den}, b.WF K → l ∈ (b.without l).labels → False
    | .field l' d b, hw, h => by
      by_cases e : l = l'
      · subst e; simp only [Den.without, ite_true] at h; exact hw.1 h
      · simp only [Den.without, e, ite_false, Den.labels, List.mem_cons, false_or] at h; exact without_self hw.2.2 h
    | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by simp [Den.without, Den.labels] at h

end

theorem typing_sound : Typing.Le Sound := typing_le ⟨fun _ _ _ _ _ h =>
  ⟨typing_intro.1 _ _ _ _ _ ((Step_mono sound_le).1 _ _ _ _ _ h), fun he hN _ _ hΓ hρ hvs n => has_sound h he hN hΓ hρ hvs n⟩, fun _ _ _ _ _ h => mat_sound h⟩

/-- **Safety.** A program that has a type does not go wrong. Here for programs without large rests; for all programs, see `run_safe` in `OneML/References.lean`. -/
theorem safe {e : ExpF} (he : e.NL) {ns : List Kind} {d : Den} (h : HasDen e [] .nil ns d) (n : Nat) : eval n [] e ≠ .wrong := by
  intro hn
  have := (typing_sound.1 _ _ _ _ _ h).2 he trivial (fun _ => noSem.only) [] trivial ⟨fun i ls h => by simp at h, fun i m h => by simp at h⟩ rfl n
  rw [hn] at this; exact this

/-- A program of type `int` that ends gives an integer. -/
theorem safe_int {e : ExpF} (he : e.NL) {ns : List Kind} (h : HasDen e [] .nil ns (.sm .int)) {n : Nat} {v : Val} (hn : eval n [] e = .val v) : v = .int := by
  have := (typing_sound.1 _ _ _ _ _ h).2 he trivial (fun _ => noSem.only) [] trivial ⟨fun i ls h => by simp at h, fun i m h => by simp at h⟩ rfl n
  rw [hn] at this; obtain ⟨_, _, _, h⟩ := this; exact h

/-- The higher-order example runs, and gives an integer. -/
example : eval 9 [] higher = .val .int := by simp [eval, higher, mk1, Val.look]

end OneML.Principal
