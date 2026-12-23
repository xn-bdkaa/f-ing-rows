import RowModules.TargetSafety

/-!
# A logical relation for the target (step 4 of `docs/levels.md`, 2026-12-23)

Two target programs are related at a type when they behave alike, abstract types being read as
arbitrary relations (Reynolds). The fundamental theorem, `fundamental`: a well-typed term is related to
itself, for every reading of its type variables. From it:
* `normalisation`: every closed well-typed term evaluates to a value (`Tm.progress` only says that it does
  not get stuck);
* `abstraction`: two packages of one `∃`-type that are related for *some* reading of the hidden types
  cannot be told apart by a client with an integer result.

**Set-up.** Types play no part in evaluation, so terms are erased (`ETm`) and evaluated by a big-step
relation (`Ev`); `Ev.steps` relates it to the small steps of `TargetSafety.lean`. Relations range over
erased terms and are not required to respect typing, which makes the theorem stronger. System F is
impredicative, and so is `Prop`: `∀` is read as a quantification over all relations.
-/

namespace RowModules

/-! ## Erased terms -/

inductive ETm where
  | var : Nat → ETm
  | lit : Int → ETm
  | lam : ETm → ETm
  | app : ETm → ETm → ETm
  | tlam : ETm → ETm
  | tapp : ETm → ETm
  | pack : ETm → ETm
  | unpack : ETm → ETm → ETm
  | rnil : ETm
  | rcons : Label → ETm → ETm → ETm
  | proj : ETm → Label → ETm

namespace ETm

def upr (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

def ren (f : Nat → Nat) : ETm → ETm
  | var i => var (f i)
  | lit k => lit k
  | lam e => lam (e.ren (upr f))
  | app a b => app (a.ren f) (b.ren f)
  | tlam e => tlam (e.ren f)
  | tapp e => tapp (e.ren f)
  | pack e => pack (e.ren f)
  | unpack a b => unpack (a.ren f) (b.ren (upr f))
  | rnil => rnil
  | rcons l a b => rcons l (a.ren f) (b.ren f)
  | proj e l => proj (e.ren f) l

def up (γ : Nat → ETm) : Nat → ETm
  | 0 => var 0
  | i + 1 => (γ i).ren (· + 1)

def sub (γ : Nat → ETm) : ETm → ETm
  | var i => γ i
  | lit k => lit k
  | lam e => lam (e.sub (up γ))
  | app a b => app (a.sub γ) (b.sub γ)
  | tlam e => tlam (e.sub γ)
  | tapp e => tapp (e.sub γ)
  | pack e => pack (e.sub γ)
  | unpack a b => unpack (a.sub γ) (b.sub (up γ))
  | rnil => rnil
  | rcons l a b => rcons l (a.sub γ) (b.sub γ)
  | proj e l => proj (e.sub γ) l

/-- `v` for variable 0, `γ` for the others. -/
def cons (v : ETm) (γ : Nat → ETm) : Nat → ETm
  | 0 => v
  | i + 1 => γ i

/-- Replace variable 0. -/
def sub1 (e v : ETm) : ETm := e.sub (cons v var)

theorem up_var : up var = var := by funext i; cases i <;> rfl

theorem sub_var : ∀ e : ETm, e.sub var = e
  | var _ | lit _ | rnil => rfl
  | lam e => by simp [sub, up_var, sub_var e]
  | app a b => by simp [sub, sub_var a, sub_var b]
  | tlam e => by simp [sub, sub_var e]
  | tapp e => by simp [sub, sub_var e]
  | pack e => by simp [sub, sub_var e]
  | unpack a b => by simp [sub, up_var, sub_var a, sub_var b]
  | rcons _ a b => by simp [sub, sub_var a, sub_var b]
  | proj e _ => by simp [sub, sub_var e]

theorem ren_sub (f : Nat → Nat) (γ : Nat → ETm) : ∀ e : ETm, (e.ren f).sub γ = e.sub fun i => γ (f i) := by
  have hup : ∀ (f : Nat → Nat) (γ : Nat → ETm), (fun i => up γ (upr f i)) = up fun i => γ (f i) :=
    fun f γ => by funext i; cases i <;> rfl
  intro e
  induction e generalizing f γ with
  | var | lit | rnil => rfl
  | lam e ih => simp only [ren, sub, ih, hup]
  | unpack a b iha ihb => simp only [ren, sub, iha, ihb, hup]
  | app a b iha ihb | rcons _ a b iha ihb => simp only [ren, sub, iha, ihb]
  | tlam e ih | tapp e ih | pack e ih | proj e _ ih => simp only [ren, sub, ih]

theorem ren_ren (f g : Nat → Nat) : ∀ e : ETm, (e.ren f).ren g = e.ren fun i => g (f i) := by
  have hup : ∀ f g : Nat → Nat, (fun i => upr g (upr f i)) = upr fun i => g (f i) :=
    fun f g => by funext i; cases i <;> rfl
  intro e
  induction e generalizing f g with
  | var | lit | rnil => rfl
  | lam e ih => simp only [ren, ih, hup]
  | unpack a b iha ihb => simp only [ren, iha, ihb, hup]
  | app a b iha ihb | rcons _ a b iha ihb => simp only [ren, iha, ihb]
  | tlam e ih | tapp e ih | pack e ih | proj e _ ih => simp only [ren, ih]

theorem sub_ren (γ : Nat → ETm) (f : Nat → Nat) : ∀ e : ETm, (e.sub γ).ren f = e.sub fun i => (γ i).ren f := by
  have hup : ∀ (γ : Nat → ETm) (f : Nat → Nat), (fun i => (up γ i).ren (upr f)) = up fun i => (γ i).ren f :=
    fun γ f => by
      funext i; cases i with
      | zero => rfl
      | succ i => simp only [up, ren_ren]; rfl
  intro e
  induction e generalizing γ f with
  | var | lit | rnil => rfl
  | lam e ih => simp only [ren, sub, ih, hup]
  | unpack a b iha ihb => simp only [ren, sub, iha, ihb, hup]
  | app a b iha ihb | rcons _ a b iha ihb => simp only [ren, sub, iha, ihb]
  | tlam e ih | tapp e ih | pack e ih | proj e _ ih => simp only [ren, sub, ih]

theorem sub_sub (γ δ : Nat → ETm) : ∀ e : ETm, (e.sub γ).sub δ = e.sub fun i => (γ i).sub δ := by
  have hup : ∀ γ δ : Nat → ETm, (fun i => (up γ i).sub (up δ)) = up fun i => (γ i).sub δ :=
    fun γ δ => by
      funext i; cases i with
      | zero => rfl
      | succ i => simp only [up, ren_sub, sub_ren]
  intro e
  induction e generalizing γ δ with
  | var | lit | rnil => rfl
  | lam e ih => simp only [sub, ih, hup]
  | unpack a b iha ihb => simp only [sub, iha, ihb, hup]
  | app a b iha ihb | rcons _ a b iha ihb => simp only [sub, iha, ihb]
  | tlam e ih | tapp e ih | pack e ih | proj e _ ih => simp only [sub, ih]

/-- Substituting under a binder, then for it. -/
theorem up_sub1 (e v : ETm) (γ : Nat → ETm) : (e.sub (up γ)).sub1 v = e.sub (cons v γ) := by
  simp only [sub1, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [up, ren_sub, cons]; exact sub_var _

/-- Field lookup in a record value. -/
def get (l : Label) : ETm → Option ETm
  | rcons l' v r => if l = l' then some v else r.get l
  | _ => none

/-! ## Evaluation -/

/-- `e` evaluates to `v` (call by value). -/
inductive Ev : ETm → ETm → Prop
  | lit {k} : Ev (lit k) (lit k)
  | lam {e} : Ev (lam e) (lam e)
  | tlam {e} : Ev (tlam e) (tlam e)
  | app {f a b v w} : Ev f (lam b) → Ev a v → Ev (b.sub1 v) w → Ev (app f a) w
  | tapp {e b w} : Ev e (tlam b) → Ev b w → Ev (tapp e) w
  | pack {e v} : Ev e v → Ev (pack e) (pack v)
  | unpack {a b v w} : Ev a (pack v) → Ev (b.sub1 v) w → Ev (unpack a b) w
  | rnil : Ev rnil rnil
  | rcons {l a r v w} : Ev a v → Ev r w → Ev (rcons l a r) (rcons l v w)
  | proj {e v l w} : Ev e v → v.get l = some w → Ev (proj e l) w

/-- Evaluation has one result. -/
theorem Ev.det {e v : ETm} (h : Ev e v) : ∀ {w}, Ev e w → v = w := by
  induction h with
  | lit | lam | tlam | rnil => intro w h; cases h; rfl
  | app _ _ _ ih₁ ih₂ ih₃ =>
    intro w h; cases h with
    | app h₁ h₂ h₃ => cases ih₁ h₁; cases ih₂ h₂; exact ih₃ h₃
  | tapp _ _ ih₁ ih₂ => intro w h; cases h with | tapp h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | pack _ ih => intro w h; cases h with | pack h => rw [ih h]
  | unpack _ _ ih₁ ih₂ => intro w h; cases h with | unpack h₁ h₂ => cases ih₁ h₁; exact ih₂ h₂
  | rcons _ _ ih₁ ih₂ => intro w h; cases h with | rcons h₁ h₂ => rw [ih₁ h₁, ih₂ h₂]
  | proj _ hg ih =>
    intro w h; cases h with
    | proj h₁ hg' => rw [ih h₁, hg'] at hg; exact (Option.some.inj hg).symm

end ETm

open ETm

/-- Forget the types. Type abstractions and packages stay, since they delay and carry evaluation. -/
def Tm.erase : Tm → ETm
  | .var i => .var i
  | .lit k => .lit k
  | .lam _ e => .lam e.erase
  | .app f e => .app f.erase e.erase
  | .tlam _ e => .tlam e.erase
  | .tapp e _ => .tapp e.erase
  | .pack _ e _ => .pack e.erase
  | .unpack _ a b => .unpack a.erase b.erase
  | .rnil => .rnil
  | .rcons l a b => .rcons l a.erase b.erase
  | .proj e l => .proj e.erase l

/-! ## Types as relations -/

def VRel := ETm → ETm → Prop
/-- A reading of the type variables. -/
def REnv := Nat → VRel

/-- Read the `n` innermost variables by `R`. -/
def REnv.ext (n : Nat) (R ρ : REnv) : REnv := fun i => if i < n then R i else ρ (i - n)

/-- Values are what evaluates to itself. -/
def VRel.Vals (R : VRel) : Prop := ∀ v w, R v w → Ev v v ∧ Ev w w
/-- Only relations between values are allowed as readings. -/
def REnv.Vals (ρ : REnv) : Prop := ∀ i, VRel.Vals (ρ i)

theorem REnv.Vals.ext {n : Nat} {R ρ : REnv} (hR : R.Vals) (hρ : ρ.Vals) : (REnv.ext n R ρ).Vals :=
  fun i => by
    unfold REnv.ext
    split
    · exact hR i
    · exact hρ _

/-- The values related at a type, for a reading `β` of the base types and `ρ` of the variables. -/
def FTy.V (β : String → VRel) : FTy → REnv → VRel
  | .var i, ρ, v, w => ρ i v w
  | .int, _, v, w => ∃ k, v = .lit k ∧ w = .lit k
  | .base b, _, v, w => β b v w
  | .arr A B, ρ, v, w => ∃ e e', v = .lam e ∧ w = .lam e' ∧ ∀ a a', A.V β ρ a a' →
      ∃ r r', Ev (e.sub1 a) r ∧ Ev (e'.sub1 a') r' ∧ B.V β ρ r r'
  | .all n B, ρ, v, w => ∃ e e', v = .tlam e ∧ w = .tlam e' ∧ ∀ R : REnv, R.Vals →
      ∃ r r', Ev e r ∧ Ev e' r' ∧ B.V β (REnv.ext n R ρ) r r'
  | .ex n B, ρ, v, w => ∃ a a', v = .pack a ∧ w = .pack a' ∧ ∃ R : REnv, R.Vals ∧
      B.V β (REnv.ext n R ρ) a a'
  | .rnil, _, v, w => v = .rnil ∧ w = .rnil
  | .rcons l A R, ρ, v, w => ∃ a r a' r', v = .rcons l a r ∧ w = .rcons l a' r' ∧
      A.V β ρ a a' ∧ R.V β ρ r r'

/-- The terms related at a type: both evaluate, to related values. -/
def FTy.E (β : String → VRel) (A : FTy) (ρ : REnv) (e e' : ETm) : Prop :=
  ∃ r r', Ev e r ∧ Ev e' r' ∧ A.V β ρ r r'

/-! ### Type substitution is composition of readings -/

theorem V_ren (β : String → VRel) : ∀ (A : FTy) (f : Nat → Nat) (ρ : REnv),
    (A.subst fun i => .var (f i)).V β ρ = A.V β fun i => ρ (f i) := by
  have lift : ∀ (f : Nat → Nat) (n : Nat) (B : FTy), B.subst (Subst.lift (fun i => .var (f i)) n) =
      B.subst fun i => .var (if i < n then i else f (i - n) + n) := fun f n B =>
    FTy.subst_ext (fun i => by simp only [Subst.lift]; split <;> rfl) B
  have ext : ∀ (f : Nat → Nat) (n : Nat) (R ρ : REnv),
      (fun i => REnv.ext n R ρ (if i < n then i else f (i - n) + n)) = REnv.ext n R fun i => ρ (f i) :=
    fun f n R ρ => by
      funext i; simp only [REnv.ext]
      by_cases h : i < n
      · simp [h]
      · simp [h, show ¬ f (i - n) + n < n by omega]
  intro A
  induction A with
  | var | int | base | rnil => intros; rfl
  | arr A B ihA ihB => intro f ρ; funext v w; simp only [FTy.subst, FTy.V, ihA, ihB]
  | rcons l A R ihA ihR => intro f ρ; funext v w; simp only [FTy.subst, FTy.V, ihA, ihR]
  | all n B ih => intro f ρ; funext v w; simp only [FTy.subst, FTy.V, lift, ih, ext]
  | ex n B ih => intro f ρ; funext v w; simp only [FTy.subst, FTy.V, lift, ih, ext]

theorem V_shift (β : String → VRel) (A : FTy) (n : Nat) (R ρ : REnv) :
    (A.shift n).V β (REnv.ext n R ρ) = A.V β ρ := by
  have e : A.shift n = A.subst fun i => .var (i + n) := FTy.subst_ext (fun _ => rfl) A
  rw [e, V_ren]
  congr 1
  funext i
  simp [REnv.ext, show ¬ i + n < n by omega]

theorem V_subst (β : String → VRel) : ∀ (A : FTy) (σ : FSubst) (ρ : REnv),
    (A.fsubst σ).V β ρ = A.V β fun i => (σ i).V β ρ := by
  have ext : ∀ (σ : FSubst) (n : Nat) (R ρ : REnv),
      (fun i => (σ.lift n i).V β (REnv.ext n R ρ)) = REnv.ext n R fun i => (σ i).V β ρ :=
    fun σ n R ρ => by
      funext i; simp only [FSubst.lift]
      by_cases h : i < n
      · simp only [h, ite_true]; funext v w; simp [FTy.V, REnv.ext, h]
      · simp only [h, ite_false, V_shift]; simp [REnv.ext, h]
  intro A
  induction A with
  | var | int | base | rnil => intros; rfl
  | arr A B ihA ihB => intro f ρ; funext v w; simp only [FTy.fsubst, FTy.V, ihA, ihB]
  | rcons l A R ihA ihR => intro f ρ; funext v w; simp only [FTy.fsubst, FTy.V, ihA, ihR]
  | all n B ih => intro f ρ; funext v w; simp only [FTy.fsubst, FTy.V, ih, ext]
  | ex n B ih => intro f ρ; funext v w; simp only [FTy.fsubst, FTy.V, ih, ext]

/-- Instantiating a quantifier picks a relation. -/
theorem V_inst (β : String → VRel) (B : FTy) (n : Nat) (ts : Nat → FTy) (ρ : REnv) :
    (B.fsubst (FSubst.inst n ts)).V β ρ = B.V β (REnv.ext n (fun i => (ts i).V β ρ) ρ) := by
  rw [V_subst]
  congr 1
  funext i
  simp only [FSubst.inst, REnv.ext]
  split <;> rfl

theorem V_lookup {β : String → VRel} {ρ : REnv} {l : Label} : ∀ {R A : FTy} {v w : ETm},
    R.lookup l = some A → R.V β ρ v w → ∃ a a', v.get l = some a ∧ w.get l = some a' ∧ A.V β ρ a a'
  | .rcons l' B R, A, v, w, h, ⟨a, r, a', r', e, e', hB, hR⟩ => by
      subst e; subst e'
      simp only [FTy.lookup] at h
      simp only [ETm.get]
      split at h
      · rename_i hl; cases h; exact ⟨a, a', by simp [hl], by simp [hl], hB⟩
      · rename_i hl
        obtain ⟨b, b', h₁, h₂, h₃⟩ := V_lookup h hR
        exact ⟨b, b', by simp [hl, h₁], by simp [hl, h₂], h₃⟩
  | .var _, _, _, _, h, _ | .int, _, _, _, h, _ | .base _, _, _, _, h, _ | .arr _ _, _, _, _, h, _
  | .all _ _, _, _, _, h, _ | .ex _ _, _, _, _, h, _ | .rnil, _, _, _, h, _ => by
      simp [FTy.lookup] at h

/-- Related terms are values. -/
theorem V_vals {β : String → VRel} (hβ : ∀ b, (β b).Vals) : ∀ (A : FTy) {ρ : REnv}, ρ.Vals →
    ∀ {v w : ETm}, A.V β ρ v w → Ev v v ∧ Ev w w
  | .var i, _, hρ, _, _, h => hρ i _ _ h
  | .int, _, _, _, _, ⟨_, e, e'⟩ => by subst e; subst e'; exact ⟨.lit, .lit⟩
  | .base b, _, _, _, _, h => hβ b _ _ h
  | .arr _ _, _, _, _, _, ⟨_, _, e, e', _⟩ => by subst e; subst e'; exact ⟨.lam, .lam⟩
  | .all _ _, _, _, _, _, ⟨_, _, e, e', _⟩ => by subst e; subst e'; exact ⟨.tlam, .tlam⟩
  | .ex _ B, _, hρ, _, _, ⟨_, _, e, e', _, hR, h⟩ => by
      subst e; subst e'
      obtain ⟨h₁, h₂⟩ := V_vals hβ B (hR.ext hρ) h
      exact ⟨.pack h₁, .pack h₂⟩
  | .rnil, _, _, _, _, ⟨e, e'⟩ => by subst e; subst e'; exact ⟨.rnil, .rnil⟩
  | .rcons _ A R, _, hρ, _, _, ⟨_, _, _, _, e, e', hA, hR⟩ => by
      subst e; subst e'
      obtain ⟨a₁, a₂⟩ := V_vals hβ A hρ hA
      obtain ⟨r₁, r₂⟩ := V_vals hβ R hρ hR
      exact ⟨.rcons a₁ r₁, .rcons a₂ r₂⟩

/-! ## The fundamental theorem -/

/-- Related values for the variables of `Γ`. -/
def Rel (β : String → VRel) (Γ : List FTy) (ρ : REnv) (γ γ' : Nat → ETm) : Prop :=
  ∀ (i : Nat) (A : FTy), Γ[i]? = some A → A.V β ρ (γ i) (γ' i)

theorem Rel.cons {β : String → VRel} {Γ : List FTy} {ρ : REnv} {γ γ' : Nat → ETm} {A : FTy}
    {v v' : ETm} (h : Rel β Γ ρ γ γ') (hv : A.V β ρ v v') :
    Rel β (A :: Γ) ρ (ETm.cons v γ) (ETm.cons v' γ') := by
  intro i B e
  cases i with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at e; subst e; exact hv
  | succ i => exact h i B (by simpa using e)

theorem Rel.shift {β : String → VRel} {Γ : List FTy} {ρ : REnv} {γ γ' : Nat → ETm}
    (h : Rel β Γ ρ γ γ') (n : Nat) (R : REnv) : Rel β (FCtx.shift n Γ) (REnv.ext n R ρ) γ γ' := by
  intro i A e
  simp only [FCtx.shift, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨B, hB, rfl⟩ := e
  rw [V_shift]; exact h i B hB

/-- **The fundamental theorem.** A well-typed term, under related values for its variables, evaluates to
related values, for every reading of its type variables. -/
theorem fundamental {β : String → VRel} (hβ : ∀ b, (β b).Vals) : ∀ (e : Tm) {Γ : List FTy} {T : FTy},
    Tm.infer Γ e = some T → ∀ {ρ : REnv}, ρ.Vals → ∀ {γ γ' : Nat → ETm}, Rel β Γ ρ γ γ' →
      T.E β ρ (e.erase.sub γ) (e.erase.sub γ')
  | .var i, _, T, h, _, hρ, _, _, hγ => by
      have := hγ i T h
      obtain ⟨h₁, h₂⟩ := V_vals hβ T hρ this
      exact ⟨_, _, h₁, h₂, this⟩
  | .lit k, _, _, h, _, _, _, _, _ => by cases h; exact ⟨_, _, .lit, .lit, k, rfl, rfl⟩
  | .lam a e, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨B, he, rfl⟩ := Tm.inv_lam h
      refine ⟨_, _, .lam, .lam, _, _, rfl, rfl, fun v v' hv => ?_⟩
      rw [up_sub1, up_sub1]
      exact fundamental hβ e he hρ (hγ.cons hv)
  | .app f e, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨A, hf, he⟩ := Tm.inv_app h
      obtain ⟨_, _, f₁, f₂, b, b', rfl, rfl, hb⟩ := fundamental hβ f hf hρ hγ
      obtain ⟨v, v', e₁, e₂, hv⟩ := fundamental hβ e he hρ hγ
      obtain ⟨r, r', r₁, r₂, hr⟩ := hb v v' hv
      exact ⟨r, r', .app f₁ e₁ r₁, .app f₂ e₂ r₂, hr⟩
  | .tlam n e, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨B, he, rfl⟩ := Tm.inv_tlam h
      exact ⟨_, _, .tlam, .tlam, _, _, rfl, rfl, fun R hR =>
        fundamental hβ e he (hR.ext hρ) (hγ.shift n R)⟩
  | .tapp e ts, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨n, B, he, -, rfl⟩ := Tm.inv_tapp h
      obtain ⟨_, _, e₁, e₂, b, b', rfl, rfl, hb⟩ := fundamental hβ e he hρ hγ
      obtain ⟨r, r', r₁, r₂, hr⟩ := hb (fun i => (FSubst.ofList ts i).V β ρ)
        fun _ _ _ h => V_vals hβ _ hρ h
      exact ⟨r, r', .tapp e₁ r₁, .tapp e₂ r₂, by rw [V_inst]; exact hr⟩
  | .pack ts e b, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨he, rfl⟩ := Tm.inv_pack h
      obtain ⟨v, v', e₁, e₂, hv⟩ := fundamental hβ e he hρ hγ
      rw [V_inst] at hv
      exact ⟨_, _, .pack e₁, .pack e₂, v, v', rfl, rfl, _, fun _ _ _ h => V_vals hβ _ hρ h, hv⟩
  | .unpack n a b, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨B, C, ha, hb, hC⟩ := Tm.inv_unpack h
      obtain ⟨_, _, a₁, a₂, v, v', rfl, rfl, R, hR, hv⟩ := fundamental hβ a ha hρ hγ
      obtain ⟨r, r', r₁, r₂, hr⟩ := fundamental hβ b hb (hR.ext hρ) ((hγ.shift n R).cons hv)
      rw [FTy.eq_of_unshift hC, V_shift] at hr
      rw [← up_sub1] at r₁ r₂
      exact ⟨r, r', .unpack a₁ r₁, .unpack a₂ r₂, hr⟩
  | .rnil, _, _, h, _, _, _, _, _ => by cases h; exact ⟨_, _, .rnil, .rnil, rfl, rfl⟩
  | .rcons l a b, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨A, R, ha, hb, rfl⟩ := Tm.inv_rcons h
      obtain ⟨v, v', a₁, a₂, hv⟩ := fundamental hβ a ha hρ hγ
      obtain ⟨w, w', b₁, b₂, hw⟩ := fundamental hβ b hb hρ hγ
      exact ⟨_, _, .rcons a₁ b₁, .rcons a₂ b₂, v, w, v', w', rfl, rfl, hv, hw⟩
  | .proj e l, _, _, h, ρ, hρ, γ, γ', hγ => by
      obtain ⟨R, he, hl⟩ := Tm.inv_proj h
      obtain ⟨v, v', e₁, e₂, hv⟩ := fundamental hβ e he hρ hγ
      obtain ⟨a, a', g₁, g₂, ha⟩ := V_lookup hl hv
      exact ⟨a, a', .proj e₁ g₁, .proj e₂ g₂, ha⟩

/-! ## Evaluation and the small steps -/

theorem Steps.trans {a b c : Tm} (h : Steps a b) (h' : Steps b c) : Steps a c := by
  induction h with
  | refl => exact h'
  | step s _ ih => exact .step s (ih h')

/-- Steps under a frame. -/
theorem Steps.frame {F : Tm → Tm} (hF : ∀ {a b}, Step a b → Step (F a) (F b)) {a b : Tm}
    (h : Steps a b) : Steps (F a) (F b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (hF s) ih

theorem erase_tsubst : ∀ (e : Tm) (σ : FSubst), (e.tsubst σ).erase = e.erase
  | .var _, _ | .lit _, _ | .rnil, _ => rfl
  | .lam _ e, _ | .tlam _ e, _ | .tapp e _, _ | .pack _ e _, _ | .proj e _, _ => by
      simp only [Tm.tsubst, Tm.erase, erase_tsubst e]
  | .app a b, _ | .unpack _ a b, _ | .rcons _ a b, _ => by
      simp only [Tm.tsubst, Tm.erase, erase_tsubst a, erase_tsubst b]

theorem erase_wk : ∀ (e : Tm) (c : Nat), (e.wk c).erase = e.erase.ren fun i => if i < c then i else i + 1
  | .var _, _ | .lit _, _ | .rnil, _ => rfl
  | .lam _ e, c => by simp only [Tm.wk, Tm.erase, ETm.ren, erase_wk e, upr_wk]
  | .unpack _ a b, c => by simp only [Tm.wk, Tm.erase, ETm.ren, erase_wk a, erase_wk b, upr_wk]
  | .tlam _ e, _ | .tapp e _, _ | .pack _ e _, _ | .proj e _, _ => by
      simp only [Tm.wk, Tm.erase, ETm.ren, erase_wk e]
  | .app a b, _ | .rcons _ a b, _ => by simp only [Tm.wk, Tm.erase, ETm.ren, erase_wk a, erase_wk b]
where
  upr_wk {c : Nat} : upr (fun i => if i < c then i else i + 1) = fun i => if i < c + 1 then i else i + 1 := by
    funext i; cases i with
    | zero => simp [upr]
    | succ i => simp only [upr, Nat.add_lt_add_iff_right]; split <;> rfl

/-- Variable `j` replaced by `v`. -/
def at_ (j : Nat) (v : ETm) : Nat → ETm := fun i => if i < j then .var i else if i = j then v else .var (i - 1)

theorem up_at (j : Nat) (v : ETm) : up (at_ j v) = at_ (j + 1) (v.ren (· + 1)) := by
  funext i; cases i with
  | zero => simp [up, at_]
  | succ i =>
    simp only [up, at_, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    split
    · rfl
    · split
      · rfl
      · simp only [ETm.ren]; congr 1; omega

theorem erase_subst : ∀ (e : Tm) (j : Nat) (v : Tm), (e.subst j v).erase = e.erase.sub (at_ j v.erase)
  | .var i, j, v => by
      simp only [Tm.subst, Tm.erase, ETm.sub, at_]; split
      · rfl
      · split <;> rfl
  | .lit _, _, _ | .rnil, _, _ => rfl
  | .lam _ e, j, v => by
      simp only [Tm.subst, Tm.erase, ETm.sub, erase_subst e, erase_wk, up_at]; rfl
  | .unpack _ a b, j, v => by
      simp only [Tm.subst, Tm.erase, ETm.sub, erase_subst a, erase_subst b, erase_wk, up_at, Tm.tshift,
        erase_tsubst]; rfl
  | .tlam _ e, _, _ => by simp only [Tm.subst, Tm.erase, ETm.sub, erase_subst e, Tm.tshift, erase_tsubst]
  | .tapp e _, _, _ | .pack _ e _, _, _ | .proj e _, _, _ => by
      simp only [Tm.subst, Tm.erase, ETm.sub, erase_subst e]
  | .app a b, _, _ | .rcons _ a b, _, _ => by
      simp only [Tm.subst, Tm.erase, ETm.sub, erase_subst a, erase_subst b]

theorem erase_subst0 (e v : Tm) : (e.subst 0 v).erase = e.erase.sub1 v.erase := by
  rw [erase_subst]
  unfold sub1
  congr 1
  funext i; cases i with
  | zero => rfl
  | succ i => simp [at_, ETm.cons]

/-- A projection from a record value reaches the field. -/
theorem proj_steps {l : Label} : ∀ {v : Tm} {w : ETm}, Value v → v.erase.get l = some w →
    ∃ u, Steps (.proj v l) u ∧ Value u ∧ u.erase = w
  | _, _, .rcons l' (v := v) (r := r) hv hr, h => by
      simp only [Tm.erase, ETm.get] at h
      split at h
      · rename_i e; subst e; cases h
        exact ⟨v, .step (.projHit hv hr) (.refl _), hv, rfl⟩
      · rename_i e
        obtain ⟨u, s, hu, eu⟩ := proj_steps hr h
        exact ⟨u, .step (.projMiss hv hr e) s, hu, eu⟩
  | _, _, .lit _, h | _, _, .lam _ _, h | _, _, .tlam _ _, h | _, _, .pack _ _ _, h
  | _, _, .rnil, h => by simp [Tm.erase, ETm.get] at h

/-- **Evaluation is what the small steps do.** -/
theorem ETm.Ev.steps {a w : ETm} (h : Ev a w) : ∀ {e : Tm}, e.erase = a →
    ∃ v, Steps e v ∧ Value v ∧ v.erase = w := by
  induction h with
  | lit => intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.lit.injEq] at he
           subst he; exact ⟨_, .refl _, .lit _, rfl⟩
  | lam => intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.lam.injEq] at he
           exact ⟨_, .refl _, .lam _ _, by simp [Tm.erase, he]⟩
  | tlam => intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.tlam.injEq] at he
            exact ⟨_, .refl _, .tlam _ _, by simp [Tm.erase, he]⟩
  | rnil => intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq] at he
            exact ⟨_, .refl _, .rnil, rfl⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
    intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.app.injEq] at he
    obtain ⟨f, s₁, vf, ef⟩ := ih₁ he.1
    obtain ⟨v, s₂, vv, ev⟩ := ih₂ he.2
    cases vf <;> simp only [Tm.erase, reduceCtorEq, ETm.lam.injEq] at ef
    rename_i A b
    obtain ⟨u, s₃, vu, eu⟩ := ih₃ (e := b.subst 0 v) (by rw [erase_subst0, ef, ev])
    exact ⟨u, (s₁.frame (F := fun f => .app f _) .appL).trans
      ((s₂.frame (F := fun e => .app (.lam A b) e) (.appR (.lam _ _))).trans (.step (.beta vv) s₃)), vu, eu⟩
  | tapp _ _ ih₁ ih₂ =>
    intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.tapp.injEq] at he
    rename_i ts
    obtain ⟨f, s₁, vf, ef⟩ := ih₁ he
    cases vf <;> simp only [Tm.erase, reduceCtorEq, ETm.tlam.injEq] at ef
    rename_i n b
    obtain ⟨u, s₂, vu, eu⟩ := ih₂ (e := b.tsubst (FSubst.inst n (FSubst.ofList ts)))
      (by rw [erase_tsubst, ef])
    exact ⟨u, (s₁.frame (F := fun f => .tapp f ts) .tapp).trans (.step .tbeta s₂), vu, eu⟩
  | pack _ ih =>
    intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.pack.injEq] at he
    rename_i ts _ B
    obtain ⟨v, s, vv, ev⟩ := ih he
    exact ⟨_, s.frame (F := fun e => .pack ts e B) .pack, .pack ts B vv, by simp [Tm.erase, ev]⟩
  | unpack _ _ ih₁ ih₂ =>
    intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.unpack.injEq] at he
    rename_i n _ b
    obtain ⟨f, s₁, vf, ef⟩ := ih₁ he.1
    cases vf <;> simp only [Tm.erase, reduceCtorEq, ETm.pack.injEq] at ef
    rename_i ts v B vv
    obtain ⟨u, s₂, vu, eu⟩ := ih₂ (e := (b.tsubst (FSubst.inst n (FSubst.ofList ts))).subst 0 v)
      (by rw [erase_subst0, erase_tsubst, he.2, ef])
    exact ⟨u, (s₁.frame (F := fun e => .unpack n e b) .unpack).trans (.step (.unpackPack vv) s₂), vu, eu⟩
  | rcons _ _ ih₁ ih₂ =>
    intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.rcons.injEq] at he
    obtain ⟨rfl, h₁, h₂⟩ := he
    obtain ⟨v, s₁, vv, ev⟩ := ih₁ h₁
    obtain ⟨w, s₂, vw, ew⟩ := ih₂ h₂
    exact ⟨_, (s₁.frame (F := fun e => .rcons _ e _) .rconsL).trans
      (s₂.frame (F := fun e => .rcons _ v e) (.rconsR vv)), .rcons _ vv vw, by simp [Tm.erase, ev, ew]⟩
  | proj _ hg ih =>
    intro e he; cases e <;> simp only [Tm.erase, reduceCtorEq, ETm.proj.injEq] at he
    obtain ⟨h₁, rfl⟩ := he
    obtain ⟨v, s₁, vv, ev⟩ := ih h₁
    obtain ⟨u, s₂, vu, eu⟩ := proj_steps vv (by rw [ev]; exact hg)
    exact ⟨u, (s₁.frame (F := fun e => .proj e _) .proj).trans s₂, vu, eu⟩

/-! ## Consequences -/

/-- The reading with nothing in it. -/
def REnv.none : REnv := fun _ _ _ => False

theorem REnv.none_vals : REnv.none.Vals := fun _ _ _ h => h.elim

/-- A closed term is related to itself. -/
theorem closed_related {β : String → VRel} (hβ : ∀ b, (β b).Vals) {e : Tm} {T : FTy}
    (h : Tm.infer [] e = some T) {ρ : REnv} (hρ : ρ.Vals) : T.E β ρ e.erase e.erase := by
  have := fundamental hβ e h hρ (γ := ETm.var) (γ' := ETm.var) fun i A hi => by simp at hi
  rwa [sub_var] at this

/-- **Normalisation.** Every closed well-typed term evaluates to a value. -/
theorem normalisation {e : Tm} {T : FTy} (h : Tm.infer [] e = some T) : ∃ v, Steps e v ∧ Value v := by
  obtain ⟨r, _, hr, -, -⟩ := closed_related (β := fun _ _ _ => False) (fun _ _ _ h => h.elim) h
    REnv.none_vals
  obtain ⟨v, s, vv, -⟩ := hr.steps rfl
  exact ⟨v, s, vv⟩

/-- **Abstraction.** Two implementations of one type that are related there, abstract types being read
by any relation between values, are not told apart by a client whose result is an integer. -/
theorem abstraction {β : String → VRel} (hβ : ∀ b, (β b).Vals) {ρ : REnv} (hρ : ρ.Vals) {T : FTy}
    {v v' c : Tm} (hv : T.E β ρ v.erase v'.erase) (hc : Tm.infer [T] c = some .int) :
    ∃ k, Steps (.app (.lam T c) v) (.lit k) ∧ Steps (.app (.lam T c) v') (.lit k) := by
  obtain ⟨r, r', h₁, h₂, hr⟩ := hv
  obtain ⟨_, _, e₁, e₂, k, rfl, rfl⟩ := fundamental hβ c hc hρ (γ := ETm.cons r .var)
    (γ' := ETm.cons r' .var) (Rel.cons (Γ := []) (fun i A hi => by simp at hi) hr)
  have lit : ∀ {e : Tm}, Ev e.erase (.lit k) → Steps e (.lit k) := fun h => by
    obtain ⟨u, s, vu, eu⟩ := h.steps rfl
    cases vu <;> simp only [Tm.erase, reduceCtorEq, ETm.lit.injEq] at eu
    exact eu ▸ s
  exact ⟨k, lit (.app .lam h₁ e₁), lit (.app .lam h₂ e₂)⟩

end RowModules
