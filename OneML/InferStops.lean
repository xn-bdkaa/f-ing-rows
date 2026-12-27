import OneML.InferSteps

/-!
# Inference always answers

A functor's body is checked with its abstract parameter, never with an argument. So which steps the algorithm takes depends only on the *skeleton* of what names stand for: which are
functors, with which bodies, but not which types they have (`Den.erase`). A functor is *good* if checking its body stops and gives something good; in a good environment every
expression stops, and gives something good. The condition is that signatures mention only abstract types that they have (`ExpF.Deep`), which is so for every program that was
written with names.
-/

namespace OneML.Principal

open Ty

/-! ## Skeletons -/

namespace Den

def erase : Den → Den
  | .sm _ => .sm .int
  | .tc _ => .tc .int
  | .mod _ b => .mod .int b.erase
  | .fct s e Γ => .fct s e Γ.erase
  | .poly e Γ a => .poly e Γ.erase a.erase
  | .nil => .nil
  | .bind d Γ => .bind d.erase Γ.erase
  | .field l d b => .field l d.erase b.erase

theorem erase_fill (θ : Nat → Ty) : ∀ d : Den, (d.fillIn θ).erase = d.erase
  | .sm _ | .nil => rfl
  | .tc _ => rfl
  | .mod _ b => by simp [fillIn, erase, erase_fill θ b]
  | .fct _ _ Γ => by simp [fillIn, erase, erase_fill θ Γ]
  | .poly _ Γ a => by simp [fillIn, erase, erase_fill θ Γ, erase_fill θ a]
  | .bind d Γ => by simp [fillIn, erase, erase_fill θ d, erase_fill θ Γ]
  | .field _ d b => by simp [fillIn, erase, erase_fill θ d, erase_fill θ b]

theorem erase_subst (s : Nat → Ty) : ∀ d : Den, (d.subst s).erase = d.erase
  | .sm _ | .nil => rfl
  | .tc _ => rfl
  | .mod _ b => by simp [subst, erase, erase_subst s b]
  | .fct _ _ Γ => by simp [subst, erase, erase_subst s Γ]
  | .poly _ Γ a => by simp [subst, erase, erase_subst s Γ, erase_subst s a]
  | .bind d Γ => by simp [subst, erase, erase_subst s d, erase_subst s Γ]
  | .field _ d b => by simp [subst, erase, erase_subst s d, erase_subst s b]

theorem erase_erase : ∀ d : Den, d.erase.erase = d.erase
  | .sm _ | .nil => rfl
  | .tc _ => rfl
  | .mod _ b => by simp [erase, erase_erase b]
  | .fct _ _ Γ => by simp [erase, erase_erase Γ]
  | .poly _ Γ a => by simp [erase, erase_erase Γ, erase_erase a]
  | .bind d Γ => by simp [erase, erase_erase d, erase_erase Γ]
  | .field _ d b => by simp [erase, erase_erase d, erase_erase b]

theorem erase_look (l : String) : ∀ b : Den, b.erase.look l = (b.look l).map erase
  | .field l' d b => by by_cases e : l = l' <;> simp [erase, look, e, erase_look l b]
  | .sm _ | .tc _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .bind _ _ => rfl

theorem erase_without (l : String) : ∀ b : Den, (b.without l).erase = b.erase.without l
  | .field l' d b => by by_cases e : l = l' <;> simp [erase, without, e, erase_without l b]
  | .sm _ | .tc _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .bind _ _ => rfl

theorem erase_bigOf (d : Den) : d.bigOf.erase = d.erase.bigOf := by cases d <;> rfl

theorem erase_get : ∀ (Γ : Den) (x : Nat), Γ.erase.get x = (Γ.get x).map erase
  | .bind _ _, 0 => rfl
  | .bind _ Γ, x + 1 => erase_get Γ x
  | .sm _, _ | .tc _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .field _ _ _, _ => by simp [erase, get]

theorem erase_mkMod {r r' : Ty} {b b' : Den} (h : b.erase = b'.erase) : (mkMod r b).erase = (mkMod r' b').erase := by
  cases b <;> cases b' <;> simp_all [erase, mkMod]

theorem erase_isMod {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) : d.erase = (mkMod .int b).erase := by
  rw [isMod_iff.mp h]; exact erase_mkMod rfl

end Den

/-- The fields of an abstract module that are not small, as a skeleton -/
def SigF.funsE (γ : Den) : SigF → Den
  | .base _ => .nil
  | .func l a b s => .field l (.fct a (.any b) γ) (s.funsE γ)
  | .con l s => .field l (.tc .int) (s.funsE γ)

theorem funs_skel {own : Nat → Ty} (Γ : Den) : ∀ (s : SigF) (m : Nat), (s.funs own Γ m).erase = s.funsE Γ.erase
  | .base _, _ => rfl
  | .func _ _ _ s, m => by simp only [SigF.funs, Den.erase, SigF.funsE]; rw [funs_skel Γ s m]
  | .con _ s, m => by simp only [SigF.funs, Den.erase, SigF.funsE]; rw [funs_skel Γ s (m + 1)]

theorem funsE_erase (γ : Den) : ∀ s : SigF, (s.funsE γ).erase = s.funsE γ.erase
  | .base _ => rfl
  | .func _ _ _ s => by simp only [Den.erase, SigF.funsE]; rw [funsE_erase γ s]
  | .con _ s => by simp only [Den.erase, SigF.funsE]; rw [funsE_erase γ s]

/-- The skeleton of the types of an abstract module: they are used by its functors. -/
def SigF.consE : SigF → Den
  | .base _ => .nil
  | .func _ _ _ s => s.consE
  | .con l s => .field l (.tc .int) s.consE

theorem cons_skel {own : Nat → Ty} : ∀ (s : SigF) (m : Nat), (s.consOf own m).erase = s.consE
  | .base _, _ => rfl
  | .func _ _ _ s, m => cons_skel s m
  | .con _ s, m => by simp only [SigF.consOf, Den.erase, SigF.consE]; rw [cons_skel s (m + 1)]

theorem consE_erase : ∀ s : SigF, s.consE.erase = s.consE
  | .base _ => rfl
  | .func _ _ _ s => consE_erase s
  | .con _ s => by simp only [SigF.consE, Den.erase]; rw [consE_erase s]

theorem types_skel (s : SigF) (own : Nat → Ty) : (typesOf s own).erase = (mkMod .int s.consE).erase := Den.erase_mkMod (by rw [cons_skel, consE_erase])

/-- The skeleton of the parameter -/
def selfE (s : SigF) (γ : Den) : Den := (mkMod .int (s.funsE (.bind (mkMod .int s.consE) γ))).erase

theorem selfE_congr {s : SigF} {γ γ' : Den} (h : γ.erase = γ'.erase) : selfE s γ = selfE s γ' :=
  Den.erase_mkMod (by rw [funsE_erase, funsE_erase]; simp [Den.erase, h])

theorem self_erase {s : SigF} {K : List Kind} {Γ p : Den} (h : SelfF s K Γ p) : p.erase = selfE s Γ := by
  obtain ⟨r, _, h, _⟩ := h
  rw [Den.erase_isMod h]
  exact Den.erase_mkMod (by rw [funs_skel, funsE_erase]; simp only [Den.erase, types_skel])

theorem self_big {s : SigF} {K : List Kind} {Γ p : Den} (h : SelfF s K Γ p) : ∃ γ, p.bigOf.erase = s.funsE γ := by
  obtain ⟨r, _, h, _⟩ := h
  rw [← IsMod.big h]; exact ⟨_, funs_skel _ s _⟩

/-! ## Signatures that mention only what they have -/

/-- The signatures inside -/
def SigF.Parts : SigF → Prop
  | .base _ => True
  | .func _ a b s => (a.Scoped ∧ a.Parts) ∧ (b.Scoped ∧ b.Parts) ∧ s.Parts
  | .con _ s => s.Parts

def SigF.Deep (s : SigF) : Prop := s.Scoped ∧ s.Parts

theorem SigF.Deep.isScoped {s : SigF} (h : s.Deep) : s.Scoped := h.1

def ExpF.Deep : ExpF → Prop
  | .lam e => e.Deep
  | .app f e => f.Deep ∧ e.Deep
  | .ext e _ e' => e.Deep ∧ e'.Deep
  | .drop e _ | .dot e _ => e.Deep
  | .seal e s => e.Deep ∧ s.Deep
  | .let_ e e' => e.Deep ∧ e'.Deep
  | .fn s e => s.Deep ∧ e.Deep
  | .any s => s.Deep
  | .ref e => e.Deep
  | _ => True

/-! ## Combining steps that answer -/

section
variable {n : Nat} {U : Unks} {O : ShapeR}

/-- What an answer says holds for something. -/
theorem IsAns.sat {O : Shape} {P : (Nat → Ty) → Den → Prop} {n' : Nat} {U' : Unks} {S : Nat → Ty} {d : Den} (h : IsAns n U O P n' U' S d) :
    ∃ θ θ', Sol U θ ∧ Sol U' θ' ∧ P θ (d.fillIn θ') := by
  have h₁ : Sol U' fun i => (U' i).2.some := fun i => some_WF _ _
  have h₂ := after_sol (n := n) (U := U) (fun i hi => (h.sub i hi).1) h₁
  exact ⟨_, _, h₂, h₁, h.sound _ _ h₂ h₁ fun i hi => after_eq i hi⟩

theorem AskR.congr_some {Q Q' : QuestR} {h : ∀ θ ns d, Sol U θ → (Q θ ns d ↔ Q' θ ns d)} {r : AskR n U O Q} (hr : r.isSome) : (AskR.congr h r).isSome := by
  simpa [AskR.congr] using hr

theorem AskR.congr_eq {Q Q' : QuestR} (h : ∀ θ ns d, Sol U θ → (Q θ ns d ↔ Q' θ ns d)) (r : AskR n U O Q) : (AskR.congr h r).isSome = r.isSome := by
  simp [AskR.congr]

theorem AskR.const_some {ns₀ : List Kind} {P : (Nat → Ty) → Den → Prop} {a : Ask n U (O ns₀) P} (h : a.isSome) : (AskR.const (O := O) ns₀ a).isSome := by
  simpa [AskR.const] using h

theorem AskR.after_some {O₀ : Shape} {P : (Nat → Ty) → Den → Prop} {P₂ : (Nat → Ty) → Den → List Kind → Den → Prop} {hl : ∀ d, LocalR n fun θ => P₂ θ d} {a : Ans n U O₀ P}
    {k : ∀ n' U' S d, n ≤ n' → IsSub n U n' U' S → O₀ U' n' d → d.Low n' → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') (d.fillIn θ')}
    (hk : ∀ n' U' S d (h : IsAns n U O₀ P n' U' S d), (k n' U' S d h.le h.sub h.out h.low).isSome) : (AskR.after hl a k).isSome := by
  cases a with
  | no a => rfl
  | ok n' U' S d h => simpa [AskR.after] using hk n' U' S d h

theorem AskR.andThen_some {O₁ : ShapeR} {Q : QuestR} {P₂ : (Nat → Ty) → List Kind → Den → List Kind → Den → Prop} {r : AskR n U O₁ Q} {hl : ∀ ms d, LocalR n fun θ => P₂ θ ms d}
    {k : ∀ ms n' U' S d, n ≤ n' → IsSub n U n' U' S → O₁ ms U' n' d → d.Low n' → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') ms (d.fillIn θ')} (hr : r.isSome)
    (hk : ∀ ms n' U' S d (h : IsAns n U (O₁ ms) (fun θ d => Q θ ms d) n' U' S d), (k ms n' U' S d h.le h.sub h.out h.low).isSome) : (AskR.andThen r hl k).isSome := by
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp hr
  unfold AskR.andThen
  rw [Option.bind_some]
  rw [AskR.congr_eq]
  exact AskR.after_some fun _ _ _ _ h => hk _ _ _ _ _ h

theorem AskR.thenA_some {O' : Shape} {O₁ : ShapeR} {Q : QuestR} {P₂ : (Nat → Ty) → List Kind → Den → Den → Prop} {r : AskR n U O₁ Q} {hl : ∀ ms d, Local n fun θ => P₂ θ ms d}
    {k : ∀ ms n' U' S d, n ≤ n' → IsSub n U n' U' S → O₁ ms U' n' d → d.Low n' → Ask n' U' O' fun θ' => P₂ (Principal.after n U S θ') ms (d.fillIn θ')} (hr : r.isSome)
    (hk : ∀ ms n' U' S d (h : IsAns n U (O₁ ms) (fun θ d => Q θ ms d) n' U' S d), (k ms n' U' S d h.le h.sub h.out h.low).isSome) : (AskR.thenA r hl k).isSome := by
  obtain ⟨r, rfl⟩ := Option.isSome_iff_exists.mp hr
  unfold AskR.thenA
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ h => hk _ _ _ _ _ h)

theorem AskR.list_some {K ks : List Kind} {Q : (Nat → Ty) → List Ty → Prop} {P₂ : (Nat → Ty) → List Ty → List Kind → Den → Prop}
    {a : Ask n U (ListShape K ks) fun θ g => ∃ L, WFs K L ks ∧ Q θ L ∧ g = encL L} {hl : ∀ L, LocalR n fun θ => P₂ θ L}
    {k : ∀ n' U' S L, n ≤ n' → IsSub n U n' U' S → Pats n' U' K L ks → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') (L.map (fillIn θ'))}
    (ha : a.isSome) (hk : ∀ n' U' S L h₁ h₂ h₃, (k n' U' S L h₁ h₂ h₃).isSome) : (AskR.list a hl k).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp ha
  unfold AskR.list
  rw [Option.bind_some]
  rw [AskR.congr_eq]
  refine AskR.after_some fun _ _ _ _ _ => ?_
  dsimp only
  rw [AskR.congr_eq]
  exact hk ..

theorem AskR.down_some {P₂ : (Nat → Ty) → Den → List Kind → Den → Prop} {K K' : List Kind} {d : Den} {hK : K <+: K'} {hd : d.PW U K'} {hld : d.Low n} {hl : ∀ d, LocalR n fun θ => P₂ θ d}
    {k : ∀ n' U' S d', n ≤ n' → IsSub n U n' U' S → Den.PW U' K d' → d'.Low n' → AskR n' U' O fun θ' => P₂ (Principal.after n U S θ') (d'.fillIn θ')}
    (hk : ∀ n' U' S d' h₁ h₂ h₃ h₄, d'.erase = d.erase → (k n' U' S d' h₁ h₂ h₃ h₄).isSome) : (AskR.down d hK hd hld hl k).isSome := by
  unfold AskR.down
  rw [AskR.congr_eq]
  refine (AskR.after_some fun _ _ _ d' h => hk _ _ _ _ _ _ _ _ ?_)
  obtain ⟨θ, θ', _, _, e, _⟩ := h.sat
  have := congrArg Den.erase e
  rwa [Den.erase_fill, Den.erase_fill] at this

theorem Ask.down_some' {O : Shape} {K : List Kind} {P₂ : (Nat → Ty) → Den → Den → Prop} {K' : List Kind} {d : Den} {hK : K <+: K'} {hd : d.PW U K'} {hld : d.Low n} {hl : ∀ d, Local n fun θ => P₂ θ d}
    {k : ∀ n' U' S d', n ≤ n' → IsSub n U n' U' S → Den.PW U' K d' → d'.Low n' → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (d'.fillIn θ')}
    (hk : ∀ n' U' S d' h₁ h₂ h₃ h₄, d'.erase = d.erase → (k n' U' S d' h₁ h₂ h₃ h₄).isSome) : (Ask.down d hK hd hld hl k).isSome := by
  refine Ask.down_some fun _ _ _ d' h => hk _ _ _ _ _ _ _ _ ?_
  obtain ⟨θ, θ', _, _, e, _⟩ := h.sat
  have := congrArg Den.erase e
  rwa [Den.erase_fill, Den.erase_fill] at this

theorem Ask.small_some {O : Shape} {P₂ : (Nat → Ty) → Ty → Den → Prop} {d : Den} {k : ∀ t, d = .sm t → Ask n U O fun θ => P₂ θ (t.fillIn θ)} (hk : ∀ t e, (k t e).isSome) : (Ask.small d k).isSome := by
  cases d with
  | sm t => unfold Ask.small; exact Ask.congr_some (hk _ _)
  | _ => rfl

theorem cast_some {O₁ O₂ : Shape} (e : O₁ = O₂) {P : (Nat → Ty) → Den → Prop} {a : Ask n U O₁ P} (h : a.isSome) : (e ▸ a : Ask n U O₂ P).isSome := by cases e; exact h

theorem AskR.plain_some {K : List Kind} {P : (Nat → Ty) → Den → Prop} {a : Ask n U (DenShape K) P} (h : a.isSome) : (AskR.plain a).isSome := by
  unfold AskR.plain
  refine AskR.const_some (O := HasShape K) ?_
  have : ∀ {K' : List Kind} (e : K = K'), (show Ask n U (DenShape K') P from e ▸ a).isSome := fun e => by cases e; exact h
  exact this (List.append_nil K).symm

theorem AskR.prepend_some {K ms : List Kind} {Q : QuestR} {r : AskR n U (HasShape (K ++ ms)) Q} (h : r.isSome) : (AskR.prepend ms r).isSome := by
  simpa [AskR.prepend] using h

end

/-! ## Calls and matching that answer -/

section
variable {A : Algo}

/-- Matching against `s` answers for modules with a skeleton in `P`. -/
def MatRun (A : Algo) (s : SigF) (P : Den → Prop) : Prop :=
  ∀ (hs : s.WF) (K : List Kind) (n : Nat) (U : Unks) (Γ a : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n) (h₃ : a.PW U K) (h₄ : a.Low n), P a.erase → (A.mat s hs K Γ a h₁ h₂ h₃ h₄).isSome

/-- Typing `e` answers in environments with the skeleton `γ`. -/
def HasRun (A : Algo) (e : ExpF) (γ : Den) : Prop :=
  ∀ (K : List Kind) (n : Nat) (U : Unks) (Γ : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n), Γ.erase = γ → (A.has e K Γ h₁ h₂).isSome

/-- What `e` stands for has a skeleton in `R`. -/
def Gives (e : ExpF) (γ : Den) (R : Den → Prop) : Prop := ∀ (K : List Kind) (Γ : Den) (ns : List Kind) (d : Den), Γ.erase = γ → Typing.has e K Γ ns d → R d.erase

/-- The skeleton of the environment of a functor's body -/
def bodyE (s : SigF) (γ : Den) : Den := .bind (selfE s γ) γ

theorem call_some {F a : Den} {n : Nat} {U : Unks} {K : List Kind} {hF : F.PW U K} {hFl : F.Low n} {ha : a.PW U K} {hal : a.Low n}
    (h : ∀ s e γ, F.erase = .fct s e γ → s.Scoped ∧ MatRun A s (· = a.erase) ∧ HasRun A e (bodyE s γ)) : (callA A F a hF hFl ha hal).isSome := by
  cases F with
  | fct s e Γ =>
    obtain ⟨hsc, hm, hb⟩ := h s e _ rfl
    unfold callA; dsimp only
    rw [dite_eq_left hsc, Option.isSome_map]
    refine AskR.list_some (hm _ _ _ _ _ _ _ _ _ _ rfl) fun n₁ U₁ S₁ L _ _ _ => ?_
    obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := s) (hs := hF.1) (hsc := hsc) (Γ := Γ.fillIn S₁) (hΓ := Den.sub_PW ‹_› (inside_PW hF.2) hFl) (hΓl := Den.sub_low ‹_› hFl))
    rw [e']
    rw [Option.bind_some]
    rw [AskR.congr_eq]
    refine AskR.after_some fun n₂ U₂ S₂ p hp => ?_
    rw [AskR.congr_eq]
    refine AskR.andThen_some (hb _ _ _ _ _ _ ?_) fun _ _ _ _ _ _ => rfl
    obtain ⟨θ, θ', _, _, hself⟩ := hp.sat
    have := self_erase hself
    rw [Den.erase_fill] at this
    simp only [Den.erase, bodyE, Den.erase_fill, this]
    rw [selfE_congr (show ((Γ.fillIn S₁).fillIn θ).erase = Γ.erase.erase by rw [Den.erase_fill, Den.erase_fill, Den.erase_erase])]
  | _ => rfl

theorem call_gives {F a d : Den} {K ns : List Kind} {s : SigF} {e : ExpF} {γ : Den} {R : Den → Prop} (h : Call Typing F K a ns d) (hF : F.erase = .fct s e γ) (hb : Gives e (bodyE s γ) R) : R d.erase := by
  obtain ⟨_, _, Γ, rfl, own, p, b, _, hp, h', rfl⟩ := h
  simp only [Den.erase, Den.fct.injEq] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  rw [Den.erase_subst]
  exact hb _ _ _ _ (by simp only [Den.erase, bodyE, self_erase hp]; rw [selfE_congr (Den.erase_erase Γ).symm]) h'

/-- A functor field can be checked: `F` is called with an `X : a`, and the result matches `b`. -/
def FieldRun (A : Algo) (a b : SigF) (F : Den) : Prop :=
  ∀ s e γ, F = .fct s e γ → s.Scoped ∧ MatRun A s (fun p => ∃ γ, p.bigOf = a.funsE γ) ∧ HasRun A e (bodyE s γ) ∧ ∃ R, Gives e (bodyE s γ) R ∧ MatRun A b R

def FunsRun (A : Algo) (s : SigF) (P : Den → Prop) : Prop :=
  ∀ (K : List Kind) (n : Nat) (U : Unks) (Γ big : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n) (h₃ : big.PW U K) (h₄ : big.Low n), P big.erase → (funsA A s Γ big h₁ h₂ h₃ h₄).isSome

theorem funs_base {s : Sig} {P : Den → Prop} : FunsRun A (.base s) P := fun _ _ _ _ _ _ _ _ _ _ => rfl

theorem funsRun_con {l : String} {s : SigF} {P : Den → Prop} (hs : FunsRun A s P) : FunsRun A (.con l s) P := fun K n U Γ big h₁ h₂ h₃ h₄ h => by
  unfold funsA; exact hs K n U Γ big h₁ h₂ h₃ h₄ h

theorem funs_func {l : String} {a b s : SigF} {P : Den → Prop} (ha : a.Scoped) (hb : b.Scoped) (hs : FunsRun A s P) (h : ∀ β, P β → ∀ F, β.look l = some F → FieldRun A a b F) :
    FunsRun A (.func l a b s) P := by
  intro K n U Γ big hΓ hΓl hbig hbl hP
  unfold funsA; split
  · rfl
  · next F hF =>
    have hf := h _ hP F.erase (by rw [Den.erase_look, hF]; rfl)
    split
    · next hab =>
      rw [dite_eq_left ⟨ha, hb⟩]
      refine Ask.congr_some (Ask.check_some ?_ fun _ _ _ _ _ => Ask.congr_some (hs _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill]; exact hP)))
      obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := a) (hs := hab.1) (hsc := ha) (Γ := Γ) (hΓ := hΓ) (hΓl := hΓl))
      rw [e']
      refine Ask.congr_some (Ask.after_some fun n₁ U₁ S₁ p hp => Ask.congr_some (AskR.thenA_some (call_some fun s' e γ eF => ?_) fun ms n₂ U₂ S₂ d hd =>
        Ask.congr_some (Ask.list_some ?_ fun _ _ _ _ _ _ _ => rfl)))
      · obtain ⟨h₁, h₂, h₃, _⟩ := hf s' e γ (by rw [← eF, Den.erase_fill])
        refine ⟨h₁, fun hs K n U Γ' a' h₁' h₂' h₃' h₄' ea => h₂ hs K n U Γ' a' h₁' h₂' h₃' h₄' ?_, h₃⟩
        obtain ⟨_, _, _, _, hself⟩ := hp.sat
        obtain ⟨γ', e'⟩ := self_big hself
        exact ⟨γ', by rw [ea, ← Den.erase_bigOf, ← e', bigOf_fill, Den.erase_fill]⟩
      · obtain ⟨_, _, _, _, hc⟩ := hd.sat
        have hc' := hc
        obtain ⟨s', e, Γ', eF, _⟩ := hc'
        have eF' : F.erase = .fct s' e Γ'.erase := by have := congrArg Den.erase eF; rwa [Den.erase_fill, Den.erase_fill] at this
        obtain ⟨_, _, _, R, hR, hm⟩ := hf _ _ _ eF'
        refine hm _ _ _ _ _ _ _ _ _ _ ?_
        have := call_gives hc (congrArg Den.erase eF) hR
        rwa [Den.erase_fill] at this
    · rfl

theorem mat_of_funs {s : SigF} {P : Den → Prop} (h : FunsRun A s P) : MatRun A.next s fun a => P a.bigOf := by
  intro hs K n U Γ a h₁ h₂ h₃ h₄ hP
  show (matStep A s hs Γ a h₁ h₂ h₃ h₄).isSome
  unfold matStep; split
  · rfl
  dsimp only; split
  · exact Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => Ask.congr_some (Ask.list_some match_some fun _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some
      (h _ _ _ _ _ _ _ _ _ (by rw [Den.erase_bigOf, Den.erase_fill, Den.erase_fill]; exact hP)) fun _ _ _ _ _ => rfl)))
  · rfl

end

/-! ## From some number of rounds on -/

def Ev (P : Algo → Prop) : Prop := ∃ f₀, ∀ f, f₀ ≤ f → P (algo f)

theorem Ev.of {P : Algo → Prop} (h : ∀ A, P A) : Ev P := ⟨0, fun _ _ => h _⟩
theorem Ev.mp {P Q : Algo → Prop} (h : Ev P) (h' : ∀ A, P A → Q A) : Ev Q := h.imp fun _ h f hf => h' _ (h f hf)
theorem Ev.and {P Q : Algo → Prop} (h : Ev P) (h' : Ev Q) : Ev fun A => P A ∧ Q A := by
  obtain ⟨f, h⟩ := h; obtain ⟨f', h'⟩ := h'
  exact ⟨max f f', fun g hg => ⟨h g (by omega), h' g (by omega)⟩⟩
theorem Ev.next {P Q : Algo → Prop} (h : Ev P) (h' : ∀ A, P A → Q A.next) : Ev Q := by
  obtain ⟨f, h⟩ := h
  refine ⟨f + 1, fun g hg => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  exact h' _ (h g (by omega))

/-! ## Matching abstract modules -/

theorem any_run {A : Algo} {s : SigF} (hs : s.Scoped) (γ : Den) : HasRun A.next (.any s) γ := by
  intro K n U Γ h₁ h₂ _
  show (anyA s Γ h₁ h₂).isSome
  unfold anyA; split
  · rw [AskR.congr_eq]; exact AskR.const_some self_some
  · rfl

theorem any_gives {s : SigF} {γ : Den} : Gives (.any s) γ (· = selfE s γ) := by
  intro K Γ ns d e h
  rw [self_erase (has_iff.mp h).2.2, ← e]; exact selfE_congr (Den.erase_erase Γ).symm

theorem selfE_big (s : SigF) (γ : Den) : ∃ γ', (selfE s γ).bigOf = s.funsE γ' := by
  have h : ∀ b : Den, (mkMod .int b).bigOf = b := fun b => (IsMod.big (isMod_iff.mpr rfl)).symm
  exact ⟨_, by rw [selfE, ← Den.erase_bigOf, h, funsE_erase]⟩

def SigF.size : SigF → Nat
  | .base _ => 1
  | .func _ a b s => a.size + b.size + s.size + 1
  | .con _ s => s.size + 1

theorem funs_look {l : String} {γ F : Den} : ∀ {s : SigF}, s.Parts → (s.funsE γ).look l = some F →
    F = .tc .int ∨ ∃ a b, F = .fct a (.any b) γ ∧ a.Deep ∧ b.Deep ∧ a.size < s.size ∧ b.size < s.size
  | .func l' a b s, hd, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h
      exact .inr ⟨a, b, h.symm, hd.1, hd.2.1, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
    · simp only [SigF.funsE, Den.look, e, ite_false] at h
      exact (funs_look (s := s) hd.2.2 h).imp id fun ⟨a', b', h₁, h₂, h₃, h₄, h₅⟩ => ⟨a', b', h₁, h₂, h₃, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
  | .con l' s, hd, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; exact .inl h.symm
    · simp only [SigF.funsE, Den.look, e, ite_false] at h
      exact (funs_look (s := s) hd h).imp id fun ⟨a', b', h₁, h₂, h₃, h₄, h₅⟩ => ⟨a', b', h₁, h₂, h₃, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
  | .base _, _, h => by cases h

theorem funs_look_all {l : String} {a b : SigF} {γ γ' : Den} : ∀ s : SigF, (s.funsE γ).look l = some (.fct a (.any b) γ) → (s.funsE γ').look l = some (.fct a (.any b) γ')
  | .base _, h => by cases h
  | .func l' a₁ b₁ s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq, Den.fct.injEq, ExpF.any.injEq] at h ⊢; simp [h]
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h
  | .con l' s, h => by
    by_cases e : l = l'
    · simp [SigF.funsE, Den.look, e] at h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h

/-- Two abstract modules: both signatures get smaller. -/
theorem self_match : ∀ (m : Nat) (s s' : SigF), s.size + s'.size ≤ m → s.Deep → s'.Deep → Ev fun A => MatRun A s fun a => ∃ γ, a.bigOf = s'.funsE γ
  | 0, s, _, h, _, _ => by cases s <;> simp only [SigF.size] at h <;> omega
  | m + 1, s, s', hm, hs, hs' => by
    -- the functor fields one by one
    have fields : ∀ t : SigF, t.size ≤ s.size → t.Parts → Ev fun A => FunsRun A t fun β => ∃ γ, β = s'.funsE γ := by
      intro t
      induction t with
      | base g => exact fun _ _ => .of fun A => funs_base
      | con l t iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        exact (iht (by omega) hd).mp fun _ => funsRun_con
      | func l a b t _ _ iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        have h₁ := iht (by omega) hd.2.2
        -- what `l` may be in `s'`
        have h₂ : Ev fun A => ∀ β, (∃ γ, β = s'.funsE γ) → ∀ F, β.look l = some F → FieldRun A a b F := by
          by_cases hl : ∃ a' b', (∀ γ, (s'.funsE γ).look l = some (.fct a' (.any b') γ)) ∧ a'.Deep ∧ b'.Deep ∧ a'.size < s'.size ∧ b'.size < s'.size
          · obtain ⟨a', b', hl, ha', hb', h₃, h₄⟩ := hl
            have r₁ := self_match m a' a (by omega) ha' hd.1
            have r₂ := self_match m b b' (by omega) hd.2.1 hb'
            have r₃ : Ev fun A => ∀ γ, HasRun A (.any b') γ := (Ev.of (P := fun _ => True) fun _ => trivial).next fun A _ γ => any_run hb'.isScoped γ
            refine ((r₁.and r₂).and r₃).mp fun A ⟨⟨r₁, r₂⟩, r₃⟩ => ?_
            rintro β ⟨γ, rfl⟩ F hF s₀ e₀ γ₀ rfl
            rw [hl γ] at hF; cases hF
            refine ⟨ha'.isScoped, r₁, r₃ _, (· = selfE b' (bodyE a' γ)), any_gives, fun hs K n U Γ d h₁ h₂ h₃ h₄ e => r₂ hs K n U Γ d h₁ h₂ h₃ h₄ ?_⟩
            rw [e]; exact selfE_big _ _
          · refine .of fun A => ?_
            rintro β ⟨γ, rfl⟩ F hF
            obtain rfl | ⟨a', b', rfl, ha', hb', h₃, h₄⟩ := funs_look hs'.2 hF
            · exact fun _ _ _ h => by cases h
            exact absurd ⟨a', b', fun γ' => funs_look_all s' hF, ha', hb', h₃, h₄⟩ hl
        exact (h₁.and h₂).mp fun A ⟨h₁, h₂⟩ => funs_func hd.1.1 hd.2.1.1 h₁ h₂
    exact (fields s (Nat.le_refl _) hs.2).next fun A h => mat_of_funs h

/-! ## Fine skeletons -/

/-- `e` stops in environments with the skeleton `γ`, and what it stands for has the skeleton `δ`. -/
def Term (e : ExpF) (γ δ : Den) : Prop := (Ev fun A => HasRun A e γ) ∧ Gives e γ (· = δ)

inductive Fine : Den → Prop
  | sm (t : Ty) : Fine (.sm t)
  | tc (t : Ty) : Fine (.tc t)
  | nil : Fine .nil
  | mod (r : Ty) {b : Den} : Fine b → Fine (.mod r b)
  | bind {d Γ : Den} : Fine d → Fine Γ → Fine (.bind d Γ)
  | field (l : String) {d b : Den} : Fine d → Fine b → Fine (.field l d b)
  | poly {e : ExpF} {γ a δ : Den} : Term e γ δ → Fine δ → Fine a → Fine (.poly e γ a)
  | fct {s : SigF} {e : ExpF} {γ δ : Den} : s.Deep → Term e (bodyE s γ) δ → Fine δ → Fine (.fct s e γ)

theorem Fine.look {l : String} {F : Den} : ∀ {b : Den}, Fine b → b.look l = some F → Fine F
  | .field l' d b, h, h' => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ hd
      · simp only [Den.look, e, ite_false] at h'; exact Fine.look hb h'
  | .sm _, _, h | .tc _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .bind _ _, _, h => by cases h

theorem Fine.without {l : String} : ∀ {b : Den}, Fine b → Fine (b.without l)
  | .field l' d b, h => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.without, e, ite_true]; exact hb
      · simp only [Den.without, e, ite_false]; exact .field _ hd (Fine.without hb)
  | .sm _, h | .tc _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .bind _ _, h => h

theorem Fine.get {F : Den} : ∀ {Γ : Den} {x : Nat}, Fine Γ → Γ.get x = some F → Fine F
  | .bind _ _, 0, h, h' => by cases h'; cases h with | bind h _ => exact h
  | .bind _ Γ, x + 1, h, h' => by cases h with | bind _ h => exact Fine.get (Γ := Γ) (x := x) h h'
  | .sm _, _, _, h | .tc _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .field _ _ _, _, _, h => by cases h

theorem Fine.bigOf {d : Den} (h : Fine d) : Fine d.bigOf := by cases h <;> first | exact .nil | assumption

theorem Fine.mkModE {r : Ty} {b : Den} (h : Fine b.erase) : Fine (OneML.Principal.mkMod r b).erase := by cases b <;> first | exact .sm _ | exact .mod _ h

theorem Fine.mkMod {r : Ty} {b : Den} (h : Fine b) : Fine (mkMod r b) := by cases b <;> first | exact .sm _ | exact .mod _ h

/-- Skeletons of skeletons -/
theorem bodyE_erase (s : SigF) (γ : Den) : bodyE s γ.erase = (bodyE s γ).erase := by
  simp only [bodyE, Den.erase]
  rw [selfE_congr (Den.erase_erase γ)]
  congr 1; unfold selfE; exact (Den.erase_erase _).symm

theorem Fine.erase {d : Den} (h : Fine d) (he : d.erase = d) : Fine d.erase := he.symm ▸ h

theorem any_term {s : SigF} (hs : s.Scoped) (γ : Den) : Term (.any s) γ (selfE s γ) :=
  ⟨(Ev.of (P := fun _ => True) fun _ => trivial).next fun _ _ => any_run hs γ, any_gives⟩

theorem cons_good : ∀ s : SigF, Fine s.consE
  | .base _ => .nil
  | .func _ _ _ s => cons_good s
  | .con l s => .field l (.tc _) (cons_good s)

theorem funs_good : ∀ {s : SigF}, s.Parts → ∀ γ, Fine (s.funsE γ)
  | .base _, _, _ => .nil
  | .con l s, h, γ => .field l (.tc _) (funs_good (s := s) h γ)
  | .func l a b s, h, γ => by
    refine .field l (.fct h.1 (any_term h.2.1.1 _) ?_) (funs_good h.2.2 γ)
    -- the result of an abstract functor is abstract
    unfold selfE
    generalize Den.bind _ (bodyE a γ) = γ'
    exact Fine.mkModE (by rw [funsE_erase]; exact funs_good h.2.1.2 _)

theorem self_good {s : SigF} (h : s.Deep) (γ : Den) : Fine (selfE s γ) := by
  unfold selfE
  generalize Den.bind _ γ = γ'
  exact Fine.mkModE (by rw [funsE_erase]; exact funs_good h.2 _)

/-! ## Matching good modules -/

theorem good_funs : ∀ (s : SigF), s.Parts → ∀ β, Fine β → Ev fun A => FunsRun A s (· = β)
  | .base _, _, _, _ => .of fun _ => funs_base
  | .con _ s, hd, β, hβ => (good_funs s hd β hβ).mp fun _ => funsRun_con
  | .func l a b s, hd, β, hβ => by
    have h₁ := good_funs s hd.2.2 β hβ
    have h₂ : Ev fun A => ∀ β', β' = β → ∀ F, β'.look l = some F → FieldRun A a b F := by
      cases hF : β.look l with
      | none => exact .of fun A β' e F h => by rw [e, hF] at h; cases h
      | some F =>
        have hg := hβ.look hF
        cases hg with
        | @fct s₀ e₀ γ₀ δ hs₀ ht hδ =>
          have r₁ := self_match _ s₀ a (Nat.le_refl _) hs₀ hd.1
          have r₂ : Ev fun A => MatRun A b fun a => a.bigOf = δ.bigOf := (good_funs b hd.2.1.2 δ.bigOf hδ.bigOf).next fun A h => mat_of_funs h
          refine ((r₁.and r₂).and ht.1).mp fun A ⟨⟨r₁, r₂⟩, r₃⟩ => ?_
          rintro β' rfl F' hF' s' e' γ' rfl
          rw [hF] at hF'; cases hF'
          exact ⟨hs₀.isScoped, r₁, r₃, (· = δ), ht.2, fun hs K n U Γ d h₁ h₂ h₃ h₄ e => r₂ hs K n U Γ d h₁ h₂ h₃ h₄ (by rw [e])⟩
        | _ =>
          refine .of fun A β' e F' h s' e' γ' h' => ?_
          rw [e, hF, h'] at h; cases h
    exact (h₁.and h₂).mp fun A ⟨h₁, h₂⟩ => funs_func hd.1.1 hd.2.1.1 h₁ h₂

theorem good_mat {s : SigF} (hs : s.Deep) {α : Den} (hα : Fine α) : Ev fun A => MatRun A s (· = α) :=
  (good_funs s hs.2 α.bigOf hα.bigOf).next fun A h hs K n U Γ a h₁ h₂ h₃ h₄ e => mat_of_funs h hs K n U Γ a h₁ h₂ h₃ h₄ (by rw [e])

/-! ## Every expression -/

section
variable {A : Algo}

theorem gives_sat {n : Nat} {U : Unks} {K ms : List Kind} {Γ : Den} {e : ExpF} {γ : Den} {R : Den → Prop} {O : Shape} {n' : Nat} {U' : Unks} {S : Nat → Ty} {d : Den} (hg : Gives e γ R) (hΓ : Γ.erase = γ)
    (h : IsAns n U O (fun θ d => Typing.has e K (Γ.fillIn θ) ms d) n' U' S d) : R d.erase := by
  obtain ⟨θ, θ', _, _, h⟩ := h.sat
  have := hg _ _ _ _ (by rw [Den.erase_fill]; exact hΓ) h
  rwa [Den.erase_fill] at this

theorem module_some {n : Nat} {U : Unks} {K : List Kind} {e : ExpF} {Γ γ : Den} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {O : Shape} {Q : Den → Den → Den → Prop} {R : Den → Prop}
    {k : ∀ n' U' S m, n ≤ n' → IsSub n U n' U' S → Den.PW U' K m → m.Low n' → Ask n' U' O fun θ' => Q (Γ.fillIn (Principal.after n U S θ')) (m.fillIn θ')}
    (he : Γ.erase = γ) (hr : HasRun A e γ) (hg : Gives e γ R) (hk : ∀ n' U' S m h₁ h₂ h₃ h₄, R m.erase → (k n' U' S m h₁ h₂ h₃ h₄).isSome) : (moduleA A e Γ hΓ hΓl Q k).isSome := by
  unfold moduleA
  refine AskR.thenA_some (hr _ _ _ _ _ _ he) fun ms n₁ U₁ S₁ m hm => Ask.congr_some (Ask.down_some' fun n₂ U₂ S₂ m' _ _ _ _ em => Ask.congr_some (hk _ _ _ _ _ _ _ _ ?_))
  rw [em]; exact gives_sat hg he hm

end

theorem ofAny : Ev fun _ => True := .of fun _ => trivial

/-- The skeleton of a module with the functor fields `b` -/
def mkModS : Den → Den
  | .nil => .sm .int
  | b => .mod .int b

theorem mkModS_eq {r : Ty} {b : Den} : (mkMod r b).erase = mkModS b.erase := by cases b <;> rfl

theorem Fine.mkModS {b : Den} (h : Fine b) : Fine (mkModS b) := by cases b <;> first | exact .sm _ | exact .mod _ h

theorem isSmall_erase (d : Den) : d.IsSmall ↔ d.erase.isSm = true := by cases d <;> simp [Den.IsSmall, Den.isSm, Den.erase]

theorem poly_of_erase {Γ e₀ γ₀ a} : ∀ {E : Den}, E.erase = .poly e₀ γ₀ a → E = Γ → ∃ Γ₀ a', E = .poly e₀ Γ₀ a' ∧ Γ₀.erase = γ₀
  | .poly _ _ _, h, _ => by simp only [Den.erase, Den.poly.injEq] at h; obtain ⟨rfl, rfl, _⟩ := h; exact ⟨_, _, rfl, rfl⟩
  | .sm _, h, _ | .tc _, h, _ | .mod _ _, h, _ | .fct _ _ _, h, _ | .nil, h, _ | .bind _ _, h, _ | .field _ _ _, h, _ => by cases h

section
variable {γ : Den}

theorem var_term (x : Nat) (hγ : Fine γ) : ∃ δ, Term (.var x) γ δ ∧ Fine δ := by
  have getE : ∀ {Γ : Den}, Γ.erase = γ → (Γ.get x).map Den.erase = γ.get x := fun {Γ} e => by rw [← e, Den.erase_get]
  -- a value is typed again
  have ⟨δ, hδ, hrun, hgive⟩ : ∃ δ, Fine δ ∧ (Ev fun A => ∀ e₀ γ₀ a, γ.get x = some (.poly e₀ γ₀ a) → HasRun A e₀ γ₀) ∧
      ∀ E, γ.get x = some E → (∀ e₀ γ₀ a, E = .poly e₀ γ₀ a → Gives e₀ γ₀ (· = δ)) ∧ ((∀ e₀ γ₀ a, E ≠ .poly e₀ γ₀ a) → E = δ) := by
    cases hx : γ.get x with
    | none => exact ⟨.nil, .nil, .of fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
    | some E =>
      have hE := hγ.get hx
      cases hE with
      | @poly e₀ γ₀ a δ ht hδ _ =>
        refine ⟨δ, hδ, ht.1.mp fun A h _ _ _ e => by cases e; exact h, fun E' e => ?_⟩
        cases e
        exact ⟨fun _ _ _ e => by cases e; exact ht.2, fun h => absurd rfl (h _ _ _)⟩
      | sm t => exact ⟨_, .sm t, .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
      | tc t => exact ⟨_, .tc t, .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
      | nil => exact ⟨_, .nil, .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
      | mod r h => exact ⟨_, .mod r h, .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
      | bind h h' => exact ⟨_, .bind h h', .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
      | field l h h' => exact ⟨_, .field l h h', .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
      | fct h h' h'' => exact ⟨_, .fct h h' h'', .of fun _ _ _ _ h => (by cases h), fun _ h => by cases h; exact ⟨fun _ _ _ h => (by cases h), fun _ => rfl⟩⟩
  refine ⟨δ, ⟨hrun.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, hδ⟩
  · show (varA A x Γ h₁ h₂).isSome
    have hg := getE e
    unfold varA; split
    · rfl
    · next E hE =>
      rw [hE] at hg
      dsimp only; split
      · next e₀ Γ₀ a =>
        rw [AskR.congr_eq]
        refine AskR.plain_some (AskR.thenA_some (hr _ _ _ hg.symm _ _ _ _ _ _ rfl) fun _ _ _ _ _ _ => ?_)
        split <;> rfl
      all_goals (rw [AskR.congr_eq]; exact AskR.plain_some rfl)
  · obtain ⟨_, E, h, h'⟩ := has_iff.mp h
    have hg := getE e
    rw [h] at hg
    obtain ⟨g₁, g₂⟩ := hgive _ hg.symm
    rcases h' with ⟨e₀, Γ₀, a, rfl, h'⟩ | ⟨hn, rfl⟩
    · exact g₁ _ _ _ rfl _ _ _ _ rfl h'
    · refine g₂ fun e₀ γ₀ a h => ?_
      obtain ⟨_, _, h, _⟩ := poly_of_erase h rfl
      exact hn _ _ _ h

theorem lam_term {e : ExpF} (h : ∃ δ, Term e (.bind (.sm .int) γ) δ ∧ Fine δ) : ∃ δ, Term (.lam e) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, _⟩ := h
  refine ⟨.sm .int, ⟨ht.1.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, .sm _⟩
  · show (lamA A _ Γ h₁ h₂).isSome
    unfold lamA
    rw [AskR.congr_eq]
    exact AskR.plain_some (Ask.fresh_some fun _ _ _ a _ _ _ _ => Ask.congr_some (AskR.thenA_some (hr _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, e])) fun _ _ _ _ _ _ =>
      Ask.congr_some (Ask.down_some' fun _ _ _ _ _ _ _ _ _ => Ask.small_some fun _ _ => rfl)))
  · obtain ⟨_, a, b, _, rfl, _⟩ := has_iff.mp h; rfl

theorem ref_term {e : ExpF} (h : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.ref e) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, _⟩ := h
  refine ⟨.sm .int, ⟨ht.1.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, .sm _⟩
  · show (refA A _ Γ h₁ h₂).isSome
    unfold refA
    rw [AskR.congr_eq]
    exact AskR.plain_some (AskR.thenA_some (hr _ _ _ _ _ _ e) fun _ _ _ _ _ _ => Ask.down_some' fun _ _ _ _ _ _ _ _ _ => Ask.small_some fun _ _ => rfl)
  · obtain ⟨_, a, _, rfl, _⟩ := has_iff.mp h; rfl

theorem call_term {f e : ExpF} (hf : ∃ δ, Term f γ δ ∧ Fine δ) (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.app f e) γ δ ∧ Fine δ := by
  obtain ⟨δ, htf, hδ⟩ := hf
  obtain ⟨α, hte, hα⟩ := he
  -- what the function is
  have ⟨β, hβ, hrun, hgive⟩ : ∃ β, Fine β ∧ (Ev fun A => ∀ s e₀ γ₀, δ = .fct s e₀ γ₀ → s.Scoped ∧ MatRun A s (· = α) ∧ HasRun A e₀ (bodyE s γ₀)) ∧
      (∀ s e₀ γ₀, δ = .fct s e₀ γ₀ → Gives e₀ (bodyE s γ₀) (· = β)) ∧ ((∀ s e₀ γ₀, δ ≠ .fct s e₀ γ₀) → β = .sm .int) := by
    cases hδ with
    | @fct s e₀ γ₀ β hs ht hβ =>
      exact ⟨β, hβ, ((good_mat hs hα).and ht.1).mp fun A ⟨h₁, h₂⟩ _ _ _ e => (by cases e; exact ⟨hs.isScoped, h₁, h₂⟩), fun _ _ _ e => (by cases e; exact ht.2), fun h => absurd rfl (h _ _ _)⟩
    | _ => exact ⟨.sm .int, .sm _, .of fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ => rfl⟩
  refine ⟨β, ⟨((htf.1.and hte.1).and hrun).next fun A ⟨⟨hrf, hre⟩, hr⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, hβ⟩
  · show (appA A _ _ Γ h₁ h₂).isSome
    unfold appA; dsimp only
    rw [AskR.congr_eq]
    refine AskR.andThen_some (hrf _ _ _ _ _ _ e) fun ms n₁ U₁ S₁ F hF => ?_
    have hF' := gives_sat htf.2 e hF
    rw [AskR.congr_eq]
    refine AskR.down_some fun n₂ U₂ S₂ F' _ _ _ _ eF => ?_
    rw [hF'] at eF
    rw [AskR.congr_eq]
    split
    · rw [AskR.congr_eq]
      refine AskR.plain_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => Ask.congr_some (AskR.thenA_some (hre _ _ _ _ _ _ (by simp only [Den.erase_fill, e])) fun _ _ _ _ _ _ =>
        Ask.congr_some (Ask.small_some fun _ _ => Ask.check_some rfl fun _ _ _ _ _ => rfl)))
    · next s e₀ Γ₀ _ _ =>
      rw [AskR.congr_eq]
      refine AskR.andThen_some (hre _ _ _ _ _ _ (by simp only [Den.erase_fill, e])) fun ms' n₃ U₃ S₃ a ha => ?_
      have ha' := gives_sat hte.2 (by simp only [Den.erase_fill, e]) ha
      rw [AskR.congr_eq]
      refine AskR.down_some fun n₄ U₄ S₄ a' _ _ _ _ ea => ?_
      rw [AskR.congr_eq]
      refine call_some fun s' e' γ' eF' => ?_
      rw [ea, ha']
      exact hr s' e' γ' (by rw [← eF', Den.erase_fill, Den.erase_fill, eF])
    all_goals rfl
  · rcases has_iff.mp h with ⟨_, a, b, _, _, rfl, h, _⟩ | ⟨F, a, _, _, h, _, _, _, hc⟩
    · have := htf.2 _ _ _ _ e h
      exact (hgive.2 fun _ _ _ h => by rw [← this] at h; cases h).symm
    · have := htf.2 _ _ _ _ e h
      obtain ⟨s, e₀, Γ₀, rfl, _⟩ := id hc
      exact call_gives hc rfl (hgive.1 _ _ _ this.symm)

theorem ext_term {l : String} {e e' : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) (he' : ∃ δ, Term e' γ δ ∧ Fine δ) : ∃ δ, Term (.ext e l e') γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  obtain ⟨α, ht', hα⟩ := he'
  refine ⟨if α.isSm then mkModS δ.bigOf else .mod .int (.field l α δ.bigOf), ⟨(ht.1.and ht'.1).next fun A ⟨hr, hr'⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, ?_⟩
  · show (extA A _ _ _ Γ h₁ h₂).isSome
    unfold extA; dsimp only
    rw [AskR.congr_eq]
    refine AskR.plain_some (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => ?_))
    split
    · rfl
    · refine Ask.congr_some (AskR.thenA_some (hr' _ _ _ _ _ _ (by simp only [Den.erase_fill, e])) fun _ _ _ _ _ _ => Ask.congr_some (Ask.down_some' fun _ _ _ _ _ _ _ _ _ => Ask.congr_some ?_))
      split
      · exact Ask.congr_some (Ask.small_some fun _ _ => rfl)
      · rfl
  · obtain ⟨_, m, r, big, a, _, _, h, hm, _, _, _, h', _, hd⟩ := has_iff.mp h
    have em := ht.2 _ _ _ _ e h
    have ea := ht'.2 _ _ _ _ e h'
    simp only at em ea
    rw [← em, ← ea, ← Den.erase_bigOf, ← IsMod.big hm]
    rcases hd with ⟨t, rfl, hd⟩ | ⟨hn, hd⟩
    · rw [isMod_iff.mp hd, mkModS_eq]; rfl
    · rw [isMod_iff.mp hd, mkModS_eq, ite_eq_right fun h => hn ((isSmall_erase a).mpr h)]; rfl
  · split
    · exact hδ.bigOf.mkModS
    · exact .mod _ (.field l hα hδ.bigOf)

theorem drop_term {l : String} {e : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.drop e l) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨mkModS (δ.bigOf.without l), ⟨ht.1.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, hδ.bigOf.without.mkModS⟩
  · show (dropA A _ _ Γ h₁ h₂).isSome
    unfold dropA; dsimp only
    rw [AskR.congr_eq]
    refine AskR.plain_some (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => Ask.congr_some ?_))
    split
    · rfl
    · exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  · obtain ⟨_, m, r, big, _, h, hm, hw, hd⟩ := has_iff.mp h
    have em := ht.2 _ _ _ _ e h
    simp only at em
    rw [← em, ← Den.erase_bigOf, ← IsMod.big hm, ← Den.erase_without]
    rcases hd with ⟨t, r', rfl, hr', _, hd⟩ | ⟨_, hd⟩
    · rw [isMod_iff.mp hd, mkModS_eq]
      -- `l` is a small field, so not one of the others
      have hl : l ∉ big.labels := fun h => (WF_of_insert ((Den.IsMod.wf hm).mp hw).1).1 h
      have : ∀ {b : Den}, l ∉ b.labels → b.without l = b := by
        intro b
        induction b with
        | field l' d b _ ih =>
          intro h
          simp only [Den.labels, List.mem_cons, not_or] at h
          simp only [Den.without, h.1, ite_false, ih h.2]
        | _ => exact fun _ => rfl
      rw [this hl]
    · rw [isMod_iff.mp hd, mkModS_eq]

theorem pick_some {n : Nat} {U : Unks} {K : List Kind} {l : String} {b : Den} {r : Ty} {o : Option Den} {ho : b.look l = o} {hb : b.PW U K} {hbl : b.Low n} {hr : PWF U K r (.row b.labels)} {hrl : ∀ i ∈ r.unks, i < n} :
    (pickA l b r o ho hb hbl hr hrl).isSome := by
  cases o with
  | some F => rfl
  | none => exact Ask.congr_some (Ask.look_some fun _ _ _ _ _ _ _ _ => rfl)

theorem dot_term {l : String} {e : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.dot e l) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨(δ.bigOf.look l).getD (.sm .int), ⟨ht.1.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, ?_⟩
  · show (dotA A _ _ Γ h₁ h₂).isSome
    unfold dotA
    rw [AskR.congr_eq]
    refine AskR.plain_some (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => Ask.congr_some ?_))
    exact pick_some
  · obtain ⟨_, m, r, big, _, h, hm, hw, hd⟩ := has_iff.mp h
    have em := ht.2 _ _ _ _ e h
    simp only at em
    rw [← em, ← Den.erase_bigOf, ← IsMod.big hm, Den.erase_look]
    rcases hd with ⟨t, hl, rfl⟩ | hd
    · have : big.look l = none := by
        cases h' : big.look l with
        | none => rfl
        | some F =>
          have := look_of_WF ((Den.IsMod.wf hm).mp hw).1 (Den.mem_labels.mp (by rw [h']; rfl))
          rw [this] at hl; cases hl
      rw [this]; rfl
    · rw [hd]; rfl
  · cases h : δ.bigOf.look l with
    | none => exact .sm _
    | some F => exact hδ.bigOf.look h

theorem seal_term {s : SigF} {e : ExpF} (hs : s.Deep) (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.seal e s) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨selfE s γ, ⟨(ht.1.and (good_mat hs hδ)).next fun A ⟨hr, hm⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, self_good hs γ⟩
  · show (sealA A _ _ Γ h₁ h₂).isSome
    unfold sealA; split
    · rw [dite_eq_left hs.isScoped, AskR.congr_eq]
      exact AskR.const_some (O := HasShape K) (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ em => Ask.congr_some (Ask.list_some (hm _ _ _ _ _ _ _ _ _ _ em) fun _ _ _ _ _ _ _ => Ask.congr_some self_some))
    · rfl
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := has_iff.mp h
    rw [self_erase h, ← e]; exact selfE_congr (Den.erase_erase Γ).symm

theorem fn_term {s : SigF} {e : ExpF} (hs : s.Deep) (he : ∃ δ, Term e (bodyE s γ) δ ∧ Fine δ) : ∃ δ, Term (.fn s e) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨.fct s e γ, ⟨ht.1.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, .fct hs ht hδ⟩
  · show (fnA A _ _ Γ h₁ h₂).isSome
    unfold fnA; split
    · next hwf =>
      rw [dite_eq_left hs.isScoped, AskR.congr_eq]
      refine AskR.plain_some ?_
      obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := s) (hs := hwf) (hsc := hs.isScoped) (Γ := Γ) (hΓ := h₁) (hΓl := h₂))
      rw [e', Option.bind_some]
      refine Ask.after_some fun n₁ U₁ S₁ p hp => Ask.congr_some (AskR.thenA_some (hr _ _ _ _ _ _ ?_) fun _ _ _ _ _ _ => rfl)
      obtain ⟨_, _, _, _, hself⟩ := hp.sat
      have := self_erase hself
      rw [Den.erase_fill] at this
      simp only [Den.erase, bodyE, Den.erase_fill, this, e]
      rw [selfE_congr (show (Γ.fillIn _).erase = γ.erase by rw [Den.erase_fill, ← e, Den.erase_erase])]
    · rfl
  · obtain ⟨_, rfl, _⟩ := has_iff.mp h; simp only [Den.erase, e]

theorem let_term {e e' : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) (he' : ∀ α, Fine α → ∃ δ, Term e' (.bind α γ) δ ∧ Fine δ) : ∃ δ, Term (.let_ e e') γ δ ∧ Fine δ := by
  obtain ⟨α, ht, hα⟩ := he
  by_cases hv : e.isValue
  · obtain ⟨δ, ht', hδ⟩ := he' (.poly e γ α) (.poly ht hα hα)
    refine ⟨δ, ⟨(ht.1.and ht'.1).next fun A ⟨hr, hr'⟩ K n U Γ h₁ h₂ eγ => ?_, fun K Γ ns d eγ h => ?_⟩, hδ⟩
    · show (letA A _ _ Γ h₁ h₂).isSome
      unfold letA
      rw [dite_eq_left hv, AskR.congr_eq]
      refine AskR.andThen_some (hr _ _ _ _ _ _ eγ) fun ms n₁ U₁ S₁ a ha => ?_
      have ea := gives_sat ht.2 eγ ha
      dsimp only; split
      · rw [AskR.congr_eq]; exact hr' _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, eγ, ea])
      · rfl
    · have h := has_iff.mp h
      simp only [Step, hv, ite_true] at h
      obtain ⟨a, h₁, h₂⟩ := h
      exact ht'.2 _ _ _ _ (by simp only [Den.erase, eγ, show a.erase = α from ht.2 _ _ _ _ eγ h₁]) h₂
  · obtain ⟨δ, ht', hδ⟩ := he' α hα
    refine ⟨δ, ⟨(ht.1.and ht'.1).next fun A ⟨hr, hr'⟩ K n U Γ h₁ h₂ eγ => ?_, fun K Γ ns d eγ h => ?_⟩, hδ⟩
    · show (letA A _ _ Γ h₁ h₂).isSome
      unfold letA
      rw [dite_eq_right hv, AskR.congr_eq]
      refine AskR.andThen_some (hr _ _ _ _ _ _ eγ) fun ms n₁ U₁ S₁ a ha => ?_
      have ea := gives_sat ht.2 eγ ha
      rw [AskR.congr_eq]
      exact AskR.prepend_some (hr' _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, eγ, ea]))
    · have h := has_iff.mp h
      simp only [Step, hv] at h
      obtain ⟨_, a, _, _, h₁, h₂⟩ := h
      exact ht'.2 _ _ _ _ (by simp only [Den.erase, eγ, show a.erase = α from ht.2 _ _ _ _ eγ h₁]) h₂

theorem const_some' {n : Nat} {U : Unks} {K : List Kind} {e : ExpF} {t : Ty} {Γ : Den} {ht : PWF U K t .ty} {hl : t.unks = []} {hf : ∀ θ, t.fillIn θ = t}
    {h : ∀ Γ ns d, (ns = [] ∧ d = .sm t) ↔ Typing.has e K Γ ns d} : (constA (n := n) e t Γ ht hl hf h).isSome := by
  unfold constA; rw [AskR.congr_eq]; exact AskR.plain_some rfl

/-- An expression that is a small type at once -/
theorem small_term {e : ExpF} (h₁ : ∀ A : Algo, HasRun A.next e γ) (h₂ : ∀ K Γ ns d, Typing.has e K Γ ns d → d.IsSmall) : ∃ δ, Term e γ δ ∧ Fine δ :=
  ⟨.sm .int, ⟨ofAny.next fun A _ => h₁ A, fun K Γ ns d _ h => by have := h₂ _ _ _ _ h; cases d <;> first | rfl | exact this.elim⟩, .sm _⟩

end

/-- **Every expression stops in a good environment**, and gives something good. -/
theorem stops : ∀ (e : ExpF), e.Deep → ∀ γ, Fine γ → ∃ δ, Term e γ δ ∧ Fine δ
  | .var x, _, _, hγ => var_term x hγ
  | .int, _, _, _ => small_term (fun _ _ _ _ _ _ _ _ => const_some' (hl := rfl) (hf := fun _ => rfl) (h := int_iff)) fun K Γ ns d h => by rw [(has_iff.mp h).2]; trivial
  | .bool, _, _, _ => small_term (fun _ _ _ _ _ _ _ _ => const_some' (hl := rfl) (hf := fun _ => rfl) (h := bool_iff)) fun K Γ ns d h => by rw [(has_iff.mp h).2]; trivial
  | .emp, _, _, _ => small_term (fun _ _ _ _ _ _ _ _ => const_some' (hl := rfl) (hf := fun _ => rfl) (h := emp_iff)) fun K Γ ns d h => by rw [(has_iff.mp h).2]; trivial
  | .typ w, _, _, _ => small_term (fun A K n U Γ h₁ h₂ _ => by
      show (typA w Γ h₁ h₂).isSome
      unfold typA; rw [AskR.congr_eq]; exact AskR.plain_some (AskT.next_some (resolve_some w) fun _ _ _ _ _ _ _ _ => rfl)) fun K Γ ns d h => by
    obtain ⟨_, _, h, _⟩ := has_iff.mp h; rw [h]; trivial
  | .tcon w, _, _, _ => ⟨.tc .int, ⟨ofAny.next fun A _ K n U Γ h₁ h₂ _ => by
      show (tconA w Γ h₁ h₂).isSome
      unfold tconA; rw [AskR.congr_eq]; exact AskR.plain_some (AskT.next_some (resolveO_some w) fun _ _ _ _ _ _ _ _ => rfl), fun K Γ ns d _ h => by
    obtain ⟨_, _, h, _⟩ := has_iff.mp h; rw [h]; rfl⟩, .tc _⟩
  | .lam e, h, _, hγ => lam_term (stops e h _ (.bind (.sm _) hγ))
  | .ref e, h, γ, hγ => ref_term (stops e h γ hγ)
  | .app f e, h, γ, hγ => call_term (stops f h.1 γ hγ) (stops e h.2 γ hγ)
  | .ext e _ e', h, γ, hγ => ext_term (stops e h.1 γ hγ) (stops e' h.2 γ hγ)
  | .drop e _, h, γ, hγ => drop_term (stops e h γ hγ)
  | .dot e _, h, γ, hγ => dot_term (stops e h γ hγ)
  | .seal e _, h, γ, hγ => seal_term h.2 (stops e h.1 γ hγ)
  | .let_ e e', h, γ, hγ => let_term (stops e h.1 γ hγ) fun _ hα => stops e' h.2 _ (.bind hα hγ)
  | .fn s e, h, γ, hγ => fn_term h.1 (stops e h.2 _ (.bind (self_good h.1 γ) hγ))
  | .any s, h, γ, _ => ⟨_, any_term (SigF.Deep.isScoped h) γ, self_good h γ⟩

/-! ## The results -/

/-- **Inference always answers.** -/
theorem infer_stops {e : ExpF} (he : e.Deep) : ∃ f₀, ∀ f, f₀ ≤ f → (infer f e).isSome := by
  obtain ⟨_, ⟨⟨f₀, h⟩, _⟩, _⟩ := stops e he .nil .nil
  exact ⟨f₀, fun f hf => by unfold infer Algo.infer; rw [Option.isSome_map]; exact h f hf _ _ _ _ _ _ rfl⟩

/-- Search for the number of rounds: `infer f e`, `infer (f + 1) e`, … -/
def inferFrom (e : ExpF) (h : ∃ f₀, ∀ f, f₀ ≤ f → (infer f e).isSome) (f : Nat) : Option SchemeF :=
  match _hf : infer f e with
  | some r => r
  | none => inferFrom e h (f + 1)
termination_by Classical.choose h - f
decreasing_by
  have h₁ := Classical.choose_spec h f
  rw [_hf] at h₁
  have : ¬ Classical.choose h ≤ f := fun h => by simpa using h₁ h
  omega

theorem inferFrom_eq (e : ExpF) (h : ∃ f₀, ∀ f, f₀ ≤ f → (infer f e).isSome) (f : Nat) : ∃ f', infer f' e = some (inferFrom e h f) := by
  rw [inferFrom]; split
  · next r hr => exact ⟨f, hr⟩
  · exact inferFrom_eq e h (f + 1)
termination_by Classical.choose h - f
decreasing_by
  have h₁ := Classical.choose_spec h f
  have : ¬ Classical.choose h ≤ f := fun h => by simp_all
  omega

/-- The type of a program: a scheme, or nothing if it has none. -/
def principal (e : ExpF) (he : e.Deep) : Option SchemeF := inferFrom e (infer_stops he) 0

/-- **Inference finds the principal type.** -/
theorem principal_some {e : ExpF} {he : e.Deep} {σ : SchemeF} (h : principal e he = some σ) (ns : List Kind) (d : Den) : HasDen e [] .nil ns d ↔ σ.Inst ns d := by
  obtain ⟨f, hf⟩ := inferFrom_eq e (infer_stops he) 0
  exact infer_some (hf.trans (congrArg some h)) ns d

theorem principal_none {e : ExpF} {he : e.Deep} (h : principal e he = none) (ns : List Kind) (d : Den) : ¬ HasDen e [] .nil ns d := by
  obtain ⟨f, hf⟩ := inferFrom_eq e (infer_stops he) 0
  exact infer_none (hf.trans (congrArg some h)) ns d

/-- Every scheme has an instance. -/
theorem SchemeF.inst_some (σ : SchemeF) : σ.Inst σ.news (σ.den.fillIn fun i => match σ.us[i]? with | some (_, k) => k.some | none => .int) := by
  refine ⟨rfl, _, fun i n k h => ?_, rfl⟩
  simp only [h]
  exact ⟨some_WF _ _, by cases k <;> trivial⟩

def SigF.decParts : (s : SigF) → Decidable s.Parts
  | .base _ => .isTrue trivial
  | .func _ a b s => @instDecidableAnd _ _ (@instDecidableAnd _ _ inferInstance a.decParts) (@instDecidableAnd _ _ (@instDecidableAnd _ _ inferInstance b.decParts) s.decParts)
  | .con _ s => s.decParts

def SigF.decDeep (s : SigF) : Decidable s.Deep := @instDecidableAnd _ _ inferInstance s.decParts

def ExpF.decDeep : (e : ExpF) → Decidable e.Deep
  | .lam e => e.decDeep
  | .app f e => @instDecidableAnd _ _ f.decDeep e.decDeep
  | .ext e _ e' => @instDecidableAnd _ _ e.decDeep e'.decDeep
  | .drop e _ | .dot e _ => e.decDeep
  | .seal e s => @instDecidableAnd _ _ e.decDeep s.decDeep
  | .let_ e e' => @instDecidableAnd _ _ e.decDeep e'.decDeep
  | .fn s e => @instDecidableAnd _ _ s.decDeep e.decDeep
  | .any s => s.decDeep
  | .ref e => e.decDeep
  | .var _ | .int | .bool | .emp | .typ _ | .tcon _ => .isTrue trivial

instance (e : ExpF) : Decidable e.Deep := e.decDeep

/-- **Whether a program has a type is decidable.** -/
def typable (e : ExpF) (he : e.Deep) : Decidable (∃ ns d, HasDen e [] .nil ns d) :=
  match h : principal e he with
  | none => .isFalse fun ⟨ns, d, h'⟩ => principal_none h ns d h'
  | some σ => .isTrue ⟨_, _, (principal_some h _ _).mpr σ.inst_some⟩

end OneML.Principal
