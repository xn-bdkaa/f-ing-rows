import OneML.InferSteps

/-!
# Inference always answers

A functor's body is checked with its abstract parameter, never with an argument. So which steps the algorithm takes depends only on the *skeleton* of what names stand for: which are
functors, with which bodies, but not which types they have (`Den.erase`). A functor is *good* if checking its body stops and gives something good; in a good environment every
expression stops, and gives something good. There are two conditions. No rest may hold large fields (`SigF.large`): a call checks the body again for
other large fields, and the proof below does not cover this; the answers are right for these programs too (`infer_some`, `infer_none`). And signatures mention only abstract types that they have (`ExpF.Deep`), which is so for every program that was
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
  | .tail k => .tail k
  | .bind d Γ => .bind d.erase Γ.erase
  | .field l d b => .field l d.erase b.erase

theorem erase_fill (θ : Nat → Ty) : ∀ d : Den, (d.fillIn θ).erase = d.erase
  | .sm _ | .nil | .tail _ => rfl
  | .tc _ => rfl
  | .mod _ b => by simp [fillIn, erase, erase_fill θ b]
  | .fct _ _ Γ => by simp [fillIn, erase, erase_fill θ Γ]
  | .poly _ Γ a => by simp [fillIn, erase, erase_fill θ Γ, erase_fill θ a]
  | .bind d Γ => by simp [fillIn, erase, erase_fill θ d, erase_fill θ Γ]
  | .field _ d b => by simp [fillIn, erase, erase_fill θ d, erase_fill θ b]

theorem erase_subst (s : Nat → Ty) : ∀ d : Den, (d.subst s).erase = d.erase
  | .sm _ | .nil | .tail _ => rfl
  | .tc _ => rfl
  | .mod _ b => by simp [subst, erase, erase_subst s b]
  | .fct _ _ Γ => by simp [subst, erase, erase_subst s Γ]
  | .poly _ Γ a => by simp [subst, erase, erase_subst s Γ, erase_subst s a]
  | .bind d Γ => by simp [subst, erase, erase_subst s d, erase_subst s Γ]
  | .field _ d b => by simp [subst, erase, erase_subst s d, erase_subst s b]

theorem erase_erase : ∀ d : Den, d.erase.erase = d.erase
  | .sm _ | .nil | .tail _ => rfl
  | .tc _ => rfl
  | .mod _ b => by simp [erase, erase_erase b]
  | .fct _ _ Γ => by simp [erase, erase_erase Γ]
  | .poly _ Γ a => by simp [erase, erase_erase Γ, erase_erase a]
  | .bind d Γ => by simp [erase, erase_erase d, erase_erase Γ]
  | .field _ d b => by simp [erase, erase_erase d, erase_erase b]

theorem erase_look (l : String) : ∀ b : Den, b.erase.look l = (b.look l).map erase
  | .field l' d b => by by_cases e : l = l' <;> simp [erase, look, e, erase_look l b]
  | .sm _ | .tc _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem erase_without (l : String) : ∀ b : Den, (b.without l).erase = b.erase.without l
  | .field l' d b => by by_cases e : l = l' <;> simp [erase, without, e, erase_without l b]
  | .sm _ | .tc _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem erase_bigOf (d : Den) : d.bigOf.erase = d.erase.bigOf := by cases d <;> rfl

theorem erase_get : ∀ (Γ : Den) (x : Nat), Γ.erase.get x = (Γ.get x).map erase
  | .bind _ _, 0 => rfl
  | .bind _ Γ, x + 1 => erase_get Γ x
  | .sm _, _ | .tc _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .field _ _ _, _ => by simp [erase, get]

theorem erase_mkMod {r r' : Ty} {b b' : Den} (h : b.erase = b'.erase) : (mkMod r b).erase = (mkMod r' b').erase := by
  cases b <;> cases b' <;> first | (simp_all [erase, mkMod]; done) | cases h

theorem erase_isMod {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) : d.erase = (mkMod .int b).erase := by
  rw [isMod_iff.mp h]; exact erase_mkMod rfl

end Den

/-- The fields of an abstract module that are not small, as a skeleton -/
def SigF.funsE (γ : Den) : SigF → Den
  | .base _ => .nil
  | .large _ _ _ => .tail false
  | .func l a b s => .field l (.fct a (.any b) γ) (s.funsE γ)
  | .con l s => .field l (.tc .int) (s.funsE γ)
  | .val l n w s => .field l (.poly (.anyV n w) γ .nil) (s.funsE γ)

theorem funs_skel {own : Nat → Ty} (Γ : Den) : ∀ (s : SigF) (m : Nat), (s.funs own Γ (.tail false) m).erase = s.funsE Γ.erase
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, m | .val _ _ _ s, m => by simp only [SigF.funs, Den.erase, SigF.funsE]; rw [funs_skel Γ s m]
  | .con _ s, m => by simp only [SigF.funs, Den.erase, SigF.funsE]; rw [funs_skel Γ s (m + 1)]

theorem funsE_erase (γ : Den) : ∀ s : SigF, (s.funsE γ).erase = s.funsE γ.erase
  | .base _ | .large _ _ _ => rfl
  | .func _ _ _ s | .val _ _ _ s => by simp only [Den.erase, SigF.funsE]; rw [funsE_erase γ s]
  | .con _ s => by simp only [Den.erase, SigF.funsE]; rw [funsE_erase γ s]

/-- The skeleton of the types of an abstract module: they are used by its functors. -/
def SigF.consE : SigF → Den
  | .base _ | .large _ _ _ => .nil
  | .func _ _ _ s | .val _ _ _ s => s.consE
  | .con l s => .field l (.tc .int) s.consE

theorem cons_skel {own : Nat → Ty} : ∀ (s : SigF) (m : Nat), (s.consOf own m).erase = s.consE
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, m | .val _ _ _ s, m => cons_skel s m
  | .con _ s, m => by simp only [SigF.consOf, Den.erase, SigF.consE]; rw [cons_skel s (m + 1)]

theorem consE_erase : ∀ s : SigF, s.consE.erase = s.consE
  | .base _ | .large _ _ _ => rfl
  | .func _ _ _ s | .val _ _ _ s => consE_erase s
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
  | .large _ _ _ => False
  | .func _ a b s => (a.Scoped ∧ a.Parts) ∧ (b.Scoped ∧ b.Parts) ∧ s.Parts
  | .con _ s | .val _ _ _ s => s.Parts

def SigF.Deep (s : SigF) : Prop := s.Scoped ∧ s.Parts

theorem SigF.Parts.small : ∀ {s : SigF}, s.Parts → s.isLarge = false
  | .base _, _ => rfl
  | .func _ _ _ s, h => small (s := s) h.2.2
  | .con _ s, h | .val _ _ _ s, h => small (s := s) h

theorem SigF.Deep.isScoped {s : SigF} (h : s.Deep) : s.Scoped := h.1

theorem SigF.Deep.both {s : SigF} (h : s.Deep) : s.Scoped ∧ s.isLarge = false := ⟨h.1, h.2.small⟩

def ExpF.Deep : ExpF → Prop
  | .lam e => e.Deep
  | .app f e => f.Deep ∧ e.Deep
  | .ext e _ e' | .extP e _ e' => e.Deep ∧ e'.Deep
  | .drop e _ | .dot e _ | .low e => e.Deep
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

/-- Using a value with the skeleton `F` answers. -/
def UsedRun (A : Algo) (F : Den) : Prop := ∀ e γ a, F = .poly e γ a → HasRun A e γ

def UsedGives (F : Den) (R : Den → Prop) : Prop := ∀ (K : List Kind) (E d : Den), E.erase = F → Used K E d → R d.erase

theorem usedRun_other {F : Den} (h : ∀ e γ a, F ≠ .poly e γ a) : UsedRun A F := fun e γ a h' => absurd h' (h e γ a)

theorem usedGives_other {F : Den} (h : ∀ e γ a, F ≠ .poly e γ a) : UsedGives F (· = F) := fun K E d e hd => by
  rcases hd with ⟨_, _, _, rfl, _⟩ | ⟨_, rfl⟩
  · exact absurd e.symm (h _ _ _)
  · exact e

theorem usedGives_poly {e : ExpF} {γ a : Den} {R : Den → Prop} (h : Gives e γ R) : UsedGives (.poly e γ a) R := fun K E d e' hd => by
  rcases hd with ⟨_, _, _, rfl, hd⟩ | ⟨hn, _⟩
  · simp only [Den.erase, Den.poly.injEq] at e'
    obtain ⟨rfl, e', _⟩ := e'; exact h _ _ _ _ e' hd
  · cases E <;> first | exact absurd rfl (hn _ _ _) | cases e'

theorem useA_some {n : Nat} {U : Unks} {K : List Kind} {E : Den} {hE : E.PW U K} {hEl : E.Low n} (h : UsedRun A E.erase) : (useA A E hE hEl).isSome := by
  cases E with
  | poly e Γ₀ a => unfold useA; exact Ask.congr_some (AskR.thenA_some (h _ _ _ rfl _ _ _ _ _ _ rfl) fun _ _ _ _ _ _ => by split <;> rfl)
  | _ => rfl

theorem hasT_some {n : Nat} {U : Unks} {K : List Kind} {e : ExpF} {Γ : Den} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} (h : HasRun A e Γ.erase) : (hasT A e K Γ hΓ hΓl).isSome := by
  unfold hasT
  refine Ask.congr_some (AskR.thenA_some (h _ _ _ _ _ _ rfl) fun ms n₁ U₁ S₁ d _ => ?_)
  split
  · cases d <;> rfl
  · rfl

/-- The fields that `p` chooses have instances. -/
def LowRun (A : Algo) (p : Option String → Bool) : Den → Prop
  | .field l d b => (p (some l) → HasRun A (.low (.var 0)) (.bind d .nil)) ∧ LowRun A p b
  | _ => True

theorem lowA_some {p : Option String → Bool} : ∀ {b : Den} {n : Nat} {U : Unks} {K : List Kind} {r : Ty} {ls : List String} {h₁ : b.PW U K} {h₂ : b.Low n} {h₃ : PWF U K r (.row (b.labels ++ ls))}
    {h₄ : ∀ i ∈ r.unks, i < n} {h₅ : ∀ l ∈ b.labels, l ∉ ls}, LowRun A p b.erase → (lowA A p b r ls h₁ h₂ h₃ h₄ h₅).isSome
  | .nil, _, _, _, _, _, _, _, _, _, _, _ | .tail true, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .tail false, _, _, _, _, _, _, _, _, _, _, _ => by unfold lowA; split <;> rfl
  | .field l d b, _, _, _, _, _, _, _, _, _, _, h => by
    unfold lowA; split
    · next hp =>
      exact Ask.congr_some (AskT.next_some (lowA_some h.2) fun _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some (hasT_some (by simp only [Den.erase, Den.erase_fill]; exact h.1 hp)) fun _ _ _ _ _ _ _ _ => rfl))
    · exact Ask.congr_some (lowA_some h.2)
  | .sm _, _, _, _, _, _, _, _, _, _, _, _ | .tc _, _, _, _, _, _, _, _, _, _, _, _ | .mod _ _, _, _, _, _, _, _, _, _, _, _, _ | .fct _ _ _, _, _, _, _, _, _, _, _, _, _, _
  | .poly _ _ _, _, _, _, _, _, _, _, _, _, _, _ | .bind _ _, _, _, _, _, _, _, _, _, _, _, _ => rfl

theorem LowRun.mono {p p' : Option String → Bool} (h : ∀ l, p' l → p l) : ∀ {b : Den}, LowRun A p b → LowRun A p' b
  | .field l _ b, h' => ⟨fun hp => h'.1 (h _ hp), LowRun.mono (b := b) h h'.2⟩
  | .sm _, _ | .tc _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => trivial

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

theorem var_run {x : Nat} {γ : Den} (h : ∀ F, γ.get x = some F → UsedRun A F) : HasRun A.next (.var x) γ := fun K n U Γ h₁ h₂ e => by
  show (varA A x Γ h₁ h₂).isSome
  unfold varA; split
  · rfl
  · next E hE =>
    dsimp only
    rw [AskR.congr_eq]
    exact AskR.plain_some (useA_some (h _ (by rw [← e, Den.erase_get, hE]; rfl)))

theorem var_gives {x : Nat} {γ : Den} {R : Den → Prop} (h : ∀ F, γ.get x = some F → UsedGives F R) : Gives (.var x) γ R := fun K Γ ns d e ht => by
  obtain ⟨_, E, h₁, h₂⟩ := has_iff.mp ht
  exact h E.erase (by rw [← e, Den.erase_get, h₁]; rfl) K E d rfl h₂

theorem pick_some {n : Nat} {U : Unks} {K : List Kind} {l : String} {b : Den} {r : Ty} {o : Option Den} {ho : b.look l = o} {hb : b.PW U K} {hbl : b.Low n} {hr : PWF U K r (.row b.labels)} {hrl : ∀ i ∈ r.unks, i < n}
    (h : ∀ F, o = some F → UsedRun A F.erase) : (pickA A l b r o ho hb hbl hr hrl).isSome := by
  cases o with
  | some F => exact Ask.congr_some (useA_some (h F rfl))
  | none => exact Ask.congr_some (Ask.look_some fun _ _ _ _ _ _ _ _ => rfl)

theorem dot_run {e : ExpF} {l : String} {γ δ : Den} (hr : HasRun A e γ) (hg : Gives e γ (· = δ)) (h : ∀ F, δ.bigOf.look l = some F → UsedRun A F) : HasRun A.next (.dot e l) γ := fun K n U Γ h₁ h₂ e' => by
  show (dotA A _ _ Γ h₁ h₂).isSome
  unfold dotA
  rw [AskR.congr_eq]
  refine AskR.plain_some (module_some e' hr hg fun _ _ _ _ _ _ _ _ em => Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => Ask.congr_some (pick_some fun F hF => h _ ?_)))
  have := congrArg (Option.map Den.erase) hF
  rwa [← Den.erase_look, Den.erase_bigOf, Den.erase_fill, em] at this

theorem dot_gives {e : ExpF} {l : String} {γ δ : Den} {R : Den → Prop} (hg : Gives e γ (· = δ)) (h : ∀ F, δ.bigOf.look l = some F → UsedGives F R) (h₀ : δ.bigOf.look l = none → R (.sm .int)) :
    Gives (.dot e l) γ R := fun K Γ ns d e' ht => by
  obtain ⟨_, m, r, big, _, h₁, hm, hw, hd⟩ := has_iff.mp ht
  have em := hg _ _ _ _ e' h₁
  simp only at em
  have eb : δ.bigOf.look l = (big.look l).map Den.erase := by rw [← em, ← Den.erase_bigOf, ← IsMod.big hm, Den.erase_look]
  rcases hd with ⟨t, hl, rfl⟩ | ⟨E, hE, hd⟩
  · refine h₀ ?_
    rw [eb]
    cases h' : big.look l with
    | none => rfl
    | some F =>
      have := look_of_WF ((Den.IsMod.wf hm).mp hw).1 (Den.mem_labels.mp (by rw [h']; rfl))
      rw [this] at hl; cases hl
  · exact h E.erase (by rw [eb, hE]; rfl) K E d rfl hd

theorem low_run {e : ExpF} {γ : Den} (hr : HasRun A e γ) (hg : Gives e γ fun δ => LowRun A (fun _ => true) δ.bigOf) : HasRun A.next (.low e) γ := fun K n U Γ h₁ h₂ e' => by
  show (lowEA A _ Γ h₁ h₂).isSome
  unfold lowEA; dsimp only
  rw [AskR.congr_eq]
  refine AskR.plain_some (module_some e' hr hg fun _ _ _ m _ _ _ _ hm => ?_)
  cases m with
  | mod r b => exact Ask.congr_some (AskT.next_some (lowA_some hm) fun _ _ _ _ _ _ _ _ => rfl)
  | _ => rfl

theorem low_gives {e : ExpF} {γ : Den} : Gives (.low e) γ (· = .sm .int) := fun K Γ ns d _ ht => by
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := has_iff.mp ht; rfl

theorem freshL_some {K : List Kind} : ∀ {j n : Nat} {U : Unks}, (freshL K j (n := n) (U := U)).isSome
  | 0, _, _ => rfl
  | j + 1, _, _ => by unfold freshL; exact Ask.congr_some (Ask.fresh_some fun _ _ _ _ _ _ _ _ => Ask.list_some freshL_some fun _ _ _ _ _ _ _ => rfl)

theorem anyV_run {j : Nat} {w : WTy} (γ : Den) : HasRun A.next (.anyV j w) γ := fun K n U Γ h₁ h₂ _ => by
  show (anyVA j w Γ h₁ h₂).isSome
  unfold anyVA
  rw [AskR.congr_eq]
  exact AskR.plain_some (Ask.list_some freshL_some fun _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some (resolve_some _) fun _ _ _ _ _ _ _ _ => rfl))

theorem anyV_gives {j : Nat} {w : WTy} {γ : Den} : Gives (.anyV j w) γ (· = .sm .int) := fun K Γ ns d _ ht => by
  obtain ⟨_, _, _, _, _, rfl, _⟩ := has_iff.mp ht; rfl

theorem call_some {F a : Den} {n : Nat} {U : Unks} {K : List Kind} {hF : F.PW U K} {hFl : F.Low n} {ha : a.PW U K} {hal : a.Low n}
    (h : ∀ s e γ, F.erase = .fct s e γ → (s.Scoped ∧ s.isLarge = false) ∧ MatRun A s (· = a.erase) ∧ HasRun A e (bodyE s γ)) : (callA A F a hF hFl ha hal).isSome := by
  cases F with
  | fct s e Γ =>
    obtain ⟨⟨hsc, hsm⟩, hm, hb⟩ := h s e _ rfl
    unfold callA; dsimp only
    rw [dite_eq_left hsc, dite_eq_left (show s.Ok a.bigOf from fun h => by rw [hsm] at h; cases h), Option.isSome_map]
    have e₀ : s.at a.bigOf = s := at_small hsm _
    have hm : MatRun A (s.at a.bigOf) (· = a.erase) := by rw [e₀]; exact hm
    have hb : HasRun A e (bodyE (s.at a.bigOf) Γ.erase) := by rw [e₀]; exact hb
    have hsm' : (s.at a.bigOf).isLarge = false := by rw [e₀]; exact hsm
    refine AskR.list_some (hm _ _ _ _ _ _ _ _ _ _ rfl) fun n₁ U₁ S₁ L _ hS₁ _ => ?_
    obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := s.at a.bigOf) (hs := SigF.wide_WF hF.1) (hsc := scoped_wide hsc _) (Γ := Γ.fillIn S₁) (hΓ := Den.sub_PW hS₁ (inside_PW hF.2) hFl) (hΓl := Den.sub_low hS₁ hFl)
      (β := (s.others a.bigOf).fillIn S₁) (hβ := Den.sub_PW hS₁ (inside_PW (others_PW (bigOf_PW ha))) (others_low (bigOf_low hal))) (hβl := Den.sub_low hS₁ (others_low (bigOf_low hal))))
    rw [e']
    rw [Option.bind_some]
    rw [AskR.congr_eq]
    refine AskR.after_some fun n₂ U₂ S₂ p hp => ?_
    rw [AskR.congr_eq]
    refine AskR.andThen_some (hb _ _ _ _ _ _ ?_) fun _ _ _ _ _ _ => rfl
    obtain ⟨θ, θ', _, _, hself⟩ := hp.sat
    have := self_erase (self_small hsm' hself)
    rw [Den.erase_fill] at this
    simp only [Den.erase, bodyE, Den.erase_fill, this]
    rw [selfE_congr (show ((Γ.fillIn S₁).fillIn θ).erase = Γ.erase.erase by rw [Den.erase_fill, Den.erase_fill, Den.erase_erase])]
  | _ => rfl

theorem call_gives {F a d : Den} {K ns : List Kind} {s : SigF} {e : ExpF} {γ : Den} {R : Den → Prop} (hsm : s.isLarge = false) (h : Call Typing F K a ns d) (hF : F.erase = .fct s e γ) (hb : Gives e (bodyE s γ) R) : R d.erase := by
  obtain ⟨_, _, Γ, rfl, _⟩ := id h
  simp only [Den.erase, Den.fct.injEq] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  obtain ⟨own, p, b, _, hp, h', rfl⟩ := (call_small hsm).mp h
  rw [Den.erase_subst]
  exact hb _ _ _ _ (by simp only [Den.erase, bodyE, self_erase hp]; rw [selfE_congr (Den.erase_erase Γ).symm]) h'

/-- A functor field can be checked: `F` is called with an `X : a`, and the result matches `b`. -/
def FieldRun (A : Algo) (a b : SigF) (F : Den) : Prop :=
  ∀ s e γ, F = .fct s e γ → (s.Scoped ∧ s.isLarge = false) ∧ MatRun A s (fun p => ∃ γ, p = selfE a γ) ∧ HasRun A e (bodyE s γ) ∧ ∃ R, Gives e (bodyE s γ) R ∧ MatRun A b R

/-- `P` is about the skeleton of the whole module. -/
def FunsRun (A : Algo) (s : SigF) (P : Den → Prop) : Prop :=
  ∀ (K : List Kind) (n : Nat) (U : Unks) (Γ m big : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n) (h₃ : m.PW U K) (h₄ : m.Low n) (h₅ : big.PW U K) (h₆ : big.Low n), P m.erase → big.erase = m.erase.bigOf →
    (funsA A s Γ m big h₁ h₂ h₃ h₄ h₅ h₆).isSome

theorem funs_base {s : Sig} {P : Den → Prop} : FunsRun A (.base s) P := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem funsRun_con {l : String} {s : SigF} {P : Den → Prop} (hs : FunsRun A s P) : FunsRun A (.con l s) P := fun K n U Γ m big h₁ h₂ h₃ h₄ h₅ h₆ h h' => by
  unfold funsA; exact hs K n U Γ m big h₁ h₂ h₃ h₄ h₅ h₆ h h'

theorem funsRun_val {l : String} {j : Nat} {w : WTy} {s : SigF} {P : Den → Prop} (hs : FunsRun A s P) (h : ∀ α, P α → HasRun A (.low (.dot (.var 0) l)) (.bind α .nil)) : FunsRun A (.val l j w s) P :=
  fun K n U Γ m big h₁ h₂ h₃ h₄ h₅ h₆ hP hb => by
    unfold funsA; dsimp only
    exact Ask.congr_some (Ask.check_some (Ask.congr_some (AskT.next_some (hasT_some (h _ hP)) fun _ _ _ _ _ _ _ _ => Ask.congr_some is_some)) fun _ _ _ _ _ =>
      Ask.congr_some (hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill]; exact hP) (by rw [Den.erase_fill, Den.erase_fill]; exact hb)))

theorem funs_func {l : String} {a b s : SigF} {P : Den → Prop} (ha : a.Scoped) (hb : b.Scoped) (hs : FunsRun A s P) (h : ∀ α, P α → ∀ F, α.bigOf.look l = some F → FieldRun A a b F) :
    FunsRun A (.func l a b s) P := by
  intro K n U Γ m₀ big hΓ hΓl hm₀ hml₀ hbig hbl hP hbm
  unfold funsA; split
  · rfl
  · next F hF =>
    have hf := h _ hP F.erase (by rw [← hbm, Den.erase_look, hF]; rfl)
    split
    · next hab =>
      rw [dite_eq_left ⟨ha, hb⟩]
      refine Ask.congr_some (Ask.check_some ?_ fun _ _ _ _ _ => Ask.congr_some (hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill]; exact hP) (by rw [Den.erase_fill, Den.erase_fill]; exact hbm)))
      obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := a) (hs := hab.1) (hsc := ha) (Γ := Γ) (hΓ := hΓ) (hΓl := hΓl) (β := .tail false) (hβ := trivial) (hβl := trivial))
      rw [e']
      refine Ask.congr_some (Ask.after_some fun n₁ U₁ S₁ p hp => Ask.congr_some (AskR.thenA_some (call_some fun s' e γ eF => ?_) fun ms n₂ U₂ S₂ d hd =>
        ?_))
      · obtain ⟨h₁, h₂, h₃, _⟩ := hf s' e γ (by rw [← eF, Den.erase_fill])
        refine ⟨h₁, fun hs K n U Γ' a' h₁' h₂' h₃' h₄' ea => h₂ hs K n U Γ' a' h₁' h₂' h₃' h₄' ?_, h₃⟩
        obtain ⟨_, _, _, _, hself⟩ := hp.sat
        have := self_erase hself
        rw [Den.erase_fill] at this
        exact ⟨_, ea.trans this⟩
      · dsimp only; split
        · refine Ask.congr_some (Ask.list_some ?_ fun _ _ _ _ _ _ _ => rfl)
          obtain ⟨_, _, _, _, hc⟩ := hd.sat
          have hc' := hc
          obtain ⟨s', e, Γ', eF, _⟩ := hc'
          have eF' : F.erase = .fct s' e Γ'.erase := by have := congrArg Den.erase eF; rwa [Den.erase_fill, Den.erase_fill] at this
          obtain ⟨⟨_, hsm⟩, _, _, R, hR, hm⟩ := hf _ _ _ eF'
          refine hm _ _ _ _ _ _ _ _ _ _ ?_
          have := call_gives hsm hc (congrArg Den.erase eF) hR
          rwa [Den.erase_fill] at this
        · rfl
    · rfl

theorem mat_of_funs {s : SigF} {P : Den → Prop} (h : FunsRun A s P) (hl : ∀ α, P α → LowRun A s.lows α.bigOf) : MatRun A.next s P := by
  intro hs K n U Γ a h₁ h₂ h₃ h₄ hP
  show (matStep A s hs Γ a h₁ h₂ h₃ h₄).isSome
  unfold matStep; split
  · rfl
  dsimp only
  refine Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some (lowA_some (by rw [Den.erase_bigOf, Den.erase_fill]; exact hl _ hP)) fun _ _ _ _ _ _ _ _ =>
    Ask.congr_some ?_))
  unfold matRest
  exact Ask.list_some match_some fun _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some
    (h _ _ _ _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill, Den.erase_fill, Den.erase_fill]; exact hP) (Den.erase_bigOf _)) fun _ _ _ _ _ => rfl)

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
  | .base _ | .large _ _ _ => 1
  | .func _ a b s => a.size + b.size + s.size + 1
  | .con _ s | .val _ _ _ s => s.size + 1

/-- Fields of an abstract module have instances, or none, after a few rounds. -/
theorem abs_low {A : Algo} {p : Option String → Bool} : ∀ (s : SigF) (γ : Den), LowRun A.next.next.next p (s.funsE γ)
  | .base _, _ | .large _ _ _, _ => trivial
  | .func l a b s, γ => ⟨fun _ => low_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact usedRun_other fun _ _ _ h => by cases h) (var_gives (x := 0) fun F h => by
      obtain rfl := Option.some.inj h; exact fun K E d e hd => by rw [usedGives_other (fun _ _ _ h => by cases h) K E d e hd]; trivial), abs_low s γ⟩
  | .con l s, γ => ⟨fun _ => low_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact usedRun_other fun _ _ _ h => by cases h) (var_gives (x := 0) fun F h => by
      obtain rfl := Option.some.inj h; exact fun K E d e hd => by rw [usedGives_other (fun _ _ _ h => by cases h) K E d e hd]; trivial), abs_low s γ⟩
  | .val l n w s, γ => ⟨fun _ => low_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact fun _ _ _ h => by cases h; exact anyV_run _) (var_gives (x := 0) fun F h => by
      obtain rfl := Option.some.inj h; exact fun K E d e hd => by rw [usedGives_poly anyV_gives K E d e hd]; trivial), abs_low s γ⟩

theorem selfE_poly (s : SigF) (γ : Den) : ∀ e γ₀ a, selfE s γ ≠ .poly e γ₀ a := fun e γ₀ a h => by
  unfold selfE at h
  generalize SigF.funsE _ s = b at h
  cases b <;> cases h

theorem abs_look {l : String} {γ F : Den} : ∀ {s : SigF}, (s.funsE γ).look l = some F → F = .tc .int ∨ (∃ n w, F = .poly (.anyV n w) γ .nil) ∨ ∃ a b, F = .fct a (.any b) γ
  | .func l' a b s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; exact .inr (.inr ⟨a, b, h.symm⟩)
    · simp only [SigF.funsE, Den.look, e, ite_false] at h; exact abs_look (s := s) h
  | .con l' s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; exact .inl h.symm
    · simp only [SigF.funsE, Den.look, e, ite_false] at h; exact abs_look (s := s) h
  | .val l' n w s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; exact .inr (.inl ⟨n, w, h.symm⟩)
    · simp only [SigF.funsE, Den.look, e, ite_false] at h; exact abs_look (s := s) h
  | .base _, h | .large _ _ _, h => by cases h

theorem abs_val {A : Algo} {l : String} (s : SigF) (γ : Den) : HasRun A.next.next.next (.low (.dot (.var 0) l)) (.bind (selfE s γ) .nil) := by
  obtain ⟨γ', hb⟩ := selfE_big s γ
  have g₀ : Gives (.var 0) (.bind (selfE s γ) .nil) (· = selfE s γ) := var_gives fun F h => by obtain rfl := Option.some.inj h; exact usedGives_other (selfE_poly s γ)
  refine low_run (dot_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact usedRun_other (selfE_poly s γ)) g₀ fun F h => ?_) (dot_gives g₀ (fun F h => ?_) fun _ => trivial)
  · rw [hb] at h
    rcases abs_look h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact usedRun_other fun _ _ _ h => by cases h
    · exact fun _ _ _ h => by cases h; exact anyV_run _
    · exact usedRun_other fun _ _ _ h => by cases h
  · rw [hb] at h
    rcases abs_look h with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact fun K E d e hd => by rw [usedGives_other (fun _ _ _ h => by cases h) K E d e hd]; trivial
    · exact fun K E d e hd => by rw [usedGives_poly anyV_gives K E d e hd]; trivial
    · exact fun K E d e hd => by rw [usedGives_other (fun _ _ _ h => by cases h) K E d e hd]; trivial

theorem Ev.three {P : Algo → Prop} (h : ∀ A : Algo, P A.next.next.next) : Ev P :=
  ((Ev.of (P := fun _ => True) fun _ => trivial).next (Q := fun A => ∃ B : Algo, A = B.next) fun A _ => ⟨A, rfl⟩).next (Q := fun A => ∃ B : Algo, A = B.next.next) (fun A ⟨B, e⟩ => ⟨B, by rw [e]⟩) |>.next
    fun A ⟨B, e⟩ => by rw [e]; exact h B

theorem funs_look {l : String} {γ F : Den} : ∀ {s : SigF}, s.Parts → (s.funsE γ).look l = some F →
    (∀ s e γ, F ≠ .fct s e γ) ∨ ∃ a b, F = .fct a (.any b) γ ∧ a.Deep ∧ b.Deep ∧ a.size < s.size ∧ b.size < s.size
  | .func l' a b s, hd, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h
      exact .inr ⟨a, b, h.symm, hd.1, hd.2.1, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
    · simp only [SigF.funsE, Den.look, e, ite_false] at h
      exact (funs_look (s := s) hd.2.2 h).imp id fun ⟨a', b', h₁, h₂, h₃, h₄, h₅⟩ => ⟨a', b', h₁, h₂, h₃, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
  | .con l' s, hd, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; subst h; exact .inl fun _ _ _ h => by cases h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h
      exact (funs_look (s := s) hd h).imp id fun ⟨a', b', h₁, h₂, h₃, h₄, h₅⟩ => ⟨a', b', h₁, h₂, h₃, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
  | .val l' _ _ s, hd, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; subst h; exact .inl fun _ _ _ h => by cases h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h
      exact (funs_look (s := s) hd h).imp id fun ⟨a', b', h₁, h₂, h₃, h₄, h₅⟩ => ⟨a', b', h₁, h₂, h₃, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
  | .base _, _, h | .large _ _ _, _, h => by cases h

theorem funs_look_all {l : String} {a b : SigF} {γ γ' : Den} : ∀ s : SigF, (s.funsE γ).look l = some (.fct a (.any b) γ) → (s.funsE γ').look l = some (.fct a (.any b) γ')
  | .base _, h | .large _ _ _, h => by cases h
  | .func l' a₁ b₁ s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq, Den.fct.injEq, ExpF.any.injEq] at h ⊢; simp [h]
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h
  | .con l' s, h => by
    by_cases e : l = l'
    · simp [SigF.funsE, Den.look, e] at h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h
  | .val l' _ _ s, h => by
    by_cases e : l = l'
    · simp [SigF.funsE, Den.look, e] at h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h

/-- Two abstract modules: both signatures get smaller. -/
theorem self_match : ∀ (m : Nat) (s s' : SigF), s.size + s'.size ≤ m → s.Deep → s'.Deep → Ev fun A => MatRun A s fun a => ∃ γ, a = selfE s' γ
  | 0, s, _, h, _, _ => by cases s <;> simp only [SigF.size] at h <;> omega
  | m + 1, s, s', hm, hs, hs' => by
    -- the functor fields one by one
    have fields : ∀ t : SigF, t.size ≤ s.size → t.Parts → Ev fun A => FunsRun A t fun α => ∃ γ, α = selfE s' γ := by
      intro t
      induction t with
      | base g => exact fun _ _ => .of fun A => funs_base
      | large _ _ _ => exact fun _ h => h.elim
      | con l t iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        exact (iht (by omega) hd).mp fun _ => funsRun_con
      | val l n w t iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        exact ((iht (by omega) hd).and (Ev.three (P := fun A => ∀ γ, HasRun A (.low (.dot (.var 0) l)) (.bind (selfE s' γ) .nil)) fun A γ => abs_val s' γ)).mp fun _ ⟨h₁, h₂⟩ => funsRun_val h₁ fun α ⟨γ, e⟩ => e ▸ h₂ γ
      | func l a b t _ _ iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        have h₁ := iht (by omega) hd.2.2
        -- what `l` may be in `s'`
        have h₂ : Ev fun A => ∀ α, (∃ γ, α = selfE s' γ) → ∀ F, α.bigOf.look l = some F → FieldRun A a b F := by
          by_cases hl : ∃ a' b', (∀ γ, (s'.funsE γ).look l = some (.fct a' (.any b') γ)) ∧ a'.Deep ∧ b'.Deep ∧ a'.size < s'.size ∧ b'.size < s'.size
          · obtain ⟨a', b', hl, ha', hb', h₃, h₄⟩ := hl
            have r₁ := self_match m a' a (by omega) ha' hd.1
            have r₂ := self_match m b b' (by omega) hd.2.1 hb'
            have r₃ : Ev fun A => ∀ γ, HasRun A (.any b') γ := (Ev.of (P := fun _ => True) fun _ => trivial).next fun A _ γ => any_run hb'.isScoped γ
            refine ((r₁.and r₂).and r₃).mp fun A ⟨⟨r₁, r₂⟩, r₃⟩ => ?_
            rintro α ⟨γ₁, rfl⟩ F hF s₀ e₀ γ₀ rfl
            obtain ⟨γ, hb⟩ := selfE_big s' γ₁
            rw [hb, hl γ] at hF; cases hF
            refine ⟨ha'.both, r₁, r₃ _, (· = selfE b' _), any_gives, fun hs K n U Γ d h₁ h₂ h₃ h₄ e => r₂ hs K n U Γ d h₁ h₂ h₃ h₄ ⟨_, e⟩⟩
          · refine .of fun A => ?_
            rintro α ⟨γ₁, rfl⟩ F hF
            obtain ⟨γ, hb⟩ := selfE_big s' γ₁
            rw [hb] at hF
            obtain hn | ⟨a', b', rfl, ha', hb', h₃, h₄⟩ := funs_look hs'.2 hF
            · exact fun _ _ _ h => absurd h (hn _ _ _)
            exact absurd ⟨a', b', fun γ' => funs_look_all s' hF, ha', hb', h₃, h₄⟩ hl
        exact (h₁.and h₂).mp fun A ⟨h₁, h₂⟩ => funs_func hd.1.1 hd.2.1.1 h₁ h₂
    exact ((fields s (Nat.le_refl _) hs.2).and (Ev.three (P := fun A => ∀ γ, LowRun A s.lows (s'.funsE γ)) fun A γ' => abs_low s' γ')).next fun A ⟨h, h'⟩ => mat_of_funs h fun α ⟨γ, e⟩ => by
      obtain ⟨γ', hb⟩ := selfE_big s' γ
      rw [e, hb]; exact h' γ'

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
  | .sm _, _, h | .tc _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem Fine.without {l : String} : ∀ {b : Den}, Fine b → Fine (b.without l)
  | .field l' d b, h => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.without, e, ite_true]; exact hb
      · simp only [Den.without, e, ite_false]; exact .field _ hd (Fine.without hb)
  | .sm _, h | .tc _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

theorem Fine.get {F : Den} : ∀ {Γ : Den} {x : Nat}, Fine Γ → Γ.get x = some F → Fine F
  | .bind _ _, 0, h, h' => by cases h'; cases h with | bind h _ => exact h
  | .bind _ Γ, x + 1, h, h' => by cases h with | bind _ h => exact Fine.get (Γ := Γ) (x := x) h h'
  | .sm _, _, _, h | .tc _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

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
  | .base _ | .large _ _ _ => .nil
  | .func _ _ _ s | .val _ _ _ s => cons_good s
  | .con l s => .field l (.tc _) (cons_good s)

theorem anyV_term {n : Nat} {w : WTy} (γ : Den) : Term (.anyV n w) γ (.sm .int) := ⟨(Ev.of (P := fun _ => True) fun _ => trivial).next fun _ _ => anyV_run γ, anyV_gives⟩

theorem funs_good : ∀ {s : SigF}, s.Parts → ∀ γ, Fine (s.funsE γ)
  | .base _, _, _ => .nil
  | .con l s, h, γ => .field l (.tc _) (funs_good (s := s) h γ)
  | .val l _ _ s, h, γ => .field l (.poly (anyV_term γ) (.sm _) .nil) (funs_good (s := s) h γ)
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

/-! ## Names, fields and instances -/

theorem fine_used {F : Den} (h : Fine F) : ∃ δ, Fine δ ∧ (Ev fun A => UsedRun A F) ∧ UsedGives F (· = δ) := by
  have other : (∀ e γ a, F ≠ .poly e γ a) → ∃ δ, Fine δ ∧ (Ev fun A => UsedRun A F) ∧ UsedGives F (· = δ) := fun hn => ⟨F, h, .of fun _ => usedRun_other hn, usedGives_other hn⟩
  cases h with
  | poly ht hδ _ => exact ⟨_, hδ, ht.1.mp fun A h _ _ _ e => (by cases e; exact h), usedGives_poly ht.2⟩
  | _ => exact other fun _ _ _ h => by cases h

theorem var_term {γ : Den} (x : Nat) (hγ : Fine γ) : ∃ δ, Term (.var x) γ δ ∧ Fine δ := by
  cases hx : γ.get x with
  | none => exact ⟨.nil, ⟨(Ev.of (P := fun _ => True) fun _ => trivial).next fun _ _ => var_run fun F h => (by rw [hx] at h; cases h), var_gives fun F h => (by rw [hx] at h; cases h)⟩, .nil⟩
  | some F =>
    obtain ⟨δ, hδ, h₁, h₂⟩ := fine_used (hγ.get hx)
    exact ⟨δ, ⟨h₁.next fun _ h => var_run fun F' h' => (by rw [hx] at h'; cases h'; exact h), var_gives fun F' h' => (by rw [hx] at h'; cases h'; exact h₂)⟩, hδ⟩

theorem dot_term {γ : Den} {l : String} {e : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.dot e l) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  cases hx : δ.bigOf.look l with
  | none => exact ⟨.sm .int, ⟨ht.1.next fun _ h => dot_run h ht.2 fun F h => (by rw [hx] at h; cases h), dot_gives ht.2 (fun F h => (by rw [hx] at h; cases h)) fun _ => rfl⟩, .sm _⟩
  | some F =>
    obtain ⟨δ', hδ', h₁, h₂⟩ := fine_used (hδ.bigOf.look hx)
    exact ⟨δ', ⟨(ht.1.and h₁).next fun _ ⟨h, h'⟩ => dot_run h ht.2 fun F' e => (by rw [hx] at e; cases e; exact h'),
      dot_gives ht.2 (fun F' e => (by rw [hx] at e; cases e; exact h₂)) fun e => (by rw [hx] at e; cases e)⟩, hδ'⟩

theorem low_name {δ δ₁ : Den} (hr : Ev fun A => UsedRun A δ) (hg : UsedGives δ (· = δ₁)) (hq : Ev fun A => LowRun A (fun _ => true) δ₁.bigOf) : Ev fun A => HasRun A (.low (.var 0)) (.bind δ .nil) :=
  ((hr.next (Q := fun A => HasRun A (.var 0) (.bind δ .nil)) fun A h => var_run fun F e => by obtain rfl := Option.some.inj e; exact h).and hq).next fun A ⟨h₁, h₂⟩ => low_run h₁ fun K Γ ns d e h => by
    have := var_gives (x := 0) (γ := .bind δ .nil) (R := (· = δ₁)) (fun F e => by obtain rfl := Option.some.inj e; exact hg) K Γ ns d e h
    simp only at this
    rw [this]; exact h₂

/-- The fields of good modules have instances: here, matching asks for the types of values again. -/
theorem fine_low {δ : Den} (h : Fine δ) : (Ev fun A => LowRun A (fun _ => true) δ) ∧ (Ev fun A => LowRun A (fun _ => true) δ.bigOf) ∧ Ev fun A => HasRun A (.low (.var 0)) (.bind δ .nil) := by
  have triv : ∀ {d : Den}, (∀ A, LowRun A (fun _ => true) d) → Ev fun A => LowRun A (fun _ => true) d := fun h => .of h
  have name : ∀ {d : Den}, (∀ e γ a, d ≠ .poly e γ a) → (Ev fun A => LowRun A (fun _ => true) d.bigOf) → Ev fun A => HasRun A (.low (.var 0)) (.bind d .nil) := fun hn hq =>
    low_name (.of fun _ => usedRun_other hn) (usedGives_other hn) hq
  induction h with
  | mod r hb ih => exact ⟨triv fun _ => trivial, ih.1, name (fun _ _ _ h => by cases h) ih.1⟩
  | field l hd hb ihd ihb => exact ⟨(ihd.2.2.and ihb.1).mp fun _ ⟨h, h'⟩ => ⟨fun _ => h, h'⟩, triv fun _ => trivial, name (fun _ _ _ h => by cases h) (triv fun _ => trivial)⟩
  | poly ht _ _ ih _ => exact ⟨triv fun _ => trivial, triv fun _ => trivial, low_name (ht.1.mp fun A h _ _ _ e => by cases e; exact h) (usedGives_poly ht.2) ih.2.1⟩
  | _ => exact ⟨triv fun _ => trivial, triv fun _ => trivial, name (fun _ _ _ h => by cases h) (triv fun _ => trivial)⟩

theorem low_term {γ : Den} {e : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.low e) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  exact ⟨.sm .int, ⟨(ht.1.and (fine_low hδ).2.1).next fun _ ⟨h, h'⟩ => low_run h fun K Γ ns d e h => (by rw [show d.erase = δ from ht.2 K Γ ns d e h]; exact h'), low_gives⟩, .sm _⟩

/-! ## Matching good modules -/

theorem mat_of_good {s : SigF} {α : Den} (hα : Fine α) (h : Ev fun A => FunsRun A s (· = α)) : Ev fun A => MatRun A s (· = α) :=
  (h.and (fine_low hα).2.1).next fun _ ⟨h, h'⟩ => mat_of_funs h fun α' e => by
    subst e; exact h'.mono fun _ _ => rfl

theorem good_funs : ∀ (s : SigF), s.Parts → ∀ α, Fine α → Ev fun A => FunsRun A s (· = α)
  | .base _, _, _, _ => .of fun _ => funs_base
  | .con _ s, hd, α, hα => (good_funs s hd α hα).mp fun _ => funsRun_con
  | .val l _ _ s, hd, α, hα => by
    obtain ⟨_, ht, _⟩ := low_term (dot_term (l := l) (var_term 0 (.bind hα .nil)))
    exact ((good_funs s hd α hα).and ht.1).mp fun _ ⟨h, h'⟩ => funsRun_val h fun α' e => by subst e; exact h'
  | .func l a b s, hd, α, hα => by
    have h₁ := good_funs s hd.2.2 α hα
    have h₂ : Ev fun A => ∀ α', α' = α → ∀ F, α'.bigOf.look l = some F → FieldRun A a b F := by
      cases hF : α.bigOf.look l with
      | none => exact .of fun A α' e F h => by rw [e, hF] at h; cases h
      | some F =>
        have hg := hα.bigOf.look hF
        cases hg with
        | @fct s₀ e₀ γ₀ δ hs₀ ht hδ =>
          have r₁ := self_match _ s₀ a (Nat.le_refl _) hs₀ hd.1
          have r₂ : Ev fun A => MatRun A b (· = δ) := mat_of_good hδ (good_funs b hd.2.1.2 δ hδ)
          refine ((r₁.and r₂).and ht.1).mp fun A ⟨⟨r₁, r₂⟩, r₃⟩ => ?_
          rintro α' rfl F' hF' s' e' γ' rfl
          rw [hF] at hF'; cases hF'
          exact ⟨hs₀.both, r₁, r₃, (· = δ), ht.2, r₂⟩
        | _ =>
          refine .of fun A α' e F' h s' e' γ' h' => ?_
          rw [e, hF, h'] at h; cases h
    exact (h₁.and h₂).mp fun A ⟨h₁, h₂⟩ => funs_func hd.1.1 hd.2.1.1 h₁ h₂

theorem good_mat {s : SigF} (hs : s.Deep) {α : Den} (hα : Fine α) : Ev fun A => MatRun A s (· = α) := mat_of_good hα (good_funs s hs.2 α hα)

/-! ## Every expression -/

section
variable {A : Algo}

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
  | .sm _, h, _ | .tc _, h, _ | .mod _ _, h, _ | .fct _ _ _, h, _ | .nil, h, _ | .tail _, h, _ | .bind _ _, h, _ | .field _ _ _, h, _ => by cases h

section
variable {γ : Den}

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
  have ⟨β, hβ, hrun, hgive⟩ : ∃ β, Fine β ∧ (Ev fun A => ∀ s e₀ γ₀, δ = .fct s e₀ γ₀ → (s.Scoped ∧ s.isLarge = false) ∧ MatRun A s (· = α) ∧ HasRun A e₀ (bodyE s γ₀)) ∧
      (∀ s e₀ γ₀, δ = .fct s e₀ γ₀ → s.isLarge = false ∧ Gives e₀ (bodyE s γ₀) (· = β)) ∧ ((∀ s e₀ γ₀, δ ≠ .fct s e₀ γ₀) → β = .sm .int) := by
    cases hδ with
    | @fct s e₀ γ₀ β hs ht hβ =>
      exact ⟨β, hβ, ((good_mat hs hα).and ht.1).mp fun A ⟨h₁, h₂⟩ _ _ _ e => (by cases e; exact ⟨hs.both, h₁, h₂⟩), fun _ _ _ e => (by cases e; exact ⟨hs.2.small, ht.2⟩), fun h => absurd rfl (h _ _ _)⟩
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
      exact call_gives (hgive.1 _ _ _ this.symm).1 hc rfl (hgive.1 _ _ _ this.symm).2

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

theorem extP_term {l : String} {e e' : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) (he' : ∃ δ, Term e' γ δ ∧ Fine δ) : ∃ δ, Term (.extP e l e') γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  obtain ⟨α, ht', hα⟩ := he'
  refine ⟨.mod .int (.field l (.poly e' γ α) δ.bigOf), ⟨(ht.1.and ht'.1).next fun A ⟨hr, hr'⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, .mod _ (.field l (.poly ht' hα hα) hδ.bigOf)⟩
  · show (extPA A _ _ _ Γ h₁ h₂).isSome
    unfold extPA; split
    · dsimp only
      rw [AskR.congr_eq]
      refine AskR.plain_some (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => ?_))
      split
      · rfl
      · refine Ask.congr_some (AskR.thenA_some (hr' _ _ _ _ _ _ (by simp only [Den.erase_fill, e])) fun _ _ _ _ _ _ => ?_)
        split <;> rfl
    · rfl
  · obtain ⟨_, _, m, r, big, a, _, h, hm, _, _, _, h', hd⟩ := has_iff.mp h
    have em := ht.2 _ _ _ _ e h
    have ea := ht'.2 _ _ _ _ e h'
    simp only at em ea
    rw [isMod_iff.mp hd, ← em, ← ea, ← Den.erase_bigOf, ← IsMod.big hm]
    simp only [mkMod, Den.erase, e]

theorem seal_term {s : SigF} {e : ExpF} (hs : s.Deep) (he : ∃ δ, Term e γ δ ∧ Fine δ) : ∃ δ, Term (.seal e s) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨selfE s γ, ⟨(ht.1.and (good_mat hs hδ)).next fun A ⟨hr, hm⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, self_good hs γ⟩
  · show (sealA A _ _ Γ h₁ h₂).isSome
    unfold sealA; split
    · rw [dite_eq_left hs.isScoped, AskR.congr_eq]
      exact AskR.const_some (O := HasShape K) (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ em => by
        dsimp only; split
        · exact Ask.congr_some (Ask.list_some (hm _ _ _ _ _ _ _ _ _ _ em) fun _ _ _ _ _ _ _ => Ask.congr_some self_some)
        · rfl)
    · rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := has_iff.mp h
    rw [self_erase h, ← e]; exact selfE_congr (Den.erase_erase Γ).symm

theorem fn_term {s : SigF} {e : ExpF} (hs : s.Deep) (he : ∃ δ, Term e (bodyE s γ) δ ∧ Fine δ) : ∃ δ, Term (.fn s e) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨.fct s e γ, ⟨ht.1.next fun A hr K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, .fct hs ht hδ⟩
  · show (fnA A _ _ Γ h₁ h₂).isSome
    unfold fnA; split
    · next hwf =>
      rw [dite_eq_left hs.isScoped, AskR.congr_eq]
      refine AskR.plain_some ?_
      obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := s) (hs := hwf) (hsc := hs.isScoped) (Γ := Γ) (hΓ := h₁) (hΓl := h₂) (β := .tail false) (hβ := trivial) (hβl := trivial))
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
  | .low e, h, γ, hγ => low_term (stops e h γ hγ)
  | .extP e _ e', h, γ, hγ => extP_term (stops e h.1 γ hγ) (stops e' h.2 γ hγ)
  | .anyV _ _, _, γ, _ => ⟨_, anyV_term γ, .sm _⟩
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
  | .large _ _ _ => .isFalse id
  | .func _ a b s => @instDecidableAnd _ _ (@instDecidableAnd _ _ inferInstance a.decParts) (@instDecidableAnd _ _ (@instDecidableAnd _ _ inferInstance b.decParts) s.decParts)
  | .con _ s | .val _ _ _ s => s.decParts

def SigF.decDeep (s : SigF) : Decidable s.Deep := @instDecidableAnd _ _ inferInstance s.decParts

def ExpF.decDeep : (e : ExpF) → Decidable e.Deep
  | .lam e => e.decDeep
  | .app f e => @instDecidableAnd _ _ f.decDeep e.decDeep
  | .ext e _ e' | .extP e _ e' => @instDecidableAnd _ _ e.decDeep e'.decDeep
  | .drop e _ | .dot e _ | .low e => e.decDeep
  | .seal e s => @instDecidableAnd _ _ e.decDeep s.decDeep
  | .let_ e e' => @instDecidableAnd _ _ e.decDeep e'.decDeep
  | .fn s e => @instDecidableAnd _ _ s.decDeep e.decDeep
  | .any s => s.decDeep
  | .ref e => e.decDeep
  | .var _ | .int | .bool | .emp | .typ _ | .tcon _ | .anyV _ _ => .isTrue trivial

instance (e : ExpF) : Decidable e.Deep := e.decDeep

/-- **Whether a program has a type is decidable.** -/
def typable (e : ExpF) (he : e.Deep) : Decidable (∃ ns d, HasDen e [] .nil ns d) :=
  match h : principal e he with
  | none => .isFalse fun ⟨ns, d, h'⟩ => principal_none h ns d h'
  | some σ => .isTrue ⟨_, _, (principal_some h _ _).mpr σ.inst_some⟩

end OneML.Principal
