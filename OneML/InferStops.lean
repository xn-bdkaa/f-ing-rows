import OneML.InferSteps

/-!
# Inference always answers

A functor's body is checked with its abstract parameter, never with an argument. So which steps the algorithm takes depends only on the *skeleton* of what names stand for: which are
functors, with which bodies, but not which types they have (`Den.erase`). A functor is *good* if checking its body stops and gives something good; in a good environment every
expression stops, and gives something good. The condition is that signatures mention only abstract types that they have (`ExpF.Deep`), which is so for every program that was
written with names.

A rest that may hold large fields needs more. A call checks the body again, now with the large fields that the argument has, so for a new skeleton each time. But the definition was
checked without knowing them, so what the body does cannot depend on them: if `e` has a type where the tails are not known, then the algorithm stops for `e` whatever the tails are (`stop_typing`).
-/

namespace OneML.Principal

open Ty

/-! ## Skeletons -/

namespace Den

def erase : Den → Den
  | .sm _ => .sm .int
  | .tc m _ => .tc m .int
  | .mod _ b => .mod .int b.erase
  | .fct s e Γ => .fct s e Γ.erase
  | .poly e Γ a => .poly e Γ.erase a.erase
  | .nil => .nil
  | .tail k => .tail k
  | .bind d Γ => .bind d.erase Γ.erase
  | .field l d b => .field l d.erase b.erase

theorem erase_fill (θ : Nat → Ty) : ∀ d : Den, (d.fillIn θ).erase = d.erase
  | .sm _ | .nil | .tail _ => rfl
  | .tc _ _ => rfl
  | .mod _ b => by simp [fillIn, erase, erase_fill θ b]
  | .fct _ _ Γ => by simp [fillIn, erase, erase_fill θ Γ]
  | .poly _ Γ a => by simp [fillIn, erase, erase_fill θ Γ, erase_fill θ a]
  | .bind d Γ => by simp [fillIn, erase, erase_fill θ d, erase_fill θ Γ]
  | .field _ d b => by simp [fillIn, erase, erase_fill θ d, erase_fill θ b]

theorem erase_subst (s : Nat → Ty) : ∀ d : Den, (d.subst s).erase = d.erase
  | .sm _ | .nil | .tail _ => rfl
  | .tc _ _ => rfl
  | .mod _ b => by simp [subst, erase, erase_subst s b]
  | .fct _ _ Γ => by simp [subst, erase, erase_subst s Γ]
  | .poly _ Γ a => by simp [subst, erase, erase_subst s Γ, erase_subst s a]
  | .bind d Γ => by simp [subst, erase, erase_subst s d, erase_subst s Γ]
  | .field _ d b => by simp [subst, erase, erase_subst s d, erase_subst s b]

theorem erase_erase : ∀ d : Den, d.erase.erase = d.erase
  | .sm _ | .nil | .tail _ => rfl
  | .tc _ _ => rfl
  | .mod _ b => by simp [erase, erase_erase b]
  | .fct _ _ Γ => by simp [erase, erase_erase Γ]
  | .poly _ Γ a => by simp [erase, erase_erase Γ, erase_erase a]
  | .bind d Γ => by simp [erase, erase_erase d, erase_erase Γ]
  | .field _ d b => by simp [erase, erase_erase d, erase_erase b]

theorem erase_look (l : String) : ∀ b : Den, b.erase.look l = (b.look l).map erase
  | .field l' d b => by by_cases e : l = l' <;> simp [erase, look, e, erase_look l b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem erase_without (l : String) : ∀ b : Den, (b.without l).erase = b.erase.without l
  | .field l' d b => by by_cases e : l = l' <;> simp [erase, without, e, erase_without l b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem erase_bigOf (d : Den) : d.bigOf.erase = d.erase.bigOf := by cases d <;> rfl

theorem erase_get : ∀ (Γ : Den) (x : Nat), Γ.erase.get x = (Γ.get x).map erase
  | .bind _ _, 0 => rfl
  | .bind _ Γ, x + 1 => erase_get Γ x
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .field _ _ _, _ => by simp [erase, get]

theorem erase_mkMod {r r' : Ty} {b b' : Den} (h : b.erase = b'.erase) : (mkMod r b).erase = (mkMod r' b').erase := by
  cases b <;> cases b' <;> first | (simp_all [erase, mkMod]; done) | cases h

theorem erase_isMod {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) : d.erase = (mkMod .int b).erase := by
  rw [isMod_iff.mp h]; exact erase_mkMod rfl

end Den

/-- The fields of an abstract module that are not small, as a skeleton -/
def SigF.funsE (γ : Den) (β : Den := .tail false) : SigF → Den
  | .base _ => .nil
  | .large _ _ _ => β
  | .func l a b s => .field l (.fct a (.any b) γ) (s.funsE γ β)
  | .con l m s => .field l (.tc m .int) (s.funsE γ β)
  | .val l n w s => .field l (.poly (.anyV n w) γ .nil) (s.funsE γ β)

theorem funs_skel {own : Nat → Ty} (Γ β : Den) : ∀ (s : SigF) (m : Nat), (s.funs own Γ β m).erase = s.funsE Γ.erase β.erase
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, m | .val _ _ _ s, m => by simp only [SigF.funs, Den.erase, SigF.funsE]; rw [funs_skel Γ β s m]
  | .con _ _ s, m => by simp only [SigF.funs, Den.erase, SigF.funsE]; rw [funs_skel Γ β s (m + 1)]

theorem funsE_erase (γ β : Den) : ∀ s : SigF, (s.funsE γ β).erase = s.funsE γ.erase β.erase
  | .base _ | .large _ _ _ => rfl
  | .func _ _ _ s | .val _ _ _ s => by simp only [Den.erase, SigF.funsE]; rw [funsE_erase γ β s]
  | .con _ _ s => by simp only [Den.erase, SigF.funsE]; rw [funsE_erase γ β s]

/-- The skeleton of the types of an abstract module: they are used by its functors. -/
def SigF.consE : SigF → Den
  | .base _ | .large _ _ _ => .nil
  | .func _ _ _ s | .val _ _ _ s => s.consE
  | .con l m s => .field l (.tc m .int) s.consE

theorem cons_skel {own : Nat → Ty} : ∀ (s : SigF) (m : Nat), (s.consOf own m).erase = s.consE
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, m | .val _ _ _ s, m => cons_skel s m
  | .con _ _ s, m => by simp only [SigF.consOf, Den.erase, SigF.consE]; rw [cons_skel s (m + 1)]

theorem consE_erase : ∀ s : SigF, s.consE.erase = s.consE
  | .base _ | .large _ _ _ => rfl
  | .func _ _ _ s | .val _ _ _ s => consE_erase s
  | .con _ _ s => by simp only [SigF.consE, Den.erase]; rw [consE_erase s]

theorem types_skel (s : SigF) (own : Nat → Ty) : (typesOf s own).erase = (mkMod .int s.consE).erase := Den.erase_mkMod (by rw [cons_skel, consE_erase])

/-- The skeleton of the parameter, whose rest holds `β` -/
def selfE (s : SigF) (γ : Den) (β : Den := .tail false) : Den := (mkMod .int (s.funsE (.bind (mkMod .int s.consE) γ) β)).erase

theorem selfE_congr {s : SigF} {γ γ' β β' : Den} (h : γ.erase = γ'.erase) (h' : β.erase = β'.erase) : selfE s γ β = selfE s γ' β' :=
  Den.erase_mkMod (by rw [funsE_erase, funsE_erase]; simp [Den.erase, h, h'])

theorem self_erase {s : SigF} {K : List Kind} {Γ p β : Den} (h : SelfF s K Γ p β) : p.erase = selfE s Γ β := by
  obtain ⟨r, _, h, _⟩ := h
  rw [Den.erase_isMod h]
  exact Den.erase_mkMod (by rw [funs_skel, funsE_erase]; simp only [Den.erase, types_skel])

theorem others_erase (s : SigF) : ∀ b : Den, s.others b.erase = (s.others b).erase
  | .field l d b => by by_cases e : s.names l <;> simp [Den.erase, SigF.others, e, others_erase s b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem labels_erase : ∀ b : Den, b.erase.labels = b.labels
  | .field l d b => by simp [Den.erase, Den.labels, labels_erase b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem at_erase (s : SigF) (a : Den) : s.at a.erase.bigOf = s.at a.bigOf := by unfold SigF.at; rw [← Den.erase_bigOf, others_erase, labels_erase]
theorem ok_erase {s : SigF} {a : Den} : s.Ok a.erase.bigOf ↔ s.Ok a.bigOf := by unfold SigF.Ok; rw [← Den.erase_bigOf, others_erase, labels_erase]

/-- A module with this skeleton, with small types that fit. Only the labels matter. -/
def conc : Den → Den
  | .mod _ b => .mod .nil (conc b)
  | .fct s e Γ => .fct s e (conc Γ)
  | .poly e Γ a => .poly e (conc Γ) (conc a)
  | .bind d Γ => .bind (conc d) (conc Γ)
  | .field l d b => .field l (conc d) (conc b)
  | .sm _ => .sm .int
  | .tc m _ => .tc m .int
  | .nil => .nil
  | .tail k => .tail k

theorem conc_erase : ∀ d : Den, (conc d).erase = d.erase
  | .mod _ b => by simp [conc, Den.erase, conc_erase b]
  | .fct _ _ Γ => by simp [conc, Den.erase, conc_erase Γ]
  | .poly _ Γ a => by simp [conc, Den.erase, conc_erase Γ, conc_erase a]
  | .bind d Γ => by simp [conc, Den.erase, conc_erase d, conc_erase Γ]
  | .field _ d b => by simp [conc, Den.erase, conc_erase d, conc_erase b]
  | .sm _ | .tc _ _ | .nil | .tail _ => rfl

theorem conc_WF {K : List Kind} : ∀ {d : Den}, d.WF K → (conc d.erase).WF []
  | .mod _ b, h => ⟨trivial, conc_WF h.2⟩
  | .fct _ _ Γ, h => ⟨h.1, conc_WF (d := Γ) h.2⟩
  | .poly _ _ _, h | .bind _ _, h => ⟨conc_WF h.1, conc_WF h.2⟩
  | .field l d b, h => ⟨by rw [← labels_erase, conc_erase, labels_erase, labels_erase]; exact h.1, conc_WF h.2.1, conc_WF h.2.2⟩
  | .sm _, _ | .tc _ _, _ | .nil, _ | .tail _, _ => trivial

theorem conc_PW {U : Unks} {K : List Kind} {d : Den} (h : d.PW U K) : (conc d.erase).WF [] := by
  have := conc_WF (Den.fill_WF (θ := fun i => (U i).2.some) (fun i => some_WF _ _) h)
  rwa [Den.erase_fill] at this

/-! ## Signatures that mention only what they have -/

/-- The signatures inside -/
def SigF.Parts : SigF → Prop
  | .base _ => True
  | .large _ _ _ => True
  | .func _ a b s => (a.Scoped ∧ a.Parts) ∧ (b.Scoped ∧ b.Parts) ∧ s.Parts
  | .con _ _ s | .val _ _ _ s => s.Parts

def SigF.Deep (s : SigF) : Prop := s.Scoped ∧ s.Parts

theorem SigF.Deep.isScoped {s : SigF} (h : s.Deep) : s.Scoped := h.1

theorem parts_wide (L : List String) : ∀ {s : SigF}, s.Parts → (s.wide L).Parts
  | .base _, h | .large _ _ _, h => h
  | .func _ _ _ _, h => ⟨h.1, h.2.1, parts_wide L h.2.2⟩
  | .con _ _ s, h | .val _ _ _ s, h => parts_wide L (s := s) h

theorem deep_wide (L : List String) {s : SigF} (h : s.Deep) : (s.wide L).Deep := ⟨scoped_wide h.1 L, parts_wide L h.2⟩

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

/-- Matching against `s` answers in environments with the skeleton `γ`, for modules with a skeleton in `P`. -/
def MatRun (A : Algo) (s : SigF) (γ : Den) (P : Den → Prop) : Prop :=
  ∀ (hs : s.WF) (K : List Kind) (n : Nat) (U : Unks) (Γ a : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n) (h₃ : a.PW U K) (h₄ : a.Low n), Γ.erase = γ → P a.erase → (A.mat s hs K Γ a h₁ h₂ h₃ h₄).isSome

/-- Typing `e` answers in environments with the skeleton `γ`. -/
def HasRun (A : Algo) (e : ExpF) (γ : Den) : Prop :=
  ∀ (K : List Kind) (n : Nat) (U : Unks) (Γ : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n), Γ.erase = γ → (A.has e K Γ h₁ h₂).isSome

/-- What `e` stands for has a skeleton in `R`. -/
def Gives (e : ExpF) (γ : Den) (R : Den → Prop) : Prop := ∀ (K : List Kind) (Γ : Den) (ns : List Kind) (d : Den), Γ.WF K ∧ Γ.erase = γ → Typing.has e K Γ ns d → R d.erase

/-- The skeleton of the environment of a functor's body -/
def bodyE (s : SigF) (γ : Den) (β : Den := .tail false) : Den := .bind (selfE s γ β) γ

/-- Using a value with the skeleton `F` answers. -/
def UsedRun (A : Algo) (F : Den) : Prop := ∀ e γ a, F = .poly e γ a → HasRun A e γ

def UsedGives (F : Den) (R : Den → Prop) : Prop := ∀ (K : List Kind) (E d : Den), E.WF K ∧ E.erase = F → Used K E d → R d.erase

theorem usedRun_other {F : Den} (h : ∀ e γ a, F ≠ .poly e γ a) : UsedRun A F := fun e γ a h' => absurd h' (h e γ a)

theorem usedGives_other {F : Den} (h : ∀ e γ a, F ≠ .poly e γ a) : UsedGives F (· = F) := fun K E d e hd => by
  rcases hd with ⟨_, _, _, rfl, _⟩ | ⟨_, rfl⟩
  · exact absurd e.2.symm (h _ _ _)
  · exact e.2

theorem usedGives_poly {e : ExpF} {γ a : Den} {R : Den → Prop} (h : Gives e γ R) : UsedGives (.poly e γ a) R := fun K E d ⟨hw, e'⟩ hd => by
  rcases hd with ⟨_, _, _, rfl, hd⟩ | ⟨hn, _⟩
  · simp only [Den.erase, Den.poly.injEq] at e'
    obtain ⟨rfl, e', _⟩ := e'; exact h _ _ _ _ ⟨hw.1, e'⟩ hd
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
  | .sm _, _, _, _, _, _, _, _, _, _, _, _ | .tc _ _, _, _, _, _, _, _, _, _, _, _, _ | .mod _ _, _, _, _, _, _, _, _, _, _, _, _ | .fct _ _ _, _, _, _, _, _, _, _, _, _, _, _
  | .poly _ _ _, _, _, _, _, _, _, _, _, _, _, _ | .bind _ _, _, _, _, _, _, _, _, _, _, _, _ => rfl

theorem LowRun.mono {p p' : Option String → Bool} (h : ∀ l, p' l → p l) : ∀ {b : Den}, LowRun A p b → LowRun A p' b
  | .field l _ b, h' => ⟨fun hp => h'.1 (h _ hp), LowRun.mono (b := b) h h'.2⟩
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => trivial

theorem gives_sat {n : Nat} {U : Unks} {K ms : List Kind} {Γ : Den} {e : ExpF} {γ : Den} {R : Den → Prop} {O : Shape} {n' : Nat} {U' : Unks} {S : Nat → Ty} {d : Den} (hg : Gives e γ R) (hw : Γ.PW U K) (hΓ : Γ.erase = γ)
    (h : IsAns n U O (fun θ d => Typing.has e K (Γ.fillIn θ) ms d) n' U' S d) : R d.erase := by
  obtain ⟨θ, θ', hθ, _, h⟩ := h.sat
  have := hg _ _ _ _ ⟨Den.fill_WF hθ hw, by rw [Den.erase_fill]; exact hΓ⟩ h
  rwa [Den.erase_fill] at this

theorem module_some {n : Nat} {U : Unks} {K : List Kind} {e : ExpF} {Γ γ : Den} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {O : Shape} {Q : Den → Den → Den → Prop} {R : Den → Prop}
    {k : ∀ n' U' S m, n ≤ n' → IsSub n U n' U' S → Den.PW U' K m → m.Low n' → Ask n' U' O fun θ' => Q (Γ.fillIn (Principal.after n U S θ')) (m.fillIn θ')}
    (he : Γ.erase = γ) (hr : HasRun A e γ) (hg : Gives e γ R) (hk : ∀ n' U' S m h₁ h₂ h₃ h₄, R m.erase → (k n' U' S m h₁ h₂ h₃ h₄).isSome) : (moduleA A e Γ hΓ hΓl Q k).isSome := by
  unfold moduleA
  refine AskR.thenA_some (hr _ _ _ _ _ _ he) fun ms n₁ U₁ S₁ m hm => Ask.congr_some (Ask.down_some' fun n₂ U₂ S₂ m' _ _ _ _ em => Ask.congr_some (hk _ _ _ _ _ _ _ _ ?_))
  rw [em]; exact gives_sat hg hΓ he hm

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
  exact h E.erase (by rw [← e.2, Den.erase_get, h₁]; rfl) K E d ⟨Den.get_WF e.1 h₁, rfl⟩ h₂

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
  · exact h E.erase (by rw [eb, hE]; rfl) K E d ⟨Den.look_WF ((Den.IsMod.wf hm).mp hw).2 hE, rfl⟩ hd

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

/-- What is asked of a call of `F` with `α`, if the argument has the labels that it may have -/
def CallRun (A : Algo) (F α : Den) (R : SigF → ExpF → Den → Prop) : Prop :=
  ∀ s e γ, F = .fct s e γ → s.Scoped ∧ ((conc α).WF [] → s.Ok α.bigOf → MatRun A (s.at α.bigOf) γ (· = α) ∧ HasRun A e (bodyE (s.at α.bigOf) γ (s.others α.bigOf)) ∧ R s e γ)

theorem call_some {F a : Den} {n : Nat} {U : Unks} {K : List Kind} {hF : F.PW U K} {hFl : F.Low n} {ha : a.PW U K} {hal : a.Low n} {R : SigF → ExpF → Den → Prop}
    (h : CallRun A F.erase a.erase R) : (callA A F a hF hFl ha hal).isSome := by
  cases F with
  | fct s e Γ =>
    obtain ⟨hsc, h⟩ := h s e _ rfl
    unfold callA; dsimp only
    rw [dite_eq_left hsc]
    split
    · next hok =>
      obtain ⟨hm, hb, _⟩ := h (conc_PW ha) (ok_erase.mpr hok)
      rw [at_erase] at hm hb
      rw [← Den.erase_bigOf, others_erase] at hb
      rw [Option.isSome_map]
      refine AskR.list_some (hm _ _ _ _ _ _ _ _ _ _ rfl rfl) fun n₁ U₁ S₁ L _ hS₁ _ => ?_
      obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := s.at a.bigOf) (hs := SigF.wide_WF hF.1) (hsc := scoped_wide hsc _) (Γ := Γ.fillIn S₁) (hΓ := Den.sub_PW hS₁ (inside_PW hF.2) hFl) (hΓl := Den.sub_low hS₁ hFl)
        (β := (s.others a.bigOf).fillIn S₁) (hβ := Den.sub_PW hS₁ (inside_PW (others_PW (bigOf_PW ha))) (others_low (bigOf_low hal))) (hβl := Den.sub_low hS₁ (others_low (bigOf_low hal))))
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
      rw [selfE_congr (show ((Γ.fillIn S₁).fillIn θ).erase = Γ.erase.erase by rw [Den.erase_fill, Den.erase_fill, Den.erase_erase]) (show (((s.others a.bigOf).fillIn S₁).fillIn θ).erase = (s.others a.bigOf).erase.erase by
        rw [Den.erase_fill, Den.erase_fill, Den.erase_erase])]
    · rfl
  | _ => rfl

/-- What a call gives has the skeleton that the body gives. -/
theorem call_gives {F a d : Den} {K ns : List Kind} {s : SigF} {e : ExpF} {γ : Den} {R : Den → Prop} (h : Call Typing F K a ns d) (hw : F.WF K) (hF : F.erase = .fct s e γ)
    (hb : s.Ok a.erase.bigOf → Gives e (bodyE (s.at a.erase.bigOf) γ (s.others a.erase.bigOf)) R) : R d.erase := by
  obtain ⟨_, _, Γ, rfl, hok, own, p, b, _, hp, h', rfl⟩ := h
  simp only [Den.erase, Den.fct.injEq] at hF
  obtain ⟨rfl, rfl, rfl⟩ := hF
  have hb := hb (ok_erase.mpr hok)
  rw [at_erase, ← Den.erase_bigOf, others_erase] at hb
  rw [Den.erase_subst]
  exact hb _ _ _ _ ⟨show (Den.bind p Γ).WF _ from ⟨hp.choose_spec.2.2, hw.2.weaken _⟩, by simp only [Den.erase, bodyE, self_erase hp]; rw [selfE_congr (Den.erase_erase Γ).symm (Den.erase_erase (_ : Den)).symm]⟩ h'

/-- A functor field can be checked: `F` is called with an `X : a`, and the result matches `b`. -/
def FieldRun (A : Algo) (γ : Den) (a b : SigF) (F : Den) : Prop :=
  CallRun A F (selfE a γ) fun s e γ₀ => ∃ R, Gives e (bodyE (s.at (selfE a γ).bigOf) γ₀ (s.others (selfE a γ).bigOf)) R ∧ MatRun A b (.bind (selfE a γ) γ) R

/-- `P` is about the skeleton of the whole module. -/
def FunsRun (A : Algo) (s : SigF) (γ : Den) (P : Den → Prop) : Prop :=
  ∀ (K : List Kind) (n : Nat) (U : Unks) (Γ m big : Den) (h₁ : Γ.PW U K) (h₂ : Γ.Low n) (h₃ : m.PW U K) (h₄ : m.Low n) (h₅ : big.PW U K) (h₆ : big.Low n), Γ.erase = γ → P m.erase → big.erase = m.erase.bigOf →
    (funsA A s Γ m big h₁ h₂ h₃ h₄ h₅ h₆).isSome

theorem funs_base {s : Sig} {γ : Den} {P : Den → Prop} : FunsRun A (.base s) γ P := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
theorem funs_large {ts : List String} {w : WTy} {ls : List String} {γ : Den} {P : Den → Prop} : FunsRun A (.large ts w ls) γ P := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

theorem funsRun_con {l : String} {j : Nat} {s : SigF} {γ : Den} {P : Den → Prop} (hs : FunsRun A s γ P) : FunsRun A (.con l j s) γ P := fun K n U Γ m big h₁ h₂ h₃ h₄ h₅ h₆ h₀ h h' => by
  unfold funsA; exact hs K n U Γ m big h₁ h₂ h₃ h₄ h₅ h₆ h₀ h h'

theorem funsRun_val {l : String} {j : Nat} {w : WTy} {s : SigF} {γ : Den} {P : Den → Prop} (hs : FunsRun A s γ P) (h : ∀ α, P α → HasRun A (.low (.dot (.var 0) l)) (.bind α .nil)) : FunsRun A (.val l j w s) γ P :=
  fun K n U Γ m big h₁ h₂ h₃ h₄ h₅ h₆ h₀ hP hb => by
    unfold funsA; dsimp only
    exact Ask.congr_some (Ask.check_some (Ask.congr_some (AskT.next_some (hasT_some (h _ hP)) fun _ _ _ _ _ _ _ _ => Ask.congr_some is_some)) fun _ _ _ _ _ =>
      Ask.congr_some (hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill]; exact h₀) (by rw [Den.erase_fill]; exact hP) (by rw [Den.erase_fill, Den.erase_fill]; exact hb)))

theorem funs_func {l : String} {a b s : SigF} {γ : Den} {P : Den → Prop} (ha : a.Scoped) (hb : b.Scoped) (hs : FunsRun A s γ P) (h : ∀ α, P α → ∀ F, α.bigOf.look l = some F → FieldRun A γ a b F) :
    FunsRun A (.func l a b s) γ P := by
  intro K n U Γ m₀ big hΓ hΓl hm₀ hml₀ hbig hbl h₀ hP hbm
  unfold funsA; split
  · rfl
  · next F hF =>
    have hf := h _ hP F.erase (by rw [← hbm, Den.erase_look, hF]; rfl)
    split
    · next hab =>
      rw [dite_eq_left ⟨ha, hb⟩]
      refine Ask.congr_some (Ask.check_some ?_ fun _ _ _ _ _ => Ask.congr_some (hs _ _ _ _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill]; exact h₀) (by rw [Den.erase_fill]; exact hP) (by rw [Den.erase_fill, Den.erase_fill]; exact hbm)))
      obtain ⟨sa, e'⟩ := Option.isSome_iff_exists.mp (self_some (s := a) (hs := hab.1) (hsc := ha) (Γ := Γ) (hΓ := hΓ) (hΓl := hΓl) (β := .tail false) (hβ := trivial) (hβl := trivial))
      rw [e']
      refine Ask.congr_some (Ask.after_some fun n₁ U₁ S₁ p hp => ?_)
      -- the skeleton of the parameter
      have ep : p.erase = selfE a γ := by
        obtain ⟨θ, _, _, _, hself⟩ := hp.sat
        have := self_erase hself
        rw [Den.erase_fill] at this
        rw [this, ← h₀]; exact selfE_congr (by rw [Den.erase_fill, Den.erase_erase]) rfl
      have hf' : CallRun A (F.fillIn S₁).erase p.erase fun s e γ₀ => ∃ R, Gives e (bodyE (s.at (selfE a γ).bigOf) γ₀ (s.others (selfE a γ).bigOf)) R ∧ MatRun A b (.bind (selfE a γ) γ) R := by
        rw [Den.erase_fill, ep]; exact hf
      refine Ask.congr_some (AskR.thenA_some (call_some hf') fun ms n₂ U₂ S₂ d hd => ?_)
      dsimp only; split
      · refine Ask.congr_some (Ask.list_some ?_ fun _ _ _ _ _ _ _ => rfl)
        obtain ⟨θ, θ', hθ, _, hc⟩ := hd.sat
        obtain ⟨s', e, Γ', eF, hok', _⟩ := id hc
        have eF' : F.erase = .fct s' e Γ'.erase := by have := congrArg Den.erase eF; rwa [Den.erase_fill, Den.erase_fill] at this
        have eα : (p.fillIn θ).erase = selfE a γ := by rw [Den.erase_fill, ep]
        obtain ⟨_, _, R, hR, hm⟩ := (hf _ _ _ eF').2 (by rw [← ep]; exact conc_PW hp.out) (by rw [← eα]; exact ok_erase.mpr hok')
        refine hm _ _ _ _ _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, ep, h₀]) ?_
        have := call_gives hc ((Den.fill_WF hθ (Den.sub_PW hp.sub (look_PWD hbig hF) (look_lowD hbl hF))).weaken _) (congrArg Den.erase eF) (R := R) fun _ => by rw [eα]; exact hR
        rwa [Den.erase_fill] at this
      · rfl
    · rfl

theorem mat_of_funs {s : SigF} {γ : Den} {P : Den → Prop} (h : FunsRun A s (.bind (mkMod .int s.consE).erase γ) P) (hl : ∀ α, P α → LowRun A s.lows α.bigOf) : MatRun A.next s γ P := by
  intro hs K n U Γ a h₁ h₂ h₃ h₄ h₀ hP
  show (matStep A s hs Γ a h₁ h₂ h₃ h₄).isSome
  unfold matStep; split
  · rfl
  dsimp only
  refine Ask.congr_some (AskT.next_some mod_some fun _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some (lowA_some (by rw [Den.erase_bigOf, Den.erase_fill]; exact hl _ hP)) fun _ _ _ _ _ _ _ _ =>
    Ask.congr_some ?_))
  unfold matRest
  exact Ask.list_some match_some fun _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some
    (h _ _ _ _ _ _ _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, types_skel, h₀]) (by rw [Den.erase_fill, Den.erase_fill, Den.erase_fill]; exact hP) (Den.erase_bigOf _)) fun _ _ _ _ _ => rfl)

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
  rw [self_erase (has_iff.mp h).2.2, ← e.2]; exact selfE_congr (Den.erase_erase Γ).symm rfl

theorem selfE_big (s : SigF) (γ : Den) : ∃ γ', (selfE s γ).bigOf = s.funsE γ' := by
  have h : ∀ b : Den, (mkMod .int b).bigOf = b := fun b => (IsMod.big (isMod_iff.mpr rfl)).symm
  exact ⟨(Den.bind (mkMod .int s.consE) γ).erase, by rw [selfE, ← Den.erase_bigOf, h, funsE_erase]; rfl⟩

def SigF.size : SigF → Nat
  | .base _ | .large _ _ _ => 1
  | .func _ a b s => a.size + b.size + s.size + 1
  | .con _ _ s | .val _ _ _ s => s.size + 1

/-- Fields of an abstract module have instances, or none, after a few rounds. -/
theorem abs_low {A : Algo} {p : Option String → Bool} : ∀ (s : SigF) (γ : Den), LowRun A.next.next.next p (s.funsE γ)
  | .base _, _ | .large _ _ _, _ => trivial
  | .func l a b s, γ => ⟨fun _ => low_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact usedRun_other fun _ _ _ h => by cases h) (var_gives (x := 0) fun F h => by
      obtain rfl := Option.some.inj h; exact fun K E d e hd => by rw [usedGives_other (fun _ _ _ h => by cases h) K E d e hd]; trivial), abs_low s γ⟩
  | .con l _ s, γ => ⟨fun _ => low_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact usedRun_other fun _ _ _ h => by cases h) (var_gives (x := 0) fun F h => by
      obtain rfl := Option.some.inj h; exact fun K E d e hd => by rw [usedGives_other (fun _ _ _ h => by cases h) K E d e hd]; trivial), abs_low s γ⟩
  | .val l n w s, γ => ⟨fun _ => low_run (var_run (x := 0) fun F h => by obtain rfl := Option.some.inj h; exact fun _ _ _ h => by cases h; exact anyV_run _) (var_gives (x := 0) fun F h => by
      obtain rfl := Option.some.inj h; exact fun K E d e hd => by rw [usedGives_poly anyV_gives K E d e hd]; trivial), abs_low s γ⟩

theorem selfE_poly (s : SigF) (γ : Den) : ∀ e γ₀ a, selfE s γ ≠ .poly e γ₀ a := fun e γ₀ a h => by
  unfold selfE at h
  generalize SigF.funsE _ _ s = b at h
  cases b <;> cases h

theorem abs_look {l : String} {γ F : Den} : ∀ {s : SigF}, (s.funsE γ).look l = some F → (∃ m, F = .tc m .int) ∨ (∃ n w, F = .poly (.anyV n w) γ .nil) ∨ ∃ a b, F = .fct a (.any b) γ
  | .func l' a b s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; exact .inr (.inr ⟨a, b, h.symm⟩)
    · simp only [SigF.funsE, Den.look, e, ite_false] at h; exact abs_look (s := s) h
  | .con l' _ s, h => by
    by_cases e : l = l'
    · simp only [SigF.funsE, Den.look, e, ite_true, Option.some.injEq] at h; exact .inl ⟨_, h.symm⟩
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
    rcases abs_look h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact usedRun_other fun _ _ _ h => by cases h
    · exact fun _ _ _ h => by cases h; exact anyV_run _
    · exact usedRun_other fun _ _ _ h => by cases h
  · rw [hb] at h
    rcases abs_look h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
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
  | .con l' _ s, hd, h => by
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
  | .con l' _ s, h => by
    by_cases e : l = l'
    · simp [SigF.funsE, Den.look, e] at h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h
  | .val l' _ _ s, h => by
    by_cases e : l = l'
    · simp [SigF.funsE, Den.look, e] at h
    · simp only [SigF.funsE, Den.look, e, ite_false] at h ⊢; exact funs_look_all s h

theorem MatRun.mono {A : Algo} {s : SigF} {γ : Den} {P P' : Den → Prop} (h : MatRun A s γ P) (h' : ∀ α, P' α → P α) : MatRun A s γ P' := fun hs K n U Γ a h₁ h₂ h₃ h₄ h₅ h₆ => h hs K n U Γ a h₁ h₂ h₃ h₄ h₅ (h' _ h₆)

/-- Two abstract modules: both signatures get smaller. -/
theorem self_match : ∀ (m : Nat) (s s' : SigF), s.size + s'.size ≤ m → s.Deep → s'.Deep → Ev fun A => ∀ L γ, MatRun A (s.wide L) γ fun a => ∃ γ', a = selfE s' γ'
  | 0, s, _, h, _, _ => by cases s <;> simp only [SigF.size] at h <;> omega
  | m + 1, s, s', hm, hs, hs' => by
    -- the functor fields one by one
    have fields : ∀ t : SigF, t.size ≤ s.size → t.Parts → Ev fun A => ∀ L γ, FunsRun A (t.wide L) γ fun α => ∃ γ', α = selfE s' γ' := by
      intro t
      induction t with
      | base g => exact fun _ _ => .of fun A _ _ => funs_base
      | large _ _ _ => exact fun _ _ => .of fun A _ _ => funs_large
      | con l _ t iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        exact (iht (by omega) hd).mp fun _ h L γ => funsRun_con (h L γ)
      | val l n w t iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        exact ((iht (by omega) hd).and (Ev.three (P := fun A => ∀ γ, HasRun A (.low (.dot (.var 0) l)) (.bind (selfE s' γ) .nil)) fun A γ => abs_val s' γ)).mp fun _ ⟨h₁, h₂⟩ L γ => funsRun_val (h₁ L γ) fun α ⟨γ, e⟩ => e ▸ h₂ γ
      | func l a b t _ _ iht =>
        intro hsz hd
        simp only [SigF.size] at hsz
        have h₁ := iht (by omega) hd.2.2
        -- what `l` may be in `s'`
        have h₂ : Ev fun A => ∀ γ α, (∃ γ', α = selfE s' γ') → ∀ F, α.bigOf.look l = some F → FieldRun A γ a b F := by
          by_cases hl : ∃ a' b', (∀ γ, (s'.funsE γ).look l = some (.fct a' (.any b') γ)) ∧ a'.Deep ∧ b'.Deep ∧ a'.size < s'.size ∧ b'.size < s'.size
          · obtain ⟨a', b', hl, ha', hb', h₃, h₄⟩ := hl
            have r₁ := self_match m a' a (by omega) ha' hd.1
            have r₂ := self_match m b b' (by omega) hd.2.1 hb'
            have r₃ : Ev fun A => ∀ γ, HasRun A (.any b') γ := (Ev.of (P := fun _ => True) fun _ => trivial).next fun A _ γ => any_run hb'.isScoped γ
            refine ((r₁.and r₂).and r₃).mp fun A ⟨⟨r₁, r₂⟩, r₃⟩ => ?_
            rintro γ₂ α ⟨γ₁, rfl⟩ F hF s₀ e₀ γ₀ rfl
            obtain ⟨γ, hb⟩ := selfE_big s' γ₁
            rw [hb, hl γ] at hF; cases hF
            refine ⟨ha'.1, fun _ _ => ⟨(r₁ _ _).mono fun _ e => ⟨_, e⟩, r₃ _, (· = selfE b' _), any_gives, ?_⟩⟩
            have := r₂ [] (.bind (selfE a γ₂) γ₂)
            rw [wide_nil] at this
            exact this.mono fun _ e => ⟨_, e⟩
          · refine .of fun A => ?_
            rintro γ₂ α ⟨γ₁, rfl⟩ F hF
            obtain ⟨γ, hb⟩ := selfE_big s' γ₁
            rw [hb] at hF
            obtain hn | ⟨a', b', rfl, ha', hb', h₃, h₄⟩ := funs_look hs'.2 hF
            · exact fun _ _ _ h => absurd h (hn _ _ _)
            exact absurd ⟨a', b', fun γ' => funs_look_all s' hF, ha', hb', h₃, h₄⟩ hl
        exact (h₁.and h₂).mp fun A ⟨h₁, h₂⟩ L γ => funs_func hd.1.1 hd.2.1.1 (h₁ L γ) (h₂ γ)
    exact ((fields s (Nat.le_refl _) hs.2).and (Ev.three (P := fun A => ∀ p γ, LowRun A p (s'.funsE γ)) fun A p γ' => abs_low s' γ')).next fun A ⟨h, h'⟩ L γ₀ => mat_of_funs (h L _) fun α ⟨γ, e⟩ => by
      obtain ⟨γ', hb⟩ := selfE_big s' γ
      rw [e, hb]; exact h' _ γ'

/-! ## Fine skeletons -/

/-- `e` stops in environments with the skeleton `γ`, and what it stands for has the skeleton `δ`. -/
def Term (e : ExpF) (γ δ : Den) : Prop := (Ev fun A => HasRun A e γ) ∧ Gives e γ (· = δ)

inductive Fine : Den → Prop
  | sm (t : Ty) : Fine (.sm t)
  | tc (m : Nat) (t : Ty) : Fine (.tc m t)
  | nil : Fine .nil
  | tail (k : Bool) : Fine (.tail k)
  | mod (r : Ty) {b : Den} : Fine b → Fine (.mod r b)
  | bind {d Γ : Den} : Fine d → Fine Γ → Fine (.bind d Γ)
  | field (l : String) {d b : Den} : Fine d → Fine b → Fine (.field l d b)
  | poly {e : ExpF} {γ a δ : Den} : Term e γ δ → Fine δ → Fine a → Fine (.poly e γ a)
  /-- a functor whose definition has a type, for some types in the environment -/
  | fct {s : SigF} {e : ExpF} {γ : Den} (hs : s.Deep) (he : e.Deep) (hγ : Fine γ) {K ms : List Kind} {Γ p b : Den} (hΓ : Γ.erase = γ) (hw : Γ.WF K) (hsw : s.WF) (hp : SelfF s K Γ p)
      (hb : Typing.has e (K ++ s.kinds) (.bind p Γ) ms b) : Fine (.fct s e γ)
  | abs {a b : SigF} {γ : Den} (ha : a.Deep) (hb : b.Deep) : Fine (.fct a (.any b) γ)

theorem Fine.look {l : String} {F : Den} : ∀ {b : Den}, Fine b → b.look l = some F → Fine F
  | .field l' d b, h, h' => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ hd
      · simp only [Den.look, e, ite_false] at h'; exact Fine.look hb h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem Fine.without {l : String} : ∀ {b : Den}, Fine b → Fine (b.without l)
  | .field l' d b, h => by
    cases h with
    | field _ hd hb =>
      by_cases e : l = l'
      · simp only [Den.without, e, ite_true]; exact hb
      · simp only [Den.without, e, ite_false]; exact .field _ hd (Fine.without hb)
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

theorem Fine.get {F : Den} : ∀ {Γ : Den} {x : Nat}, Fine Γ → Γ.get x = some F → Fine F
  | .bind _ _, 0, h, h' => by cases h'; cases h with | bind h _ => exact h
  | .bind _ Γ, x + 1, h, h' => by cases h with | bind _ h => exact Fine.get (Γ := Γ) (x := x) h h'
  | .sm _, _, _, h | .tc _ _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem Fine.bigOf {d : Den} (h : Fine d) : Fine d.bigOf := by cases h <;> first | exact .nil | assumption

theorem Fine.mkModE {r : Ty} {b : Den} (h : Fine b.erase) : Fine (OneML.Principal.mkMod r b).erase := by cases b <;> first | exact .sm _ | exact .mod _ h

theorem Fine.mkMod {r : Ty} {b : Den} (h : Fine b) : Fine (mkMod r b) := by cases b <;> first | exact .sm _ | exact .mod _ h

theorem Fine.others (s : SigF) : ∀ {b : Den}, Fine b → Fine (s.others b)
  | .field l d b, h => by
    cases h with
    | field _ hd hb =>
      by_cases e : s.names l
      · simp only [SigF.others, e, ite_true]; exact Fine.others s hb
      · simp only [SigF.others, e]; exact .field l hd (Fine.others s hb)
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => .tail _

theorem any_term {s : SigF} (hs : s.Scoped) (γ : Den) : Term (.any s) γ (selfE s γ) :=
  ⟨(Ev.of (P := fun _ => True) fun _ => trivial).next fun _ _ => any_run hs γ, any_gives⟩

theorem cons_good : ∀ s : SigF, Fine s.consE
  | .base _ | .large _ _ _ => .nil
  | .func _ _ _ s | .val _ _ _ s => cons_good s
  | .con l _ s => .field l (.tc _ _) (cons_good s)

theorem anyV_term {n : Nat} {w : WTy} (γ : Den) : Term (.anyV n w) γ (.sm .int) := ⟨(Ev.of (P := fun _ => True) fun _ => trivial).next fun _ _ => anyV_run γ, anyV_gives⟩

theorem funs_good {β : Den} (hβ : Fine β) : ∀ {s : SigF}, s.Parts → ∀ γ, Fine (s.funsE γ β)
  | .base _, _, _ => .nil
  | .large _ _ _, _, _ => hβ
  | .con l _ s, h, γ => .field l (.tc _ _) (funs_good hβ (s := s) h γ)
  | .val l _ _ s, h, γ => .field l (.poly (anyV_term γ) (.sm _) .nil) (funs_good hβ (s := s) h γ)
  | .func l a b s, h, γ => .field l (.abs h.1 h.2.1) (funs_good hβ h.2.2 γ)

theorem self_good {s : SigF} (h : s.Deep) (γ : Den) {β : Den} (hβ : Fine β.erase) : Fine (selfE s γ β) := by
  unfold selfE
  exact Fine.mkModE (by rw [funsE_erase]; exact funs_good hβ h.2 _)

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

def SigF.funcs : SigF → List (String × SigF × SigF)
  | .base _ | .large _ _ _ => []
  | .func l a b s => (l, a, b) :: s.funcs
  | .con _ _ s | .val _ _ _ s => s.funcs

theorem funcs_ok {l : String} {a b : SigF} : ∀ {s : SigF}, s.Parts → (l, a, b) ∈ s.funcs → a.Deep ∧ b.Deep ∧ a.size < s.size ∧ b.size < s.size
  | .base _, _, h | .large _ _ _, _, h => by simp [SigF.funcs] at h
  | .func _ _ _ s, hd, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨hd.1, hd.2.1, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := funcs_ok (s := s) hd.2.2 h
      exact ⟨h₁, h₂, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩
  | .con _ _ s, hd, h | .val _ _ _ s, hd, h => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := funcs_ok (s := s) hd h
    exact ⟨h₁, h₂, by simp only [SigF.size]; omega, by simp only [SigF.size]; omega⟩

/-- The body of a functor `F` stops for the parameter of `a`, and matching what it gives against `b` stops. -/
def FieldT (γ : Den) (a b : SigF) (F : Den) : Prop :=
  ∀ s e γ₀, F = .fct s e γ₀ → (conc (selfE a γ)).WF [] → s.Ok (selfE a γ).bigOf →
    ∃ δ, Term e (bodyE (s.at (selfE a γ).bigOf) γ₀ (s.others (selfE a γ).bigOf)) δ ∧ Ev fun A => MatRun A b (.bind (selfE a γ) γ) (· = δ)

open Classical in
theorem funs_ev {γ α : Den} (hα : Fine α) : ∀ {s : SigF}, s.Parts → (∀ l a b, (l, a, b) ∈ s.funcs → ∀ F, α.bigOf.look l = some F → FieldT γ a b F) → ∀ L, Ev fun A => FunsRun A (s.wide L) γ (· = α)
  | .base _, _, _, _ => .of fun _ => funs_base
  | .large _ _ _, _, _, _ => .of fun _ => funs_large
  | .con _ _ s, hd, H, L => (funs_ev hα (s := s) hd H L).mp fun _ => funsRun_con
  | .val l _ _ s, hd, H, L => by
    obtain ⟨_, ht, _⟩ := low_term (dot_term (l := l) (var_term 0 (.bind hα .nil)))
    exact ((funs_ev hα (s := s) hd H L).and ht.1).mp fun _ ⟨h, h'⟩ => funsRun_val h fun α' e => by subst e; exact h'
  | .func l a b s, hd, H, L => by
    have h₁ := funs_ev hα (s := s) hd.2.2 (fun l' a' b' h => H l' a' b' (List.mem_cons_of_mem _ h)) L
    have h₂ : Ev fun A => ∀ α', α' = α → ∀ F, α'.bigOf.look l = some F → FieldRun A γ a b F := by
      cases hF : α.bigOf.look l with
      | none => exact .of fun A α' e F h => by rw [e, hF] at h; cases h
      | some F =>
        have hg := hα.bigOf.look hF
        have hT := H l a b List.mem_cons_self F hF
        have key : ∀ {s₀ : SigF} {e₀ : ExpF} {γ₀ : Den}, F = .fct s₀ e₀ γ₀ → s₀.Deep → Ev fun A => ∀ α', α' = α → ∀ F, α'.bigOf.look l = some F → FieldRun A γ a b F := fun {s₀ e₀ γ₀} eF hs₀ => by
          have r₁ := self_match _ s₀ a (Nat.le_refl _) hs₀ hd.1
          by_cases hc : (conc (selfE a γ)).WF [] ∧ s₀.Ok (selfE a γ).bigOf
          · obtain ⟨δ, h₃, h₄⟩ := hT s₀ e₀ γ₀ eF hc.1 hc.2
            refine ((r₁.and h₃.1).and h₄).mp fun A ⟨⟨r₁, r₂⟩, r₃⟩ => ?_
            rintro α' rfl F' hF' s' e' γ' rfl
            rw [hF, eF] at hF'; cases hF'
            exact ⟨hs₀.1, fun _ _ => ⟨(r₁ _ _).mono fun _ e => ⟨_, e⟩, r₂, (· = δ), h₃.2, r₃⟩⟩
          · refine .of fun A => ?_
            rintro α' rfl F' hF' s' e' γ' rfl
            rw [hF, eF] at hF'; cases hF'
            exact ⟨hs₀.1, fun h h' => absurd ⟨h, h'⟩ hc⟩
        cases hg with
        | fct hs₀ _ _ _ _ _ _ _ => exact key rfl hs₀
        | abs hs₀ _ => exact key rfl hs₀
        | _ =>
          refine .of fun A α' e F' h s' e' γ' h' => ?_
          rw [e, hF, h'] at h; cases h
    exact (h₁.and h₂).mp fun A ⟨h₁, h₂⟩ => funs_func hd.1.1 hd.2.1.1 h₁ h₂

theorem consE_wide (L : List String) : ∀ s : SigF, (s.wide L).consE = s.consE
  | .base _ | .large _ _ _ => rfl
  | .func _ _ _ s | .val _ _ _ s => consE_wide L s
  | .con _ _ s => by simp only [SigF.wide, SigF.consE, consE_wide L s]

/-- The environment of the functor fields -/
def typesE (s : SigF) (γ : Den) : Den := .bind (mkMod .int s.consE).erase γ

theorem mat_ev {s : SigF} {γ α : Den} (hs : s.Deep) (hα : Fine α) (H : ∀ l a b, (l, a, b) ∈ s.funcs → ∀ F, α.bigOf.look l = some F → FieldT (typesE s γ) a b F) (L : List String) :
    Ev fun A => MatRun A (s.wide L) γ (· = α) :=
  ((funs_ev hα hs.2 H L).and (fine_low hα).2.1).next fun _ ⟨h, h'⟩ => mat_of_funs (by rw [consE_wide]; exact h) fun α' e => by
    subst e; exact h'.mono fun _ _ => rfl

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
  | .sm _, h, _ | .tc _ _, h, _ | .mod _ _, h, _ | .fct _ _ _, h, _ | .nil, h, _ | .tail _, h, _ | .bind _ _, h, _ | .field _ _ _, h, _ => by cases h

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

/-- What is asked of a call -/
def CallT (δ α : Den) : Prop :=
  ∀ s e γ, δ = .fct s e γ → s.Scoped ∧ ((conc α).WF [] → α.erase = α → s.Ok α.bigOf → (Ev fun A => MatRun A (s.at α.bigOf) γ (· = α)) ∧
    ∃ β, Term e (bodyE (s.at α.bigOf) γ (s.others α.bigOf)) β ∧ Fine β)

open Classical in
theorem call_term {f e : ExpF} (hf : ∃ δ, Term f γ δ ∧ Fine δ) (he : ∃ δ, Term e γ δ ∧ Fine δ) (hc : ∀ δ α, Term f γ δ → Term e γ α → Fine δ → Fine α → CallT δ α) : ∃ δ, Term (.app f e) γ δ ∧ Fine δ := by
  obtain ⟨δ, htf, hδ⟩ := hf
  obtain ⟨α, hte, hα⟩ := he
  have hc := hc δ α htf hte hδ hα
  -- what the function is
  have ⟨β, hβ, hrun, hgive⟩ : ∃ β, Fine β ∧ (Ev fun A => α.erase = α → CallRun A δ α fun _ _ _ => True) ∧
      ((∀ s e₀ γ₀, δ = .fct s e₀ γ₀ → (conc α).WF [] → α.erase = α → s.Ok α.bigOf → Gives e₀ (bodyE (s.at α.bigOf) γ₀ (s.others α.bigOf)) (· = β)) ∧ ((∀ s e₀ γ₀, δ ≠ .fct s e₀ γ₀) → β = .sm .int)) := by
    by_cases hd : ∃ s e₀ γ₀, δ = .fct s e₀ γ₀
    · obtain ⟨s, e₀, γ₀, rfl⟩ := hd
      obtain ⟨hsc, h⟩ := hc s e₀ γ₀ rfl
      by_cases hk : (conc α).WF [] ∧ α.erase = α ∧ s.Ok α.bigOf
      · obtain ⟨h₁, β, h₂, h₃⟩ := h hk.1 hk.2.1 hk.2.2
        exact ⟨β, h₃, (h₁.and h₂.1).mp fun A ⟨h₁, h₂⟩ _ _ _ _ e => (by cases e; exact ⟨hsc, fun _ _ => ⟨h₁, h₂, trivial⟩⟩), fun _ _ _ e _ _ _ => (by cases e; exact h₂.2), fun h => absurd rfl (h _ _ _)⟩
      · exact ⟨.sm .int, .sm _, .of fun A he _ _ _ e => (by cases e; exact ⟨hsc, fun h₁ h₂ => absurd ⟨h₁, he, h₂⟩ hk⟩), fun _ _ _ e h₁ h₂ h₃ => (by cases e; exact absurd ⟨h₁, h₂, h₃⟩ hk), fun _ => rfl⟩
    · exact ⟨.sm .int, .sm _, .of fun _ _ s e γ h => absurd ⟨s, e, γ, h⟩ hd, fun s e γ h => absurd ⟨s, e, γ, h⟩ hd, fun _ => rfl⟩
  refine ⟨β, ⟨((htf.1.and hte.1).and hrun).next fun A ⟨⟨hrf, hre⟩, hr⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, hβ⟩
  · show (appA A _ _ Γ h₁ h₂).isSome
    unfold appA; dsimp only
    rw [AskR.congr_eq]
    refine AskR.andThen_some (hrf _ _ _ _ _ _ e) fun ms n₁ U₁ S₁ F hF => ?_
    have hF' := gives_sat htf.2 h₁ e hF
    rw [AskR.congr_eq]
    refine AskR.down_some fun n₂ U₂ S₂ F' _ hS₂ _ _ eF => ?_
    rw [hF'] at eF
    rw [AskR.congr_eq]
    split
    · rw [AskR.congr_eq]
      refine AskR.plain_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => Ask.congr_some (AskR.thenA_some (hre _ _ _ _ _ _ (by simp only [Den.erase_fill, e])) fun _ _ _ _ _ _ =>
        Ask.congr_some (Ask.small_some fun _ _ => Ask.check_some rfl fun _ _ _ _ _ => rfl)))
    · next s e₀ Γ₀ _ _ =>
      rw [AskR.congr_eq]
      refine AskR.andThen_some (hre _ _ _ _ _ _ (by simp only [Den.erase_fill, e])) fun ms' n₃ U₃ S₃ a ha => ?_
      have ha' := gives_sat hte.2 (Den.sub_PW hS₂ (Den.sub_PW hF.sub h₁ h₂) (Den.sub_low hF.sub h₂)) (by simp only [Den.erase_fill, e]) ha
      rw [AskR.congr_eq]
      refine AskR.down_some fun n₄ U₄ S₄ a' _ _ _ _ ea => ?_
      rw [AskR.congr_eq]
      refine call_some (R := fun _ _ _ => True) ?_
      rw [ea, ha', Den.erase_fill, Den.erase_fill, eF]
      exact hr (by rw [← ha', Den.erase_erase])
    all_goals rfl
  · rcases has_iff.mp h with ⟨_, a, b, _, _, rfl, h, _⟩ | ⟨F, a, _, _, h, hFw, h', haw, hc⟩
    · have := htf.2 _ _ _ _ e h
      exact (hgive.2 fun _ _ _ h => by rw [← this] at h; cases h).symm
    · have := htf.2 _ _ _ _ e h
      have ea := hte.2 _ _ _ _ e h'
      simp only at ea
      obtain ⟨s, e₀, Γ₀, rfl, _⟩ := id hc
      refine call_gives (R := (· = β)) hc hFw rfl fun hok => ?_
      have hcw := conc_WF haw
      rw [ea] at hok hcw ⊢
      exact hgive.1 _ _ _ this.symm hcw (by rw [← ea, Den.erase_erase]) hok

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
    simp only [mkMod, Den.erase, e.2]

theorem seal_term {s : SigF} {e : ExpF} (hs : s.Deep) (he : ∃ δ, Term e γ δ ∧ Fine δ) (hm : ∀ α, Term e γ α → Fine α → Ev fun A => MatRun A s γ (· = α)) :
    ∃ δ, Term (.seal e s) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, hδ⟩ := he
  refine ⟨selfE s γ, ⟨(ht.1.and (hm δ ht hδ)).next fun A ⟨hr, hm⟩ K n U Γ h₁ h₂ e => ?_, fun K Γ ns d e h => ?_⟩, self_good hs γ (.tail _)⟩
  · show (sealA A _ _ Γ h₁ h₂).isSome
    unfold sealA; split
    · rw [dite_eq_left hs.isScoped, AskR.congr_eq]
      exact AskR.const_some (O := HasShape K) (module_some e hr ht.2 fun _ _ _ _ _ _ _ _ em => by
        dsimp only; split
        · exact Ask.congr_some (Ask.list_some (hm _ _ _ _ _ _ _ _ _ _ (by rw [Den.erase_fill]; exact e) em) fun _ _ _ _ _ _ _ => Ask.congr_some self_some)
        · rfl)
    · rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := has_iff.mp h
    rw [self_erase h, ← e.2]; exact selfE_congr (Den.erase_erase Γ).symm rfl

open Classical in
theorem fn_term {s : SigF} {e : ExpF} (hs : s.Deep) (hde : e.Deep) (hγ : Fine γ) (he : ∃ δ, Term e (bodyE s γ) δ ∧ Fine δ) : ∃ δ, Term (.fn s e) γ δ ∧ Fine δ := by
  obtain ⟨δ, ht, _⟩ := he
  have run : Ev fun A => HasRun A (.fn s e) γ := ht.1.next fun A hr K n U Γ h₁ h₂ e => by
    show (fnA A _ _ Γ h₁ h₂).isSome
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
      rw [selfE_congr (show (Γ.fillIn _).erase = γ.erase by rw [Den.erase_fill, ← e, Den.erase_erase]) rfl]
    · rfl
  by_cases h : ∃ (K : List Kind) (Γ : Den) (ns : List Kind) (d : Den), (Γ.WF K ∧ Γ.erase = γ) ∧ Typing.has (.fn s e) K Γ ns d
  · obtain ⟨K, Γ, ns, d, ⟨hw, hΓ⟩, h⟩ := h
    obtain ⟨_, _, hsw, p, ms, b, hp, hb⟩ := has_iff.mp h
    exact ⟨.fct s e γ, ⟨run, fun K Γ ns d e h => by obtain ⟨_, rfl, _⟩ := has_iff.mp h; simp only [Den.erase, e.2]⟩, .fct hs hde hγ hΓ hw hsw hp hb⟩
  · exact ⟨.sm .int, ⟨run, fun K Γ ns d e h' => absurd ⟨K, Γ, ns, d, e, h'⟩ h⟩, .sm _⟩

theorem let_term {e e' : ExpF} (he : ∃ δ, Term e γ δ ∧ Fine δ) (he' : ∀ α, Term e γ α → Fine α → ∃ δ, Term e' (.bind (if e.isValue then .poly e γ α else α) γ) δ ∧ Fine δ) : ∃ δ, Term (.let_ e e') γ δ ∧ Fine δ := by
  obtain ⟨α, ht, hα⟩ := he
  have he' := he' α ht hα
  by_cases hv : e.isValue
  · rw [ite_eq_left hv] at he'
    obtain ⟨δ, ht', hδ⟩ := he'
    refine ⟨δ, ⟨(ht.1.and ht'.1).next fun A ⟨hr, hr'⟩ K n U Γ h₁ h₂ eγ => ?_, fun K Γ ns d eγ h => ?_⟩, hδ⟩
    · show (letA A _ _ Γ h₁ h₂).isSome
      unfold letA
      rw [dite_eq_left hv, AskR.congr_eq]
      refine AskR.andThen_some (hr _ _ _ _ _ _ eγ) fun ms n₁ U₁ S₁ a ha => ?_
      have ea := gives_sat ht.2 h₁ eγ ha
      dsimp only; split
      · rw [AskR.congr_eq]; exact hr' _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, eγ, ea])
      · rfl
    · have h := has_iff.mp h
      simp only [Step, hv, ite_true] at h
      obtain ⟨a, h₁, h₂⟩ := h
      have ha : a.WF K := by have := typing_WF h₁ eγ.1; simpa using this
      exact ht'.2 _ _ _ _ ⟨show (Den.bind (.poly e Γ a) Γ).WF K from ⟨⟨eγ.1, ha⟩, eγ.1⟩, by simp only [Den.erase, eγ.2, show a.erase = α from ht.2 _ _ _ _ eγ h₁]⟩ h₂
  · rw [ite_eq_right hv] at he'
    obtain ⟨δ, ht', hδ⟩ := he'
    refine ⟨δ, ⟨(ht.1.and ht'.1).next fun A ⟨hr, hr'⟩ K n U Γ h₁ h₂ eγ => ?_, fun K Γ ns d eγ h => ?_⟩, hδ⟩
    · show (letA A _ _ Γ h₁ h₂).isSome
      unfold letA
      rw [dite_eq_right hv, AskR.congr_eq]
      refine AskR.andThen_some (hr _ _ _ _ _ _ eγ) fun ms n₁ U₁ S₁ a ha => ?_
      have ea := gives_sat ht.2 h₁ eγ ha
      rw [AskR.congr_eq]
      exact AskR.prepend_some (hr' _ _ _ _ _ _ (by simp only [Den.erase, Den.erase_fill, eγ, ea]))
    · have h := has_iff.mp h
      simp only [Step, hv] at h
      obtain ⟨_, a, _, _, h₁, h₂⟩ := h
      exact ht'.2 _ _ _ _ ⟨show (Den.bind a Γ).WF _ from ⟨typing_WF h₁ eγ.1, eγ.1.weaken _⟩, by simp only [Den.erase, eγ.2, show a.erase = α from ht.2 _ _ _ _ eγ h₁]⟩ h₂

theorem const_some' {n : Nat} {U : Unks} {K : List Kind} {e : ExpF} {t : Ty} {Γ : Den} {ht : PWF U K t .ty} {hl : t.unks = []} {hf : ∀ θ, t.fillIn θ = t}
    {h : ∀ Γ ns d, (ns = [] ∧ d = .sm t) ↔ Typing.has e K Γ ns d} : (constA (n := n) e t Γ ht hl hf h).isSome := by
  unfold constA; rw [AskR.congr_eq]; exact AskR.plain_some rfl

/-- An expression that is a small type at once -/
theorem small_term {e : ExpF} (h₁ : ∀ A : Algo, HasRun A.next e γ) (h₂ : ∀ K Γ ns d, Typing.has e K Γ ns d → d.IsSmall) : ∃ δ, Term e γ δ ∧ Fine δ :=
  ⟨.sm .int, ⟨ofAny.next fun A _ => h₁ A, fun K Γ ns d _ h => by have := h₂ _ _ _ _ h; cases d <;> first | rfl | exact this.elim⟩, .sm _⟩

end

/-! ## Expressions that have a type

If `e` has a type in an environment with unknown tails, then the algorithm stops for `e` when the tails are known, whatever they are: what `e` does cannot depend on them. This is used for the
bodies of functors. A call checks the body for the large fields that the argument has, and the definition was checked without knowing them. By induction on the typing, as `fill_typing`. -/

theorem int_term : ∃ δ, Term .int γ δ ∧ Fine δ := small_term (fun _ _ _ _ _ _ _ _ => const_some' (hl := rfl) (hf := fun _ => rfl) (h := int_iff)) fun K Γ ns d h => by rw [(has_iff.mp h).2]; trivial
theorem bool_term : ∃ δ, Term .bool γ δ ∧ Fine δ := small_term (fun _ _ _ _ _ _ _ _ => const_some' (hl := rfl) (hf := fun _ => rfl) (h := bool_iff)) fun K Γ ns d h => by rw [(has_iff.mp h).2]; trivial
theorem emp_term : ∃ δ, Term .emp γ δ ∧ Fine δ := small_term (fun _ _ _ _ _ _ _ _ => const_some' (hl := rfl) (hf := fun _ => rfl) (h := emp_iff)) fun K Γ ns d h => by rw [(has_iff.mp h).2]; trivial
theorem typ_term {w : WTy} : ∃ δ, Term (.typ w) γ δ ∧ Fine δ := small_term (fun A K n U Γ h₁ h₂ _ => by
    show (typA w Γ h₁ h₂).isSome
    unfold typA; rw [AskR.congr_eq]; exact AskR.plain_some (AskT.next_some (resolve_some w) fun _ _ _ _ _ _ _ _ => rfl)) fun K Γ ns d h => by
  obtain ⟨_, _, h, _⟩ := has_iff.mp h; rw [h]; trivial
theorem tcon_term {m : Nat} {w : WTy} : ∃ δ, Term (.tcon m w) γ δ ∧ Fine δ := ⟨.tc m .int, ⟨ofAny.next fun A _ K n U Γ h₁ h₂ _ => by
    show (tconA m w Γ h₁ h₂).isSome
    unfold tconA; rw [AskR.congr_eq]; exact AskR.plain_some (AskT.next_some (resolveO_some w) fun _ _ _ _ _ _ _ _ => rfl), fun K Γ ns d _ h => by
  obtain ⟨_, _, h, _⟩ := has_iff.mp h; rw [h]; rfl⟩, .tc _ _⟩

/-- What is to be shown of a typing -/
def StopR : Rel where
  has e K Γ ns d := Typing.has e K Γ ns d ∧ (e.Deep → ∀ (K₂ B : List Kind) (N : Nat → List String) (Γ' : Den), B <+: K₂ → KLe K K₂ → FillInv K N → Γ.WF K → Γ'.WF K₂ → Fill N B Γ Γ' → Fine Γ'.erase →
    ∃ δ, Term e Γ'.erase δ ∧ Fine δ)
  mat s K Γ a own := Typing.mat s K Γ a own ∧ ∀ (s₀ : SigF) (L₁ L₂ : List String), s = s₀.wide L₁ → s₀.Deep → s₀.WF → ∀ (K₂ B : List Kind) (N : Nat → List String) (Γ' a' : Den), B <+: K₂ → KLe K K₂ → FillInv K N →
    Γ.WF K → Γ'.WF K₂ → a.WF K → a'.WF K₂ → Fill N B Γ Γ' → Fill N B a a' → Fine a'.erase → Ev fun A => MatRun A (s₀.wide L₂) Γ'.erase (· = a'.erase)

theorem stopR_le : StopR.Le Typing := ⟨fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1⟩

section
variable {N : Nat → List String} {B K K₂ : List Kind} {Γ Γ' : Den}

/-- The rest of a good argument is good. -/
theorem fine_rest {s : SigF} {a : Den} (h : Fine a.erase) : Fine (s.others a.bigOf).erase := by
  rw [← others_erase, Den.erase_bigOf]; exact h.bigOf.others s

theorem bodyE_eq {s : SigF} {K : List Kind} {Γ p a : Den} (h : SelfF (s.at a.bigOf) K Γ p (s.others a.bigOf)) : bodyE (s.at a.erase.bigOf) Γ.erase (s.others a.erase.bigOf) = (Den.bind p Γ).erase := by
  simp only [bodyE, Den.erase, self_erase h, at_erase]
  rw [← Den.erase_bigOf, others_erase, selfE_congr (Den.erase_erase Γ) (Den.erase_erase _)]

/-- Calls, from what is known about the parts of the typing -/
theorem call_ih (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) {F F' a a' d : Den} {ns : List Kind} (h : Call StopR F K a ns d) (hF : F.WF K) (hF' : F'.WF K₂) (ha : a.WF K) (ha' : a'.WF K₂)
    (hf : Fill N B F F') (hfa : Fill N B a a') (hgF : Fine F'.erase) (hga : Fine a'.erase) : CallT F'.erase a'.erase := by
  obtain ⟨s, e, Γ, rfl, hok, own, p, b, h₁, h₂, h₃, rfl⟩ := h
  cases hf with
  | @fct _ _ _ Γ' hΓ =>
  intro s' e' γ' eq
  simp only [Den.erase, Den.fct.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have hs : s.Deep := by simp only [Den.erase] at hgF; cases hgF <;> assumption
  have hmat : Ev fun A => MatRun A (s.at a'.erase.bigOf) Γ'.erase (· = a'.erase) :=
    h₁.2 s _ _ rfl hs hF.1 K₂ B N Γ' a' hB hK hN hF.2 hF'.2 ha ha' hΓ hfa hga
  refine ⟨hs.1, fun _ _ _ => ⟨hmat, ?_⟩⟩
  obtain ⟨_, hL, N', p', hold, hinv, h₄, h₅, _⟩ := call_open hK hN hF.1 hF'.2 ha ha' hok h₁.1 h₂ hΓ hfa
  simp only [Den.erase] at hgF
  cases hgF with
  | abs _ hb => exact ⟨_, any_term hb.1 _, self_good hb _ (.tail _)⟩
  | fct _ he hγ _ _ _ _ _ =>
    have hp : p.WF (K ++ (s.at a.bigOf).kinds) := h₂.choose_spec.2.2
    have hp' : p'.WF (K₂ ++ (s.at a'.bigOf).kinds) := h₄.choose_spec.2.2
    rw [bodyE_eq h₄]
    refine h₃.2 he _ B N' (.bind p' Γ') (hB.trans (List.prefix_append _ _)) (hK.append (kinds_le s hL)) hinv ⟨hp, hF.2.weaken _⟩ ⟨hp', hF'.2.weaken _⟩ (.bind h₅ (hΓ.mono hold)) (.bind ?_ hγ)
    rw [self_erase h₄]; exact self_good (deep_wide _ hs) _ (fine_rest hga)

/-- The functor fields -/
theorem funs_ih (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) {m big big' : Den} (hΓ : Fill N B Γ Γ') (hb : Fill N B big big') (hw : Γ.WF K) (hw' : Γ'.WF K₂) (hwb : big.WF K) (hwb' : big'.WF K₂)
    (hga : Fine big'.erase) {own : Nat → Ty} {l : String} {a b : SigF} {F : Den} (hF : big'.erase.look l = some F) : ∀ {s : SigF} {n : Nat}, s.Parts → MatFuns StopR K Γ m big own s n → (l, a, b) ∈ s.funcs → FieldT Γ'.erase a b F
  | .base _, _, _, _, h | .large _ _ _, _, _, _, h => by simp [SigF.funcs] at h
  | .con _ _ s, _, hd, ⟨_, h⟩, hm | .val _ _ _ s, _, hd, ⟨_, h⟩, hm => funs_ih hB hK hN hΓ hb hw hw' hwb hwb' hga hF (s := s) hd h hm
  | .func l₀ a₀ b₀ s, _, hd, ⟨⟨F₀, p, ms, d, own', h₁, ha, hbw, h₂, h₃, hok, h₄⟩, h₅⟩, hm => by
    refine (List.mem_cons.mp hm).elim (fun hm => ?_) fun hm => funs_ih hB hK hN hΓ hb hw hw' hwb hwb' hga hF (s := s) hd.2.2 h₅ hm
    cases hm
    obtain ⟨F', h₆, hfF⟩ := hb.look h₁
    have eF : F = F'.erase := by rw [Den.erase_look, h₆] at hF; exact (Option.some.inj hF).symm
    obtain ⟨p', h₇, hp⟩ := self_fill₀ ha hK hΓ hw' h₂
    have hpw := h₂.choose_spec.2.2
    have hpw' := h₇.choose_spec.2.2
    have hFw := Den.look_WF hwb h₁
    have hFw' := Den.look_WF hwb' h₆
    have hK' := hK.append (.refl a.kinds)
    have hB' := hB.trans (List.prefix_append K₂ a.kinds)
    have ep : p'.erase = selfE a Γ'.erase := by rw [self_erase h₇]; exact selfE_congr (Den.erase_erase _).symm rfl
    have hgp : Fine p'.erase := by rw [ep]; exact self_good hd.1 _ (.tail _)
    have hgF : Fine F'.erase := by rw [← eF]; exact hga.look hF
    have hcall := call_ih hB' hK' (hN.append _) h₃ (hFw.weaken _) (hFw'.weaken _) hpw hpw' hfF hp hgF hgp
    obtain ⟨d', h₈, hfd⟩ := call_fill hB' hK' (hN.append _) (Call_mono fill_typing (Call_mono stopR_le h₃)) (hFw.weaken _) (hFw'.weaken _) hpw hpw' hfF hp
    intro s₀ e₀ γ₀ eq hcw hok'
    subst eF
    rw [← ep] at hcw hok' ⊢
    obtain ⟨_, h⟩ := hcall s₀ e₀ γ₀ eq
    obtain ⟨_, δ, hδ, hgδ⟩ := h hcw (Den.erase_erase _) hok'
    refine ⟨δ, hδ, ?_⟩
    have ed : d'.erase = δ := call_gives (R := (· = δ)) h₈ (hFw'.weaken _) eq fun _ => hδ.2
    have hdw := call_WF (Call_mono stopR_le h₃) (hFw.weaken _) hpw
    have hdw' := call_WF h₈ (hFw'.weaken _) hpw'
    have := h₄.2 b [] [] (wide_nil b).symm hd.2.1 hbw _ B N (.bind p' Γ') d' (hB'.trans (List.prefix_append _ _)) (hK'.append (.refl _)) ((hN.append _).append _) ⟨hpw.weaken _, (hw.weaken _).weaken _⟩
      ⟨hpw'.weaken _, (hw'.weaken _).weaken _⟩ hdw hdw' (.bind hp hΓ) hfd (by rw [ed]; exact hgδ)
    rw [wide_nil, ed] at this; exact this

theorem stop_step : (Step StopR).Le StopR := by
  constructor
  · intro e K Γ ns d h
    have hT : Typing.has e K Γ ns d := typing_intro.1 _ _ _ _ _ ((Step_mono stopR_le).1 _ _ _ _ _ h)
    refine ⟨hT, fun hd K₂ B N Γ' hB hK hN hΓ hΓ' hf hg => ?_⟩
    -- a typing where more is known, and its skeleton
    have fill : ∀ {e : ExpF} {ms : List Kind} {a : Den}, Typing.has e K Γ ms a → ∃ a', Typing.has e K₂ Γ' ms a' ∧ Fill N B a a' ∧ ∀ {δ}, Term e Γ'.erase δ → a'.erase = δ := fun h => by
      obtain ⟨a', h₁, h₂⟩ := (fill_typing.1 _ _ _ _ _ h).2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      exact ⟨a', h₁, h₂, fun ht => ht.2 _ _ _ _ ⟨hΓ', rfl⟩ h₁⟩
    have ih : ∀ {e : ExpF} {ms : List Kind} {a : Den}, StopR.has e K Γ ms a → e.Deep → ∃ δ, Term e Γ'.erase δ ∧ Fine δ := fun h hd => h.2 hd K₂ B N Γ' hB hK hN hΓ hΓ' hf hg
    cases e with
    | var x => exact var_term x hg
    | int => exact int_term
    | bool => exact bool_term
    | emp => exact emp_term
    | typ w => exact typ_term
    | tcon m w => exact tcon_term
    | anyV n w => exact ⟨_, anyV_term _, .sm _⟩
    | any s => exact ⟨_, any_term (SigF.Deep.isScoped hd) _, self_good hd _ (.tail _)⟩
    | lam e =>
      obtain ⟨_, a, b, ms, _, ha, h₁, _⟩ := h
      exact lam_term (h₁.2 hd K₂ B N (.bind (.sm a) Γ') hB hK hN ⟨ha, hΓ⟩ ⟨hK.wf ha, hΓ'⟩ (.bind (.sm a) hf) (.bind (.sm _) hg))
    | ref e => obtain ⟨_, _, _, _, h₁, _⟩ := h; exact ref_term (ih h₁ hd)
    | low e => obtain ⟨_, _, _, _, h₁, _⟩ := h; exact low_term (ih h₁ hd)
    | drop e l => obtain ⟨_, _, _, _, _, h₁, _⟩ := h; exact drop_term (ih h₁ hd)
    | dot e l => obtain ⟨_, _, _, _, _, h₁, _⟩ := h; exact dot_term (ih h₁ hd)
    | ext e l e' => obtain ⟨_, _, _, _, _, _, _, h₁, _, _, _, _, h₂, _⟩ := h; exact ext_term (ih h₁ hd.1) (ih h₂ hd.2)
    | extP e l e' => obtain ⟨_, _, _, _, _, _, _, h₁, _, _, _, _, h₂, _⟩ := h; exact extP_term (ih h₁ hd.1) (ih h₂ hd.2)
    | app f e =>
      rcases h with ⟨_, a, b, ms, ms', _, h₁, _, h₂⟩ | ⟨F, a, ms, ms', h₁, hF, h₂, ha, h₃⟩
      · refine call_term (ih h₁ hd.1) (ih h₂ hd.2) fun δ α hδ _ _ _ => ?_
        obtain ⟨F', _, h₃, h₄⟩ := fill h₁.1
        cases h₃
        rw [← h₄ hδ]; exact fun _ _ _ h => by cases h
      · refine call_term (ih h₁ hd.1) (ih h₂ hd.2) fun δ α hδ hα hgδ hgα => ?_
        obtain ⟨F', h₄, h₅, e₁⟩ := fill h₁.1
        obtain ⟨a', h₆, h₇, e₂⟩ := fill h₂.1
        have hF' := fill_scope hB hK h₅ hF (typing_WF h₄ hΓ')
        have ha' := fill_scope hB hK h₇ ha (typing_WF h₆ hΓ')
        rw [← e₁ hδ] at hgδ ⊢; rw [← e₂ hα] at hgα ⊢
        exact call_ih hB hK hN h₃ hF hF' ha ha' h₅ h₇ hgδ hgα
    | «seal» e s =>
      obtain ⟨_, hs, a, own, ms, h₁, ha, _, h₂, _⟩ := h
      refine seal_term hd.2 (ih h₁ hd.1) fun α hα hgα => ?_
      obtain ⟨a', h₆, h₇, e₂⟩ := fill h₁.1
      have ha' := fill_scope hB hK h₇ ha (typing_WF h₆ hΓ')
      rw [← e₂ hα] at hgα ⊢
      have := h₂.2 s [] [] (wide_nil s).symm hd.2 hs K₂ B N Γ' a' hB hK hN hΓ hΓ' ha ha' hf h₇ hgα
      rwa [wide_nil] at this
    | fn s e =>
      obtain ⟨_, _, hs, p, ms, b, h₁, h₂⟩ := h
      obtain ⟨p', h₃, h₄⟩ := self_fill₀ hs hK hf hΓ' h₁
      have ep : p'.erase = selfE s Γ'.erase := by rw [self_erase h₃]; exact selfE_congr (Den.erase_erase _).symm rfl
      have := h₂.2 hd.2 _ B N (.bind p' Γ') (hB.trans (List.prefix_append _ _)) (hK.append (.refl _)) (hN.append _) ⟨h₁.choose_spec.2.2, hΓ.weaken _⟩ ⟨h₃.choose_spec.2.2, hΓ'.weaken _⟩ (.bind h₄ hf)
        (.bind (by rw [ep]; exact self_good hd.1 _ (.tail _)) hg)
      refine fn_term hd.1 hd.2 hg ?_
      simp only [Den.erase, ep] at this; exact this
    | let_ e e' =>
      simp only [Step] at h
      split at h
      · next hv =>
        obtain ⟨a, h₁, h₂⟩ := h
        refine let_term (ih h₁ hd.1) fun α hα hgα => ?_
        rw [ite_eq_left hv]
        obtain ⟨a', h₃, h₄, e₂⟩ := fill h₁.1
        have ha : a.WF K := by have := typing_WF h₁.1 hΓ; simpa using this
        have ha' : a'.WF K₂ := by have := typing_WF h₃ hΓ'; simpa using this
        have := h₂.2 hd.2 K₂ B N (.bind (.poly e Γ' a') Γ') hB hK hN ⟨⟨hΓ, ha⟩, hΓ⟩ ⟨⟨hΓ', ha'⟩, hΓ'⟩ (.bind (.poly e hf h₄) hf) (.bind (.poly (by rw [← e₂ hα] at hα; exact hα) (by rw [e₂ hα]; exact hgα) (by rw [e₂ hα]; exact hgα)) hg)
        simp only [Den.erase, e₂ hα] at this; exact this
      · next hv =>
        obtain ⟨ms, a, ns', _, h₁, h₂⟩ := h
        refine let_term (ih h₁ hd.1) fun α hα hgα => ?_
        rw [ite_eq_right hv]
        obtain ⟨a', h₃, h₄, e₂⟩ := fill h₁.1
        have := h₂.2 hd.2 (K₂ ++ ms) B N (.bind a' Γ') (hB.trans (List.prefix_append _ _)) (hK.append (.refl _)) (hN.append _) ⟨typing_WF h₁.1 hΓ, hΓ.weaken _⟩ ⟨typing_WF h₃ hΓ', hΓ'.weaken _⟩ (.bind h₄ hf)
          (.bind (by rw [e₂ hα]; exact hgα) hg)
        simp only [Den.erase, e₂ hα] at this; exact this
  · intro s K Γ a own h
    have hT := typing_intro.2 _ _ _ _ _ ((Step_mono stopR_le).2 _ _ _ _ _ h)
    refine ⟨hT, fun s₀ L₁ L₂ es hd hs K₂ B N Γ' a' hB hK hN hΓ hΓ' ha ha' hf hfa hga => mat_ev hd hga (fun l a₀ b₀ hm F hF => ?_) L₂⟩
    subst es
    obtain ⟨r, big, r', h₁, _, _, h₆, _⟩ := h
    rw [matFuns_wide, typesOf_wide, wide_kinds] at h₆
    obtain ⟨big', hm', hb, _⟩ := hfa.isMod h₁
    have hw := h₁.wf.mp ha
    have hw' := hm'.wf.mp ha'
    have hfit : ∀ j k, s₀.kinds[j]? = some k → (own j).WF K k := fun j k hj => by
      have := (kinds_le s₀ (L₁ := []) (L₂ := L₁) (by simp))
      rw [wide_nil] at this
      have h₇ := this.2 j k hj
      cases k with
      | ty | con _ => exact mat_fit hT ha j _ h₇
      | row ls => obtain ⟨ls', h₈, h₉⟩ := h₇; exact (mat_fit hT ha j _ h₈).mono_row h₉
    have ea : a'.erase.bigOf = big'.erase := by rw [← Den.erase_bigOf, bigOf_mod hm']
    rw [ea] at hF
    have := funs_ih hB hK hN (.bind (.refl (typesOf s₀ own)) hf) hb ⟨typesOf_WF hs hfit, hΓ⟩ ⟨typesOf_WF hs fun j k hj => hK.wf (hfit j k hj), hΓ'⟩ hw.2 hw'.2 (by rw [← ea]; exact hga.bigOf) hF hd.2 h₆ hm
    simp only [Den.erase, types_skel] at this; exact this

end

theorem stop_typing : Typing.Le StopR := typing_le stop_step

/-! ## Every expression -/

/-- The body of a good functor stops, for the large fields of any good argument. -/
theorem body_term {s : SigF} {e : ExpF} {γ α : Den} (hF : Fine (.fct s e γ)) (hα : Fine α) (hc : (conc α).WF []) (he : α.erase = α) (hok : s.Ok α.bigOf) :
    ∃ β, Term e (bodyE (s.at α.bigOf) γ (s.others α.bigOf)) β ∧ Fine β := by
  cases hF with
  | abs _ hb => exact ⟨_, any_term hb.1 _, self_good hb _ (.tail _)⟩
  | @fct _ _ _ hs hd hγ K ms Γ p b hΓ hw hsw hp hb =>
    have ec : (conc α).erase = α := by rw [conc_erase, he]
    have hbw : (conc α).bigOf.WF K := by have := (bigOf_WF hc).weaken K; simpa using this
    have hok' : s.Ok (conc α).bigOf := ok_erase.mp (by rw [ec]; exact hok)
    obtain ⟨N, p', hinv, hK, h₃, h₄⟩ := open_rest hsw hw hbw hok' hp
    have hgr : Fine (s.others (conc α).bigOf).erase := fine_rest (by rw [ec]; exact hα)
    have := (stop_typing.1 _ _ _ _ _ hb).2 hd _ K N (.bind p' Γ) (List.prefix_append _ _) hK hinv ⟨hp.choose_spec.2.2, hw.weaken _⟩ ⟨h₃.choose_spec.2.2, hw.weaken _⟩ (.bind h₄ (.refl Γ))
      (.bind (by rw [self_erase h₃]; exact self_good (deep_wide _ hs) _ hgr) (by rw [hΓ]; exact hγ))
    rw [← bodyE_eq h₃, ec, hΓ] at this; exact this

/-- Matching good modules stops. -/
theorem good_mat : ∀ (n : Nat) (s : SigF), s.size ≤ n → s.Deep → ∀ {α : Den}, Fine α → ∀ (γ : Den) (L : List String), Ev fun A => MatRun A (s.wide L) γ (· = α)
  | 0, s, h, _, _, _, _, _ => by cases s <;> simp only [SigF.size] at h <;> omega
  | n + 1, s, hn, hs, α, hα, γ, L => mat_ev hs hα (fun l a b hm F hF s₀ e₀ γ₀ eF hc hok => by
      obtain ⟨ha, hb, h₁, h₂⟩ := funcs_ok hs.2 hm
      have hgp : Fine (selfE a (typesE s γ)) := self_good ha _ (.tail _)
      subst eF
      obtain ⟨δ, hδ, hgδ⟩ := body_term (hα.bigOf.look hF) hgp hc (by unfold selfE; exact Den.erase_erase _) hok
      have := good_mat n b (by omega) hb hgδ (.bind (selfE a (typesE s γ)) (typesE s γ)) []
      rw [wide_nil] at this
      exact ⟨δ, hδ, this⟩) L

/-- **Every expression stops in a good environment**, and gives something good. -/
theorem stops : ∀ (e : ExpF), e.Deep → ∀ γ, Fine γ → ∃ δ, Term e γ δ ∧ Fine δ
  | .var x, _, _, hγ => var_term x hγ
  | .int, _, _, _ => int_term
  | .bool, _, _, _ => bool_term
  | .emp, _, _, _ => emp_term
  | .typ _, _, _, _ => typ_term
  | .tcon _ _, _, _, _ => tcon_term
  | .lam e, h, _, hγ => lam_term (stops e h _ (.bind (.sm _) hγ))
  | .ref e, h, γ, hγ => ref_term (stops e h γ hγ)
  | .app f e, h, γ, hγ => call_term (stops f h.1 γ hγ) (stops e h.2 γ hγ) fun δ α _ _ hδ hα s e₀ γ₀ eq => by
      subst eq
      have hs : s.Deep := by cases hδ <;> assumption
      exact ⟨hs.1, fun hc he hok => ⟨good_mat _ s (Nat.le_refl _) hs hα γ₀ _, body_term hδ hα hc he hok⟩⟩
  | .ext e _ e', h, γ, hγ => ext_term (stops e h.1 γ hγ) (stops e' h.2 γ hγ)
  | .drop e _, h, γ, hγ => drop_term (stops e h γ hγ)
  | .low e, h, γ, hγ => low_term (stops e h γ hγ)
  | .extP e _ e', h, γ, hγ => extP_term (stops e h.1 γ hγ) (stops e' h.2 γ hγ)
  | .anyV _ _, _, γ, _ => ⟨_, anyV_term γ, .sm _⟩
  | .dot e _, h, γ, hγ => dot_term (stops e h γ hγ)
  | .seal e s, h, γ, hγ => seal_term h.2 (stops e h.1 γ hγ) fun α _ hα => by have := good_mat _ s (Nat.le_refl _) h.2 hα γ []; rwa [wide_nil] at this
  | .let_ e e', h, γ, hγ => let_term (stops e h.1 γ hγ) fun α ht hα => by
      split
      · exact stops e' h.2 _ (.bind (.poly ht hα hα) hγ)
      · exact stops e' h.2 _ (.bind hα hγ)
  | .fn s e, h, γ, hγ => fn_term h.1 h.2 hγ (stops e h.2 _ (.bind (self_good h.1 γ (.tail _)) hγ))
  | .any s, h, γ, _ => ⟨_, any_term (SigF.Deep.isScoped h) γ, self_good h γ (.tail _)⟩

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
  | .large _ _ _ => .isTrue trivial
  | .func _ a b s => @instDecidableAnd _ _ (@instDecidableAnd _ _ inferInstance a.decParts) (@instDecidableAnd _ _ (@instDecidableAnd _ _ inferInstance b.decParts) s.decParts)
  | .con _ _ s | .val _ _ _ s => s.decParts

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
  | .var _ | .int | .bool | .emp | .typ _ | .tcon _ _ | .anyV _ _ => .isTrue trivial

instance (e : ExpF) : Decidable e.Deep := e.decDeep

/-- **Whether a program has a type is decidable.** -/
def typable (e : ExpF) (he : e.Deep) : Decidable (∃ ns d, HasDen e [] .nil ns d) :=
  match h : principal e he with
  | none => .isFalse fun ⟨ns, d, h'⟩ => principal_none h ns d h'
  | some σ => .isTrue ⟨_, _, (principal_some h _ _).mpr σ.inst_some⟩

end OneML.Principal
