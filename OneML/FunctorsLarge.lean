import OneML.FunctorsSubst

/-!
# Rests with large fields: checking the definition is enough (`docs/inference-parity.md`)

The body of a functor with a large rest is checked for a parameter with an unknown tail, `Den.tail false`. A call types it again, with the large fields that the argument
has. Here it is shown that this cannot fail: `call_ok`.

`Fill N B d d'`: `d'` is `d`, where unknown tails may have become fields. `N i` are the labels that are new for the rest `con i`, so a module may only get new labels that its small
rest was not said to lack. The new fields are in the scope `B`.
-/

namespace OneML.Principal

open Ty

/-! ## The rest of a row -/

def Ty.tailCon : Ty → Option Nat
  | .con i => some i
  | .cons _ _ r => r.tailCon
  | _ => none

theorem tail_insert (l : String) (a : Ty) : ∀ r : Ty, (r.insert l a).tailCon = r.tailCon
  | .cons m c r => by
    simp only [Ty.insert]; split
    · rfl
    · simp only [Ty.tailCon]; exact tail_insert l a r
  | .int | .bool | .con _ | .unk _ | .arr _ _ | .typ _ | .rcd _ | .nil | .app _ _ | .lam _ _ | .bv _ _ => rfl

theorem tail_without (ls : List String) : ∀ r : Ty, (r.without ls).tailCon = r.tailCon
  | .cons m c r => by
    simp only [Ty.without]; split
    · exact tail_without ls r
    · simp only [Ty.tailCon]; exact tail_without ls r
  | .int | .bool | .con _ | .unk _ | .arr _ _ | .typ _ | .rcd _ | .nil | .app _ _ | .lam _ _ | .bv _ _ => rfl

theorem tail_subst {K : List Kind} {s : Nat → Ty} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) → (r.subst s).tailCon = r.tailCon.bind fun i => (s i).tailCon
  | .con _, _, _ | .nil, _, _ => rfl
  | .cons l a r, ls, h => by simp only [Ty.subst, tail_insert, Ty.tailCon]; exact tail_subst h.2.2.1

/-- What it means that a row lacks labels -/
theorem row_iff {K : List Kind} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) ↔ r.WF K (.row []) ∧ (∀ l ∈ ls, r.look l = none) ∧ ∀ i, r.tailCon = some i → ∃ ls₀, K[i]? = some (.row ls₀) ∧ ∀ l ∈ ls, l ∈ ls₀
  | .con i, ls => ⟨fun ⟨ls₀, h, h'⟩ => ⟨⟨ls₀, h, fun _ h => by cases h⟩, fun _ _ => rfl, fun j e => by cases e; exact ⟨ls₀, h, h'⟩⟩, fun ⟨_, _, h⟩ => h i rfl⟩
  | .nil, ls => ⟨fun _ => ⟨trivial, fun _ _ => rfl, fun _ e => by cases e⟩, fun _ => trivial⟩
  | .cons l a r, ls => by
    constructor
    · intro h
      have h₁ := row_iff.mp h.2.2.1
      refine ⟨⟨by simp, h.2.1, h.2.2.1.mono_row (by simp), h.2.2.2⟩, fun l' h' => look_of_WF h h', fun i e => ?_⟩
      obtain ⟨ls₀, h₂, h₃⟩ := h₁.2.2 i e
      exact ⟨ls₀, h₂, fun l' h' => h₃ l' (List.mem_cons_of_mem _ h')⟩
    · rintro ⟨h₁, h₂, h₃⟩
      have hl : l ∉ ls := fun h => by have := h₂ l h; simp [Ty.look] at this
      have h₄ := row_iff.mp h₁.2.2.1
      refine ⟨hl, h₁.2.1, row_iff.mpr ⟨h₄.1, fun l' h' => ?_, fun i e => ?_⟩, h₁.2.2.2⟩
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact h₄.2.1 _ (by simp)
        · have := h₂ l' h'
          have hne : l' ≠ l := fun e => hl (e ▸ h')
          simpa [Ty.look, hne] using this
      · obtain ⟨ls₀, h₅, h₆⟩ := h₃ i e
        obtain ⟨ls₁, h₇, h₈⟩ := h₄.2.2 i e
        rw [h₅] at h₇; cases h₇
        exact ⟨ls₀, h₅, fun l' h' => (List.mem_cons.mp h').elim (fun e => h₈ _ (by simp [e])) (h₆ l')⟩
  | .int, _ | .bool, _ | .unk _, _ | .arr _ _, _ | .typ _, _ | .rcd _, _ | .app _ _, _ | .lam _ _, _ | .bv _ _, _ => ⟨fun h => h.elim, fun h => h.1.elim⟩

theorem row_and {K : List Kind} {r : Ty} {ls ls' : List String} (h : r.WF K (.row ls)) (h' : r.WF K (.row ls')) : r.WF K (.row (ls ++ ls')) := by
  obtain ⟨h₁, h₂, h₃⟩ := row_iff.mp h
  obtain ⟨_, h₄, h₅⟩ := row_iff.mp h'
  refine row_iff.mpr ⟨h₁, fun l hl => (List.mem_append.mp hl).elim (h₂ l) (h₄ l), fun i e => ?_⟩
  obtain ⟨ls₀, h₆, h₇⟩ := h₃ i e
  obtain ⟨ls₁, h₈, h₉⟩ := h₅ i e
  rw [h₆] at h₈; cases h₈
  exact ⟨ls₀, h₆, fun l hl => (List.mem_append.mp hl).elim (h₇ l) (h₉ l)⟩

/-! ## Rests that lack more -/

/-- The same constants; rests in `K₂` may lack more labels. -/
def KLe (K K₂ : List Kind) : Prop := K.length = K₂.length ∧ Repl K K₂ .con

theorem KLe.refl (K : List Kind) : KLe K K := ⟨rfl, fun _ _ h => con_WF h⟩

theorem KLe.wf {K K₂ : List Kind} (h : KLe K K₂) {t : Ty} {k : Kind} {o : Option Nat} (ht : t.WF K k o) : t.WF K₂ k o := by
  have := Ty.subst_WF h.2 ht
  rwa [Ty.subst_id (fun _ _ => rfl) ht] at this

theorem KLe.append {K K₂ ks ks' : List Kind} (h : KLe K K₂) (h' : KLe ks ks') : KLe (K ++ ks) (K₂ ++ ks') := by
  refine ⟨by simp [h.1, h'.1], fun i k hi => ?_⟩
  by_cases hlt : i < K.length
  · rw [List.getElem?_append_left hlt] at hi; exact (h.2 i k hi).weaken _
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
    have := h'.2 _ k hi
    have e : (K₂ ++ ks')[i]? = ks'[i - K.length]? := by rw [List.getElem?_append_right (by rw [← h.1]; exact Nat.le_of_not_lt hlt), h.1]
    cases k with
    | ty | con _ => show (K₂ ++ ks')[i]? = _; rw [e]; exact this
    | row ls => obtain ⟨ls₀, h₁, h₂⟩ := this; exact ⟨ls₀, by rw [e]; exact h₁, h₂⟩

theorem kinds_le (s : SigF) {L₁ L₂ : List String} (h : ∀ l ∈ L₁, l ∈ L₂) : KLe (s.wide L₁).kinds (s.wide L₂).kinds := by
  have hs : KLe (s.wide L₁).sig.kinds (s.wide L₂).sig.kinds := by
    obtain ⟨_, e₁, e₂, _⟩ := SigF.wide_labels L₁ s
    obtain ⟨_, e₃, e₄, _⟩ := SigF.wide_labels L₂ s
    unfold Sig.kinds
    rw [e₂, e₄, e₁, e₃, SigF.wide_rest, SigF.wide_rest]
    refine (KLe.refl _).append ?_
    cases s.sig.rest with
    | none => simp only [Option.map_none, ite_self]; exact .refl _
    | some ls =>
      by_cases hl : s.isLarge
      · simp only [hl, ite_true, Option.map_some]
        refine ⟨rfl, fun i k hi => ?_⟩
        cases i with
        | zero =>
          cases hi
          refine ⟨_, rfl, fun l hl => ?_⟩
          simp only [List.mem_append] at hl ⊢
          rcases hl with hl | hl | hl
          · exact .inl hl
          · exact .inr (.inl hl)
          · exact .inr (.inr (h l hl))
        | succ i => simp at hi
      · simp only [hl]; exact .refl _
  have hc : (s.wide L₁).conKinds = (s.wide L₂).conKinds := by rw [(SigF.wide_labels L₁ s).2.2.2.2.1, (SigF.wide_labels L₂ s).2.2.2.2.1]
  unfold SigF.kinds; rw [hc]; exact hs.append (.refl _)

theorem wide_nil : ∀ s : SigF, s.wide [] = s
  | .base _ => rfl
  | .large _ _ _ => by simp [SigF.wide]
  | .func _ _ _ s | .con _ _ s | .val _ _ _ s => by simp only [SigF.wide, wide_nil s]

theorem wide_names (L : List String) (s : SigF) (l : String) : (s.wide L).names l = s.names l := by
  obtain ⟨h₁, h₂, _⟩ := SigF.wide_labels L s
  unfold SigF.names; rw [h₁, h₂]

theorem wide_others (L : List String) (s : SigF) : ∀ b : Den, (s.wide L).others b = s.others b
  | .field l d b => by simp only [SigF.others, wide_names, wide_others L s b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

/-! ## Filling tails -/

def Den.IsRest : Den → Prop
  | .field _ _ b => b.IsRest
  | .tail _ => True
  | _ => False

/-- New labels only where the small rest may have them -/
def FillNew (N : Nat → List String) (r : Ty) (b b' : Den) : Prop := ∀ l ∈ b'.labels, l ∉ b.labels → ∃ i, r.tailCon = some i ∧ l ∈ N i

inductive Fill (N : Nat → List String) (B : List Kind) : Den → Den → Prop where
  | sm (t : Ty) : Fill N B (.sm t) (.sm t)
  | tc (m : Nat) (b : Ty) : Fill N B (.tc m b) (.tc m b)
  | mod (r : Ty) {b b' : Den} (h : Fill N B b b') (hn : FillNew N r b b') : Fill N B (.mod r b) (.mod r b')
  | fct (s : SigF) (e : ExpF) {Γ Γ' : Den} (h : Fill N B Γ Γ') : Fill N B (.fct s e Γ) (.fct s e Γ')
  | poly (e : ExpF) {Γ Γ' a a' : Den} (h : Fill N B Γ Γ') (h' : Fill N B a a') : Fill N B (.poly e Γ a) (.poly e Γ' a')
  | nil : Fill N B .nil .nil
  | tail (k : Bool) : Fill N B (.tail k) (.tail k)
  | rest {b : Den} (h : b.IsRest) (hw : b.WF B) : Fill N B (.tail false) b
  | bind {d d' Γ Γ' : Den} (h : Fill N B d d') (h' : Fill N B Γ Γ') : Fill N B (.bind d Γ) (.bind d' Γ')
  | field (l : String) {d d' b b' : Den} (h : Fill N B d d') (h' : Fill N B b b') : Fill N B (.field l d b) (.field l d' b')

section
variable {N : Nat → List String} {B : List Kind}

theorem Fill.refl : ∀ d : Den, Fill N B d d
  | .sm t => .sm t
  | .tc m b => .tc m b
  | .mod r b => .mod r (Fill.refl b) fun _ h h' => absurd h h'
  | .fct s e Γ => .fct s e (Fill.refl Γ)
  | .poly e Γ a => .poly e (Fill.refl Γ) (Fill.refl a)
  | .nil => .nil
  | .tail k => .tail k
  | .bind d Γ => .bind (Fill.refl d) (Fill.refl Γ)
  | .field l d b => .field l (Fill.refl d) (Fill.refl b)

theorem Fill.mono {N' : Nat → List String} (hN : ∀ i, ∀ l ∈ N i, l ∈ N' i) {d d' : Den} (h : Fill N B d d') : Fill N' B d d' := by
  induction h with
  | sm t => exact .sm t
  | tc m b => exact .tc m b
  | mod r _ hn ih => exact .mod r ih fun l h h' => by obtain ⟨i, h₁, h₂⟩ := hn l h h'; exact ⟨i, h₁, hN i l h₂⟩
  | fct s e _ ih => exact .fct s e ih
  | poly e _ _ ih ih' => exact .poly e ih ih'
  | nil => exact .nil
  | tail k => exact .tail k
  | rest h hw => exact .rest h hw
  | bind _ _ ih ih' => exact .bind ih ih'
  | field l _ _ ih ih' => exact .field l ih ih'

theorem Fill.look {l : String} {F : Den} {b b' : Den} (h : Fill N B b b') : b.look l = some F → ∃ F', b'.look l = some F' ∧ Fill N B F F' := by
  induction h with
  | field l' hd _ _ ih =>
    intro h
    by_cases e : l = l'
    · simp only [Den.look, e, ite_true, Option.some.injEq] at h ⊢; subst h; exact ⟨_, rfl, hd⟩
    · simp only [Den.look, e, ite_false] at h ⊢; exact ih h
  | _ => intro h; cases h

theorem Fill.labels {b b' : Den} (h : Fill N B b b') : ∀ l ∈ b.labels, l ∈ b'.labels := fun l hl => by
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp (Den.mem_labels.mpr hl)
  obtain ⟨_, h', _⟩ := h.look hF
  exact Den.mem_labels.mp (by rw [h']; rfl)

theorem Fill.get {F : Den} {Γ Γ' : Den} (h : Fill N B Γ Γ') : ∀ {x : Nat}, Γ.get x = some F → ∃ F', Γ'.get x = some F' ∧ Fill N B F F' := by
  induction h with
  | bind hd _ _ ih =>
    intro x h
    cases x with
    | zero => cases h; exact ⟨_, rfl, hd⟩
    | succ x => exact ih h
  | _ => intro x h; cases h

theorem Fill.small {d d' : Den} (h : Fill N B d d') {t : Ty} (ht : d.small = some t) : d'.small = some t := by cases h <;> first | exact ht | cases ht

theorem Fill.view {d d' : Den} (h : Fill N B d d') {t : Ty} (ht : d.view = some t) : d'.view = some t := by
  cases h with
  | poly e _ ha => exact ha.small ht
  | sm t => exact ht
  | mod r _ _ => exact ht
  | _ => cases ht

theorem Fill.conAt {b : Ty} : ∀ (ls : List String) {d d' : Den}, Fill N B d d' → d.conAt ls = some b → d'.conAt ls = some b
  | [], _, _, h, hb => by cases h <;> first | exact hb | cases hb
  | l :: ls, _, _, h, hb => by
    cases h with
    | mod r h _ =>
      obtain ⟨g, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨g', h₃, h₄⟩ := h.look h₁
      exact Option.bind_eq_some_iff.mpr ⟨g', h₃, Fill.conAt ls h₄ h₂⟩
    | _ => cases hb

theorem Fill.conV {b : Ty} {ls : List String} {d d' : Den} (h : Fill N B d d') (hb : d.conV ls = some b) : d'.conV ls = some b := by
  have h₀ := h
  cases h with
  | poly e _ ha => exact ha.conAt ls hb
  | rest _ _ => cases ls <;> cases hb
  | _ => exact h₀.conAt ls hb

theorem Fill.small_back {d d' : Den} (h : Fill N B d d') (hs : d'.IsSmall) : d.IsSmall := by
  cases h with
  | sm _ => trivial
  | rest h _ => cases d' <;> first | exact h.elim | exact hs.elim
  | _ => exact hs.elim

theorem IsRest.ne {b : Den} (h : b.IsRest) : b ≠ .nil := fun e => by subst e; exact h

theorem Fill.isMod {d d' : Den} {r : Ty} {b : Den} (h : Fill N B d d') (hm : d.IsMod r b) : ∃ b', d'.IsMod r b' ∧ Fill N B b b' ∧ FillNew N r b b' := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩
  · cases h; exact ⟨.nil, .inl ⟨rfl, rfl⟩, .nil, fun _ h => by cases h⟩
  · cases h with
    | mod _ h hn => exact ⟨_, .inr ⟨rfl, fun e => by subst e; cases h with
        | nil => exact hb rfl
        | rest h _ => exact h.elim⟩, h, hn⟩

theorem Fill.mk {b b' : Den} (h : Fill N B b b') {r : Ty} (hn : FillNew N r b b') {d : Den} (hm : d.IsMod r b) : ∃ d', d'.IsMod r b' ∧ Fill N B d d' := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩
  · cases h; exact ⟨_, .inl ⟨rfl, rfl⟩, .sm _⟩
  · exact ⟨_, .inr ⟨rfl, fun e => by subst e; cases h with
      | nil => exact hb rfl
      | rest h _ => exact h.elim⟩, .mod r h hn⟩

theorem Fill.without {l : String} {b b' : Den} (h : Fill N B b b') (hl : (b.look l).isSome) : Fill N B (b.without l) (b'.without l) := by
  induction h with
  | field l' hd hb _ ih =>
    by_cases e : l = l'
    · simp only [Den.without, e, ite_true]; exact hb
    · simp only [Den.without, Den.look, e, ite_false] at hl ⊢; exact .field l' hd (ih hl)
  | _ => cases hl

theorem without_mem {l l' : String} (h : l' ≠ l) : ∀ {b : Den}, l' ∈ b.labels → l' ∈ (b.without l).labels
  | .field m d b, h' => by
    by_cases e : l = m
    · simp only [Den.without, e, ite_true]
      rcases List.mem_cons.mp h' with e' | h'
      · exact absurd (e'.trans e.symm) h
      · exact h'
    · simp only [Den.without, e, ite_false]
      rcases List.mem_cons.mp h' with e' | h'
      · exact e' ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (without_mem h h')
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => by cases h

theorem others_mem {s : SigF} {l : String} (h : s.names l = false) : ∀ {b : Den}, l ∈ b.labels → l ∈ (s.others b).labels
  | .field m d b, h' => by
    by_cases e : s.names m
    · simp only [SigF.others, e, ite_true]
      rcases List.mem_cons.mp h' with rfl | h'
      · rw [h] at e; cases e
      · exact others_mem h h'
    · simp only [SigF.others, e]
      rcases List.mem_cons.mp h' with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (others_mem h h')
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => by cases h

theorem others_rest {s : SigF} : ∀ {b : Den}, b.IsRest → (∀ l ∈ b.labels, s.names l = false) → s.others b = b
  | .field l d b, h, h' => by
    simp only [SigF.others, h' l List.mem_cons_self]
    rw [others_rest (b := b) h fun l' hl => h' l' (List.mem_cons_of_mem _ hl)]; rfl
  | .tail _, _, _ => rfl

theorem others_isRest (s : SigF) : ∀ b : Den, (s.others b).IsRest
  | .field l d b => by
    by_cases e : s.names l
    · simp only [SigF.others, e, ite_true]; exact others_isRest s b
    · simp only [SigF.others, e]; exact others_isRest s b
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => trivial

theorem Fill.others {K₂ : List Kind} (s : SigF) {b b' : Den} (h : Fill N B b b') : b'.WF K₂ → (∀ l ∈ b'.labels, l ∉ b.labels → s.names l = false) → Fill N B (s.others b) (s.others b') := by
  induction h with
  | field l hd hb _ ih =>
    intro hw hn
    have ih := ih hw.2.2 fun l' h h' => hn l' (List.mem_cons_of_mem _ h) fun h'' => (List.mem_cons.mp h'').elim (fun e => hw.1 (e ▸ h)) h'
    by_cases e : s.names l
    · simp only [SigF.others, e, ite_true]; exact ih
    · simp only [SigF.others, e]; exact .field l hd ih
  | rest h hw => intro _ hn; rw [others_rest h fun l hl => hn l hl (by simp [Den.labels])]; exact .rest h hw
  | tail k => intro _ _; exact .tail k
  | _ => intro _ _; exact .tail true

theorem isRest_subst (s : Nat → Ty) : ∀ {b : Den}, b.IsRest → (b.subst s).IsRest
  | .field _ _ b, h => isRest_subst s (b := b) h
  | .tail _, _ => trivial

theorem Fill.subst {K : List Kind} {s : Nat → Ty} {N' : Nat → List String} (hB : ∀ i, i < B.length → s i = .con i) (hs : ∀ i l, i < K.length → l ∈ N i → ∃ i', (s i).tailCon = some i' ∧ l ∈ N' i') {d d' : Den} (h : Fill N B d d') :
    d.WF K → Fill N' B (d.subst s) (d'.subst s) := by
  induction h with
  | sm t => exact fun _ => .sm _
  | tc m b => exact fun _ => .tc _ _
  | mod r _ hn ih =>
    intro hw
    refine .mod _ (ih hw.2) fun l h h' => ?_
    rw [Den.subst_labels] at h h'
    obtain ⟨i, h₁, h₂⟩ := hn l h h'
    obtain ⟨_, h₃, _⟩ := (row_iff.mp hw.1).2.2 i h₁
    obtain ⟨i', h₄, h₅⟩ := hs i l (List.getElem?_eq_some_iff.mp h₃).1 h₂
    exact ⟨i', by rw [tail_subst hw.1, h₁]; exact h₄, h₅⟩
  | fct s e _ ih => exact fun hw => .fct s e (ih hw.2)
  | poly e _ _ ih ih' => exact fun hw => .poly e (ih hw.1) (ih' hw.2)
  | nil => exact fun _ => .nil
  | tail k => exact fun _ => .tail k
  | rest h hw => exact fun _ => by rw [show Den.subst s _ = _ from Den.subst_id hB hw]; exact .rest h hw
  | bind _ _ ih ih' => exact fun hw => .bind (ih hw.1) (ih' hw.2)
  | field l _ _ ih ih' => exact fun hw => .field l (ih hw.2.1) (ih' hw.2.2)

/-! ## Written types -/

theorem Fill.env {Γ Γ' : Den} (h : Fill N B Γ Γ') : ∀ {x : Nat} {S : List Kind → Ty → Prop} {C : List String → Ty → Prop}, (envOf Γ)[x]? = some (.val S C) →
    ∃ S' C', (envOf Γ')[x]? = some (.val S' C') ∧ (∀ K K₂ u, S K u → S' K₂ u) ∧ ∀ ls b, C ls b → C' ls b := by
  induction h with
  | bind hd _ _ ih =>
    intro x S C h
    cases x with
    | zero =>
      simp only [envOf, List.getElem?_cons_zero, Option.some.injEq, Entry.val.injEq] at h
      obtain ⟨h₁, h₂⟩ := h; subst h₁; subst h₂
      exact ⟨_, _, rfl, fun _ _ _ h => hd.view h, fun _ _ h => hd.conV h⟩
    | succ x => simp only [envOf, List.getElem?_cons_succ] at h ⊢; exact ih h
  | _ => intro x S C h; simp [envOf] at h

variable {K K₂ : List Kind} {Γ Γ' : Den}

theorem RestIs_fill (hΓ : Fill N B Γ Γ') {x : Nat} {ls : List String} {t : Ty} : RestIs K (envOf Γ) x ls t → RestIs K₂ (envOf Γ') x ls t
  | ⟨hn, S, C, r, h₁, h₂, h₃⟩ => by obtain ⟨S', C', h₄, h₅, _⟩ := hΓ.env h₁; exact ⟨hn, S', C', r, h₄, h₅ _ _ _ h₂, h₃⟩

theorem Ends_fill (hΓ : Fill N B Γ Γ') {w : WTy} {ls₀ : List String} {t : Ty} (h : w.Ends K (envOf Γ) ls₀ t) : w.Ends K₂ (envOf Γ') ls₀ t :=
  fun x ls e => ⟨(h x ls e).1, RestIs_fill hΓ (h x ls e).2⟩

theorem Is_fill (hΓ : Fill N B Γ Γ') {M M₂ : List Kind} (hM : KLe M M₂) {own : Nat → Ty} {p : Option Nat} : ∀ (w : WTy) {t : Ty}, w.Is K (envOf Γ) own t M p → w.Is K₂ (envOf Γ') own t M₂ p
  | .int, _, h | .bool, _, h | .nil, _, h | .bv _ _, _, h | .own _, _, h => h
  | .same _ _, _, h => RestIs_fill hΓ h
  | .path x ls, _, ⟨S, C, u, h₁, h₂, h₃⟩ => by obtain ⟨S', C', h₄, h₅, _⟩ := hΓ.env h₁; exact ⟨S', C', u, h₄, h₅ _ _ u h₂, h₃⟩
  | .ownA i a, _, ⟨u, e, ⟨m, hm, hs⟩, hu, h⟩ => ⟨u, e, ⟨m, hM.wf hm, hs⟩, hM.wf hu, Is_fill hΓ hM a h⟩
  | .pathA x ls a, _, ⟨S, C, m, b, u, h₁, h₂, e, hs, hu, h⟩ => by obtain ⟨S', C', h₄, _, h₅⟩ := hΓ.env h₁; exact ⟨S', C', m, b, u, h₄, h₅ ls _ h₂, e, hs, hM.wf hu, Is_fill hΓ hM a h⟩
  | .arr a b, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_fill hΓ hM a h₁, Is_fill hΓ hM b h₂⟩
  | .typ a, _, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_fill hΓ hM a h₁⟩
  | .rcd a, _, ⟨t₁, e, h₁⟩ => ⟨t₁, e, Is_fill hΓ hM a h₁⟩
  | .cons l a r, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_fill hΓ hM a h₁, Is_fill hΓ hM r h₂⟩

theorem Row_fill (hΓ : Fill N B Γ Γ') {M M₂ : List Kind} (hM : KLe M M₂) {own : Nat → Ty} {tail : Ty} : ∀ (w : WTy) {t : Ty}, w.Row K (envOf Γ) own tail t M → w.Row K₂ (envOf Γ') own tail t M₂
  | .cons l a r, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_fill hΓ hM a h₁, Row_fill hΓ hM r h₂⟩
  | .same _ _, _, ⟨h, h'⟩ => ⟨h, RestIs_fill hΓ h'⟩
  | .int, _, h | .bool, _, h | .own _, _, h | .path _ _, _, h | .arr _ _, _, h | .typ _, _, h | .rcd _, _, h | .nil, _, h | .ownA _ _, _, h | .pathA _ _ _, _, h | .bv _ _, _, h => h

theorem Fits_fill (hΓ : Fill N B Γ Γ') (hM : KLe K K₂) {own : Nat → Ty} : ∀ (w : WTy) {t : Ty}, w.Fits K (envOf Γ) own t → w.Fits K₂ (envOf Γ') own t
  | .arr a b, _, ⟨t₁, t₂, e, h₁, h₂⟩ => ⟨t₁, t₂, e, Is_fill hΓ hM a h₁, Fits_fill hΓ hM b h₂⟩
  | .rcd r, _, ⟨t₁, e, h₁, h₂⟩ => ⟨t₁, e, Fits_fill hΓ hM r h₁, Ends_fill (w := r) hΓ h₂⟩
  | .nil, _, _ | .same _ _, _, _ => trivial
  | .cons l a r, _, ⟨⟨t₁, h₁, h₂⟩, h₃⟩ => ⟨⟨t₁, h₁, Fits_fill hΓ hM a h₂⟩, Fits_fill hΓ hM r h₃⟩
  | .int, _, h => Is_fill hΓ hM .int h
  | .bool, _, h => Is_fill hΓ hM .bool h
  | .own j, _, h => Is_fill hΓ hM (.own j) h
  | .path x ls, _, h => Is_fill hΓ hM (.path x ls) h
  | .typ a, _, h => Is_fill hΓ hM (.typ a) h
  | .ownA i a, _, h => Is_fill hΓ hM (.ownA i a) h
  | .pathA x ls a, _, h => Is_fill hΓ hM (.pathA x ls a) h
  | .bv m i, _, h => Is_fill hΓ hM (.bv m i) h

theorem row_tail {own : Nat → Ty} {tail : Ty} {E : Env} {M : List Kind} {l : String} (hn : tail ≠ .nil) : ∀ (w : WTy) {t : Ty}, w.Row K E own tail t M → t.tailCon = tail.tailCon ∧ (l ∉ w.labels → t.look l = tail.look l)
  | .cons m a r, _, ⟨t₁, t₂, e, _, h₂⟩ => by
    subst e
    have ih := row_tail (l := l) hn r h₂
    refine ⟨by rw [tail_insert, ih.1], fun h => ?_⟩
    simp only [WTy.labels, List.mem_cons, not_or] at h
    rw [look_insert_ne h.1]; exact ih.2 h.2
  | .same _ _, _, h => absurd h.1 hn
  | .int, _, h | .bool, _, h | .own _, _, h | .path _ _, _, h | .arr _ _, _, h | .typ _, _, h | .rcd _, _, h | .nil, _, h | .ownA _ _, _, h | .pathA _ _ _, _, h | .bv _ _, _, h => by
    rw [show _ = _ from h]; exact ⟨rfl, fun _ => rfl⟩

theorem types_tail {own : Nat → Ty} {l : String} {r : Ty} : ∀ (ts : List String) (n : Nat), (Sig.typeFields own ts n r).tailCon = r.tailCon ∧ (l ∉ ts → (Sig.typeFields own ts n r).look l = r.look l)
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | m :: ts, n => by
    have ih := types_tail (own := own) (l := l) (r := r) ts (n + 1)
    refine ⟨by rw [Sig.typeFields, tail_insert, ih.1], fun h => ?_⟩
    simp only [List.mem_cons, not_or] at h
    rw [Sig.typeFields, look_insert_ne h.1]; exact ih.2 h.2

end

/-! ## Parameters -/

/-- What `N` is for: labels that a rest does not lack -/
def FillInv (K : List Kind) (N : Nat → List String) : Prop := ∀ i l, l ∈ N i → ∃ ls, K[i]? = some (.row ls) ∧ l ∉ ls

theorem FillInv.append {K : List Kind} {N : Nat → List String} (h : FillInv K N) (ks : List Kind) : FillInv (K ++ ks) N := fun i l hl => by
  obtain ⟨ls, h₁, h₂⟩ := h i l hl
  exact ⟨ls, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h₁).1]; exact h₁, h₂⟩

/-- A row that lacks a label does not get it. -/
theorem FillNew.lacks {K : List Kind} {N : Nat → List String} (hN : FillInv K N) {r : Ty} {b b' : Den} (h : FillNew N r b b') {l : String} (hr : r.WF K (.row [l])) (hl : l ∉ b.labels) : l ∉ b'.labels := fun h' => by
  obtain ⟨i, h₁, h₂⟩ := h l h' hl
  obtain ⟨ls, h₃, h₄⟩ := hN i l h₂
  obtain ⟨ls', h₅, h₆⟩ := (row_iff.mp hr).2.2 i h₁
  rw [h₃] at h₅; cases h₅; exact h₄ (h₆ l (by simp))

section
variable {N : Nat → List String} {B K K₂ : List Kind} {Γ Γ' : Den}

theorem funs_wide (L : List String) {own : Nat → Ty} {G β : Den} : ∀ (s : SigF) (n : Nat), (s.wide L).funs own G β n = s.funs own G β n
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, n | .val _ _ _ s, n => by simp only [SigF.wide, SigF.funs, funs_wide L s n]
  | .con _ _ s, n => by simp only [SigF.wide, SigF.funs, funs_wide L s (n + 1)]

theorem funs_fill {own : Nat → Ty} {Γ₁ Γ₂ β β' : Den} (hΓ : Fill N B Γ₁ Γ₂) (hβ : Fill N B β β') : ∀ {s : SigF} {n : Nat}, Fill N B (s.funs own Γ₁ β n) (s.funs own Γ₂ β' n)
  | .base _, _ => .nil
  | .large _ _ _, _ => hβ
  | .func l a b s, _ => .field l (.fct a (.any b) hΓ) (funs_fill hΓ hβ (s := s))
  | .con l _ s, _ => .field l (.tc _ _) (funs_fill hΓ hβ (s := s))
  | .val l n w s, _ => .field l (.poly (.anyV n w) hΓ .nil) (funs_fill hΓ hβ (s := s))

theorem funs_labels_mem {own : Nat → Ty} {Γ₁ β : Den} {l : String} : ∀ {s : SigF} {n : Nat}, l ∈ (s.funs own Γ₁ β n).labels ↔ l ∈ s.funLabels ∨ (s.isLarge ∧ l ∈ β.labels)
  | .base _, _ => by simp [SigF.funs, Den.labels, SigF.funLabels, SigF.isLarge]
  | .large _ _ _, _ => by simp [SigF.funs, SigF.funLabels, SigF.isLarge]
  | .func _ _ _ s, n | .val _ _ _ s, n => by simp only [SigF.funs, Den.labels, SigF.funLabels, SigF.isLarge, List.mem_cons, funs_labels_mem (s := s) (n := n), or_assoc]
  | .con _ _ s, n => by simp only [SigF.funs, Den.labels, SigF.funLabels, SigF.isLarge, List.mem_cons, funs_labels_mem (s := s) (n := n + 1), or_assoc]

theorem funs_fill_WF {M M₂ : List Kind} (hM : KLe M M₂) {own : Nat → Ty} {Γ₁ Γ₂ β β' : Den} (hΓ : Γ₂.WF M₂) (hβ : β'.WF M₂) : ∀ {s : SigF} {n : Nat}, (s.isLarge → ∀ l ∈ β'.labels, l ∉ s.funLabels) →
    (s.funs own Γ₁ β n).WF M → (s.funs own Γ₂ β' n).WF M₂ := fun {s} => by
  have lab : ∀ {l : String} {s : SigF} {n : Nat}, ((s.isLarge → ∀ l' ∈ β'.labels, l' ∉ l :: s.funLabels)) → l ∉ (s.funs own Γ₁ β n).labels → l ∉ (s.funs own Γ₂ β' n).labels := fun h h' h'' =>
    (funs_labels_mem.mp h'').elim (fun h'' => h' (funs_labels_mem.mpr (.inl h''))) fun ⟨h₁, h₂⟩ => h h₁ _ h₂ List.mem_cons_self
  induction s with
  | base _ => exact fun _ _ => trivial
  | large _ _ _ => exact fun _ _ => hβ
  | func l a b s _ _ ih => exact fun h hw => ⟨lab h hw.1, ⟨hw.2.1.1, hΓ⟩, ih (fun hl l' h' h'' => h hl l' h' (List.mem_cons_of_mem _ h'')) hw.2.2⟩
  | con l _ s ih => exact fun h hw => ⟨lab h hw.1, hM.wf hw.2.1, ih (fun hl l' h' h'' => h hl l' h' (List.mem_cons_of_mem _ h'')) hw.2.2⟩
  | val l n w s ih => exact fun h hw => ⟨lab h hw.1, ⟨hΓ, trivial⟩, ih (fun hl l' h' h'' => h hl l' h' (List.mem_cons_of_mem _ h'')) hw.2.2⟩

theorem consOf_wide (L : List String) {own : Nat → Ty} : ∀ (s : SigF) (n : Nat), (s.wide L).consOf own n = s.consOf own n
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, n | .val _ _ _ s, n => consOf_wide L s n
  | .con _ _ s, n => by simp only [SigF.wide, SigF.consOf, consOf_wide L s (n + 1)]

theorem sig_kinds_length {s : Sig} : s.kinds.length = s.types.length + if s.rest.isSome then 1 else 0 := by unfold Sig.kinds; cases s.rest <;> simp

theorem wide_kinds (L : List String) (s : SigF) : (s.wide L).sig.kinds.length = s.sig.kinds.length := by
  obtain ⟨_, _, h, _, _, _, h'⟩ := SigF.wide_labels L s
  rw [sig_kinds_length, sig_kinds_length, h, h']

theorem typesOf_wide (L : List String) (s : SigF) (own : Nat → Ty) : typesOf (s.wide L) own = typesOf s own := by
  unfold typesOf; rw [consOf_wide, wide_kinds, (SigF.wide_labels L s).2.2.1]

theorem large_rest : ∀ {s : SigF}, s.isLarge → ∃ ls, s.sig.rest = some ls
  | .large _ _ ls, _ => ⟨ls, rfl⟩
  | .func _ _ _ s, h | .con _ _ s, h | .val _ _ _ s, h => large_rest (s := s) h

/-- The kind of the rest, among the constants of a signature -/
theorem rest_kind {s : SigF} {ls : List String} (h : s.sig.rest = some ls) : s.kinds[s.sig.types.length]? = some (.row (s.sig.labels ++ ls)) := by
  refine kinds_small ?_
  unfold Sig.kinds; rw [h, List.getElem?_append_right (by simp)]; simp

/-- **Parameters**: if more is known about the environment and about the large fields of the rest, the same holds for the parameter. -/
theorem self_fill {s : SigF} (hs : s.WF) {L₁ L₂ : List String} (hL : ∀ l ∈ L₁, l ∈ L₂) (hK : KLe K K₂) (hΓ : Fill N B Γ Γ') (hwΓ : Γ'.WF K₂) {β β' p : Den} (hβ : Fill N B β β') (hwβ : β'.WF K₂)
    (hn : s.isLarge → ∀ l ∈ β'.labels, s.names l = false) (hl : s.isLarge → ∀ l ∈ β'.labels, l ∉ β.labels → l ∈ L₂ ∧ l ∈ N (K.length + s.sig.types.length)) (hp : SelfF (s.wide L₁) K Γ p β) :
    ∃ p', SelfF (s.wide L₂) K₂ Γ' p' β' ∧ Fill N B p p' := by
  obtain ⟨r, ⟨r₀, h₁, h₁'⟩, h₂, h₃⟩ := hp
  obtain ⟨f₁, e₁, t₁, w₁, c₁, b₁, i₁⟩ := SigF.wide_labels L₁ s
  obtain ⟨f₂, e₂, t₂, w₂, c₂, b₂, i₂⟩ := SigF.wide_labels L₂ s
  have hM := hK.append (kinds_le s hL)
  rw [typesOf_wide, wide_kinds, funs_wide] at h₂
  rw [w₁, i₁, t₁] at h₁
  rw [t₁] at h₁'
  cases h₁'
  have hw := h₂.wf.mp h₃
  let own : Nat → Ty := fun i => .con (K.length + i)
  have hF : Fill N B (s.funs own (.bind (typesOf s own) Γ) β s.sig.kinds.length) (s.funs own (.bind (typesOf s own) Γ') β' s.sig.kinds.length) := funs_fill (.bind (.refl _) hΓ) hβ
  have hne : s.sig.rest.isSome → (if s.sig.rest.isSome then own s.sig.types.length else .nil : Ty) ≠ .nil := fun h => by rw [ite_eq_left h]; exact fun h => by cases h
  have look₀ : s.sig.rest.isSome → ∀ {l}, s.names l = false → (Sig.typeFields own s.sig.types 0 r₀).look l = none := fun hr {l} h => by
    simp only [SigF.names, Bool.or_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not, Sig.labels, List.mem_append, not_or] at h
    rw [(types_tail s.sig.types 0).2 h.2.1, (row_tail (hne hr) s.sig.fields h₁).2 h.2.2]
    split <;> rfl
  have tail₀ : s.sig.rest.isSome → (Sig.typeFields own s.sig.types 0 r₀).tailCon = some (K.length + s.sig.types.length) := fun h => by
    rw [(types_tail (l := "") s.sig.types 0).1, (row_tail (l := "") (hne h) s.sig.fields h₁).1, ite_eq_left h]; rfl
  have hnew : FillNew N (Sig.typeFields own s.sig.types 0 r₀) (s.funs own (.bind (typesOf s own) Γ) β s.sig.kinds.length) (s.funs own (.bind (typesOf s own) Γ') β' s.sig.kinds.length) := fun l h h' => by
    rw [funs_labels_mem, not_or, not_and] at h'
    rw [funs_labels_mem] at h
    obtain ⟨h₄, h₅⟩ := h.resolve_left h'.1
    obtain ⟨_, hr⟩ := large_rest h₄
    exact ⟨_, tail₀ (by rw [hr]; rfl), (hl h₄ l h₅ (h'.2 h₄)).2⟩
  obtain ⟨p', h₄, h₅⟩ := hF.mk hnew h₂
  refine ⟨p', ⟨_, ⟨r₀, ?_, by rw [t₂, ← hK.1]⟩, ?_, h₄.wf.mpr ⟨?_, ?_⟩⟩, h₅⟩
  · rw [w₂, i₂, t₂, ← hK.1]; exact Row_fill hΓ hM _ h₁
  · rw [typesOf_wide, wide_kinds, funs_wide, ← hK.1]; exact h₄
  · -- the row lacks the new labels
    refine row_iff.mpr ⟨hM.wf (hw.1.mono_row (by simp)), fun l h => ?_, fun i e => ?_⟩
    · rw [funs_labels_mem] at h
      rcases h with h | ⟨h, h'⟩
      · exact look_of_WF hw.1 (funs_labels_mem.mpr (.inl h))
      · exact look₀ (by obtain ⟨_, e⟩ := large_rest h; rw [e]; rfl) (hn h l h')
    · obtain ⟨ls₀, h₆, h₇⟩ := (row_iff.mp hw.1).2.2 i e
      by_cases hr : s.sig.rest.isSome
      · rw [tail₀ hr] at e; cases e
        obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.mp hr
        have g : ∀ L : List String, (s.wide L).sig.rest = some (if s.isLarge then ls ++ L else ls) := fun L => by rw [SigF.wide_rest, hls]; split <;> rfl
        have k₁ := rest_kind (g L₁); have k₂ := rest_kind (g L₂)
        rw [t₁, e₁] at k₁; rw [t₂, e₂] at k₂
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, k₁] at h₆
        cases h₆
        refine ⟨_, by rw [hK.1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact k₂, fun l h => ?_⟩
        have old : l ∈ (s.funs own (.bind (typesOf s own) Γ) β s.sig.kinds.length).labels → l ∈ s.sig.labels ++ (if s.isLarge then ls ++ L₂ else ls) := fun h => by
          have := h₇ l h
          simp only [List.mem_append] at this ⊢
          rcases this with h | h
          · exact .inl h
          · right; split at h
            · next hh => rw [ite_eq_left hh]; exact List.mem_append.mpr ((List.mem_append.mp h).imp id (hL l))
            · next hh => rw [ite_eq_right hh]; exact h
        by_cases ho : l ∈ (s.funs own (.bind (typesOf s own) Γ) β s.sig.kinds.length).labels
        · exact old ho
        · rw [funs_labels_mem, not_or, not_and] at ho
          rw [funs_labels_mem] at h
          obtain ⟨h₈, h₉⟩ := h.resolve_left ho.1
          simp only [h₈, ite_true, List.mem_append]
          exact .inr (.inr (hl h₈ l h₉ (ho.2 h₈)).1)
      · -- the row ends in the rest of an earlier parameter
        obtain ⟨ls', h₈, h₉⟩ := hM.2 i _ h₆
        refine ⟨ls', h₈, fun l h => h₉ l (h₇ l ?_)⟩
        rw [funs_labels_mem] at h ⊢
        exact h.imp id fun h => absurd (by obtain ⟨_, e⟩ := large_rest h.1; rw [e]; rfl) hr
  · have ho := typesOf_WF (s := s.wide L₂) (SigF.wide_WF hs) (own_wf (s.wide L₂) K₂)
    rw [typesOf_wide, ← hK.1] at ho
    refine funs_fill_WF hM (show (Den.bind (typesOf s own) Γ').WF _ from ⟨ho, hwΓ.weaken _⟩) (hwβ.weaken _) (fun h l h' h'' => ?_) hw.2
    have := hn h l h'
    simp [SigF.names, h''] at this

end

/-! ## Matching -/

section
variable {K : List Kind}

/-- What instances of fields do to a row -/
theorem low_row {R : Rel} {p : Option String → Bool} {r : Ty} : ∀ {b : Den} {r' : Ty}, LowAt R K p r b r' → r'.tailCon = r.tailCon ∧
    ∀ l, r.look l = none → (l ∈ b.labels → p (some l) = false) → r'.look l = none
  | .nil, _, h | .tail true, _, h => by rw [show _ = _ from h]; exact ⟨rfl, fun _ h _ => h⟩
  | .tail false, _, h => by rw [h.2]; exact ⟨rfl, fun _ h _ => h⟩
  | .field l d b, r', h => by
    unfold LowAt at h; split at h
    · next hp =>
      obtain ⟨t, r₁, _, h₂, rfl⟩ := h
      have ih := low_row h₂
      refine ⟨by rw [tail_insert, ih.1], fun l' h₃ h₄ => ?_⟩
      have hne : l' ≠ l := fun e => by rw [e] at h₄; rw [h₄ List.mem_cons_self] at hp; cases hp
      rw [look_insert_ne hne]; exact ih.2 l' h₃ fun h => h₄ (List.mem_cons_of_mem _ h)
    · have ih := low_row (b := b) h
      exact ⟨ih.1, fun l' h₃ h₄ => ih.2 l' h₃ fun h => h₄ (List.mem_cons_of_mem _ h)⟩
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .bind _ _, _, h => h.elim

theorem lows_names {s : SigF} {l : String} (h : s.names l = false) (hp : s.lows none = false) : s.lows (some l) = false := by
  simp only [SigF.names, Bool.or_eq_false_iff] at h
  simp only [SigF.lows] at hp ⊢
  rw [hp, h.2]; simp

/-- A field of a module: in its small part, or not -/
theorem dot_mem {m : Den} {r : Ty} {big : Den} {l : String} {t : Ty} {M : List Kind} (hm : m.IsMod r big) (h : Typing.has (.low (.dot (.var 0) l)) M (.bind m .nil) [] (.sm t)) :
    (r.look l).isSome ∨ l ∈ big.labels := by
  obtain ⟨_, _, _, _, h₁, _⟩ := typing_elim.1 _ _ _ _ _ h
  obtain ⟨_, m', r', b', _, h₂, hm', _, h₃⟩ := typing_elim.1 _ _ _ _ _ h₁
  obtain ⟨_, E, h₄, h₅⟩ := typing_elim.1 _ _ _ _ _ h₂
  cases h₄
  obtain rfl : m' = m := by
    rcases h₅ with ⟨_, _, _, e, _⟩ | ⟨_, h⟩
    · rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [h] at e; cases e)
    · exact h
  have e : r' = r ∧ b' = big := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rcases hm' with ⟨h, rfl⟩ | ⟨h, _⟩ <;> cases h <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e
  rcases h₃ with ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact .inl (by rw [h]; rfl)
  · exact .inr (Den.mem_labels.mp (by rw [h]; rfl))

theorem funs_mem {Γ m : Den} {r : Ty} {big : Den} {own : Nat → Ty} {l : String} (hm : m.IsMod r big) : ∀ {s : SigF} {n : Nat}, MatFuns Typing K Γ m big own s n → l ∈ s.funLabels → (r.look l).isSome ∨ l ∈ big.labels
  | .base _, _, _, h | .large _ _ _, _, _, h => by simp [SigF.funLabels] at h
  | .func _ _ _ s, _, ⟨⟨F, _, _, _, _, h₁, _⟩, h₂⟩, h => (List.mem_cons.mp h).elim (fun e => .inr (by subst e; exact Den.mem_labels.mp (by rw [h₁]; rfl))) (funs_mem hm (s := s) h₂)
  | .con _ _ s, _, ⟨⟨_, h₁, _⟩, h₂⟩, h => (List.mem_cons.mp h).elim (fun e => .inr (by subst e; exact Den.mem_labels.mp (by rw [h₁]; rfl))) (funs_mem hm (s := s) h₂)
  | .val _ _ _ s, _, ⟨⟨_, h₁, _⟩, h₂⟩, h => (List.mem_cons.mp h).elim (fun e => by subst e; exact dot_mem hm h₁) (funs_mem hm (s := s) h₂)

/-- A module that matches has the fields that the signature names. -/
theorem mat_mem {s : SigF} {Γ a : Den} {r : Ty} {big : Den} {own : Nat → Ty} {l : String} (hm : a.IsMod r big) (h : Typing.mat s K Γ a own) (hl : s.names l) : (r.look l).isSome ∨ l ∈ big.labels := by
  obtain ⟨r₁, b₁, r', h₁, h₂, h₃, h₄, _⟩ := typing_elim.2 _ _ _ _ _ h
  have e : r₁ = r ∧ b₁ = big := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rcases h₁ with ⟨h, rfl⟩ | ⟨h, _⟩ <;> cases h <;> exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := e
  simp only [SigF.names, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hl
  rcases hl with hl | hl
  · exact funs_mem hm h₄ hl
  · have : (r'.look l).isSome := by
      obtain ⟨_, e, h₅, h₆, _⟩ := h₃
      cases e
      rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem hl; rw [h₅ i l hi]; rfl
      · exact Fits_labels _ h₆ l hl
    refine Classical.byContradiction fun hn => ?_
    rw [not_or] at hn
    rw [(low_row h₂).2 l (by simpa using hn.1) fun h => absurd h hn.2] at this; cases this

/-- What the rest stands for -/
theorem mat_rest {s : SigF} {Γ a : Den} {r : Ty} {big : Den} {own : Nat → Ty} {ls : List String} (hm : a.IsMod r big) (h : Typing.mat s K Γ a own) (hr : s.sig.rest = some ls) :
    (own s.sig.types.length).tailCon = r.tailCon ∧ (own s.sig.types.length).WF K (.row (s.sig.labels ++ ls)) := by
  obtain ⟨r₁, b₁, r', h₁, h₂, ⟨_, e, _, _, h₅, _⟩, _⟩ := typing_elim.2 _ _ _ _ _ h
  have e' : r₁ = r := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rcases h₁ with ⟨h, rfl⟩ | ⟨h, _⟩ <;> cases h <;> rfl
  subst e'; cases e
  obtain ⟨h₆, h₇⟩ := h₅ ls hr
  rw [h₆]; exact ⟨by rw [tail_without, (low_row h₂).1], h₇⟩

theorem matFuns_wide {R : Rel} {Γ m big : Den} {own : Nat → Ty} (L : List String) : ∀ {s : SigF} {n : Nat}, MatFuns R K Γ m big own (s.wide L) n ↔ MatFuns R K Γ m big own s n
  | .base _, _ | .large _ _ _, _ => Iff.rfl
  | .func _ _ _ s, _ | .con _ _ s, _ | .val _ _ _ s, _ => and_congr Iff.rfl (matFuns_wide L (s := s))

/-- Matching does not depend on what is said about the large fields in the rest. -/
theorem mat_wide {s : SigF} {L₁ L₂ : List String} {Γ a : Den} {own : Nat → Ty} (ha : a.WF K) (h : Typing.mat (s.wide L₁) K Γ a own) (hL : ∀ l ∈ L₂, l ∈ (s.others a.bigOf).labels) :
    Typing.mat (s.wide L₂) K Γ a own := by
  obtain ⟨r, big, r', h₁, h₂, ⟨r₀, e, h₃, h₄, h₅, h₈⟩, h₆, h₇⟩ := typing_elim.2 _ _ _ _ _ h
  cases e
  obtain ⟨f₁, e₁, t₁, w₁, c₁, b₁, i₁⟩ := SigF.wide_labels L₁ s
  obtain ⟨f₂, e₂, t₂, w₂, c₂, b₂, i₂⟩ := SigF.wide_labels L₂ s
  have el : (s.wide L₁).lows = (s.wide L₂).lows := by funext l; cases l <;> simp only [SigF.lows, f₁, f₂, e₁, e₂, b₁, b₂, i₁, i₂]
  have hw := h₁.wf.mp ha
  have eb : a.bigOf = big := by rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rfl
  refine typing_intro.2 _ _ _ _ _ ⟨r, big, r', h₁, by rw [← el]; exact h₂, ⟨_, rfl, by rw [t₂]; rw [t₁] at h₃; exact h₃, by rw [w₂]; rw [w₁] at h₄; exact h₄, fun ls hls => ?_, by rw [w₂, e₂]; rw [w₁, e₁] at h₈; exact h₈⟩, ?_, fun j hj => h₇ j ?_⟩
  · rw [SigF.wide_rest] at hls
    rw [t₂, e₂]
    split at hls
    · next hl =>
      obtain ⟨ls₀, h₈, rfl⟩ := Option.map_eq_some_iff.mp hls
      have := h₅ (ls₀ ++ L₁) (by rw [SigF.wide_rest, ite_eq_left hl, h₈]; rfl)
      rw [t₁, e₁] at this
      refine ⟨this.1, ?_⟩
      rw [← List.append_assoc]
      refine row_and (this.2.mono_row fun l h => by simp only [List.mem_append] at h ⊢; exact h.imp id .inl) (row_iff.mpr ⟨this.2.mono_row (by simp), fun l hl' => ?_, fun i ei => ?_⟩)
      · have hl₁ := hL l hl'
        rw [eb] at hl₁
        have hl₂ := SigF.others_labels hl₁
        rw [look_without]; split
        · rfl
        · refine (low_row h₂).2 l (look_of_WF hw.1 hl₂.1) fun _ => ?_
          refine lows_names (by rw [wide_names]; exact hl₂.2) ?_
          simp only [SigF.lows, b₁, hl]; simp
      · rw [tail_without, (low_row h₂).1] at ei
        obtain ⟨ls₁, h₉, h₁₀⟩ := (row_iff.mp hw.1).2.2 i ei
        exact ⟨ls₁, h₉, fun l hl' => h₁₀ l (SigF.others_labels (by have := hL l hl'; rwa [eb] at this)).1⟩
    · next hl => have := h₅ ls (by rw [SigF.wide_rest, ite_eq_right hl]; exact hls); rwa [t₁, e₁] at this
  · rw [typesOf_wide, wide_kinds, matFuns_wide]; rw [typesOf_wide, wide_kinds, matFuns_wide] at h₆; exact h₆
  · have := (kinds_le s (L₁ := []) (L₂ := L₁) (by simp)).1; have := (kinds_le s (L₁ := []) (L₂ := L₂) (by simp)).1; omega

end

/-! ## The step -/

/-- What is to be shown: if more is known about the environment, there is a typing where more is known about the result. -/
def FillR : Rel where
  has e K Γ ns d := Typing.has e K Γ ns d ∧ ∀ (K₂ B : List Kind) (N : Nat → List String) (Γ' : Den), B <+: K₂ → KLe K K₂ → FillInv K N → Γ.WF K → Γ'.WF K₂ → Fill N B Γ Γ' →
    ∃ d', Typing.has e K₂ Γ' ns d' ∧ Fill N B d d'
  mat s K Γ a own := Typing.mat s K Γ a own ∧ ∀ (K₂ B : List Kind) (N : Nat → List String) (Γ' a' : Den), B <+: K₂ → s.WF → KLe K K₂ → FillInv K N → Γ.WF K → Γ'.WF K₂ → a.WF K → a'.WF K₂ → Fill N B Γ Γ' → Fill N B a a' →
    Typing.mat s K₂ Γ' a' own

theorem fillR_le : FillR.Le Typing := ⟨fun _ _ _ _ _ h => h.1, fun _ _ _ _ _ h => h.1⟩

section
variable {N : Nat → List String} {B K K₂ : List Kind} {Γ Γ' : Den}

/-- What does not mention new types does not when more is known. -/
theorem fill_scope {ms : List Kind} (hB : B <+: K₂) (hK : KLe K K₂) {d d' : Den} (hf : Fill N B d d') : d.WF K → d'.WF (K₂ ++ ms) → d'.WF K₂ := by
  have old : ∀ {t : Ty} {k k' : Kind} {o : Option Nat}, t.WF K k' o → t.WF (K₂ ++ ms) k o → t.WF K₂ k o := fun h h' => h'.strengthen (by rw [← hK.1]; exact below_of_WF h)
  induction hf with
  | sm t => exact fun h _ => hK.wf h
  | tc m b => exact fun h _ => hK.wf h
  | mod r _ _ ih => exact fun h h' => ⟨old h.1 h'.1, ih h.2 h'.2⟩
  | fct s e _ ih => exact fun h h' => ⟨h.1, ih h.2 h'.2⟩
  | poly e _ _ ih ih' => exact fun h h' => ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | nil => exact fun _ _ => trivial
  | tail _ => exact fun _ _ => trivial
  | rest h hw => exact fun _ _ => by obtain ⟨ks, rfl⟩ := hB; exact hw.weaken _
  | bind _ _ ih ih' => exact fun h h' => ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | field l _ _ ih ih' => exact fun h h' => ⟨h'.1, ih h.2.1 h'.2.1, ih' h.2.2 h'.2.2⟩

theorem fill_type {e : ExpF} {ns : List Kind} {t : Ty} (h : FillR.has e K Γ ns (.sm t)) (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) (hΓ : Γ.WF K) (hΓ' : Γ'.WF K₂) (hf : Fill N B Γ Γ') : Typing.has e K₂ Γ' ns (.sm t) := by
  obtain ⟨_, h₁, h₂⟩ := h.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
  cases h₂; exact h₁

/-- New labels are not named by the signature. -/
theorem new_names {s : SigF} {a a' : Den} {own : Nat → Ty} (h : Typing.mat s K Γ a own) {r : Ty} {big big' : Den} (hm : a.IsMod r big) (hm' : a'.IsMod r big') (ha' : a'.WF K₂) :
    ∀ l ∈ big'.labels, l ∉ big.labels → s.names l = false := fun l hl hn => by
  by_cases h' : s.names l
  · rcases mat_mem hm h h' with h' | h'
    · rw [look_of_WF (hm'.wf.mp ha').1 hl] at h'; cases h'
    · exact absurd h' hn
  · simpa using h'

theorem bigOf_mod {a : Den} {r : Ty} {big : Den} (h : a.IsMod r big) : a.bigOf = big := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ <;> rfl

theorem mat_isMod {s : SigF} {a : Den} {own : Nat → Ty} (h : Typing.mat s K Γ a own) : ∃ r, a.IsMod r a.bigOf := by
  obtain ⟨r, big, _, h, _⟩ := typing_elim.2 _ _ _ _ _ h
  exact ⟨r, by rw [bigOf_mod h]; exact h⟩

/-- The labels that the rest must not have are not among the new ones. -/
theorem ok_fill {s : SigF} {L : List String} {a a' : Den} {own : Nat → Ty} (hN : FillInv K N) (h : Typing.mat (s.wide L) K Γ a own) (ha' : a'.WF K₂) (hf : Fill N B a a') (hok : s.Ok a.bigOf) : s.Ok a'.bigOf := by
  intro hl l h₁ ls hls hls'
  obtain ⟨r, hm⟩ := mat_isMod h
  obtain ⟨big', hm', _, hn⟩ := hf.isMod hm
  rw [bigOf_mod hm'] at h₁
  have h₂ := SigF.others_labels h₁
  by_cases h₃ : l ∈ a.bigOf.labels
  · exact hok hl l (others_mem h₂.2 h₃) ls hls hls'
  · obtain ⟨i, h₄, h₅⟩ := hn l h₂.1 h₃
    obtain ⟨h₆, h₇⟩ := mat_rest hm h (ls := ls ++ L) (by rw [SigF.wide_rest, ite_eq_left hl, hls]; rfl)
    obtain ⟨ls₀, h₈, h₉⟩ := (row_iff.mp h₇).2.2 i (h₆.trans h₄)
    obtain ⟨ls₁, h₁₀, h₁₁⟩ := hN i l h₅
    rw [h₈] at h₁₀; cases h₁₀
    exact h₁₁ (h₉ l (by simp [hls']))

theorem low_skip {R : Rel} {p : Option String → Bool} {r : Ty} (hp : p none = false) : ∀ {b : Den}, b.IsRest → (∀ l ∈ b.labels, p (some l) = false) → LowAt R K p r b r
  | .field l d b, h, h' => by unfold LowAt; rw [h' l List.mem_cons_self]; exact low_skip hp (b := b) h fun l' hl => h' l' (List.mem_cons_of_mem _ hl)
  | .tail true, _, _ => rfl
  | .tail false, _, _ => ⟨hp, rfl⟩

theorem low_fill (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) {p : Option String → Bool} {r : Ty} {b b' : Den} (hf : Fill N B b b') : ∀ {r' : Ty}, b.WF K → b'.WF K₂ →
    (p none = false → ∀ l ∈ b'.labels, l ∉ b.labels → p (some l) = false) → LowAt FillR K p r b r' → LowAt Typing K₂ p r b' r' := by
  induction hf with
  | nil => exact fun _ _ _ h => h
  | tail k => cases k <;> exact fun _ _ _ h => h
  | rest hr _ => intro r' _ _ hp h; rw [h.2]; exact low_skip h.1 hr fun l hl => hp h.1 l hl (by simp [Den.labels])
  | @field l d d' b b' hd _ _ ih =>
    intro r' hw hw' hp h
    have hp' : p none = false → ∀ l' ∈ b'.labels, l' ∉ b.labels → p (some l') = false := fun h₀ l' h₁ h₂ =>
      hp h₀ l' (List.mem_cons_of_mem _ h₁) fun h => (List.mem_cons.mp h).elim (fun e => hw'.1 (e ▸ h₁)) h₂
    unfold LowAt at h ⊢
    split at h
    · next hpl =>
      rw [ite_eq_left hpl]
      obtain ⟨t, r₁, h₁, h₂, h₃⟩ := h
      exact ⟨t, r₁, fill_type h₁ hB hK hN ⟨hw.2.1, trivial⟩ ⟨hw'.2.1, trivial⟩ (.bind hd .nil), ih hw.2.2 hw'.2.2 hp' h₂, h₃⟩
    · next hpl => rw [ite_eq_right hpl]; exact ih hw.2.2 hw'.2.2 hp' h
  | _ => exact fun _ _ _ h => h.elim

/-- The parameter of a definition: the rest is not known. -/
theorem self_fill₀ {s : SigF} (hs : s.WF) (hK : KLe K K₂) (hΓ : Fill N B Γ Γ') (hwΓ : Γ'.WF K₂) {p : Den} (hp : SelfF s K Γ p) : ∃ p', SelfF s K₂ Γ' p' ∧ Fill N B p p' := by
  have := self_fill (s := s) (L₁ := []) (L₂ := []) hs (fun _ h => h) hK hΓ hwΓ (β := .tail false) (β' := .tail false) (.tail false) trivial (fun _ l h => by simp [Den.labels] at h) (fun _ l h => by simp [Den.labels] at h)
    (p := p) (by rw [wide_nil]; exact hp)
  rwa [wide_nil] at this

theorem kinds_same (s : SigF) (L₁ L₂ : List String) : (s.wide L₁).kinds.length = (s.wide L₂).kinds.length := by
  have := (kinds_le s (L₁ := []) (L₂ := L₁) (by simp)).1; have := (kinds_le s (L₁ := []) (L₂ := L₂) (by simp)).1; omega

/-- The parameter for a call, if more is known about the functor and the argument -/
theorem call_open (hK : KLe K K₂) (hN : FillInv K N) {s : SigF} {Γ Γ' a a' p : Den} {own : Nat → Ty} (hs : s.WF) (hΓ' : Γ'.WF K₂) (ha : a.WF K) (ha' : a'.WF K₂) (hok : s.Ok a.bigOf)
    (h₁ : Typing.mat (s.at a.bigOf) K Γ a own) (h₂ : SelfF (s.at a.bigOf) K Γ p (s.others a.bigOf)) (hΓ : Fill N B Γ Γ') (hfa : Fill N B a a') :
    s.Ok a'.bigOf ∧ (∀ l ∈ (s.others a.bigOf).labels, l ∈ (s.others a'.bigOf).labels) ∧ ∃ N' p', (∀ i, ∀ l ∈ N i, l ∈ N' i) ∧ FillInv (K ++ (s.at a.bigOf).kinds) N' ∧
      SelfF (s.at a'.bigOf) K₂ Γ' p' (s.others a'.bigOf) ∧ Fill N' B p p' ∧ (∀ i l, l ∈ N' i → ∃ i', (fill K.length (s.at a.bigOf).kinds.length own i).tailCon = some i' ∧ l ∈ N i') := by
  obtain ⟨r, hm⟩ := mat_isMod h₁
  obtain ⟨big', hm', hfb, hnew⟩ := hfa.isMod hm
  have eb := bigOf_mod hm'
  have hw := hm.wf.mp ha
  have hw' := hm'.wf.mp ha'
  -- the large fields of the rest
  have hnames : ∀ l ∈ big'.labels, l ∉ a.bigOf.labels → s.names l = false := fun l h h' => by
    have := new_names h₁ hm hm' ha' l h h'; rwa [SigF.at, wide_names] at this
  have hβ := hfb.others s hw'.2 hnames
  have hwβ : (s.others big').WF K₂ := SigF.others_WF hw'.2
  have hok' : s.Ok a'.bigOf := ok_fill hN h₁ ha' hfa hok
  -- the parameter
  let q := K.length + s.sig.types.length
  let N' : Nat → List String := fun i => if i < K.length then N i else if i = q ∧ s.isLarge then (s.others big').labels.filter (fun l => !(s.others a.bigOf).labels.contains l) else []
  have hold : ∀ i, ∀ l ∈ N i, l ∈ N' i := fun i l hl => by
    obtain ⟨_, h, _⟩ := hN i l hl
    simp only [N', (List.getElem?_eq_some_iff.mp h).1, ite_true]; exact hl
  have hnewq : ∀ l ∈ N' q, l ∈ (s.others big').labels ∧ l ∉ (s.others a.bigOf).labels ∧ s.isLarge := fun l hl => by
    simp only [N', q, show ¬ K.length + s.sig.types.length < K.length by omega, ite_false, true_and] at hl
    split at hl
    · next h => simpa [h] using hl
    · simp at hl
  have hL : ∀ l ∈ (s.others a.bigOf).labels, l ∈ (s.others a'.bigOf).labels := by rw [eb]; exact hβ.labels
  obtain ⟨p', h₄, h₅⟩ := self_fill (L₁ := (s.others a.bigOf).labels) (L₂ := (s.others a'.bigOf).labels) (N := N') hs hL hK (hΓ.mono hold) hΓ' (hβ.mono hold) hwβ (fun _ l h => (SigF.others_labels h).2)
    (fun hl l h h' => ⟨by rw [eb]; exact h, by
      simp only [N', q, show ¬ K.length + s.sig.types.length < K.length by omega, ite_false, true_and, hl, ite_true, List.mem_filter]; exact ⟨h, by simpa using h'⟩⟩) h₂
  have hinv : FillInv (K ++ (s.wide (s.others a.bigOf).labels).kinds) N' := fun i l hl => by
    by_cases hi : i < K.length
    · simp only [N', hi, ite_true] at hl
      obtain ⟨ls, h, h'⟩ := hN i l hl
      exact ⟨ls, by rw [List.getElem?_append_left hi]; exact h, h'⟩
    · by_cases hq : i = q
      · subst hq
        obtain ⟨g₁, g₂, g₃⟩ := hnewq l hl
        obtain ⟨ls, hls⟩ := large_rest g₃
        have k := rest_kind (s := s.wide (s.others a.bigOf).labels) (ls := ls ++ (s.others a.bigOf).labels) (by rw [SigF.wide_rest, ite_eq_left g₃, hls]; rfl)
        rw [(SigF.wide_labels _ s).2.2.1, (SigF.wide_labels _ s).2.1] at k
        refine ⟨_, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact k, fun h => ?_⟩
        simp only [List.mem_append] at h
        rcases h with h | h | h
        · have := (SigF.others_labels g₁).2; simp [SigF.names, h] at this
        · exact hok' g₃ l (by rw [eb]; exact g₁) ls hls h
        · exact g₂ h
      · simp [N', hi, hq] at hl
  refine ⟨hok', hL, N', p', hold, hinv, by rw [eb] at h₄ ⊢; exact h₄, h₅, fun i l hl => ?_⟩
  by_cases hi' : i < K.length
  · simp only [N', hi', ite_true] at hl
    exact ⟨i, by simp [fill, hi', Ty.tailCon], hl⟩
  · by_cases hq : i = q
    · subst hq
      obtain ⟨g₁, g₂, g₃⟩ := hnewq l hl
      obtain ⟨ls, hls⟩ := large_rest g₃
      have g₄ := SigF.others_labels g₁
      obtain ⟨i', g₅, g₆⟩ := hnew l g₄.1 fun h => g₂ (others_mem g₄.2 h)
      have g₇ := (mat_rest hm h₁ (ls := ls ++ (s.others a.bigOf).labels) (by rw [SigF.at, SigF.wide_rest, ite_eq_left g₃, hls]; rfl)).1
      rw [SigF.at, (SigF.wide_labels _ s).2.2.1] at g₇
      have hlt : s.sig.types.length < (s.at a.bigOf).kinds.length := by
        have := (List.getElem?_eq_some_iff.mp (rest_kind hls)).1
        have h' := kinds_same s [] (s.others a.bigOf).labels
        rw [wide_nil] at h'; unfold SigF.at; omega
      refine ⟨i', ?_, g₆⟩
      simp only [fill, q, show ¬ K.length + s.sig.types.length < K.length by omega, show K.length + s.sig.types.length < K.length + (s.at a.bigOf).kinds.length by omega, ite_true, ite_false, Nat.add_sub_cancel_left]
      exact g₇.trans g₅
    · simp [N', hi', hq] at hl

/-- **Calls**: if more is known about the functor and the argument, there still is a call. -/
theorem call_fill (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) {F F' a a' d : Den} {ns : List Kind} (h : Call FillR F K a ns d) (hF : F.WF K) (hF' : F'.WF K₂) (ha : a.WF K) (ha' : a'.WF K₂)
    (hf : Fill N B F F') (hfa : Fill N B a a') : ∃ d', Call Typing F' K₂ a' ns d' ∧ Fill N B d d' := by
  obtain ⟨s, e, Γ, rfl, hok, own, p, b, h₁, h₂, h₃, rfl⟩ := h
  cases hf with
  | @fct _ _ _ Γ' hΓ =>
  obtain ⟨hok', hL, N', p', hold, hinv, h₄, h₅, htail⟩ := call_open hK hN hF.1 hF'.2 ha ha' hok h₁.1 h₂ hΓ hfa
  have hmat := mat_wide (L₂ := (s.others a'.bigOf).labels) ha' (h₁.2 K₂ B N Γ' a' hB (SigF.wide_WF hF.1) hK hN hF.2 hF'.2 ha ha' hΓ hfa) fun _ h => h
  have hp : p.WF (K ++ (s.at a.bigOf).kinds) := h₂.choose_spec.2.2
  have hp' : p'.WF (K₂ ++ (s.at a'.bigOf).kinds) := h₄.choose_spec.2.2
  obtain ⟨b', h₆, h₇⟩ := h₃.2 _ B N' (.bind p' Γ') (hB.trans (List.prefix_append _ _)) (hK.append (kinds_le s hL)) hinv ⟨hp, hF.2.weaken _⟩ ⟨hp', hF'.2.weaken _⟩ (.bind h₅ (hΓ.mono hold))
  refine ⟨_, ⟨s, e, Γ', rfl, hok', own, p', b', hmat, h₄, h₆, rfl⟩, ?_⟩
  have hb := typing_WF h₃.1 (show (Den.bind p Γ).WF _ from ⟨hp, hF.2.weaken _⟩)
  have elen : (s.at a'.bigOf).kinds.length = (s.at a.bigOf).kinds.length := kinds_same s _ _
  rw [elen, ← hK.1]
  exact h₇.subst (fun i hi => by have := hB.length_le; simp only [fill, show i < K.length by have := hK.1; omega, ite_true]) (fun i l _ hl => htail i l hl) hb

theorem funs_step (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) {m m' big big' : Den} (hΓ : Fill N B Γ Γ') (hm : Fill N B m m') (hb : Fill N B big big') (hw : Γ.WF K) (hw' : Γ'.WF K₂) (hwm : m.WF K) (hwm' : m'.WF K₂) (hwb : big.WF K) (hwb' : big'.WF K₂)
    {own : Nat → Ty} : ∀ {s : SigF} {n : Nat}, MatFuns FillR K Γ m big own s n → MatFuns Typing K₂ Γ' m' big' own s n
  | .base _, _, _ | .large _ _ _, _, _ => trivial
  | .con l _ s, _, ⟨⟨b, h₁, h₂⟩, h₃⟩ => by
    obtain ⟨_, h₄, h₅⟩ := hb.look h₁
    cases h₅; exact ⟨⟨b, h₄, h₂⟩, funs_step hB hK hN hΓ hm hb hw hw' hwm hwm' hwb hwb' h₃⟩
  | .val l j w s, _, ⟨⟨t, h₁, h₂⟩, h₃⟩ => by
    refine ⟨⟨t, fill_type h₁ (hB.trans (List.prefix_append _ _)) (hK.append (.refl _)) (hN.append _) ⟨hwm.weaken _, trivial⟩ ⟨hwm'.weaken _, trivial⟩ (.bind hm .nil), ?_⟩, funs_step hB hK hN hΓ hm hb hw hw' hwm hwm' hwb hwb' h₃⟩
    rw [← hK.1]; exact Is_fill hΓ (hK.append (.refl _)) w h₂
  | .func l a b s, _, ⟨⟨F, p, ms, d, own', h₁, ha, hbw, h₂, h₃, hok, h₄⟩, h₅⟩ => by
    refine ⟨?_, funs_step hB hK hN hΓ hm hb hw hw' hwm hwm' hwb hwb' h₅⟩
    obtain ⟨F', h₆, hF⟩ := hb.look h₁
    obtain ⟨p', h₇, hp⟩ := self_fill₀ ha hK hΓ hw' h₂
    have hpw := h₂.choose_spec.2.2
    have hpw' := h₇.choose_spec.2.2
    have hFw := Den.look_WF hwb h₁
    have hFw' := Den.look_WF hwb' h₆
    have hK' := hK.append (.refl a.kinds)
    obtain ⟨d', h₈, hd⟩ := call_fill (hB.trans (List.prefix_append _ _)) hK' (hN.append _) h₃ (hFw.weaken _) (hFw'.weaken _) hpw hpw' hF hp
    have hdw := call_WF (Call_mono fillR_le h₃) (hFw.weaken _) hpw
    have hdw' := call_WF h₈ (hFw'.weaken _) hpw'
    have hwB : (Den.bind p Γ).WF (K ++ a.kinds ++ ms) := ⟨hpw.weaken _, (hw.weaken _).weaken _⟩
    have hwB' : (Den.bind p' Γ').WF (K₂ ++ a.kinds ++ ms) := ⟨hpw'.weaken _, (hw'.weaken _).weaken _⟩
    exact ⟨F', p', ms, d', own', h₆, ha, hbw, h₇, h₈, ok_fill (L := []) ((hN.append _).append _) (by rw [wide_nil]; exact h₄.1) hdw' hd hok,
      h₄.2 _ B N _ _ (hB.trans (by rw [List.append_assoc]; exact List.prefix_append _ _)) hbw (hK'.append (.refl _)) ((hN.append _).append _) hwB hwB' hdw hdw' (.bind hp hΓ) hd⟩

/-- Using a name or a field -/
theorem used_fill (hB : B <+: K₂) (hK : KLe K K₂) (hN : FillInv K N) {E E' d : Den} (hE : E.WF K) (hE' : E'.WF K₂) (hf : Fill N B E E')
    (h : (∃ e Γ₀ a, E = .poly e Γ₀ a ∧ FillR.has e K Γ₀ [] d) ∨ ((∀ e Γ₀ a, E ≠ .poly e Γ₀ a) ∧ d = E)) :
    ∃ d', ((∃ e Γ₀ a, E' = .poly e Γ₀ a ∧ Typing.has e K₂ Γ₀ [] d') ∨ ((∀ e Γ₀ a, E' ≠ .poly e Γ₀ a) ∧ d' = E')) ∧ Fill N B d d' := by
  rcases h with ⟨e, Γ₀, a, rfl, h⟩ | ⟨h, rfl⟩
  · cases hf with
    | poly _ h₁ h₂ => obtain ⟨d', h₃, h₄⟩ := h.2 K₂ B N _ hB hK hN hE.1 hE'.1 h₁; exact ⟨d', .inl ⟨e, _, _, rfl, h₃⟩, h₄⟩
  · refine ⟨E', .inr ⟨fun e Γ₀ a h' => ?_, rfl⟩, hf⟩
    subst h'
    cases hf with
    | poly _ _ _ => exact h _ _ _ rfl
    | rest h _ => exact h.elim

theorem fill_step : (Step FillR).Le FillR := by
  constructor
  · intro e K Γ ns d h
    have hT : Typing.has e K Γ ns d := typing_intro.1 _ _ _ _ _ ((Step_mono fillR_le).1 _ _ _ _ _ h)
    refine ⟨hT, fun K₂ B N Γ' hB hK hN hΓ hΓ' hf => ?_⟩
    suffices H : ∃ d', (Step Typing).has e K₂ Γ' ns d' ∧ Fill N B d d' from H.imp fun _ h => ⟨typing_intro.1 _ _ _ _ _ h.1, h.2⟩
    cases e with
    | var x =>
      obtain ⟨rfl, E, h₁, h₂⟩ := h
      obtain ⟨E', h₃, h₄⟩ := hf.get h₁
      obtain ⟨d', h₅, h₆⟩ := used_fill hB hK hN (Den.get_WF hΓ h₁) (Den.get_WF hΓ' h₃) h₄ h₂
      exact ⟨d', ⟨rfl, E', h₃, h₅⟩, h₆⟩
    | int => obtain ⟨rfl, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, .sm _⟩
    | bool => obtain ⟨rfl, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, .sm _⟩
    | emp => obtain ⟨rfl, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, .sm _⟩
    | lam e =>
      obtain ⟨rfl, a, b, ms, rfl, ha, h₁, hb⟩ := h
      exact ⟨_, ⟨rfl, a, b, ms, rfl, hK.wf ha, fill_type h₁ hB hK hN ⟨ha, hΓ⟩ ⟨hK.wf ha, hΓ'⟩ (.bind (.sm a) hf), hK.wf hb⟩, .sm _⟩
    | ref e =>
      obtain ⟨rfl, a, ms, rfl, h₁, ha⟩ := h
      exact ⟨_, ⟨rfl, a, ms, rfl, fill_type h₁ hB hK hN hΓ hΓ' hf, hK.wf ha⟩, .sm _⟩
    | typ w =>
      obtain ⟨rfl, a, rfl, h₁, ha⟩ := h
      exact ⟨_, ⟨rfl, a, rfl, Is_fill hf hK w h₁, hK.wf ha⟩, .sm _⟩
    | tcon m w =>
      obtain ⟨rfl, a, rfl, h₁, ha⟩ := h
      exact ⟨_, ⟨rfl, a, rfl, Is_fill hf hK w h₁, hK.wf ha⟩, .tc _ _⟩
    | anyV n w =>
      obtain ⟨rfl, us, t, h₁, h₂, rfl, h₃, ht⟩ := h
      exact ⟨_, ⟨rfl, us, t, fun i hi => hK.wf (h₁ i hi), h₂, rfl, Is_fill hf hK w h₃, hK.wf ht⟩, .sm _⟩
    | app f e =>
      rcases h with ⟨rfl, a, b, ms, ms', rfl, h₁, hw, h₂⟩ | ⟨F, a, ms, ms', h₁, hF, h₂, ha, h₃⟩
      · exact ⟨_, .inl ⟨rfl, a, b, ms, ms', rfl, fill_type h₁ hB hK hN hΓ hΓ' hf, hK.wf (k := .ty) (t := .arr a b) hw, fill_type h₂ hB hK hN hΓ hΓ' hf⟩, .sm _⟩
      · obtain ⟨F', h₄, h₅⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
        obtain ⟨a', h₆, h₇⟩ := h₂.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
        have hF' := fill_scope hB hK h₅ hF (typing_WF h₄ hΓ')
        have ha' := fill_scope hB hK h₇ ha (typing_WF h₆ hΓ')
        obtain ⟨d', h₈, h₉⟩ := call_fill hB hK hN h₃ hF hF' ha ha' h₅ h₇
        exact ⟨d', .inr ⟨F', a', ms, ms', h₄, hF', h₆, ha', h₈⟩, h₉⟩
    | ext e l e' =>
      obtain ⟨rfl, m, r, big, a, ms, ms', h₁, hm, hwm, hr, hl, h₂, ha, hd⟩ := h
      obtain ⟨m', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      obtain ⟨a', h₅, h₆⟩ := h₂.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      have hwm' := fill_scope hB hK h₄ hwm (typing_WF h₃ hΓ')
      have ha' := fill_scope hB hK h₆ ha (typing_WF h₅ hΓ')
      obtain ⟨big', hm', hb, hn⟩ := h₄.isMod hm
      have hr' : r.WF K₂ (.row (l :: big'.labels)) := row_and (ls := [l]) (hK.wf (hr.mono_row (by simp))) (hm'.wf.mp hwm').1
      have hl' : l ∉ big'.labels := hn.lacks hN (hr.mono_row (by simp)) hl
      rcases hd with ⟨t, rfl, hd⟩ | ⟨hs, hd⟩
      · cases h₆
        obtain ⟨d', h₇, h₈⟩ := hb.mk (r := r.insert l t) (fun l' h h' => by rw [tail_insert]; exact hn l' h h') hd
        exact ⟨d', ⟨rfl, m', r, big', _, ms, ms', h₃, hm', hwm', hr', hl', h₅, ha', .inl ⟨t, rfl, h₇⟩⟩, h₈⟩
      · obtain ⟨d', h₇, h₈⟩ := (Fill.field l h₆ hb).mk (r := r) (fun l' h h' => hn l' ((List.mem_cons.mp h).resolve_left fun e => h' (e ▸ List.mem_cons_self)) fun h'' => h' (List.mem_cons_of_mem _ h'')) hd
        refine ⟨d', ⟨rfl, m', r, big', a', ms, ms', h₃, hm', hwm', hr', hl', h₅, ha', .inr ⟨fun h => hs ?_, h₇⟩⟩, h₈⟩
        exact h₆.small_back h
    | extP e l e' =>
      obtain ⟨rfl, hv, m, r, big, a, ms, h₁, hm, hwm, hr, hl, h₂, hd⟩ := h
      obtain ⟨m', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      obtain ⟨a', h₅, h₆⟩ := h₂.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      have hwm' := fill_scope hB hK h₄ hwm (typing_WF h₃ hΓ')
      obtain ⟨big', hm', hb, hn⟩ := h₄.isMod hm
      have hr' : r.WF K₂ (.row (l :: big'.labels)) := row_and (ls := [l]) (hK.wf (hr.mono_row (by simp))) (hm'.wf.mp hwm').1
      have hl' : l ∉ big'.labels := hn.lacks hN (hr.mono_row (by simp)) hl
      obtain ⟨d', h₇, h₈⟩ := (Fill.field l (.poly e' hf h₆) hb).mk (r := r) (fun l' h h' => hn l' ((List.mem_cons.mp h).resolve_left fun e => h' (e ▸ List.mem_cons_self)) fun h'' => h' (List.mem_cons_of_mem _ h'')) hd
      exact ⟨d', ⟨rfl, hv, m', r, big', a', ms, h₃, hm', hwm', hr', hl', h₅, h₇⟩, h₈⟩
    | drop e l =>
      obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
      obtain ⟨m', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      have hwm' := fill_scope hB hK h₄ hwm (typing_WF h₃ hΓ')
      obtain ⟨big', hm', hb, hn⟩ := h₄.isMod hm
      have hw' := hm'.wf.mp hwm'
      rcases hd with ⟨t, r', rfl, hr, ht, hd⟩ | ⟨hl, hd⟩
      · obtain ⟨d', h₇, h₈⟩ := hb.mk (r := r') (fun l' h h' => by have := hn l' h h'; rwa [tail_insert] at this) hd
        exact ⟨d', ⟨rfl, m', _, big', ms, h₃, hm', hwm', .inl ⟨t, r', rfl, (WF_of_insert hw'.1).2.2, hK.wf ht, h₇⟩⟩, h₈⟩
      · obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp hl
        obtain ⟨F', hF', _⟩ := hb.look hF
        obtain ⟨d', h₇, h₈⟩ := (hb.without hl).mk (r := r) (fun l' h h' => hn l' (Den.without_labels h) fun h'' => h' (without_mem (fun e => by subst e; exact has_sound.without_self hw'.2 h) h'')) hd
        exact ⟨d', ⟨rfl, m', r, big', ms, h₃, hm', hwm', .inr ⟨by rw [hF']; rfl, h₇⟩⟩, h₈⟩
    | dot e l =>
      obtain ⟨rfl, m, r, big, ms, h₁, hm, hwm, hd⟩ := h
      obtain ⟨m', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      have hwm' := fill_scope hB hK h₄ hwm (typing_WF h₃ hΓ')
      obtain ⟨big', hm', hb, hn⟩ := h₄.isMod hm
      rcases hd with ⟨t, h₅, rfl⟩ | ⟨E, h₅, h₆⟩
      · exact ⟨_, ⟨rfl, m', r, big', ms, h₃, hm', hwm', .inl ⟨t, h₅, rfl⟩⟩, .sm _⟩
      · obtain ⟨E', h₇, h₈⟩ := hb.look h₅
        obtain ⟨d', h₉, h₁₀⟩ := used_fill hB hK hN (Den.look_WF (hm.wf.mp hwm).2 h₅) (Den.look_WF (hm'.wf.mp hwm').2 h₇) h₈ h₆
        exact ⟨d', ⟨rfl, m', r, big', ms, h₃, hm', hwm', .inr ⟨E', h₇, h₉⟩⟩, h₁₀⟩
    | low e =>
      obtain ⟨rfl, m, ms, t, h₁, hwm, rfl, h₂⟩ := h
      obtain ⟨m', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      have hwm' := fill_scope hB hK h₄ hwm (typing_WF h₃ hΓ')
      rcases h₂ with rfl | ⟨r, big, r', rfl, h₅, rfl⟩
      · cases h₄; exact ⟨_, ⟨rfl, _, ms, t, h₃, hwm', rfl, .inl rfl⟩, .sm _⟩
      · cases h₄ with
        | mod _ hb hn => exact ⟨_, ⟨rfl, _, ms, _, h₃, hwm', rfl, .inr ⟨r, _, r', rfl, low_fill hB hK hN hb hwm.2 hwm'.2 (fun h => by cases h) h₅, rfl⟩⟩, .sm _⟩
    | «seal» e s =>
      obtain ⟨rfl, hs, a, own, ms, h₁, ha, hok, h₂, h₃⟩ := h
      obtain ⟨a', h₄, h₅⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
      have ha' := fill_scope hB hK h₅ ha (typing_WF h₄ hΓ')
      obtain ⟨d', h₆, h₇⟩ := self_fill₀ hs hK hf hΓ' h₃
      exact ⟨d', ⟨rfl, hs, a', own, ms, h₄, ha', ok_fill (L := []) hN (by rw [wide_nil]; exact h₂.1) ha' h₅ hok, h₂.2 K₂ B N Γ' a' hB hs hK hN hΓ hΓ' ha ha' hf h₅, h₆⟩, h₇⟩
    | any s =>
      obtain ⟨d', h₆, h₇⟩ := self_fill₀ h.2.1 hK hf hΓ' h.2.2
      exact ⟨d', ⟨h.1, h.2.1, h₆⟩, h₇⟩
    | fn s e =>
      obtain ⟨rfl, rfl, hs, p, ms, b, h₁, h₂⟩ := h
      obtain ⟨p', h₃, h₄⟩ := self_fill₀ hs hK hf hΓ' h₁
      obtain ⟨b', h₅, _⟩ := h₂.2 _ B N (.bind p' Γ') (hB.trans (List.prefix_append _ _)) (hK.append (.refl _)) (hN.append _) ⟨h₁.choose_spec.2.2, hΓ.weaken _⟩ ⟨h₃.choose_spec.2.2, hΓ'.weaken _⟩ (.bind h₄ hf)
      exact ⟨_, ⟨rfl, rfl, hs, p', ms, b', h₃, h₅⟩, .fct s e hf⟩
    | let_ e e' =>
      simp only [Step] at h ⊢
      split at h
      · next hv =>
        simp only [ite_eq_left hv]
        obtain ⟨a, h₁, h₂⟩ := h
        obtain ⟨a', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
        have ha : a.WF K := by have := typing_WF h₁.1 hΓ; simpa using this
        have ha' : a'.WF K₂ := by have := typing_WF h₃ hΓ'; simpa using this
        obtain ⟨d', h₅, h₆⟩ := h₂.2 K₂ B N (.bind (.poly e Γ' a') Γ') hB hK hN ⟨⟨hΓ, ha⟩, hΓ⟩ ⟨⟨hΓ', ha'⟩, hΓ'⟩ (.bind (.poly e hf h₄) hf)
        exact ⟨d', ⟨a', h₃, h₅⟩, h₆⟩
      · next hv =>
        simp only [ite_eq_right hv]
        obtain ⟨ms, a, ns', rfl, h₁, h₂⟩ := h
        obtain ⟨a', h₃, h₄⟩ := h₁.2 K₂ B N Γ' hB hK hN hΓ hΓ' hf
        obtain ⟨d', h₅, h₆⟩ := h₂.2 (K₂ ++ ms) B N (.bind a' Γ') (hB.trans (List.prefix_append _ _)) (hK.append (.refl _)) (hN.append _) ⟨typing_WF h₁.1 hΓ, hΓ.weaken _⟩ ⟨typing_WF h₃ hΓ', hΓ'.weaken _⟩ (.bind h₄ hf)
        exact ⟨d', ⟨ms, a', ns', rfl, h₃, h₅⟩, h₆⟩
  · intro s K Γ a own h
    have hT := typing_intro.2 _ _ _ _ _ ((Step_mono fillR_le).2 _ _ _ _ _ h)
    refine ⟨hT, fun K₂ B N Γ' a' hB hs hK hN hΓ hΓ' ha ha' hf hfa => typing_intro.2 _ _ _ _ _ ?_⟩
    obtain ⟨r, big, r', h₁, h₂, ⟨_, e, h₃, h₄, h₅, h₈⟩, h₆, h₇⟩ := h
    cases e
    obtain ⟨big', hm', hb, hn⟩ := hfa.isMod h₁
    have hw := h₁.wf.mp ha
    have hw' := hm'.wf.mp ha'
    have hfit := mat_fit hT ha
    have hnm := new_names hT h₁ hm' ha'
    exact ⟨r, big', r', hm', low_fill hB hK hN hb hw.2 hw'.2 (fun hp l h h' => lows_names (hnm l h h') hp) h₂, ⟨_, rfl, h₃, Fits_fill hf hK _ h₄, (fun ls hls => ⟨(h₅ ls hls).1, hK.wf (h₅ ls hls).2⟩), Ends_fill hf h₈⟩,
      funs_step hB hK hN (.bind (.refl _) hf) hfa hb ⟨typesOf_WF hs hfit, hΓ⟩ ⟨typesOf_WF hs fun j k hj => hK.wf (hfit j k hj), hΓ'⟩ ha ha' hw.2 hw'.2 h₆, h₇⟩

end

theorem fill_typing : Typing.Le FillR := typing_le fill_step

/-! ## The theorem -/

/-- The parameter of the definition, and the one for an argument with the large fields `β` in the rest -/
theorem open_rest {s : SigF} {Γ p b : Den} {K : List Kind} (hs : s.WF) (hΓ : Γ.WF K) (hb : b.WF K) (hok : s.Ok b) (h : SelfF s K Γ p) :
    ∃ (N : Nat → List String) (p' : Den), FillInv (K ++ s.kinds) N ∧ KLe (K ++ s.kinds) (K ++ (s.at b).kinds) ∧ SelfF (s.at b) K Γ p' (s.others b) ∧ Fill N K p p' := by
  let q := K.length + s.sig.types.length
  let N : Nat → List String := fun i => if i = q ∧ s.isLarge then (s.others b).labels else []
  have hN₀ : ∀ l ∈ N q, l ∈ (s.others b).labels ∧ s.isLarge := fun l hl => by
    simp only [N, true_and] at hl; split at hl
    · next h => exact ⟨hl, h⟩
    · simp at hl
  have hinv : FillInv (K ++ s.kinds) N := fun i l hl => by
    by_cases hi : i = q
    · subst hi
      obtain ⟨g₁, g₂⟩ := hN₀ l hl
      obtain ⟨ls, hls⟩ := large_rest g₂
      refine ⟨_, by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact rest_kind hls, fun h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · have := (SigF.others_labels g₁).2; simp [SigF.names, h] at this
      · exact hok g₂ l g₁ ls hls h
    · simp [N, hi] at hl
  have hβ : (s.others b).WF K := SigF.others_WF hb
  obtain ⟨p', h₃, h₄⟩ := self_fill (N := N) (B := K) (s := s) (L₁ := []) (L₂ := (s.others b).labels) hs (by simp) (.refl K) (.refl Γ) hΓ (.rest (others_isRest s _) hβ) hβ (fun _ l h => (SigF.others_labels h).2)
    (fun hl l h _ => ⟨h, by simp [N, q, hl, h]⟩) (by rw [wide_nil]; exact h)
  have := kinds_le s (L₁ := []) (L₂ := (s.others b).labels) (by simp)
  rw [wide_nil] at this
  exact ⟨N, p', hinv, (KLe.refl K).append this, h₃, h₄⟩

/-- **Checking the definition is enough.** If the definition of a functor has a type, then each call with an argument that matches has one. For a rest that may hold large fields, the definition was checked
without knowing them. -/
theorem call_ok {s : SigF} {e : ExpF} {Γ a D : Den} {K ms : List Kind} {own : Nat → Ty} (h : Typing.has (.fn s e) K Γ ms D) (hΓ : Γ.WF K) (ha : a.WF K) (hm : Typing.mat s K Γ a own) (hok : s.Ok a.bigOf) :
    ∃ ns d, Call Typing (.fct s e Γ) K a ns d := by
  obtain ⟨_, _, hs, p, ns, b, h₁, h₂⟩ := typing_elim.1 _ _ _ _ _ h
  obtain ⟨N, p', hinv, hK, h₃, h₄⟩ := open_rest hs hΓ (bigOf_WF ha) hok h₁
  obtain ⟨b', h₅, _⟩ := (fill_typing.1 _ _ _ _ _ h₂).2 _ K N (.bind p' Γ) (List.prefix_append _ _) hK hinv ⟨h₁.choose_spec.2.2, hΓ.weaken _⟩ ⟨h₃.choose_spec.2.2, hΓ.weaken _⟩ (.bind h₄ (.refl Γ))
  exact ⟨ns, _, s, e, Γ, rfl, hok, own, p', b', mat_wide (L₁ := []) ha (by rw [wide_nil]; exact hm) fun _ h => h, h₃, h₅, rfl⟩

/-- `call_ok` in a later scope: the definition was checked with the constants `K`, and the call is where there are more. -/
theorem call_ok_later {s : SigF} {e : ExpF} {Γ a D : Den} {K ms ks : List Kind} {own : Nat → Ty} (h : Typing.has (.fn s e) K Γ ms D) (hΓ : Γ.WF K) (ha : a.WF (K ++ ks)) (hm : Typing.mat s (K ++ ks) Γ a own)
    (hok : s.Ok a.bigOf) : ∃ ns d, Call Typing (.fct s e Γ) (K ++ ks) a ns d := by
  have hr : Repl K (K ++ ks) Ty.con := fun i k hi => con_WF (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
  have h' := typing_subst h hr hΓ
  rw [Den.subst_id (fun _ _ => rfl) hΓ] at h'
  exact call_ok h' (hΓ.weaken ks) ha hm hok

/-- A functor that matches a functor field can also be called when the large fields in the rest are known, and the result matches. -/
theorem view_at {s r : SigF} {F Γ p d b : Den} {K ms : List Kind} {own : Nat → Ty} (hs : s.WF) (hr : r.WF) (hΓ : Γ.WF K) (hF : F.WF K) (hb : b.WF K) (hok : s.Ok b)
    (h₁ : SelfF s K Γ p) (h₂ : Call Typing F (K ++ s.kinds) p ms d) (h₃ : r.Ok d.bigOf) (h₄ : Typing.mat r (K ++ s.kinds ++ ms) (.bind p Γ) d own) :
    ∃ p' d', SelfF (s.at b) K Γ p' (s.others b) ∧ Call Typing F (K ++ (s.at b).kinds) p' ms d' ∧ Typing.mat r (K ++ (s.at b).kinds ++ ms) (.bind p' Γ) d' own := by
  obtain ⟨N, p', hinv, hK, h₅, h₆⟩ := open_rest hs hΓ hb hok h₁
  have hp := h₁.choose_spec.2.2
  have hp' := h₅.choose_spec.2.2
  obtain ⟨d', h₇, h₈⟩ := call_fill (B := K) (List.prefix_append _ _) hK hinv (Call_mono fill_typing h₂) (hF.weaken _) (hF.weaken _) hp hp' (.refl F) h₆
  refine ⟨p', d', h₅, h₇, (fill_typing.2 _ _ _ _ _ h₄).2 _ K N _ _ (by rw [List.append_assoc]; exact List.prefix_append _ _) hr (hK.append (.refl _)) (hinv.append _) ⟨hp.weaken _, (hΓ.weaken _).weaken _⟩
    ⟨hp'.weaken _, (hΓ.weaken _).weaken _⟩ (call_WF h₂ (hF.weaken _) hp) (call_WF h₇ (hF.weaken _) hp') (.bind h₆ (.refl Γ)) h₈⟩

end OneML.Principal
