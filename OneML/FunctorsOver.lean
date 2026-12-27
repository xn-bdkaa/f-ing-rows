import OneML.Functors

/-!
# Overlaying modules, functors and environments (for `OneML/FunctorsProof.lean`)

`Over L φ f d`: the members `f i` have the same functors, signatures and labels of functor fields, and differ in small types only; `d` is their overlay.
-/

namespace OneML.Principal

open Ty

def SigF.All (L : List String) : SigF → Prop
  | .base s => s.All L
  | .large ts w ls => (⟨ts, w, some ls⟩ : Sig).All L
  | .func l a b s => l ∈ L ∧ a.All L ∧ b.All L ∧ s.All L
  | .con l _ s => l ∈ L ∧ s.All L
  | .val l _ w s => l ∈ L ∧ w.All L ∧ s.All L

def ExpF.All (L : List String) : ExpF → Prop
  | .lam e => e.All L
  | .app f e => f.All L ∧ e.All L
  | .ext e l e' | .extP e l e' => l ∈ L ∧ e.All L ∧ e'.All L
  | .drop e l | .dot e l => l ∈ L ∧ e.All L
  | .typ w | .tcon _ w | .anyV _ w => w.All L
  | .low e => e.All L
  | .seal e s => e.All L ∧ s.All L
  | .let_ e e' => e.All L ∧ e'.All L
  | .fn s e => s.All L ∧ e.All L
  | .any s => s.All L
  | .ref e => "get" ∈ L ∧ "set" ∈ L ∧ e.All L
  | _ => True

section
variable {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty} {b : Nat}

variable (L φ) in
inductive Over : (I → Den) → Den → Prop where
  | sm {f} (t : I → Ty) (h : ∀ i, f i = .sm (t i)) : Over f (.sm (merge L φ t))
  | tc {f} (m : Nat) (b : I → Ty) (K : List Kind) (h : ∀ i, f i = .tc m (b i)) (hu : Uni L K (some m) b .ty) : Over f (.tc m (merge L φ b))
  | mod {f} (r : I → Ty) (b : I → Den) {b' : Den} (h : ∀ i, f i = .mod (r i) (b i)) (hb : Over b b') : Over f (.mod (merge L φ r) b')
  | fct {f} (s : SigF) (e : ExpF) (Γ : I → Den) {Γ' : Den} (hs : s.All L) (he : e.All L) (h : ∀ i, f i = .fct s e (Γ i)) (hΓ : Over Γ Γ') : Over f (.fct s e Γ')
  | poly {f} (e : ExpF) (Γ a : I → Den) {Γ' a' : Den} (he : e.All L) (h : ∀ i, f i = .poly e (Γ i) (a i)) (hΓ : Over Γ Γ') (ha : Over a a') : Over f (.poly e Γ' a')
  | nil {f} (h : ∀ i, f i = .nil) : Over f .nil
  | tail {f} (k : Bool) (h : ∀ i, f i = .tail k) : Over f (.tail k)
  | bind {f} (d Γ : I → Den) {d' Γ' : Den} (h : ∀ i, f i = .bind (d i) (Γ i)) (hd : Over d d') (hΓ : Over Γ Γ') : Over f (.bind d' Γ')
  | field {f} (l : String) (d b : I → Den) {d' b' : Den} (hl : l ∈ L) (h : ∀ i, f i = .field l (d i) (b i)) (hd : Over d d') (hb : Over b b') :
      Over f (.field l d' b')

theorem Over.labels {f : I → Den} {d : Den} (h : Over L φ f d) : (∀ i, (f i).labels = d.labels) ∧ ∀ l ∈ d.labels, l ∈ L := by
  induction h with
  | field l d b hl h _ _ _ ihb =>
    refine ⟨fun i => by rw [h i]; simp only [Den.labels, ihb.1 i], fun l' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact hl
    · exact ihb.2 l' h'
  | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ => exact ⟨fun i => by simp [h i, Den.labels], fun l h' => by simp [Den.labels] at h'⟩

theorem Over.wf {K : List Kind} (hv : Valid L φ K b) {f : I → Den} {d : Den} (h : Over L φ f d) : (∀ i, (f i).WF K) → d.WF K := by
  induction h with
  | sm t h => intro hw; exact hv.ty fun i => by have := hw i; rwa [h i] at this
  | tc m b K₀ h hu => intro hw; exact merge_uni hv (hu.scope fun i => by have := hw i; rwa [h i] at this)
  | mod r b h hb ih =>
    intro hw
    have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact ⟨merge_WF hv r _ hb.labels.2 fun i => by have := (hw i).1; rwa [hb.labels.1 i] at this, ih fun i => (hw i).2⟩
  | fct s e Γ hs he h _ ih => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                              exact ⟨(hw pick).1, ih fun i => (hw i).2⟩
  | poly e Γ a he h _ _ ih iha =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact ⟨ih fun i => (hw i).1, iha fun i => (hw i).2⟩
  | nil h | tail _ h => exact fun _ => trivial
  | bind d Γ h _ _ ihd ihΓ =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact ⟨ihd fun i => (hw i).1, ihΓ fun i => (hw i).2⟩
  | field l d b hl h _ hb ihd ihb =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact ⟨by have := (hw pick).1; rwa [hb.labels.1 pick] at this, ihd fun i => (hw i).2.1, ihb fun i => (hw i).2.2⟩

/-- Another answer that gives the same overlays of small types -/
theorem Over.agree {K : List Kind} {φ' : (I → Ty) → Ty} (ha : Agree L K φ φ') {f : I → Den} {d : Den} (h : Over L φ f d) : (∀ i, (f i).WF K) → Over L φ' f d := by
  induction h with
  | sm t h => intro hw; rw [← ha.ty fun i => by have := hw i; rwa [h i] at this]; exact .sm t h
  | tc m b K₀ h hu =>
    intro hw
    rw [← merge_uni_agree ha (hu.scope fun i => by have := hw i; rwa [h i] at this)]; exact .tc m b K₀ h hu
  | mod r b h hb ih =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [← ha r (.row _) hb.labels.2 fun i => by have := (hw i).1; rwa [hb.labels.1 i] at this]; exact .mod r b h (ih fun i => (hw i).2)
  | fct s e Γ hs he h _ ih => intro hw; exact .fct s e Γ hs he h (ih fun i => by have := hw i; rw [h i] at this; exact this.2)
  | poly e Γ a he h _ _ ih iha =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact .poly e Γ a he h (ih fun i => (hw i).1) (iha fun i => (hw i).2)
  | nil h => intro _; exact .nil h
  | tail k h => intro _; exact .tail k h
  | bind d Γ h _ _ ihd ihΓ =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact .bind d Γ h (ihd fun i => (hw i).1) (ihΓ fun i => (hw i).2)
  | field l d b hl h _ _ ihd ihb =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact .field l d b hl h (ihd fun i => (hw i).2.1) (ihb fun i => (hw i).2.2)

/-- The same for any other answer -/
theorem Over.change (φ' : (I → Ty) → Ty) {f : I → Den} {d : Den} (h : Over L φ f d) : ∃ d', Over L φ' f d' := by
  induction h with
  | sm t h => exact ⟨_, .sm t h⟩
  | tc m b K₀ h hu => exact ⟨_, .tc m b K₀ h hu⟩
  | mod r b h _ ih => obtain ⟨_, h'⟩ := ih; exact ⟨_, .mod r b h h'⟩
  | fct s e Γ hs he h _ ih => obtain ⟨_, h'⟩ := ih; exact ⟨_, .fct s e Γ hs he h h'⟩
  | poly e Γ a he h _ _ ih iha => obtain ⟨_, h₁⟩ := ih; obtain ⟨_, h₂⟩ := iha; exact ⟨_, .poly e Γ a he h h₁ h₂⟩
  | nil h => exact ⟨_, .nil h⟩
  | tail k h => exact ⟨_, .tail k h⟩
  | bind d Γ h _ _ ihd ihΓ => obtain ⟨_, h₁⟩ := ihd; obtain ⟨_, h₂⟩ := ihΓ; exact ⟨_, .bind d Γ h h₁ h₂⟩
  | field l d b hl h _ _ ihd ihb => obtain ⟨_, h₁⟩ := ihd; obtain ⟨_, h₂⟩ := ihb; exact ⟨_, .field l d b hl h h₁ h₂⟩

theorem Over.eq {f : I → Den} {d : Den} (h : Over L φ f d) : ∀ {d' : Den}, Over L φ f d' → d = d' := by
  induction h with
  | sm t h =>
    intro d' h'
    cases h' with
    | sm t' h' => rw [show t = t' from funext fun i => Den.sm.inj ((h i).symm.trans (h' i))]
    | mod _ _ h' _ | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | tc _ _ _ h' _ | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | tc m b K₀ h _ =>
    intro d' h'
    cases h' with
    | tc m' b' _ h' _ =>
      have e := fun i => Den.tc.inj ((h i).symm.trans (h' i))
      obtain rfl := (e pick).1
      rw [show b = b' from funext fun i => (e i).2]
    | sm _ h' | mod _ _ h' _ | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | mod r b h _ ih =>
    intro d' h'
    cases h' with
    | mod r₂ b₂ h' hb =>
      have e : ∀ i, r i = r₂ i ∧ b i = b₂ i := fun i => Den.mod.inj ((h i).symm.trans (h' i))
      obtain rfl : r = r₂ := funext fun i => (e i).1
      obtain rfl : b = b₂ := funext fun i => (e i).2
      rw [ih hb]
    | sm _ h' | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | tc _ _ _ h' _ | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | fct s e Γ _ _ h _ ih =>
    intro d' h'
    cases h' with
    | fct s₂ e₂ Γ₂ _ _ h' hb =>
      have e : ∀ i, s = s₂ ∧ e = e₂ ∧ Γ i = Γ₂ i := fun i => Den.fct.inj ((h i).symm.trans (h' i))
      obtain rfl : Γ = Γ₂ := funext fun i => (e i).2.2
      obtain ⟨rfl, rfl, _⟩ := e pick
      rw [ih hb]
    | sm _ h' | mod _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | tc _ _ _ h' _ | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | poly e Γ a _ h _ _ ih iha =>
    intro d' h'
    cases h' with
    | poly e₂ Γ₂ a₂ _ h' hb hc =>
      have e : ∀ i, e = e₂ ∧ Γ i = Γ₂ i ∧ a i = a₂ i := fun i => Den.poly.inj ((h i).symm.trans (h' i))
      obtain rfl : Γ = Γ₂ := funext fun i => (e i).2.1
      obtain rfl : a = a₂ := funext fun i => (e i).2.2
      obtain ⟨rfl, _⟩ := e pick
      rw [ih hb, iha hc]
    | sm _ h' | mod _ _ h' _ | fct _ _ _ _ _ h' _ | nil h' | tail _ h' | tc _ _ _ h' _ | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | nil h =>
    intro d' h'
    cases h' with
    | nil _ => rfl
    | tail _ h' | sm _ h' | tc _ _ _ h' _ | mod _ _ h' _ | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | tail k h =>
    intro d' h'
    cases h' with
    | tail k' h' => have := (h pick).symm.trans (h' pick); cases this; rfl
    | nil h' | sm _ h' | tc _ _ _ h' _ | mod _ _ h' _ | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | bind _ _ h' _ _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | bind d Γ h _ _ ihd ihΓ =>
    intro d' h'
    cases h' with
    | bind d₂ Γ₂ h' h₁ h₂ =>
      have e : ∀ i, d i = d₂ i ∧ Γ i = Γ₂ i := fun i => Den.bind.inj ((h i).symm.trans (h' i))
      obtain rfl : d = d₂ := funext fun i => (e i).1
      obtain rfl : Γ = Γ₂ := funext fun i => (e i).2
      rw [ihd h₁, ihΓ h₂]
    | sm _ h' | mod _ _ h' _ | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | tc _ _ _ h' _ | field _ _ _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this
  | field l d b _ h _ _ ihd ihb =>
    intro d' h'
    cases h' with
    | field l₂ d₂ b₂ _ h' h₁ h₂ =>
      have e : ∀ i, l = l₂ ∧ d i = d₂ i ∧ b i = b₂ i := fun i => Den.field.inj ((h i).symm.trans (h' i))
      obtain rfl : d = d₂ := funext fun i => (e i).2.1
      obtain rfl : b = b₂ := funext fun i => (e i).2.2
      obtain ⟨rfl, _⟩ := e pick
      rw [ihd h₁, ihb h₂]
    | sm _ h' | mod _ _ h' _ | fct _ _ _ _ _ h' _ | poly _ _ _ _ h' _ _ | nil h' | tail _ h' | tc _ _ _ h' _ | bind _ _ h' _ _ => have := (h pick).symm.trans (h' pick); cases this

/-! ## Parts of an overlay -/

theorem Over.look {f : I → Den} {d : Den} (h : Over L φ f d) (l : String) :
    ((∀ i, (f i).look l = none) ∧ d.look l = none) ∨ ∃ g g', (∀ i, (f i).look l = some (g i)) ∧ d.look l = some g' ∧ Over L φ g g' := by
  induction h with
  | field l' d b hl h hd _ _ ihb =>
    by_cases e : l = l'
    · subst e; exact .inr ⟨d, _, fun i => by rw [h i]; simp [Den.look], by simp [Den.look], hd⟩
    · rcases ihb with ⟨h₁, h₂⟩ | ⟨g, g', h₁, h₂, h₃⟩
      · exact .inl ⟨fun i => by rw [h i]; simp [Den.look, e, h₁ i], by simp [Den.look, e, h₂]⟩
      · exact .inr ⟨g, g', fun i => by rw [h i]; simp [Den.look, e, h₁ i], by simp [Den.look, e, h₂], h₃⟩
  | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ => exact .inl ⟨fun i => by rw [h i]; rfl, rfl⟩

theorem Over.get {f : I → Den} {d : Den} (h : Over L φ f d) : ∀ (x : Nat),
    ((∀ i, (f i).get x = none) ∧ d.get x = none) ∨ ∃ g g', (∀ i, (f i).get x = some (g i)) ∧ d.get x = some g' ∧ Over L φ g g' := by
  induction h with
  | bind d Γ h hd _ _ ihΓ =>
    intro x
    cases x with
    | zero => exact .inr ⟨d, _, fun i => by rw [h i]; rfl, rfl, hd⟩
    | succ x =>
      rcases ihΓ x with ⟨h₁, h₂⟩ | ⟨g, g', h₁, h₂, h₃⟩
      · exact .inl ⟨fun i => by rw [h i]; exact h₁ i, h₂⟩
      · exact .inr ⟨g, g', fun i => by rw [h i]; exact h₁ i, h₂, h₃⟩
  | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | field _ _ _ _ h _ _ => intro x; exact .inl ⟨fun i => by rw [h i]; rfl, rfl⟩

theorem Over.without {f : I → Den} {d : Den} (h : Over L φ f d) (l : String) : Over L φ (fun i => (f i).without l) (d.without l) := by
  induction h with
  | field l' d b hl h hd hb _ ihb =>
    by_cases e : l = l'
    · subst e; simp only [Den.without, ite_true]; rw [show (fun i => _) = b from funext fun i => by rw [h i]; simp [Den.without]]; exact hb
    · simp only [Den.without, e, ite_false]; exact .field l' d _ hl (fun i => by rw [h i]; simp [Den.without, e]) hd ihb
  | sm t h => exact .sm t fun i => by rw [h i]; rfl
  | tc m b K₀ h hu => exact .tc m b K₀ (fun i => by rw [h i]; rfl) hu
  | mod r b h hb _ => exact .mod r b (fun i => by rw [h i]; rfl) hb
  | fct s e Γ hs he h hΓ _ => exact .fct s e Γ hs he (fun i => by rw [h i]; rfl) hΓ
  | poly e Γ a he h hΓ ha _ _ => exact .poly e Γ a he (fun i => by rw [h i]; rfl) hΓ ha
  | nil h => exact .nil fun i => by rw [h i]; rfl
  | tail k h => exact .tail k fun i => by rw [h i]; rfl
  | bind d Γ h hd hΓ _ _ => exact .bind d Γ (fun i => by rw [h i]; rfl) hd hΓ

theorem Over.nil_iff {f : I → Den} {d : Den} (h : Over L φ f d) (i : I) : f i = .nil ↔ d = .nil := by
  cases h with
  | nil h => simp [h i]
  | tail _ h => simp [h i]
  | sm _ h | tc _ _ _ h _ | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | bind _ _ h _ _ | field _ _ _ _ h _ _ => simp [h i]

theorem Over.small_iff {f : I → Den} {d : Den} (h : Over L φ f d) (i : I) : (f i).IsSmall ↔ d.IsSmall := by
  cases h with
  | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ | field _ _ _ _ h _ _ => simp [h i, Den.IsSmall]

theorem Over.isMod {f : I → Den} {d : Den} (h : Over L φ f d) {r : I → Ty} {b : I → Den} (hm : ∀ i, (f i).IsMod (r i) (b i)) :
    ∃ b', Over L φ b b' ∧ d.IsMod (merge L φ r) b' := by
  cases h with
  | sm t h =>
    have e : ∀ i, t i = .rcd (r i) ∧ b i = .nil := fun i => by
      rcases hm i with ⟨h', h''⟩ | ⟨h', _⟩
      · rw [h i] at h'; exact ⟨Den.sm.inj h', h''⟩
      · rw [h i] at h'; cases h'
    exact ⟨.nil, .nil fun i => (e i).2, .inl ⟨by rw [show t = fun i => .rcd (r i) from funext fun i => (e i).1, merge_rcd], rfl⟩⟩
  | mod r₂ b₂ h hb =>
    have e : ∀ i, r₂ i = r i ∧ b₂ i = b i ∧ b i ≠ .nil := fun i => by
      rcases hm i with ⟨h', _⟩ | ⟨h', h''⟩
      · rw [h i] at h'; cases h'
      · rw [h i] at h'; exact ⟨(Den.mod.inj h').1, (Den.mod.inj h').2, h''⟩
    obtain rfl : r₂ = r := funext fun i => (e i).1
    obtain rfl : b₂ = b := funext fun i => (e i).2.1
    exact ⟨_, hb, .inr ⟨rfl, fun h => (e pick).2.2 ((hb.nil_iff pick).mpr h)⟩⟩
  | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ | field _ _ _ _ h _ _ =>
    rcases hm pick with ⟨h', _⟩ | ⟨h', _⟩ <;> (rw [h pick] at h'; cases h')

theorem Over.mk {b : I → Den} {b' : Den} (h : Over L φ b b') {f : I → Den} {r : I → Ty} (hm : ∀ i, (f i).IsMod (r i) (b i)) :
    ∃ d, Over L φ f d ∧ d.IsMod (merge L φ r) b' := by
  by_cases hn : b' = .nil
  · have e : ∀ i, f i = .sm (.rcd (r i)) := fun i => by
      rcases hm i with ⟨h', _⟩ | ⟨_, h'⟩
      · exact h'
      · exact absurd ((h.nil_iff i).mpr hn) h'
    exact ⟨_, .sm _ e, .inl ⟨by rw [merge_rcd], hn⟩⟩
  · have e : ∀ i, f i = .mod (r i) (b i) := fun i => by
      rcases hm i with ⟨_, h'⟩ | ⟨h', _⟩
      · exact absurd ((h.nil_iff i).mp h') hn
      · exact h'
    exact ⟨_, .mod r b e h, .inr ⟨rfl, hn⟩⟩

theorem Over.small {f : I → Den} {d : Den} (h : Over L φ f d) {t : I → Ty} (ht : ∀ i, (f i).small = some (t i)) : d.small = some (merge L φ t) := by
  cases h with
  | sm t' h => rw [show t = t' from funext fun i => by have := ht i; rw [h i] at this; simpa [Den.small] using this.symm]; rfl
  | mod r b h _ => rw [show t = fun i => .rcd (r i) from funext fun i => by have := ht i; rw [h i] at this; simpa [Den.small] using this.symm, merge_rcd]; rfl
  | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := ht pick; rw [h pick] at this; cases this

theorem Over.conAt : ∀ (ls : List String) {f : I → Den} {d : Den}, Over L φ f d → ∀ {b : I → Ty}, (∀ i, (f i).conAt ls = some (b i)) →
    ∃ m c K, (∀ i, b i = .lam m (c i)) ∧ Uni L K (some m) c .ty ∧ d.conAt ls = some (.lam m (merge L φ c))
  | [], f, d, h, b, hb => by
    cases h with
    | tc m c K h hu => exact ⟨m, c, K, fun i => by have := hb i; rw [h i] at this; exact (Option.some.inj this).symm, hu, rfl⟩
    | sm _ h | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := hb pick; rw [h pick] at this; cases this
  | l :: ls, f, d, h, b, hb => by
    cases h with
    | mod r big h hbig =>
      have : ∀ i, ∃ g, (big i).look l = some g ∧ g.conAt ls = some (b i) := fun i => by have := hb i; rw [h i] at this; exact Option.bind_eq_some_iff.mp this
      rcases hbig.look l with ⟨h₁, _⟩ | ⟨g, g', h₁, h₂, h₃⟩
      · obtain ⟨_, h, _⟩ := this pick; rw [h₁ pick] at h; cases h
      · obtain ⟨m, c, K, e, hu, h₄⟩ := Over.conAt ls h₃ fun i => by obtain ⟨_, h, h'⟩ := this i; rw [h₁ i] at h; cases h; exact h'
        exact ⟨m, c, K, e, hu, Option.bind_eq_some_iff.mpr ⟨g', h₂, h₄⟩⟩
    | sm _ h | tc _ _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := hb pick; rw [h pick] at this; cases this

theorem Over.conV {f : I → Den} {d : Den} (h : Over L φ f d) {ls : List String} {b : I → Ty} (hb : ∀ i, (f i).conV ls = some (b i)) :
    ∃ m c K, (∀ i, b i = .lam m (c i)) ∧ Uni L K (some m) c .ty ∧ d.conV ls = some (.lam m (merge L φ c)) := by
  have h₀ := h
  cases h with
  | poly e Γ a he h _ ha => exact ha.conAt ls fun i => by have := hb i; rwa [h i] at this
  | sm _ h | tc _ _ _ h _ | mod _ _ h _ | fct _ _ _ _ _ h _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => exact h₀.conAt ls fun i => by have := hb i; rw [h i] at this ⊢; exact this

theorem Over.view {f : I → Den} {d : Den} (h : Over L φ f d) {t : I → Ty} (ht : ∀ i, (f i).view = some (t i)) : d.view = some (merge L φ t) := by
  cases h with
  | poly e Γ a he h _ ha => exact ha.small fun i => by have := ht i; rwa [h i] at this
  | sm t' h => exact (Over.sm t' h).small fun i => by have := ht i; rw [h i] at this ⊢; exact this
  | mod r b h hb => exact (Over.mod r b h hb).small fun i => by have := ht i; rw [h i] at this ⊢; exact this
  | fct _ _ _ _ _ h _ | nil h | tail _ h | tc _ _ _ h _ | bind _ _ h _ _ | field _ _ _ _ h _ _ => have := ht pick; rw [h pick] at this; cases this

end

/-! ## Scopes -/

namespace Den

theorem IsMod.wf {K : List Kind} {d : Den} {r : Ty} {b : Den} (h : d.IsMod r b) : d.WF K ↔ r.WF K (.row b.labels) ∧ b.WF K := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl

theorem WF.weaken {K : List Kind} (ms : List Kind) : ∀ {d : Den}, d.WF K → d.WF (K ++ ms)
  | .sm _, h => Ty.WF.weaken ms h
  | .tc _ _, h => Ty.WF.weaken ms h
  | .mod _ _, h => ⟨Ty.WF.weaken ms h.1, h.2.weaken ms⟩
  | .fct _ _ Γ, h => ⟨h.1, WF.weaken (d := Γ) ms h.2⟩
  | .poly _ _ _, h => ⟨h.1.weaken ms, h.2.weaken ms⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨h.1.weaken ms, h.2.weaken ms⟩
  | .field _ _ _, h => ⟨h.1, h.2.1.weaken ms, h.2.2.weaken ms⟩

theorem subst_labels (s : Nat → Ty) : ∀ d : Den, (d.subst s).labels = d.labels
  | .field l _ b => by simp only [subst, labels, subst_labels s b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem subst_WF {K K' : List Kind} {s : Nat → Ty} (hs : ∀ i k, K[i]? = some k → (s i).WF K' k) : ∀ {d : Den}, d.WF K → (d.subst s).WF K'
  | .sm _, h => Ty.subst_WF hs h
  | .tc _ _, h => Ty.subst_WF hs h
  | .mod _ b, h => ⟨by rw [subst_labels]; exact Ty.subst_WF hs h.1, subst_WF hs h.2⟩
  | .fct _ _ Γ, h => ⟨h.1, subst_WF (d := Γ) hs h.2⟩
  | .poly _ _ _, h => ⟨subst_WF hs h.1, subst_WF hs h.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨subst_WF hs h.1, subst_WF hs h.2⟩
  | .field _ _ _, h => ⟨by rw [subst_labels]; exact h.1, subst_WF hs h.2.1, subst_WF hs h.2.2⟩

theorem small_WF {K : List Kind} {d : Den} {t : Ty} (h : d.WF K) (h' : d.small = some t) : t.WF K .ty := by
  cases d with
  | sm _ => cases h'; exact h
  | mod _ _ => cases h'; exact Ty.WF.mono_row h.1 (by simp)
  | _ => cases h'

theorem view_WF {K : List Kind} {d : Den} {t : Ty} (h : d.WF K) (h' : d.view = some t) : t.WF K .ty := by
  cases d with
  | poly _ _ a => exact small_WF (d := a) h.2 h'
  | sm t => exact small_WF (d := .sm t) h h'
  | mod r b => exact small_WF (d := .mod r b) h h'
  | _ => cases h'

theorem look_WF {K : List Kind} {l : String} {d' : Den} : ∀ {d : Den}, d.WF K → d.look l = some d' → d'.WF K
  | .field l' d b, h, h' => by
    by_cases e : l = l'
    · simp only [look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.2.1
    · simp only [look, e, ite_false] at h'; exact look_WF h.2.2 h'
  | .sm _, _, h | .tc _ _, _, h | .mod _ _, _, h | .fct _ _ _, _, h | .poly _ _ _, _, h | .nil, _, h | .tail _, _, h | .bind _ _, _, h => by cases h

theorem conAt_WF {K : List Kind} {b : Ty} : ∀ (ls : List String) {d : Den}, d.WF K → d.conAt ls = some b → ∃ m, b.WF K (.con m)
  | [], d, h, h' => by cases d <;> first | (rename_i m _; cases h'; exact ⟨m, rfl, h⟩) | cases h'
  | l :: ls, d, h, h' => by
    cases d with
    | mod r big => obtain ⟨g, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h'; exact conAt_WF ls (look_WF h.2 h₁) h₂
    | _ => cases h'

theorem conV_WF {K : List Kind} {b : Ty} {ls : List String} {d : Den} (h : d.WF K) (h' : d.conV ls = some b) : ∃ m, b.WF K (.con m) := by
  cases d with
  | poly _ _ a => exact conAt_WF ls (d := a) h.2 h'
  | sm t => exact conAt_WF ls (d := .sm t) h h'
  | tc m t => exact conAt_WF ls (d := .tc m t) h h'
  | mod r b => exact conAt_WF ls (d := .mod r b) h h'
  | fct s e Γ => exact conAt_WF ls (d := .fct s e Γ) h h'
  | nil => exact conAt_WF ls (d := .nil) h h'
  | tail k => exact conAt_WF ls (d := .tail k) h h'
  | bind d Γ => exact conAt_WF ls (d := .bind d Γ) h h'
  | field l d b => exact conAt_WF ls (d := .field l d b) h h'

theorem get_WF {K : List Kind} {d' : Den} : ∀ {Γ : Den} {x : Nat}, Γ.WF K → Γ.get x = some d' → d'.WF K
  | .bind _ _, 0, h, h' => by cases h'; exact h.1
  | .bind _ Γ, x + 1, h, h' => get_WF (Γ := Γ) (x := x) h.2 h'
  | .sm _, _, _, h | .tc _ _, _, _, h | .mod _ _, _, _, h | .fct _ _ _, _, _, h | .poly _ _ _, _, _, h | .nil, _, _, h | .tail _, _, _, h | .field _ _ _, _, _, h => by cases h

theorem mem_labels {l : String} : ∀ {d : Den}, (d.look l).isSome ↔ l ∈ d.labels
  | .field l' d b => by
    by_cases e : l = l'
    · simp [look, labels, e]
    · simp [look, labels, e, mem_labels (d := b)]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => by simp [look, labels]

theorem without_labels {l l' : String} : ∀ {d : Den}, l' ∈ (d.without l).labels → l' ∈ d.labels
  | .field m d b, h => by
    by_cases e : l = m
    · simp only [without, e, ite_true] at h; exact List.mem_cons_of_mem _ h
    · simp only [without, e, ite_false, labels, List.mem_cons] at h ⊢; exact h.imp id without_labels
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

theorem without_WF {K : List Kind} {l : String} : ∀ {d : Den}, d.WF K → (d.without l).WF K
  | .field m d b, h => by
    by_cases e : l = m
    · simp only [without, e, ite_true]; exact h.2.2
    · simp only [without, e, ite_false]; exact ⟨fun h' => h.1 (without_labels h'), h.2.1, without_WF h.2.2⟩
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => h

end Den

section
variable {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty} {b : Nat}

/-- An overlay of filled-in results is a filled-in overlay. -/
theorem Over.subst {K ps ns : List Kind} {own : I → Nat → Ty} (h₀ : b ≤ K.length) (hφ : Valid L φ (K ++ ns) b) (ho : ∀ i j k, ps[j]? = some k → (own i j).WF K k)
    (hu : OwnUni L K ps own) {own' : Nat → Ty} (ho' : ∀ j, j < ps.length → own' j = merge L φ fun i => own i j) {f : I → Den} {d : Den}
    (h : Over L (pull L K ps φ own) f d) : (∀ i, (f i).WF (K ++ ps ++ ns)) →
      Over L φ (fun i => (f i).subst (fill K.length ps.length (own i))) (d.subst (fill K.length ps.length own')) := by
  induction h with
  | sm t h =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [Den.subst, ← merge_subst h₀ hφ ho hu ho' t .ty (by simp [Kind.In]) hw]
    exact .sm _ fun i => by rw [h i]; rfl
  | tc m b K₀ h hc =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    have hc := hc.scope hw
    rw [Den.subst, ← merge_subst_uni h₀ hφ ho hu ho' hc]
    exact .tc _ _ _ (fun i => by rw [h i]; rfl) (hc.fill ho hu)
  | mod r b h hb ih =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [Den.subst, ← merge_subst h₀ hφ ho hu ho' r (.row _) hb.labels.2 fun i => by have := (hw i).1; rwa [hb.labels.1 i] at this]
    exact .mod _ _ (fun i => by rw [h i]; rfl) (ih fun i => (hw i).2)
  | fct s e Γ hs he h _ ih => intro hw; exact .fct s e _ hs he (fun i => by rw [h i]; rfl) (ih fun i => by have := hw i; rw [h i] at this; exact this.2)
  | poly e Γ a he h _ _ ih iha =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact .poly e _ _ he (fun i => by rw [h i]; rfl) (ih fun i => (hw i).1) (iha fun i => (hw i).2)
  | nil h => intro _; exact .nil fun i => by rw [h i]; rfl
  | tail k h => intro _; exact .tail k fun i => by rw [h i]; rfl
  | bind d Γ h _ _ ihd ihΓ =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact .bind _ _ (fun i => by rw [h i]; rfl) (ihd fun i => (hw i).1) (ihΓ fun i => (hw i).2)
  | field l d b hl h _ _ ihd ihb =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact .field l _ _ hl (fun i => by rw [h i]; rfl) (ihd fun i => (hw i).2.1) (ihb fun i => (hw i).2.2)

theorem Over.proj {K : List Kind} (i : I) {f : I → Den} {d : Den} (h : Over L (fun g => g i) f d) : (∀ i, (f i).WF K) → d = f i := by
  induction h with
  | sm t h => intro hw; rw [merge_proj i t .ty none fun i => by have := hw i; rwa [h i] at this, h i]
  | tc m b K₀ h _ => intro hw; rw [merge_proj i b .ty (some m) fun i => by have := hw i; rwa [h i] at this, h i]
  | mod r b h hb ih =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [merge_proj i r _ none fun i => by have := (hw i).1; rwa [hb.labels.1 i] at this, ih fun i => (hw i).2, h i]
  | fct s e Γ _ _ h _ ih => intro hw; rw [ih fun i => by have := hw i; rw [h i] at this; exact this.2, h i]
  | poly e Γ a _ h _ _ ih iha =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [ih fun i => (hw i).1, iha fun i => (hw i).2, h i]
  | nil h | tail _ h => intro _; rw [h i]
  | bind d Γ h _ _ ihd ihΓ =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [ihd fun i => (hw i).1, ihΓ fun i => (hw i).2, h i]
  | field l d b _ h _ _ ihd ihb =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [ihd fun i => (hw i).2.1, ihb fun i => (hw i).2.2, h i]

/-- An overlay asks finitely many questions. -/
theorem Over.questions {K : List Kind} {f : I → Den} {d : Den} (h : Over L φ f d) : (∀ i, (f i).WF K) → ∃ F : List (I → Ty),
    (∀ g ∈ F, ∃ k : Kind, k.In L ∧ ∀ i, (g i).WF K k) ∧
    (∀ (u : (I → Ty) → Ty) (s : Nat → Ty) (φ : (I → Ty) → Ty), (∀ g, ∃ j, u g = .unk j) → (∀ g ∈ F, (u g).fillIn s = φ g) →
      ∀ d, Over L u f d → Over L φ f (d.fillIn s)) := by
  induction h with
  | sm t h =>
    intro hw
    obtain ⟨F, hF, h'⟩ := finite_questions (L := L) t .ty (by simp [Kind.In]) fun i => by have := hw i; rwa [h i] at this
    refine ⟨F, hF, fun u s φ hu hs d hd => ?_⟩
    rw [← (Over.sm t h).eq hd, Den.fillIn, h' u s φ hu hs]; exact .sm t h
  | tc m b K₀ h hc =>
    intro hw
    obtain ⟨F, hF, h'⟩ := finite_questions_uni (hc.scope fun i => by have := hw i; rwa [h i] at this)
    refine ⟨F, hF, fun u s φ hu hs d hd => ?_⟩
    rw [← (Over.tc m b K₀ h hc).eq hd, Den.fillIn, h' u s φ hu hs]; exact .tc m b K₀ h hc
  | mod r b h hb ih =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    obtain ⟨F, hF, h₁⟩ := finite_questions (L := L) r (.row _) hb.labels.2 fun i => by have := (hw i).1; rwa [hb.labels.1 i] at this
    obtain ⟨G, hG, h₂⟩ := ih fun i => (hw i).2
    refine ⟨F ++ G, fun g hg => (List.mem_append.mp hg).elim (hF g) (hG g), fun u s φ hu hs d hd => ?_⟩
    obtain ⟨b₂, hb₂⟩ := hb.change u
    rw [← (Over.mod r b h hb₂).eq hd, Den.fillIn, h₁ u s φ hu fun g hg => hs g (List.mem_append_left _ hg)]
    exact .mod r b h (h₂ u s φ hu (fun g hg => hs g (List.mem_append_right _ hg)) _ hb₂)
  | fct s₀ e Γ hs₀ he h hΓ ih =>
    intro hw
    obtain ⟨F, hF, h'⟩ := ih fun i => by have := hw i; rw [h i] at this; exact this.2
    refine ⟨F, hF, fun u s φ hu hs d hd => ?_⟩
    obtain ⟨Γ₂, hΓ₂⟩ := hΓ.change u
    rw [← (Over.fct s₀ e Γ hs₀ he h hΓ₂).eq hd]; exact .fct s₀ e Γ hs₀ he h (h' u s φ hu hs _ hΓ₂)
  | poly e d Γ he h hd hΓ ihd ihΓ =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    obtain ⟨F, hF, h₁⟩ := ihd fun i => (hw i).1
    obtain ⟨G, hG, h₂⟩ := ihΓ fun i => (hw i).2
    refine ⟨F ++ G, fun g hg => (List.mem_append.mp hg).elim (hF g) (hG g), fun u s φ hu hs d₀ hd₀ => ?_⟩
    obtain ⟨d₂, hd₂⟩ := hd.change u
    obtain ⟨Γ₂, hΓ₂⟩ := hΓ.change u
    rw [← (Over.poly e d Γ he h hd₂ hΓ₂).eq hd₀]
    exact .poly e d Γ he h (h₁ u s φ hu (fun g hg => hs g (List.mem_append_left _ hg)) _ hd₂) (h₂ u s φ hu (fun g hg => hs g (List.mem_append_right _ hg)) _ hΓ₂)
  | nil h => intro _; exact ⟨[], by simp, fun u s φ _ _ d hd => by rw [← (Over.nil h).eq hd]; exact .nil h⟩
  | tail k h => intro _; exact ⟨[], by simp, fun u s φ _ _ d hd => by rw [← (Over.tail k h).eq hd]; exact .tail k h⟩
  | bind d Γ h hd hΓ ihd ihΓ =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    obtain ⟨F, hF, h₁⟩ := ihd fun i => (hw i).1
    obtain ⟨G, hG, h₂⟩ := ihΓ fun i => (hw i).2
    refine ⟨F ++ G, fun g hg => (List.mem_append.mp hg).elim (hF g) (hG g), fun u s φ hu hs d₀ hd₀ => ?_⟩
    obtain ⟨d₂, hd₂⟩ := hd.change u
    obtain ⟨Γ₂, hΓ₂⟩ := hΓ.change u
    rw [← (Over.bind d Γ h hd₂ hΓ₂).eq hd₀]
    exact .bind d Γ h (h₁ u s φ hu (fun g hg => hs g (List.mem_append_left _ hg)) _ hd₂) (h₂ u s φ hu (fun g hg => hs g (List.mem_append_right _ hg)) _ hΓ₂)
  | field l d b hl h hd hb ihd ihb =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    obtain ⟨F, hF, h₁⟩ := ihd fun i => (hw i).2.1
    obtain ⟨G, hG, h₂⟩ := ihb fun i => (hw i).2.2
    refine ⟨F ++ G, fun g hg => (List.mem_append.mp hg).elim (hF g) (hG g), fun u s φ hu hs d₀ hd₀ => ?_⟩
    obtain ⟨d₂, hd₂⟩ := hd.change u
    obtain ⟨b₂, hb₂⟩ := hb.change u
    rw [← (Over.field l d b hl h hd₂ hb₂).eq hd₀]
    exact .field l d b hl h (h₁ u s φ hu (fun g hg => hs g (List.mem_append_left _ hg)) _ hd₂) (h₂ u s φ hu (fun g hg => hs g (List.mem_append_right _ hg)) _ hb₂)

end

/-! ## Large rests -/

theorem Over.bigOf {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty} {f : I → Den} {d : Den} (h : Over L φ f d) : Over L φ (fun i => (f i).bigOf) d.bigOf := by
  cases h with
  | mod r b h hb => rwa [show (fun i => (f i).bigOf) = b from funext fun i => by rw [h i]; rfl]
  | sm _ h | tc _ _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | tail _ h | bind _ _ h _ _ | field _ _ _ _ h _ _ => exact .nil fun i => by rw [h i]; rfl

theorem Over.others {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty} (s : SigF) {f : I → Den} {d : Den} (h : Over L φ f d) : Over L φ (fun i => s.others (f i)) (s.others d) := by
  induction h with
  | field l d b hl h hd hb _ ihb =>
    by_cases e : s.names l
    · simp only [h, SigF.others, e, ite_true]; exact ihb
    · simp only [h, SigF.others, e]; exact .field l d _ hl (fun _ => rfl) hd ihb
  | tail k h => exact .tail k fun i => by rw [h i]; rfl
  | sm _ h | tc _ _ _ h _ | mod _ _ h _ | fct _ _ _ _ _ h _ | poly _ _ _ _ h _ _ | nil h | bind _ _ h _ _ => exact .tail true fun i => by rw [h i]; rfl

theorem bigOf_WF {K : List Kind} {d : Den} (h : d.WF K) : d.bigOf.WF K := by cases d <;> first | trivial | exact h.2

namespace SigF

theorem others_labels {s : SigF} {l : String} : ∀ {b : Den}, l ∈ (s.others b).labels → l ∈ b.labels ∧ s.names l = false
  | .field l' d b, h => by
    by_cases e : s.names l'
    · simp only [others, e, ite_true] at h; exact ⟨List.mem_cons_of_mem _ (others_labels h).1, (others_labels h).2⟩
    · simp only [others, e] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, by simpa using e⟩
      · exact ⟨List.mem_cons_of_mem _ (others_labels h).1, (others_labels h).2⟩
  | .sm _, h | .tc _ _, h | .mod _ _, h | .fct _ _ _, h | .poly _ _ _, h | .nil, h | .tail _, h | .bind _ _, h => by simp [others, Den.labels] at h

theorem others_WF {s : SigF} {K : List Kind} : ∀ {b : Den}, b.WF K → (s.others b).WF K
  | .field l' d b, h => by
    by_cases e : s.names l'
    · simp only [others, e, ite_true]; exact others_WF h.2.2
    · simp only [others, e]; exact ⟨fun h' => h.1 (others_labels h').1, h.2.1, others_WF h.2.2⟩
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => trivial

theorem wide_labels (ls : List String) : ∀ s : SigF, (s.wide ls).funLabels = s.funLabels ∧ (s.wide ls).sig.labels = s.sig.labels ∧ (s.wide ls).sig.types = s.sig.types ∧
    (s.wide ls).sig.fields = s.sig.fields ∧ (s.wide ls).conKinds = s.conKinds ∧ (s.wide ls).isLarge = s.isLarge ∧ (s.wide ls).sig.rest.isSome = s.sig.rest.isSome
  | base _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | large _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | func l _ _ s => by obtain ⟨h₁, h₂⟩ := wide_labels ls s; exact ⟨by simp [wide, funLabels, h₁], h₂⟩
  | con l _ s => by obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := wide_labels ls s; exact ⟨by simp [wide, funLabels, h₁], h₂, h₃, h₄, by simp [wide, conKinds, h₅], h₆⟩
  | val l _ _ s => by obtain ⟨h₁, h₂⟩ := wide_labels ls s; exact ⟨by simp [wide, funLabels, h₁], h₂⟩

theorem wide_rest (ls : List String) : ∀ s : SigF, (s.wide ls).sig.rest = if s.isLarge then s.sig.rest.map (· ++ ls) else s.sig.rest
  | base _ => rfl
  | large _ _ _ => rfl
  | func _ _ _ s | con _ _ s | val _ _ _ s => wide_rest ls s

theorem wide_WF {ls : List String} {s : SigF} (h : s.WF) : (s.wide ls).WF := by
  obtain ⟨h₁, h₂, h₃, -⟩ := wide_labels ls s
  refine ⟨by unfold Sig.WF; rw [h₂]; exact h.1, by rw [h₁]; exact h.2.1, by rw [h₁, h₂]; exact h.2.2.1, fun ls' h' l hl => ?_⟩
  rw [h₁] at hl; rw [wide_rest] at h'
  split at h'
  · obtain ⟨ls₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h'; exact List.mem_append_left _ (h.2.2.2 _ h₀ l hl)
  · exact h.2.2.2 _ h' l hl

theorem wide_All {L ls : List String} (hl : ∀ l ∈ ls, l ∈ L) : ∀ {s : SigF}, s.All L → (s.wide ls).All L
  | base _, h => h
  | large _ _ _, h => ⟨h.1, h.2.1, fun ls' h' l hl' => by
      cases h'
      exact (List.mem_append.mp hl').elim (h.2.2 _ rfl l) (hl l)⟩
  | func _ _ _ _, h => ⟨h.1, h.2.1, h.2.2.1, wide_All hl h.2.2.2⟩
  | con _ _ _, h => ⟨h.1, wide_All hl h.2⟩
  | val _ _ _ _, h => ⟨h.1, h.2.1, wide_All hl h.2.2⟩

end SigF

/-! ## Labels of a type -/

def Ty.LabIn (L : List String) : Ty → Prop
  | .arr a b => a.LabIn L ∧ b.LabIn L
  | .typ a => a.LabIn L
  | .rcd r => r.LabIn L
  | .cons l a r => l ∈ L ∧ a.LabIn L ∧ r.LabIn L
  | .app _ a | .lam _ a => a.LabIn L
  | _ => True

theorem fresh_label (ls : List String) : ∃ l, l ∉ ls := by
  have key : ∀ ls : List String, ∃ n, ∀ l ∈ ls, l.length < n := by
    intro ls
    induction ls with
    | nil => exact ⟨0, by simp⟩
    | cons a ls ih =>
      obtain ⟨n, h⟩ := ih
      refine ⟨max n (a.length + 1), fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · omega
      · have := h l hl; omega
  obtain ⟨n, h⟩ := key ls
  refine ⟨String.ofList (List.replicate n 'a'), fun hl => ?_⟩
  have := h _ hl
  simp at this

def Ty.labs : Ty → List String
  | .arr a b => a.labs ++ b.labs
  | .typ a => a.labs
  | .rcd r => r.labs
  | .cons l a r => l :: (a.labs ++ r.labs)
  | .app _ a | .lam _ a => a.labs
  | _ => []

theorem Ty.labIn_of {L : List String} : ∀ {t : Ty}, (∀ l ∈ t.labs, l ∈ L) → t.LabIn L
  | .arr _ _, h => ⟨labIn_of fun l hl => h l (List.mem_append_left _ hl), labIn_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .typ a, h => labIn_of (t := a) h
  | .rcd a, h => labIn_of (t := a) h
  | .cons _ _ _, h => ⟨h _ List.mem_cons_self, labIn_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_left _ hl)),
      labIn_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_right _ hl))⟩
  | .app _ a, h | .lam _ a, h => labIn_of (t := a) h
  | .int, _ | .bool, _ | .con _, _ | .unk _, _ | .nil, _ | .bv _ _, _ => trivial

/-- One body is uniform. -/
theorem Uni.const {I : Type} [Nonempty I] {L : List String} {K : List Kind} {o : Option Nat} : ∀ {b : Ty} {k : Kind}, k.In L → b.WF K k o → b.LabIn L → Uni L K o (fun _ : I => b) k
  | .int, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .bool, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .bv _ _, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .nil, .row _, hk, h, _ => .atom _ _ trivial hk h
  | .con _, .ty, hk, h, _ => .atom _ _ trivial hk h
  | .con _, .row _, hk, h, _ => .atom _ _ trivial hk h
  | .arr _ _, .ty, _, h, hl => .arr _ _ (Uni.const trivial h.1 hl.1) (Uni.const trivial h.2 hl.2)
  | .typ a, .ty, _, h, hl => .typ _ (Uni.const (b := a) (k := .ty) trivial h hl)
  | .rcd a, .ty, _, h, hl => .rcd _ (Uni.const (b := a) (k := .row []) (by simp [Kind.In]) h hl)
  | .app _ _, .ty, _, h, hl => .app _ _ (fun _ => h.1) (Uni.const trivial h.2 hl)
  | .cons l a r, .row ls, hk, h, hl => by
    have := Uni.row l (fun _ : I => r) (fun _ => a) ls hl.1 h.1 (Uni.const (in_cons hl.1 hk) h.2.2.1 hl.2.2) (Uni.const trivial h.2.1 hl.2.1)
    rwa [insert_above h.2.2.1 h.2.2.2] at this

end OneML.Principal
