import OneML.InferMatch

/-!
# The parameter of a functor (for `OneML/Infer.lean`)

`selfA`: what a parameter with a given signature stands for.
-/

namespace OneML.Principal

open Ty

/-! ## The type of a module with a signature, as a written type -/

def WTy.withTail (e : WTy) : WTy → WTy
  | .cons l a r => .cons l a (withTail e r)
  -- `...x` before a rest of the signature's own: no module has this
  | .same x ls => match e with | .nil => .same x ls | _ => .same x ["", ""]
  | _ => e

theorem Row_iff {K : List Kind} {Γ : Env} {own : Nat → Ty} {tail : Ty} {e : WTy} {N : List Kind} (he : ∀ t, e.Is K Γ own t N ↔ t = tail) (hn : e ≠ .nil → tail ≠ .nil) : ∀ {w : WTy} {t : Ty}, w.Row K Γ own tail t N ↔ (WTy.withTail e w).Is K Γ own t N
  | .cons _ _ _, _ => by simp only [WTy.Row, WTy.withTail, WTy.Is, Row_iff he hn]
  | .same x ls, t => by
    have key : e ≠ .nil → (tail = .nil ∧ RestIs K Γ x ls t ↔ RestIs K Γ x ["", ""] t) := fun h =>
      ⟨fun h' => absurd h'.1 (hn h), fun h' => by have := h'.1; simp at this⟩
    cases e with
    | nil =>
      have : tail = .nil := ((he .nil).mp rfl).symm
      exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩
    | _ => exact key fun h => by cases h
  | .int, t | .bool, t | .own _, t | .path _ _, t | .arr _ _, t | .typ _, t | .rcd _, t | .nil, t | .ownA _ _, t | .pathA _ _ _, t | .bv _ _, t => (he t).symm

def headsW (w : WTy) : List String → Nat → WTy
  | [], _ => w
  | l :: ts, i => .cons l (.typ (.own i)) (headsW w ts (i + 1))

theorem headsW_iff {K : List Kind} {Γ : Env} {own : Nat → Ty} {w : WTy} {N : List Kind} : ∀ (ts : List String) (i : Nat) {t : Ty},
    (headsW w ts i).Is K Γ own t N ↔ ∃ r, w.Is K Γ own r N ∧ t = Sig.typeFields own ts i r
  | [], _, t => ⟨fun h => ⟨t, h, rfl⟩, fun ⟨_, h, e⟩ => by rw [e]; exact h⟩
  | l :: ts, i, t => by
    constructor
    · rintro ⟨t₁, t₂, e, ⟨_, e₁, e₂⟩, h⟩
      obtain ⟨r, hr, e'⟩ := (headsW_iff ts (i + 1)).mp h
      cases (show _ = _ from e₂)
      exact ⟨r, hr, by rw [e, e₁, e']; rfl⟩
    · rintro ⟨r, hr, e⟩
      exact ⟨_, _, e, ⟨_, rfl, rfl⟩, (headsW_iff ts (i + 1)).mpr ⟨r, hr, rfl⟩⟩

namespace Sig

def tailW (s : Sig) : WTy := if s.rest.isSome then .own s.types.length else .nil

/-- The fields of a module with the signature -/
def selfW (s : Sig) : WTy := headsW (WTy.withTail s.tailW s.fields) s.types 0

theorem Self_iff {s : Sig} {K : List Kind} {Γ : Env} {own : Nat → Ty} {r : Ty} {N : List Kind} (ho : s.rest.isSome → own s.types.length ≠ .nil) : s.Self K Γ own (.rcd r) N ↔ s.selfW.Is K Γ own r N := by
  unfold Self selfW
  rw [headsW_iff]
  refine exists_congr fun r₀ => and_congr (Row_iff (fun t => ?_) fun h => ?_) ⟨fun h => Ty.rcd.inj h, fun h => by rw [h]⟩
  · unfold tailW; split <;> exact Iff.rfl
  · unfold tailW at h; split at h
    · next hr => rw [ite_eq_left hr]; exact ho hr
    · exact absurd rfl h

theorem owns_withTail {e : WTy} {i : Nat} : ∀ {w : WTy}, i ∈ (WTy.withTail e w).owns → i ∈ e.owns ∨ i ∈ w.owns
  | .cons _ a r, h => by
    rcases List.mem_append.mp h with h | h
    · exact .inr (List.mem_append_left _ h)
    · exact (owns_withTail h).imp id (List.mem_append_right _)
  | .same x ls, h => by
    cases e <;> exact absurd h (by simp [WTy.withTail, WTy.owns])
  | .int, h | .bool, h | .own _, h | .path _ _, h | .arr _ _, h | .typ _, h | .rcd _, h | .nil, h | .ownA _ _, h | .pathA _ _ _, h | .bv _ _, h => .inl h

theorem owns_heads {w : WTy} {i : Nat} : ∀ {ts : List String} {j : Nat}, i ∈ (headsW w ts j).owns → i < j + ts.length ∨ i ∈ w.owns
  | [], _, h => .inr h
  | l :: ts, j, h => by
    rcases List.mem_append.mp h with h | h
    · rw [List.mem_singleton.mp h]; left; simp
    · refine (owns_heads h).imp (fun h => ?_) id; simp only [List.length_cons]; omega

theorem selfW_owns {s : Sig} {m : Nat} (hm : s.kinds.length ≤ m) (hs : ∀ i ∈ s.fields.owns, i < m) : ∀ i ∈ s.selfW.owns, i < m := fun i hi => by
  rcases owns_heads hi with h | h
  · have : s.types.length ≤ s.kinds.length := by unfold Sig.kinds; simp
    omega
  · rcases owns_withTail h with h | h
    · unfold tailW at h
      cases e : s.rest with
      | none => rw [e] at h; simp [WTy.owns] at h
      | some ls => rw [e] at h; simp [WTy.owns] at h; rw [kinds_some e] at hm; simp at hm; omega
    · exact hs i h

end Sig

/-! ## The functor fields -/

namespace SigF

/-- Parameters of functor fields are well-formed. -/
def ArgsWF : SigF → Prop
  | .base _ | .large _ _ _ => True
  | .func _ a _ s => a.WF ∧ s.ArgsWF
  | .val _ _ _ s => s.ArgsWF
  | .con _ _ s => s.ArgsWF

instance : (s : SigF) → Decidable s.WF := fun s =>
  match h : s.sig.rest with
  | none => decidable_of_iff (s.sig.WF ∧ s.funLabels.Nodup ∧ (∀ l ∈ s.funLabels, l ∉ s.sig.labels)) (by unfold WF; rw [h]; simp)
  | some ls => decidable_of_iff (s.sig.WF ∧ s.funLabels.Nodup ∧ (∀ l ∈ s.funLabels, l ∉ s.sig.labels) ∧ ∀ l ∈ s.funLabels, l ∈ ls) (by unfold WF; rw [h]; simp)

def decArgs : (s : SigF) → Decidable s.ArgsWF
  | .base _ | .large _ _ _ => .isTrue trivial
  | .func _ a _ s => @instDecidableAnd _ _ (inferInstanceAs (Decidable a.WF)) (decArgs s)
  | .con _ _ s | .val _ _ _ s => decArgs s

instance (s : SigF) : Decidable s.ArgsWF := decArgs s

/-- The labels of the fields that are not small, if the rest holds `β` -/
def labsWith (β : Den) : SigF → List String
  | .base _ => []
  | .large _ _ _ => β.labels
  | .func l _ _ s | .con l _ s | .val l _ _ s => l :: s.labsWith β

theorem funs_labels (own : Nat → Ty) (Γ β : Den) : ∀ (s : SigF) (m : Nat), (s.funs own Γ β m).labels = s.labsWith β
  | .base _, _ | .large _ _ _, _ => rfl
  | .func _ _ _ s, m | .val _ _ _ s, m => by simp [funs, Den.labels, labsWith, funs_labels own Γ β s m]
  | .con _ _ s, m => by simp [funs, Den.labels, labsWith, funs_labels own Γ β s (m + 1)]

theorem labsWith_congr {β β' : Den} (h : β.labels = β'.labels) : ∀ s : SigF, s.labsWith β = s.labsWith β'
  | .base _ => rfl
  | .large _ _ _ => h
  | .func _ _ _ s | .con _ _ s | .val _ _ _ s => by simp only [labsWith, labsWith_congr h s]

theorem nodup_of_WF {K : List Kind} : ∀ {b : Den}, b.WF K → b.labels.Nodup
  | .field _ _ _, h => List.nodup_cons.mpr ⟨h.1, nodup_of_WF h.2.2⟩
  | .sm _, _ | .tc _ _, _ | .mod _ _, _ | .fct _ _ _, _ | .poly _ _ _, _ | .nil, _ | .tail _, _ | .bind _ _, _ => List.nodup_nil

/-- What the constructors of a signature stand for, as patterns -/
def ConP (n : Nat) (U : Unks) (K : List Kind) (own : Nat → Ty) (s : SigF) (m : Nat) : Prop := ∀ j m', s.conKinds[j]? = some (.con m') → Pat n U K (own (m + j)) (.con m')

theorem ConP.tail {n : Nat} {U : Unks} {K : List Kind} {own : Nat → Ty} {l : String} {m₀ : Nat} {s : SigF} {m : Nat} (h : ConP n U K own (.con l m₀ s) m) : ConP n U K own s (m + 1) :=
  (con_next (P := fun m' j => Pat n U K (own j) (.con m')) h).2

theorem ConP.head {n : Nat} {U : Unks} {K : List Kind} {own : Nat → Ty} {l : String} {m₀ : Nat} {s : SigF} {m : Nat} (h : ConP n U K own (.con l m₀ s) m) : Pat n U K (own m) (.con m₀) :=
  (con_next (P := fun m' j => Pat n U K (own j) (.con m')) h).1

theorem idsFrom_fill (θ : Nat → Ty) (m : Nat) : ∀ n i : Nat, (idsFrom m i n).fillIn θ = idsFrom m i n
  | 0, _ => rfl
  | n + 1, i => by simp only [idsFrom, Ty.fillIn, idsFrom_fill θ m n (i + 1)]

theorem idsFrom_unks (m : Nat) : ∀ n i : Nat, (idsFrom m i n).unks = []
  | 0, _ => rfl
  | n + 1, i => by simp only [idsFrom, Ty.unks, idsFrom_unks m n (i + 1), List.append_nil]

theorem idsFrom_PW {U : Unks} {K : List Kind} (m : Nat) : ∀ n i : Nat, i + n = m → PWF U K (idsFrom m i n) .ty (some m)
  | 0, _, h => ⟨rfl, by omega⟩
  | n + 1, i, h => ⟨⟨rfl, by omega⟩, idsFrom_PW m n (i + 1) (by omega)⟩

theorem fill_body {n : Nat} {U : Unks} {K : List Kind} {θ : Nat → Ty} {m : Nat} {c : Ty} (h : Pat n U K c (.con m)) : (c.body m).fillIn θ = (c.fillIn θ).body m := by
  have hw := h.1; have hn := h.3 id
  cases c with
  | con c => show Ty.app c ((ids m).fillIn θ) = .app c (ids m); rw [show (ids m).fillIn θ = ids m from idsFrom_fill θ m m 0]
  | lam _ _ => rfl
  | unk i => exact absurd rfl (hn i)
  | _ => exact hw.elim

theorem body_PW {n : Nat} {U : Unks} {K : List Kind} {m : Nat} {c : Ty} (h : Pat n U K c (.con m)) : PWF U K (c.body m) .ty (some m) := by
  have hw := h.1; have hn := h.3 id
  cases c with
  | con c => exact ⟨⟨m, hw, ids_shape m⟩, idsFrom_PW m m 0 (by omega)⟩
  | lam _ _ => obtain ⟨rfl, hw⟩ := hw; exact hw
  | unk i => exact absurd rfl (hn i)
  | _ => exact hw.elim

theorem funs_fill {n : Nat} {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) {own : Nat → Ty} (Γ β : Den) : ∀ {s : SigF} {m : Nat}, ConP n U K own s m →
    (s.funs own Γ β m).fillIn θ = s.funs (fun j => (own j).fillIn θ) (Γ.fillIn θ) (β.fillIn θ) m
  | .base _, _, _ | .large _ _ _, _, _ => rfl
  | .func _ _ _ s, m, h | .val _ _ _ s, m, h => by simp only [funs, Den.fillIn]; rw [funs_fill hθ Γ β (s := s) h]
  | .con _ _ s, m, h => by simp only [funs, Den.fillIn]; rw [fill_body h.head, funs_fill hθ Γ β (s := s) h.tail]

theorem consOf_fill {n : Nat} {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) {own : Nat → Ty} : ∀ {s : SigF} {m : Nat}, ConP n U K own s m →
    (s.consOf own m).fillIn θ = s.consOf (fun j => (own j).fillIn θ) m
  | .base _, _, _ | .large _ _ _, _, _ => rfl
  | .func _ _ _ s, m, h | .val _ _ _ s, m, h => consOf_fill hθ (s := s) h
  | .con _ _ s, m, h => by simp only [consOf, Den.fillIn]; rw [fill_body h.head, consOf_fill hθ (s := s) h.tail]

theorem funs_PW {n : Nat} {U : Unks} {K : List Kind} {own : Nat → Ty} {Γ β : Den} (hΓ : Γ.PW U K) (hβ : β.PW U K) : ∀ {s : SigF} {m : Nat}, ConP n U K own s m → s.ArgsWF → (s.labsWith β).Nodup →
    (s.funs own Γ β m).PW U K
  | .base _, _, _, _, _ => trivial
  | .large _ _ _, _, _, _, _ => hβ
  | .func _ _ _ s, _, hc, h, hn => ⟨by rw [funs_labels]; exact (List.nodup_cons.mp hn).1, ⟨h.1, hΓ⟩, funs_PW (s := s) hΓ hβ hc h.2 (List.nodup_cons.mp hn).2⟩
  | .val _ _ _ s, _, hc, h, hn => ⟨by rw [funs_labels]; exact (List.nodup_cons.mp hn).1, ⟨hΓ, trivial⟩, funs_PW (s := s) hΓ hβ hc h (List.nodup_cons.mp hn).2⟩
  | .con _ _ s, _, hc, h, hn => ⟨by rw [funs_labels]; exact (List.nodup_cons.mp hn).1, body_PW hc.head, funs_PW (s := s) hΓ hβ hc.tail h (List.nodup_cons.mp hn).2⟩

theorem consOf_PW {n : Nat} {U : Unks} {K : List Kind} {own : Nat → Ty} : ∀ {s : SigF} {m : Nat}, ConP n U K own s m → s.funLabels.Nodup → (s.consOf own m).PW U K
  | .base _, _, _, _ | .large _ _ _, _, _, _ => trivial
  | .func _ _ _ s, _, hc, hn | .val _ _ _ s, _, hc, hn => consOf_PW (s := s) hc (List.nodup_cons.mp hn).2
  | .con _ _ s, _, hc, hn => ⟨fun h => (List.nodup_cons.mp hn).1 (consOf_labels.1 _ h), body_PW hc.head, consOf_PW (s := s) hc.tail (List.nodup_cons.mp hn).2⟩

theorem body_low {n : Nat} {U : Unks} {K : List Kind} {m : Nat} {c : Ty} (h : Pat n U K c (.con m)) : ∀ i ∈ (c.body m).unks, i < n := fun i hi => by
  have hw := h.1; have hn := h.3 id
  cases c with
  | con c => rw [show (Ty.body m (.con c)).unks = (ids m).unks from rfl, show (ids m).unks = [] from idsFrom_unks m m 0] at hi; cases hi
  | lam _ _ => exact h.2 i hi
  | unk i => exact absurd rfl (hn i)
  | _ => exact hw.elim

theorem funs_low {n : Nat} {U : Unks} {K : List Kind} {own : Nat → Ty} {Γ β : Den} (hΓ : Γ.Low n) (hβ : β.Low n) : ∀ {s : SigF} {m : Nat}, ConP n U K own s m → (s.funs own Γ β m).Low n
  | .base _, _, _ => trivial
  | .large _ _ _, _, _ => hβ
  | .func _ _ _ s, _, h => ⟨hΓ, funs_low hΓ hβ (s := s) h⟩
  | .val _ _ _ s, _, h => ⟨⟨hΓ, trivial⟩, funs_low hΓ hβ (s := s) h⟩
  | .con _ _ s, _, h => ⟨body_low h.head, funs_low hΓ hβ (s := s) h.tail⟩

theorem consOf_low {n : Nat} {U : Unks} {K : List Kind} {own : Nat → Ty} : ∀ {s : SigF} {m : Nat}, ConP n U K own s m → (s.consOf own m).Low n
  | .base _, _, _ | .large _ _ _, _, _ => trivial
  | .func _ _ _ s, _, h | .val _ _ _ s, _, h => consOf_low (s := s) h
  | .con _ _ s, _, h => ⟨body_low h.head, consOf_low (s := s) h.tail⟩

theorem consOf_congr {own own' : Nat → Ty} : ∀ {s : SigF} {m : Nat}, (∀ j, j < s.conKinds.length → own (m + j) = own' (m + j)) → s.consOf own m = s.consOf own' m
  | .base _, _, _ | .large _ _ _, _, _ => rfl
  | .func _ _ _ s, _, h | .val _ _ _ s, _, h => consOf_congr (s := s) h
  | .con _ _ s, m, h => by
    simp only [consOf]
    rw [show own m = own' m from h 0 (by simp [conKinds]), consOf_congr (own := own) (own' := own') (s := s) (m := m + 1) fun j hj => by
      have := h (j + 1) (by simpa [conKinds] using hj); rwa [show m + (j + 1) = m + 1 + j by omega] at this]

theorem funs_congr {own own' : Nat → Ty} {Γ β : Den} : ∀ {s : SigF} {m : Nat}, (∀ j, j < s.conKinds.length → own (m + j) = own' (m + j)) → s.funs own Γ β m = s.funs own' Γ β m
  | .base _, _, _ | .large _ _ _, _, _ => rfl
  | .func _ _ _ s, _, h | .val _ _ _ s, _, h => by simp only [funs]; rw [funs_congr (s := s) h]
  | .con _ _ s, m, h => by
    simp only [funs]
    rw [show own m = own' m from h 0 (by simp [conKinds]), funs_congr (own := own) (own' := own') (s := s) (m := m + 1) fun j hj => by
      have := h (j + 1) (by simpa [conKinds] using hj); rwa [show m + (j + 1) = m + 1 + j by omega] at this]

theorem args_of_WF {K : List Kind} {own : Nat → Ty} {Γ β : Den} : ∀ {s : SigF} {m : Nat}, (s.funs own Γ β m).WF K → s.ArgsWF
  | .base _, _, _ | .large _ _ _, _, _ => trivial
  | .func _ _ _ s, _, h => ⟨h.2.1.1, args_of_WF (s := s) h.2.2⟩
  | .con _ _ s, _, h | .val _ _ _ s, _, h => args_of_WF (s := s) h.2.2

theorem small_le (s : SigF) : s.sig.kinds.length ≤ s.kinds.length := by unfold kinds; simp

theorem con_lt {s : SigF} {j : Nat} (h : j < s.conKinds.length) : s.sig.kinds.length + j < s.kinds.length := by unfold kinds; simp; omega

/-- Every abstract type that is mentioned is there (functor fields are looked at when they are used). -/
def Scoped (s : SigF) : Prop := ∀ i ∈ s.sig.fields.owns, i < s.kinds.length

instance (s : SigF) : Decidable s.Scoped := inferInstanceAs (Decidable (∀ i ∈ _, _))

end SigF

/-! ## The module of the abstract types -/

theorem insert_fill {U : Unks} {K : List Kind} {θ : Nat → Ty} {l : String} {a r : Ty} {ls : List String} {o : Option Nat} (h : l ∉ ls) (ha : PWF U K a .ty o) (hr : PWF U K r (.row (l :: ls)) o) :
    (r.insert l a).fillIn θ = (r.fillIn θ).insert l (a.fillIn θ) := by
  have h₀ := look_of_PWF hr List.mem_cons_self
  rw [fill_split (PWF_insert h ha hr) (look_insert h₀), without_insert h₀]

section
variable {n : Nat} {U : Unks} {K : List Kind}

theorem typeFields_pat {own : Nat → Ty} (θ : Nat → Ty) : ∀ (ts : List String) (j : Nat) (ls : List String), ts.Nodup → (∀ l ∈ ts, l ∉ ls) →
    (∀ i, i < ts.length → PWF U K (own (j + i)) .ty) →
      PWF U K (Sig.typeFields own ts j .nil) (.row ls) ∧ (Sig.typeFields own ts j .nil).fillIn θ = Sig.typeFields (fun i => (own i).fillIn θ) ts j .nil
  | [], _, _, _, _, _ => ⟨trivial, rfl⟩
  | l :: ts, j, ls, hn, hl, ho => by
    have hn' := List.nodup_cons.mp hn
    have ih := typeFields_pat θ ts (j + 1) (l :: ls) hn'.2 (fun m hm h => (List.mem_cons.mp h).elim (fun e => hn'.1 (e ▸ hm)) (hl m (List.mem_cons_of_mem _ hm)))
      fun i hi => by rw [show j + 1 + i = j + (i + 1) by omega]; exact ho (i + 1) (by simpa using hi)
    have h₀ := ho 0 (by simp)
    have hl₀ := hl l List.mem_cons_self
    refine ⟨PWF_insert hl₀ (show PWF U K (.typ _) .ty from h₀) ih.1, ?_⟩
    simp only [Sig.typeFields]
    rw [insert_fill hl₀ (show PWF U K (.typ (own j)) .ty from h₀) ih.1, ih.2]; rfl

theorem typeFields_low {own : Nat → Ty} : ∀ (ts : List String) (j : Nat), (∀ i, i < ts.length → ∀ k ∈ (own (j + i)).unks, k < n) → ∀ k ∈ (Sig.typeFields own ts j .nil).unks, k < n
  | [], _, _, _, h => by simp [Sig.typeFields, Ty.unks] at h
  | l :: ts, j, ho, k, h => by
    rcases unks_insert.mp h with h | h
    · exact ho 0 (by simp) k h
    · exact typeFields_low ts (j + 1) (fun i hi => by rw [show j + 1 + i = j + (i + 1) by omega]; exact ho (i + 1) (by simpa using hi)) k h

theorem types_own {s : SigF} {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) {j : Nat} (hj : j < s.sig.types.length) : PWF U K (own j) .ty ∧ ∀ k ∈ (own j).unks, k < n := by
  have hk := kinds_small (s := s) (kinds_types hj)
  rcases ho j with ⟨κ, h, h'⟩ | ⟨h, _⟩
  · rw [hk] at h; cases h; exact ⟨h'.1, h'.2⟩
  · rw [hk] at h; cases h

theorem cons_own {s : SigF} {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) : s.ConP n U K own s.sig.kinds.length := fun j m hj => by
  have hk := kinds_con hj
  rcases ho (s.sig.kinds.length + j) with ⟨κ, h, h'⟩ | ⟨h, _⟩
  · rw [hk] at h; cases h; exact h'
  · rw [hk] at h; cases h

theorem typesOf_PW {s : SigF} (hs : s.WF) {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) : (typesOf s own).PW U K ∧ (typesOf s own).Low n := by
  have hf := typeFields_pat .unk s.sig.types 0 (s.consOf own s.sig.kinds.length).labels (types_nodup hs.1)
    (fun l hl h => hs.2.2.1 l (SigF.consOf_labels.1 _ h) (List.mem_append_left _ hl)) fun i hi => by rw [Nat.zero_add]; exact (types_own ho hi).1
  exact ⟨mkMod_PW hf.1 (SigF.consOf_PW (cons_own ho) hs.2.1),
    mkMod_low (typeFields_low s.sig.types 0 fun i hi => by rw [Nat.zero_add]; exact (types_own ho hi).2) (SigF.consOf_low (cons_own ho))⟩

theorem typesOf_fill {s : SigF} (hs : s.WF) {own : Nat → Ty} (ho : OwnOK n U K s.kinds own) {θ : Nat → Ty} (hθ : Sol U θ) : (typesOf s own).fillIn θ = typesOf s fun i => (own i).fillIn θ := by
  unfold typesOf
  rw [mkMod_fill, (typeFields_pat θ s.sig.types 0 [] (types_nodup hs.1) (by simp) fun i hi => by rw [Nat.zero_add]; exact (types_own ho hi).1).2, SigF.consOf_fill hθ (cons_own ho)]

theorem typeFields_congr {own own' : Nat → Ty} {r : Ty} : ∀ (ts : List String) (j : Nat), (∀ i, i < ts.length → own (j + i) = own' (j + i)) → Sig.typeFields own ts j r = Sig.typeFields own' ts j r
  | [], _, _ => rfl
  | l :: ts, j, h => by
    simp only [Sig.typeFields]
    have e := typeFields_congr (own := own) (own' := own') (r := r) ts (j + 1) fun i hi => by rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) (by simpa using hi)
    rw [e, show own j = own' j from h 0 (by simp)]

theorem typesOf_congr {s : SigF} {own own' : Nat → Ty} (h : ∀ i, i < s.kinds.length → own i = own' i) : typesOf s own = typesOf s own' := by
  unfold typesOf
  have hl : s.sig.types.length ≤ s.kinds.length := Nat.le_trans (by unfold Sig.kinds; simp) s.small_le
  rw [typeFields_congr (own := own) (own' := own') (r := .nil) s.sig.types 0 fun i hi => by rw [Nat.zero_add]; exact h i (by omega),
    SigF.consOf_congr fun j hj => h _ (SigF.con_lt hj)]

theorem con_PWF {κ : Kind} {i : Nat} (h : K[i]? = some κ) : PWF U K (.con i) κ := by
  cases κ with
  | ty | con _ => exact h
  | row ls => exact ⟨ls, h, fun _ h => h⟩

theorem news_ok (ks : List Kind) : OwnOK n U (K ++ ks) ks (news K.length ks.length) := fun i => by
  cases h : ks[i]? with
  | some κ =>
    have hi := (List.getElem?_eq_some_iff.mp h).1
    refine .inl ⟨κ, rfl, ?_⟩
    simp only [news, hi, ite_true]
    exact ⟨con_PWF (by rw [List.getElem?_append_right (by omega), show K.length + i - K.length = i by omega]; exact h), by simp [Ty.unks], fun _ _ => Ty.noConfusion⟩
  | none => exact .inr ⟨rfl, by simp only [news, show ¬ i < ks.length from Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp h), ite_false]⟩

theorem news_fill (θ : Nat → Ty) (k m : Nat) : (fun i => (news k m i).fillIn θ) = news k m := funext fun i => by unfold news; split <;> rfl

/-- What the parameter stands for, given the fields -/
def selfOf (s : SigF) (K : List Kind) (Γ β : Den) (r : Ty) : Den := mkMod r (s.funs (news K.length s.kinds.length) (.bind (typesOf s (news K.length s.kinds.length)) Γ) β s.sig.kinds.length)

theorem selfOf_iff {s : SigF} (hs : s.WF) (hsc : s.Scoped) {Γ d β : Den} (hΓ : Γ.WF K) (hβ : β.WF K) :
    SelfF s K Γ d β ↔ (s.ArgsWF ∧ (s.labsWith β).Nodup) ∧ ∃ r, r.WF (K ++ s.kinds) (.row (s.labsWith β)) ∧ s.sig.selfW.Is K (envOf Γ) (news K.length s.kinds.length) r (K ++ s.kinds) ∧ d = selfOf s K Γ β r := by
  have e₁ : ∀ i, i < s.kinds.length → Ty.con (K.length + i) = news K.length s.kinds.length i := fun i hi => by simp [news, hi]
  have eT : typesOf s (fun i => .con (K.length + i)) = typesOf s (news K.length s.kinds.length) := typesOf_congr e₁
  have eF : ∀ Γ, s.funs (fun i => .con (K.length + i)) Γ β s.sig.kinds.length = s.funs (news K.length s.kinds.length) Γ β s.sig.kinds.length := fun Γ => SigF.funs_congr fun j hj => e₁ _ (SigF.con_lt hj)
  have ow := Sig.selfW_owns s.small_le hsc
  unfold SelfF selfOf
  have hs₁ : ∀ {N : List Kind} {r : Ty}, s.sig.Self K (envOf Γ) (fun i => .con (K.length + i)) (.rcd r) N ↔ _ := Sig.Self_iff fun _ h => by cases h
  simp only [isMod_iff, hs₁, eT, eF]
  constructor
  · rintro ⟨r, h₁, rfl, h₂⟩
    have hw := (Den.IsMod.wf (isMod_iff.mpr rfl)).mp h₂
    rw [SigF.funs_labels] at hw
    exact ⟨⟨SigF.args_of_WF hw.2, by have := SigF.nodup_of_WF hw.2; rwa [SigF.funs_labels] at this⟩, r, hw.1, Is_own (fun i hi => e₁ i (ow i hi)) h₁, rfl⟩
  · rintro ⟨⟨ha, hnd⟩, r, hr, h, rfl⟩
    refine ⟨r, Is_own (fun i hi => (e₁ i (ow i hi)).symm) h, rfl, (Den.IsMod.wf (isMod_iff.mpr rfl)).mpr ⟨by rw [SigF.funs_labels]; exact hr, ?_⟩⟩
    -- well-formed, as a pattern without unknowns
    have hok := news_ok (n := 0) (U := fun _ => ([], .ty)) (K := K) s.kinds
    have hsol : Sol (fun _ => ([], .ty)) fun _ => .int := fun _ => trivial
    have hT : (typesOf s (news K.length s.kinds.length)).WF (K ++ s.kinds) := by
      have := Den.fill_WF hsol (typesOf_PW hs hok).1
      rwa [typesOf_fill hs hok hsol, news_fill] at this
    have key : ∀ {s' : SigF} {m : Nat} {Γ' : Den} {K' : List Kind} {own : Nat → Ty}, Γ'.WF K' → s'.ConP 0 (fun _ => ([], .ty)) K' own m → (∀ j, (own j).fillIn (fun _ => .int) = own j) →
        s'.ArgsWF → (s'.labsWith β).Nodup → β.WF K' → (s'.funs own Γ' β m).WF K' := by
      intro s'
      induction s' with
      | base _ => exact fun _ _ _ _ _ _ => trivial
      | large _ _ _ => exact fun _ _ _ _ _ h => h
      | func l a b s' _ _ ih => exact fun hΓ hc ho h hn hβ => ⟨by rw [SigF.funs_labels]; exact (List.nodup_cons.mp hn).1, ⟨h.1, hΓ⟩, ih hΓ hc ho h.2 (List.nodup_cons.mp hn).2 hβ⟩
      | val l n w s' ih => exact fun hΓ hc ho h hn hβ => ⟨by rw [SigF.funs_labels]; exact (List.nodup_cons.mp hn).1, ⟨hΓ, trivial⟩, ih hΓ hc ho h (List.nodup_cons.mp hn).2 hβ⟩
      | con l _ s' ih =>
        exact fun hΓ hc ho h hn hβ => ⟨by rw [SigF.funs_labels]; exact (List.nodup_cons.mp hn).1,
          body_WF (by have := fillIn_WF hsol hc.head.1; rwa [ho] at this), ih hΓ hc.tail ho h (List.nodup_cons.mp hn).2 hβ⟩
    exact key ⟨hT, hΓ.weaken _⟩ (cons_own hok) (fun j => congrFun (news_fill _ _ _) j) ha hnd (hβ.weaken _)

abbrev DenShape (K : List Kind) : Shape := fun U _ d => d.PW U K

def selfA (s : SigF) (hs : s.WF) (hsc : s.Scoped) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) (β : Den := .tail false) (hβ : β.PW U K := by trivial) (hβl : β.Low n := by trivial) :
    Ask n U (DenShape (K ++ s.kinds)) fun θ d => SelfF s K (Γ.fillIn θ) d (β.fillIn θ) :=
  if ha : s.ArgsWF ∧ (s.labsWith β).Nodup then
    Ask.congr (P := fun θ d => ∃ r : Ty, r.WF (K ++ s.kinds) (.row (s.labsWith β)) ∧ Means K Γ (news K.length s.kinds.length) s.sig.selfW θ r (K ++ s.kinds) ∧ d = selfOf s K (Γ.fillIn θ) (β.fillIn θ) r)
      (fun θ d hθ => by
        rw [selfOf_iff hs hsc (Den.fill_WF hθ hΓ) (Den.fill_WF hθ hβ), SigF.labsWith_congr (Den.fillIn_labels θ β)]; unfold Means; rw [news_fill]
        exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩) <|
    AskT.next (P₂ := fun θ r d => d = selfOf s K (Γ.fillIn θ) (β.fillIn θ) r) (resolve (List.prefix_append K s.kinds) s.sig.selfW (.row (s.labsWith β)) Γ _ hΓ hΓl (news_ok s.kinds))
      (fun r θ θ₂ d he h => by dsimp only; rw [← Den.fill_low he hΓl, ← Den.fill_low he hβl]; exact h) fun n' U' S r _ hS hr hlr =>
    have hok := news_ok (n := n') (U := U') (K := K) s.kinds
    have hT := typesOf_PW hs hok
    have hB : (Den.bind (typesOf s (news K.length s.kinds.length)) (Γ.fillIn S)).PW U' (K ++ s.kinds) := ⟨hT.1, (Den.sub_PW hS hΓ hΓl).of_prefix (List.prefix_append _ _)⟩
    .pure (selfOf s K (Γ.fillIn S) (β.fillIn S) r) (mkMod_PW (by rw [SigF.funs_labels, SigF.labsWith_congr (Den.fillIn_labels S β)]; exact hr) (SigF.funs_PW hB ((Den.sub_PW hS hβ hβl).of_prefix (List.prefix_append _ _)) (cons_own hok) ha.1 (by rw [SigF.labsWith_congr (Den.fillIn_labels S β)]; exact ha.2)))
      (mkMod_low hlr (SigF.funs_low (show (Den.bind _ _).Low n' from ⟨hT.2, Den.sub_low hS hΓl⟩) (Den.sub_low hS hβl) (cons_own hok))) fun θ d hθ => by
      have e : typesOf s (news K.length s.kinds.length) = (typesOf s (news K.length s.kinds.length)).fillIn θ := by
        have := typesOf_fill hs hok hθ
        rw [news_fill] at this; exact this.symm
      unfold selfOf
      rw [mkMod_fill, SigF.funs_fill hθ _ _ (cons_own hok), Den.fillIn, ← e, Den.fill_after hS θ hΓ hΓl, Den.fill_after hS θ hβ hβl, news_fill]
  else .no fun θ d hθ h => ha (by have := ((selfOf_iff hs hsc (Den.fill_WF hθ hΓ) (Den.fill_WF hθ hβ)).mp h).1; rwa [SigF.labsWith_congr (Den.fillIn_labels θ β)] at this)

end

end OneML.Principal
