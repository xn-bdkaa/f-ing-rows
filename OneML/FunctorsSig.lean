import OneML.FunctorsSubst

/-!
# Every functor has a principal signature (`docs/inference.md`)

A functor stands for its definition, and a call types the body again. Here it is shown that this can be replaced by a signature `∀α. S → ∃β. T`, where every open
type `α` is a function of the parameters and of the new types `β`: `principal_signature`, `call_signature`. The signature is found where the functor is defined, and
is right for calls in every later scope.
-/

namespace OneML.Principal

open Ty

/-- Not a type constructor -/
@[simp] def Kind.NC : Kind → Prop
  | .con _ => False
  | _ => True

theorem Kind.In.nc {L : List String} {k : Kind} (h : k.In L) : k.NC := by cases k <;> first | trivial | exact h.elim

/-! ## Renaming constants -/

/-- `r i` for the constant `i` -/
def ren (r : Nat → Nat) (i : Nat) : Ty := .con (r i)

/-- All constants satisfy `C`. -/
def Ty.Cs (C : Nat → Prop) : Ty → Prop
  | .con i => C i
  | .arr a b => a.Cs C ∧ b.Cs C
  | .typ a => a.Cs C
  | .rcd r => r.Cs C
  | .cons _ a r => a.Cs C ∧ r.Cs C
  | .app c a => C c ∧ a.Cs C
  | .lam _ b => b.Cs C
  | _ => True

def Den.Cs (C : Nat → Prop) : Den → Prop
  | .sm t => t.Cs C
  | .tc _ b => b.Cs C
  | .mod r b => r.Cs C ∧ b.Cs C
  | .fct _ _ Γ => Γ.Cs C
  | .poly _ Γ a => Γ.Cs C ∧ a.Cs C
  | .nil | .tail _ => True
  | .bind d Γ => d.Cs C ∧ Γ.Cs C
  | .field _ d b => d.Cs C ∧ b.Cs C

namespace Ty

theorem cs_of_below {n : Nat} : ∀ {t : Ty}, t.Below n → t.Cs (· < n)
  | .con _, h => h
  | .arr _ _, h => ⟨cs_of_below h.1, cs_of_below h.2⟩
  | .typ a, h => cs_of_below (t := a) h
  | .rcd a, h => cs_of_below (t := a) h
  | .cons _ _ _, h => ⟨cs_of_below h.1, cs_of_below h.2⟩
  | .app _ _, h => ⟨h.1, cs_of_below h.2⟩
  | .lam _ a, h => cs_of_below (t := a) h
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

theorem below_of_cs {n : Nat} : ∀ {t : Ty}, t.Cs (· < n) → t.Below n
  | .con _, h => h
  | .arr _ _, h => ⟨below_of_cs h.1, below_of_cs h.2⟩
  | .typ a, h => below_of_cs (t := a) h
  | .rcd a, h => below_of_cs (t := a) h
  | .cons _ _ _, h => ⟨below_of_cs h.1, below_of_cs h.2⟩
  | .app _ _, h => ⟨h.1, below_of_cs h.2⟩
  | .lam _ a, h => below_of_cs (t := a) h
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

theorem cs_insert {C : Nat → Prop} {l : String} {a : Ty} : ∀ {r : Ty}, (r.insert l a).Cs C ↔ a.Cs C ∧ r.Cs C := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h : l < m <;> simp [Ty.insert, h, Cs, ih]; grind
  | _ => simp [Ty.insert, Cs]

theorem cs_look {C : Nat → Prop} {l : String} {a : Ty} : ∀ {r : Ty}, r.Cs C → r.look l = some a → a.Cs C
  | .cons m c r, h, h' => by
    by_cases e : l = m
    · simp only [look, e, ite_true, Option.some.injEq] at h'; exact h' ▸ h.1
    · simp only [look, e, ite_false] at h'; exact cs_look h.2 h'

theorem cs_without {C : Nat → Prop} {ls : List String} : ∀ {r : Ty}, r.Cs C → (r.without ls).Cs C := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases e : m ∈ ls
    · simp only [without, e, ite_true]; exact ih h.2
    · simp only [without, e, ite_false]; exact ⟨h.1, ih h.2⟩
  | _ => intro h; exact h

theorem cs_nth {C : Nat → Prop} : ∀ {m i : Nat} {a : Ty}, a.Cs C → (a.nth m i).Cs C
  | 0, _, _, h => by rw [nth_zero]; exact h
  | _ + 1, 0, .arr _ _, h => h.1
  | _ + 1, _ + 1, .arr _ b, h => cs_nth (a := b) h.2
  | _ + 1, _, .int, h | _ + 1, _, .bool, h | _ + 1, _, .con _, h | _ + 1, _, .unk _, h | _ + 1, _, .typ _, h | _ + 1, _, .rcd _, h | _ + 1, _, .nil, h | _ + 1, _, .cons _ _ _, h
  | _ + 1, _, .app _ _, h | _ + 1, _, .lam _ _, h | _ + 1, _, .bv _ _, h => h

theorem cs_inst {C : Nat → Prop} {a : Ty} (ha : a.Cs C) : ∀ {b : Ty}, b.Cs C → (b.inst a).Cs C
  | .arr _ _, h => ⟨cs_inst ha h.1, cs_inst ha h.2⟩
  | .typ b, h => cs_inst ha (b := b) h
  | .rcd b, h => cs_inst ha (b := b) h
  | .cons _ _ _, h => ⟨cs_inst ha h.1, cs_inst ha h.2⟩
  | .app _ _, h => ⟨h.1, cs_inst ha h.2⟩
  | .bv _ _, _ => cs_nth ha
  | .con _, h | .lam _ _, h => h
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ => trivial

theorem cs_appTy {C : Nat → Prop} {h a : Ty} (hh : h.Cs C) (ha : a.Cs C) : (appTy h a).Cs C := by
  cases h with
  | lam _ b => exact cs_inst ha (b := b) hh
  | con c => exact ⟨hh, ha⟩
  | _ => trivial

theorem cs_ren {C C' : Nat → Prop} {r : Nat → Nat} (h : ∀ i, C i → C' (r i)) : ∀ {t : Ty}, t.Cs C → (t.subst (ren r)).Cs C'
  | .con _, h' => h _ h'
  | .arr _ _, h' => ⟨cs_ren h h'.1, cs_ren h h'.2⟩
  | .typ a, h' => cs_ren (t := a) h h'
  | .rcd a, h' => cs_ren (t := a) h h'
  | .cons _ _ _, h' => cs_insert.mpr ⟨cs_ren h h'.1, cs_ren h h'.2⟩
  | .app c _, h' => ⟨h c h'.1, cs_ren h h'.2⟩
  | .lam _ a, h' => cs_ren (t := a) h h'
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

theorem look_insert_isSome (l : String) (a : Ty) : ∀ x : Ty, ((x.insert l a).look l).isSome := by
  intro x
  induction x with
  | cons m c x _ ih =>
    by_cases h₁ : l < m
    · simp [Ty.insert, h₁, look]
    · by_cases h₂ : l = m
      · subst h₂; simp [Ty.insert, h₁, look]
      · simp only [Ty.insert, h₁, ite_false, look, h₂]; exact ih
  | _ => simp [Ty.insert, look]

/-- Renamings do not add fields. -/
theorem look_ren (r : Nat → Nat) {l : String} : ∀ (t : Ty), ((t.subst (ren r)).look l).isSome = (t.look l).isSome := by
  intro t
  induction t with
  | cons m c t _ ih =>
    simp only [subst]
    by_cases e : l = m
    · subst e; rw [look_insert_isSome]; simp [look]
    · rw [look_insert_ne e, ih]; simp [look, e]
  | _ => rfl

theorem look_ren_none (r : Nat → Nat) {l : String} {t : Ty} (h : t.look l = none) : (t.subst (ren r)).look l = none := by
  have := look_ren (l := l) r t; rw [h] at this; simpa using this

theorem ren_back {K : List Kind} {r r' : Nat → Nat} (hr : ∀ i, i < K.length → r' (r i) = i) : ∀ {t : Ty} {k : Kind} {o : Option Nat}, t.WF K k o → (t.subst (ren r)).subst (ren r') = t
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .bv _ _, _, _, _ => rfl
  | .con i, .ty, _, h | .con i, .con _, _, h => by show Ty.con _ = _; rw [hr i (List.getElem?_eq_some_iff.mp h).1]
  | .con i, .row _, _, ⟨_, h, _⟩ => by show Ty.con _ = _; rw [hr i (List.getElem?_eq_some_iff.mp h).1]
  | .arr _ _, .ty, _, h => by simp only [subst, ren_back hr h.1, ren_back hr h.2]
  | .typ a, .ty, _, h => by simp only [subst, ren_back (t := a) hr h]
  | .rcd a, .ty, _, h => by simp only [subst, ren_back (t := a) hr h]
  | .app i a, .ty, _, h => by
    show Ty.app _ ((a.subst (ren r)).subst (ren r')) = _; rw [ren_back hr h.2, hr i h.1.lt]
  | .lam _ b, .con _, _, h => by simp only [subst, ren_back (t := b) hr h.2]
  | .cons l a t, .row ls, _, h => by
    rw [subst, insert_subst _ (look_ren_none r (look_of_WF h.2.2.1 List.mem_cons_self)), ren_back hr h.2.1, ren_back hr h.2.2.1, insert_above h.2.2.1 h.2.2.2]

theorem subst_congr_cs {C : Nat → Prop} {s s' : Nat → Ty} (h : ∀ i, C i → s i = s' i) : ∀ {t : Ty}, t.Cs C → t.subst s = t.subst s'
  | .con i, h' => h i h'
  | .arr _ _, h' => by simp only [subst, subst_congr_cs h h'.1, subst_congr_cs h h'.2]
  | .typ a, h' => by simp only [subst, subst_congr_cs (t := a) h h']
  | .rcd a, h' => by simp only [subst, subst_congr_cs (t := a) h h']
  | .cons _ _ _, h' => by simp only [subst, subst_congr_cs h h'.1, subst_congr_cs h h'.2]
  | .app c _, h' => by simp only [subst, h c h'.1, subst_congr_cs h h'.2]
  | .lam _ a, h' => by simp only [subst, subst_congr_cs (t := a) h h']
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => rfl

/-- Filling in and renaming -/
theorem fillIn_ren (r : Nat → Nat) {f : Nat → Ty} {K : List Kind} : ∀ {t : Ty} {k : Kind} {o : Option Nat}, (t.fillIn f).WF K k o →
    (t.fillIn f).subst (ren r) = (t.subst (ren r)).fillIn fun j => (f j).subst (ren r)
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .con _, _, _, _ | .unk _, _, _, _ | .bv _ _, _, _, _ => rfl
  | .arr _ _, .ty, _, h => by simp only [fillIn, subst, fillIn_ren r h.1, fillIn_ren r h.2]
  | .app _ _, .ty, _, h => by simp only [fillIn, subst, ren, appTy, fillIn_ren r h.2]
  | .typ a, .ty, _, h => by simp only [fillIn, subst, fillIn_ren (t := a) r (k := .ty) h]
  | .rcd a, .ty, _, h => by simp only [fillIn, subst, fillIn_ren (t := a) r (k := .row []) h]
  | .lam _ a, .con _, _, h => by simp only [fillIn, subst, fillIn_ren (t := a) r (k := .ty) h.2]
  | .cons l a t, .row ls, o, h => by
    have hi := WF_of_insert (show ((t.fillIn f).insert l (a.fillIn f)).WF K (.row ls) o from h)
    have hn := look_of_WF hi.2.2 List.mem_cons_self
    have hn' : ∀ x : Ty, (x.fillIn f).look l = none → x.look l = none := by
      intro x
      induction x with
      | cons m c x _ ih =>
        intro hx
        simp only [fillIn] at hx
        by_cases e : l = m
        · subst e
          have := look_insert_isSome l (c.fillIn f) (x.fillIn f); rw [hx] at this; cases this
        · rw [look_insert_ne e] at hx; simp [look, e, ih hx]
      | _ => intro _; rfl
    have hs : (t.subst (ren r)).look l = none := look_ren_none r (hn' t hn)
    rw [fillIn, insert_subst _ hn, subst, insert_fillIn _ hs, fillIn_ren r hi.2.1, fillIn_ren r hi.2.2]
  | .arr _ _, .row _, _, h | .typ _, .row _, _, h | .rcd _, .row _, _, h | .app _ _, .row _, _, h | .lam _ _, .row _, _, h | .lam _ _, .ty, _, h => h.elim
  | .arr _ _, .con _, _, h | .typ _, .con _, _, h | .rcd _, .con _, _, h | .app _ _, .con _, _, h => h.elim
  | .cons l a t, .ty, _, h | .cons l a t, .con _, _, h => by
    exfalso
    have : ∀ x : Ty, ∃ m c y, x.insert l (a.fillIn f) = .cons m c y := fun x => by
      cases x with
      | cons m c y => by_cases h : l < m <;> simp [Ty.insert, h]
      | _ => simp [Ty.insert]
    obtain ⟨_, _, _, e⟩ := this (t.fillIn f)
    rw [fillIn, e] at h; exact h

end Ty

namespace Den

theorem cs_of_WF {K : List Kind} : ∀ {d : Den}, d.WF K → d.Cs (· < K.length)
  | .sm t, h => Ty.cs_of_below (below_of_WF (t := t) h)
  | .tc _ t, h => Ty.cs_of_below (below_of_WF (t := t) h)
  | .mod _ _, h => ⟨Ty.cs_of_below (below_of_WF h.1), cs_of_WF h.2⟩
  | .fct _ _ Γ, h => cs_of_WF (d := Γ) h.2
  | .poly _ _ _, h => ⟨cs_of_WF h.1, cs_of_WF h.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨cs_of_WF h.1, cs_of_WF h.2⟩
  | .field _ _ _, h => ⟨cs_of_WF h.2.1, cs_of_WF h.2.2⟩

theorem subst_congr_cs {C : Nat → Prop} {s s' : Nat → Ty} (h : ∀ i, C i → s i = s' i) : ∀ {d : Den}, d.Cs C → d.subst s = d.subst s'
  | .sm t, h' => by simp only [subst, Ty.subst_congr_cs (t := t) h h']
  | .tc _ t, h' => by simp only [subst, Ty.subst_congr_cs (t := t) h h']
  | .mod _ _, h' => by simp only [subst, Ty.subst_congr_cs h h'.1, subst_congr_cs h h'.2]
  | .fct _ _ Γ, h' => by simp only [subst, subst_congr_cs (d := Γ) h h']
  | .poly _ _ _, h' => by simp only [subst, subst_congr_cs h h'.1, subst_congr_cs h h'.2]
  | .nil, _ | .tail _, _ => rfl
  | .bind _ _, h' => by simp only [subst, subst_congr_cs h h'.1, subst_congr_cs h h'.2]
  | .field _ _ _, h' => by simp only [subst, subst_congr_cs h h'.1, subst_congr_cs h h'.2]

theorem fillIn_labels (f : Nat → Ty) : ∀ d : Den, (d.fillIn f).labels = d.labels
  | .field l _ b => by simp only [fillIn, labels, fillIn_labels f b]
  | .sm _ | .tc _ _ | .mod _ _ | .fct _ _ _ | .poly _ _ _ | .nil | .tail _ | .bind _ _ => rfl

theorem fillIn_ren (r : Nat → Nat) {f : Nat → Ty} {K : List Kind} : ∀ {d : Den}, (d.fillIn f).WF K →
    (d.fillIn f).subst (ren r) = (d.subst (ren r)).fillIn fun j => (f j).subst (ren r)
  | .sm t, h => by simp only [fillIn, subst, Ty.fillIn_ren (t := t) r (k := .ty) h]
  | .tc _ t, h => by simp only [fillIn, subst, Ty.fillIn_ren (t := t) r (k := .ty) h]
  | .mod _ _, h => by simp only [fillIn, subst, Ty.fillIn_ren r h.1, fillIn_ren r h.2]
  | .fct _ _ Γ, h => by simp only [fillIn, subst, fillIn_ren (d := Γ) r h.2]
  | .poly _ _ _, h => by simp only [fillIn, subst, fillIn_ren r h.1, fillIn_ren r h.2]
  | .nil, _ | .tail _, _ => rfl
  | .bind _ _, h => by simp only [fillIn, subst, fillIn_ren r h.1, fillIn_ren r h.2]
  | .field _ _ _, h => by simp only [fillIn, subst, fillIn_ren r h.2.1, fillIn_ren r h.2.2]

end Den

/-! ## Overlays and constants -/

section
variable {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty}

theorem merge_cs {C : Nat → Prop} (hφ : ∀ f, (∀ i, (f i).Cs C) → (φ f).Cs C) (f : I → Ty) : (∀ i, (f i).Cs C) → (merge L φ f).Cs C := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro h; rw [merge_atom φ hc]; exact h pick
  | arr a b iha ihb => intro h; rw [merge_arr]; exact ⟨iha fun i => (h i).1, ihb fun i => (h i).2⟩
  | typ a ih => intro h; rw [merge_typ]; exact ih h
  | rcd a ih => intro h; rw [merge_rcd]; exact ih h
  | app c a ih => intro h; rw [merge_app]; exact ⟨(h pick).1, ih fun i => (h i).2⟩
  | lam _ a ih => intro h; rw [merge_lam]; exact ih h
  | row l hl f hf iha ihr =>
    intro h; rw [merge_look φ hl hf]
    exact cs_insert.mpr ⟨iha fun i => cs_look (h i) (fld_eq (hf i)), ihr fun i => cs_without (h i)⟩
  | differ f hd => intro h; rw [merge_differ φ hd]; exact hφ f h

theorem Over.cs {C : Nat → Prop} (hφ : ∀ f, (∀ i, (f i).Cs C) → (φ f).Cs C) {f : I → Den} {d : Den} (h : Over L φ f d) : (∀ i, (f i).Cs C) → d.Cs C := by
  induction h with
  | sm t h => intro hw; exact merge_cs hφ t fun i => by have := hw i; rwa [h i] at this
  | tc m b K₀ h _ => intro hw; exact merge_cs hφ b fun i => by have := hw i; rwa [h i] at this
  | mod r b h _ ih => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                      exact ⟨merge_cs hφ r fun i => (hw i).1, ih fun i => (hw i).2⟩
  | fct s e Γ _ _ h _ ih => intro hw; exact ih fun i => by have := hw i; rwa [h i] at this
  | poly e Γ a _ h _ _ ih iha => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                                 exact ⟨ih fun i => (hw i).1, iha fun i => (hw i).2⟩
  | nil h | tail _ h => exact fun _ => trivial
  | bind d Γ h _ _ ihd ihΓ => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                              exact ⟨ihd fun i => (hw i).1, ihΓ fun i => (hw i).2⟩
  | field l d b _ h _ _ ihd ihb => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                                   exact ⟨ihd fun i => (hw i).1, ihb fun i => (hw i).2⟩

/-- Renaming with an inverse keeps differences. -/
theorem Differ.ren {r r' : Nat → Nat} {f : I → Ty} (hr : ∀ i, ((f i).subst (ren r)).subst (ren r') = f i) (h : Differ L f) : Differ L fun i => (f i).subst (ren r) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆, h₇, h₅⟩ := h
  refine ⟨fun ⟨c, hc, h⟩ => h₁ ⟨c.subst (Principal.ren r'), ?_, fun i => by rw [← h i, hr]⟩, fun h => h₂ fun i => ?_, fun h => h₃ fun i => ?_, fun h => h₄ fun i => ?_,
    fun ⟨c, h⟩ => h₆ ⟨r' c, fun i => ?_⟩, fun ⟨m, h⟩ => h₇ ⟨m, fun i => ?_⟩, fun ⟨l, hl, h⟩ => h₅ ⟨l, hl, fun i => by rw [← look_ren r]; exact h i⟩⟩
  · cases c <;> first | trivial | exact hc.elim
  · obtain ⟨a, b, e⟩ := h i; exact ⟨a.subst (Principal.ren r'), b.subst (Principal.ren r'), by rw [← hr i, show (f i).subst (Principal.ren r) = _ from e]; rfl⟩
  · obtain ⟨a, e⟩ := h i; exact ⟨a.subst (Principal.ren r'), by rw [← hr i, show (f i).subst (Principal.ren r) = _ from e]; rfl⟩
  · obtain ⟨a, e⟩ := h i; exact ⟨a.subst (Principal.ren r'), by rw [← hr i, show (f i).subst (Principal.ren r) = _ from e]; rfl⟩
  · obtain ⟨a, e⟩ := h i; exact ⟨a.subst (Principal.ren r'), by rw [← hr i, show (f i).subst (Principal.ren r) = _ from e]; rfl⟩
  · obtain ⟨a, e⟩ := h i; exact ⟨a.subst (Principal.ren r'), by rw [← hr i, show (f i).subst (Principal.ren r) = _ from e]; rfl⟩

/-- An overlay of renamed types is a renamed overlay. -/
theorem merge_ren_uni {ψ : (I → Ty) → Ty} {K : List Kind} {r r' : Nat → Nat} (hr : ∀ i, i < K.length → r' (r i) = i)
    (hφ : ∀ f k, (∀ i, (f i).WF K k) → φ (fun i => (f i).subst (ren r)) = (ψ f).subst (ren r))
    {K₂ : List Kind} (hψ : ∀ (o : Option Nat) f k, Uni L K o f k → (merge L ψ f).WF K₂ k o) {o : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K o f k) :
    merge L φ (fun i => (f i).subst (ren r)) = (merge L ψ f).subst (ren r) := by
  induction h with
  | atom c _ hc => rw [merge_atom _ hc]; exact merge_atom φ (by cases c <;> first | trivial | exact hc.elim)
  | arr a b _ _ iha ihb => simp only [subst, merge_arr, iha, ihb]
  | typ a _ ih => simp only [subst, merge_typ, ih]
  | rcd a _ ih => simp only [subst, merge_rcd, ih]
  | app c a _ _ ih => simp only [subst, Principal.ren, appTy, merge_app]; rw [← ih]
  | row l t a ls hl _ ht _ iht iha =>
    have hn := fun i => look_of_WF (ht.wf i) List.mem_cons_self
    rw [show (fun i => ((t i).insert l (a i)).subst (Principal.ren r)) = fun i => ((t i).subst (Principal.ren r)).insert l ((a i).subst (Principal.ren r)) from
        funext fun i => insert_subst _ (hn i), merge_insert φ hl fun i => look_ren_none r (hn i), merge_insert ψ hl hn,
      insert_subst _ (look_of_WF (hψ _ _ _ ht) List.mem_cons_self), iha, iht]
  | differ f k hd hk h => rw [merge_differ _ hd, merge_differ _ (hd.ren fun i => ren_back hr (h i)), hφ f k h]

theorem merge_ren {ψ : (I → Ty) → Ty} {K : List Kind} {r r' : Nat → Nat} (hr : ∀ i, i < K.length → r' (r i) = i)
    (hφ : ∀ f k, (∀ i, (f i).WF K k) → φ (fun i => (f i).subst (ren r)) = (ψ f).subst (ren r))
    {K₂ : List Kind} (hψ : ∀ (o : Option Nat) f k, Uni L K o f k → (merge L ψ f).WF K₂ k o) (f : I → Ty) (k : Kind) (hk : k.In L) (h : ∀ i, (f i).WF K k) :
    merge L φ (fun i => (f i).subst (ren r)) = (merge L ψ f).subst (ren r) := merge_ren_uni hr hφ hψ (Uni.closed (p := none) f k hk h)

theorem Uni.ren {K K₃ : List Kind} {r r' : Nat → Nat} (hr : ∀ i, i < K.length → r' (r i) = i) (hrr : Repl K K₃ (ren r)) {o : Option Nat} {f : I → Ty} {k : Kind} (h : Uni L K o f k) :
    Uni L K₃ o (fun i => (f i).subst (Principal.ren r)) k := by
  induction h with
  | atom c k hc hk h => exact .atom _ _ (by cases c <;> first | trivial | exact hc.elim) hk (Ty.subst_WF hrr h)
  | arr _ _ _ _ iha ihb => exact .arr _ _ iha ihb
  | typ _ _ ih => exact .typ _ ih
  | rcd _ _ ih => exact .rcd _ ih
  | app c a hc _ ih => exact .app _ _ (fun i => (hc i).imp (fun _ h => hrr c _ h) fun _ => shape_subst _) ih
  | row l t a ls hl hl' ht _ iht iha =>
    rw [show (fun i => ((t i).insert l (a i)).subst (Principal.ren r)) = fun i => ((t i).subst (Principal.ren r)).insert l ((a i).subst (Principal.ren r)) from
      funext fun i => insert_subst _ (look_of_WF (ht.wf i) List.mem_cons_self)]
    exact .row _ _ _ _ hl hl' iht iha
  | differ f k hd hk h => exact .differ _ k (hd.ren fun i => ren_back hr (h i)) hk fun i => Ty.subst_WF hrr (h i)

theorem Over.ren {ψ : (I → Ty) → Ty} {K K₃ : List Kind} {r r' : Nat → Nat} (hr : ∀ i, i < K.length → r' (r i) = i) (hrr : Repl K K₃ (Principal.ren r))
    (hφ : ∀ f k, (∀ i, (f i).WF K k) → φ (fun i => (f i).subst (ren r)) = (ψ f).subst (ren r))
    {K₂ : List Kind} (hψ : ∀ (o : Option Nat) f k, Uni L K o f k → (merge L ψ f).WF K₂ k o) {f : I → Den} {d : Den} (h : Over L ψ f d) :
    (∀ i, (f i).WF K) → Over L φ (fun i => (f i).subst (ren r)) (d.subst (ren r)) := by
  induction h with
  | sm t h =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [Den.subst, ← merge_ren hr hφ hψ t .ty (by simp [Kind.In]) hw]; exact .sm _ fun i => by rw [h i]; rfl
  | tc m b K₀ h hu =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    have hu := hu.scope hw
    rw [Den.subst, ← merge_ren_uni hr hφ hψ hu]; exact .tc _ _ _ (fun i => by rw [h i]; rfl) (hu.ren hr hrr)
  | mod t b h _ ih =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    rw [Den.subst, ← merge_ren hr hφ hψ t (.row []) (by simp [Kind.In]) fun i => (hw i).1.mono_row (by simp)]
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

end

/-! ## Every way to replace newer constants -/

/-! A type constructor that does not use a parameter forgets it: from `b[a]` one cannot read off `a`. So constants for constructors are replaced only by constructors that
use all their parameters; these are enough. -/

/-- Mentions the parameter `bv m i` -/
def Ty.At (m i : Nat) : Ty → Prop
  | .bv m' i' => m' = m ∧ i' = i
  | .arr a b => a.At m i ∨ b.At m i
  | .typ a | .rcd a | .app _ a => a.At m i
  | .cons _ a r => a.At m i ∨ r.At m i
  | _ => False

/-- If it is a known constructor, it uses all its parameters. -/
def Ty.Good : Ty → Prop
  | .lam m b => ∀ i, i ≤ m → b.At m i
  | _ => True

theorem Ty.idsFrom_at (m : Nat) : ∀ (n i j : Nat), j ≤ n → (idsFrom m i n).At m (i + j)
  | 0, i, j, h => by obtain rfl : j = 0 := by omega
                     exact ⟨rfl, rfl⟩
  | _ + 1, _, 0, _ => .inl ⟨rfl, rfl⟩
  | n + 1, i, j + 1, h => .inr (by have := idsFrom_at m n (i + 1) j (by omega); rwa [show i + 1 + j = i + (j + 1) by omega] at this)

theorem Ty.ids_at {m i : Nat} (h : i ≤ m) : (ids m).At m i := by have := idsFrom_at m m 0 i h; rwa [Nat.zero_add] at this

theorem Ty.nth_inj {a a' : Ty} {m i : Nat} : ∀ {b : Ty}, b.At m i → b.inst a = b.inst a' → a.nth m i = a'.nth m i
  | .bv _ _, ⟨rfl, rfl⟩, h => h
  | .arr _ _, hu, h => by simp only [inst, Ty.arr.injEq] at h; exact hu.elim (fun hu => nth_inj hu h.1) fun hu => nth_inj hu h.2
  | .cons _ _ _, hu, h => by simp only [inst, Ty.cons.injEq, true_and] at h; exact hu.elim (fun hu => nth_inj hu h.1) fun hu => nth_inj hu h.2
  | .typ b, hu, h => nth_inj (b := b) hu (Ty.typ.inj h)
  | .rcd b, hu, h => nth_inj (b := b) hu (Ty.rcd.inj h)
  | .app _ b, hu, h => nth_inj (b := b) hu (Ty.app.inj h).2

/-- Arguments are given by their parts. -/
theorem Ty.nth_ext : ∀ {m : Nat} {a a' : Ty}, a.Shape m → a'.Shape m → (∀ i, i ≤ m → a.nth m i = a'.nth m i) → a = a'
  | 0, _, _, _, _, h => by have := h 0 (Nat.le_refl _); rwa [nth_zero, nth_zero] at this
  | m + 1, .arr b c, .arr b' c', h₁, h₂, h => by
    rw [show b = b' from h 0 (Nat.zero_le _), nth_ext (m := m) (a := c) (a' := c') h₁ h₂ fun i hi => h (i + 1) (by omega)]

theorem Ty.appTy_inj {K : List Kind} {m : Nat} {h a a' : Ty} (hh : h.WF K (.con m)) (hg : h.Good) (ha : a.Shape m) (ha' : a'.Shape m) (e : appTy h a = appTy h a') : a = a' := by
  cases h with
  | con c => exact (Ty.app.inj e).2
  | lam m' b => obtain ⟨rfl, _⟩ := hh; exact nth_ext ha ha' fun i hi => nth_inj (hg i hi) e
  | _ => exact hh.elim

theorem Ty.cs_of_inst {C : Nat → Prop} {m i : Nat} {a : Ty} : ∀ {b : Ty}, b.At m i → (b.inst a).Cs C → (a.nth m i).Cs C
  | .bv _ _, ⟨rfl, rfl⟩, h => h
  | .arr _ _, hu, h => hu.elim (fun hu => cs_of_inst hu h.1) fun hu => cs_of_inst hu h.2
  | .cons _ _ _, hu, h => hu.elim (fun hu => cs_of_inst hu h.1) fun hu => cs_of_inst hu h.2
  | .typ b, hu, h => cs_of_inst (b := b) hu h
  | .rcd b, hu, h => cs_of_inst (b := b) hu h
  | .app _ b, hu, h => cs_of_inst (b := b) hu h.2

theorem Ty.cs_ext {C : Nat → Prop} : ∀ {m : Nat} {a : Ty}, a.Shape m → (∀ i, i ≤ m → (a.nth m i).Cs C) → a.Cs C
  | 0, _, _, h => by have := h 0 (Nat.le_refl _); rwa [nth_zero] at this
  | m + 1, .arr _ c, hs, h => ⟨h 0 (Nat.zero_le _), cs_ext (m := m) (a := c) hs fun i hi => h (i + 1) (by omega)⟩

/-- The outermost former -/
def Ty.head : Ty → Nat
  | .int => 0 | .bool => 1 | .con _ => 2 | .unk _ => 3 | .arr _ _ => 4 | .typ _ => 5 | .rcd _ => 6 | .nil => 7 | .cons _ _ _ => 8 | .app _ _ => 9 | .lam _ _ => 10 | .bv _ _ => 11

section
variable (S ms : List Kind)

/-- Replacements of the constants `ms` by types over `S` -/
def Choice := { t : Nat → Ty // ∀ i k, ms[i]? = some k → (t i).WF S k ∧ (t i).Good }

variable {S ms}

/-- Constants below `n` stay, and `ms` come after them. -/
def apply (n : Nat) (t : Choice S ms) (i : Nat) : Ty := if i < n then .con i else t.1 (i - n)

/-- `a` for the constant `j`, and something of the right kind for the others -/
def choose1 (ms : List Kind) (j : Nat) (a : Ty) (i : Nat) : Ty :=
  if i = j then a else match ms[i]? with | some .ty => .int | some (.con m) => .lam m (.typ (ids m)) | _ => .nil

theorem choose1_ok {j : Nat} {a : Ty} (h : ∀ k, ms[j]? = some k → a.WF S k ∧ a.Good) : ∀ i k, ms[i]? = some k → (choose1 ms j a i).WF S k ∧ (choose1 ms j a i).Good := by
  intro i k hi
  unfold choose1
  split
  · next e => subst e; exact h k hi
  · rw [hi]; cases k <;> first | exact ⟨trivial, trivial⟩ | exact ⟨⟨rfl, ids_WF _⟩, fun _ hi => ids_at hi⟩

instance : Nonempty (Choice S ms) := ⟨⟨choose1 ms ms.length .nil, choose1_ok fun k h => by simp at h⟩⟩

/-- The outermost former of a constant that is replaced, applied if it is a constructor -/
def vhead : Ty → Nat
  | .lam _ b => b.head
  | t => t.head

/-- A replaced constant, or one applied: `n` constants stay. -/
def IsVar (n : Nat) (j : Nat) : Ty → Prop
  | .con i => i = n + j
  | .app i _ => i = n + j
  | _ => False

theorem head_inst {a b : Ty} (h : b.head ≠ 11) : (b.inst a).head = b.head := by cases b <;> first | rfl | exact absurd rfl h

theorem var_head {n j : Nat} {x : Ty} (hx : IsVar n j x) (t : Choice S ms) (h₁ : (t.1 j).head ≠ 2) (h₂ : vhead (t.1 j) ≠ 11) {N : List Kind} {k : Kind} {o : Option Nat} (hk : k.NC)
    (hw : x.WF N k o) (hj : N[n + j]? = ms[j]?) : (x.subst (apply n t)).head = vhead (t.1 j) := by
  have e : apply n t (n + j) = t.1 j := by simp only [apply, show ¬ n + j < n by omega, ite_false, Nat.add_sub_cancel_left]
  cases x with
  | con i =>
    subst hx
    show (apply n t (n + j)).head = _
    rw [e]
    have : ∀ k', ms[j]? = some k' → k'.NC := fun k' h => by
      cases k with
      | ty => rw [show N[n + j]? = _ from hw, h] at hj; cases hj; trivial
      | row ls => obtain ⟨_, hw, _⟩ := hw; rw [hw, h] at hj; cases hj; trivial
      | con _ => exact hk.elim
    obtain ⟨k', hk'⟩ : ∃ k', ms[j]? = some k' := by
      cases k with
      | ty => exact ⟨_, hj.symm.trans hw⟩
      | row ls => obtain ⟨_, hw, _⟩ := hw; exact ⟨_, hj.symm.trans hw⟩
      | con => exact hk.elim
    have hw' := (t.2 j k' hk').1
    generalize t.1 j = v at hw'
    cases v with
    | lam _ b => cases k' <;> first | exact (this _ hk').elim | exact hw'.elim
    | _ => rfl
  | app i a =>
    subst hx
    cases k with
    | ty =>
      show (appTy (apply n t (n + j)) _).head = _
      rw [e]
      obtain ⟨m, hm, _⟩ := hw.1
      have hw' := (t.2 j (.con m) (hj.symm.trans hm)).1
      generalize t.1 j = v at hw' h₁ h₂
      cases v with
      | lam _ b => exact head_inst h₂
      | con _ => exact absurd rfl h₁
      | _ => exact hw'.elim
    | row _ | con _ => exact hw.elim
  | _ => exact hx.elim

/-- Two replacements of one constant that look different -/
theorem two {j : Nat} (hj : j < ms.length) : ∃ a b : Ty, (∀ k, ms[j]? = some k → a.WF S k ∧ a.Good) ∧ (∀ k, ms[j]? = some k → b.WF S k ∧ b.Good) ∧
    (vhead a = 0 ∨ vhead a = 5 ∨ vhead a = 7) ∧ (vhead b = 1 ∨ vhead b = 4 ∨ vhead b = 8) ∧ a.head ≠ 2 ∧ b.head ≠ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, ms[j]? = some k := ⟨_, List.getElem?_eq_getElem hj⟩
  cases k with
  | ty => exact ⟨.int, .bool, fun k' h => by rw [hk] at h; cases h; exact ⟨trivial, trivial⟩, fun k' h => by rw [hk] at h; cases h; exact ⟨trivial, trivial⟩, by decide, by decide, by decide, by decide⟩
  | row ls =>
    obtain ⟨l, hl⟩ := fresh_label ls
    exact ⟨.nil, .cons l .int .nil, fun k' h => by rw [hk] at h; cases h; exact ⟨trivial, trivial⟩, fun k' h => by rw [hk] at h; cases h; exact ⟨⟨hl, trivial, trivial, trivial⟩, trivial⟩,
      by simp [vhead, Ty.head], by simp [vhead, Ty.head], by simp [Ty.head], by simp [Ty.head]⟩
  | con m =>
    exact ⟨.lam m (.typ (ids m)), .lam m (.arr (ids m) (ids m)), fun k' h => by rw [hk] at h; cases h; exact ⟨⟨rfl, ids_WF m⟩, fun _ hi => ids_at hi⟩,
      fun k' h => by rw [hk] at h; cases h; exact ⟨⟨rfl, ids_WF m, ids_WF m⟩, fun _ hi => .inl (ids_at hi)⟩,
      by simp [vhead, Ty.head], by simp [vhead, Ty.head], by simp [Ty.head], by simp [Ty.head]⟩

theorem other_head {j j' : Nat} {a : Ty} (h : j' ≠ j) (hj : j' < ms.length) : (choose1 ms j a j').head ≠ 2 ∧ vhead (choose1 ms j a j') ≠ 11 := by
  obtain ⟨k, hk⟩ : ∃ k, ms[j']? = some k := ⟨_, List.getElem?_eq_getElem hj⟩
  simp only [choose1, h, ite_false, hk]
  cases k <;> simp [vhead, Ty.head]

/-- The type `x`, which replacements of the constant `n + j` turn into the family `g` -/
structure Cand (L : List String) (N : List Kind) (g : Choice S ms → Ty) (x : Ty) : Prop where
  isVar : ∃ j, j < ms.length ∧ IsVar N.length j x
  wf : ∃ k o, k.NC ∧ x.WF (N ++ ms) k o
  labs : x.LabIn L
  eq : g = fun t => x.subst (apply N.length t)

private theorem at_new {N : List Kind} (j : Nat) : (N ++ ms)[N.length + j]? = ms[j]? := by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Two members of such a family that look different -/
theorem Cand.heads {L : List String} {N : List Kind} {g : Choice S ms → Ty} {x : Ty} (h : Cand L N g x) :
    ∃ t t', ((g t).head = 0 ∨ (g t).head = 5 ∨ (g t).head = 7) ∧ ((g t').head = 1 ∨ (g t').head = 4 ∨ (g t').head = 8) := by
  obtain ⟨⟨j, hj, hx⟩, ⟨k, _, hk, hw⟩, _, rfl⟩ := h
  obtain ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := two (S := S) hj
  let ta : Choice S ms := ⟨choose1 ms j a, choose1_ok ha⟩
  let tb : Choice S ms := ⟨choose1 ms j b, choose1_ok hb⟩
  have ea : ta.1 j = a := by simp [ta, choose1]
  have eb : tb.1 j = b := by simp [tb, choose1]
  refine ⟨ta, tb, ?_, ?_⟩
  · show (x.subst (apply N.length ta)).head = 0 ∨ _
    rw [var_head hx ta (by rw [ea]; exact h₃) (by rw [ea]; omega) hk hw (at_new j), ea]; exact h₁
  · show (x.subst (apply N.length tb)).head = 1 ∨ _
    rw [var_head hx tb (by rw [eb]; exact h₄) (by rw [eb]; omega) hk hw (at_new j), eb]; exact h₂

theorem Cand.differ {L L' : List String} {N : List Kind} {g : Choice S ms → Ty} {x : Ty} (h : Cand L N g x) : Differ L' g := by
  obtain ⟨t, t', h₁, h₂⟩ := h.heads
  refine ⟨fun ⟨c, _, h⟩ => by rw [h t] at h₁; rw [h t'] at h₂; omega, fun h => ?_, fun h => ?_, fun h => ?_, fun ⟨c, h⟩ => ?_, fun ⟨_, h⟩ => ?_, fun ⟨l, _, h⟩ => ?_⟩
  · obtain ⟨_, _, e⟩ := h t; rw [e] at h₁; simp [Ty.head] at h₁
  · obtain ⟨_, e⟩ := h t'; rw [e] at h₂; simp [Ty.head] at h₂
  · obtain ⟨_, e⟩ := h t'; rw [e] at h₂; simp [Ty.head] at h₂
  · obtain ⟨_, e⟩ := h t'; rw [e] at h₂; simp [Ty.head] at h₂
  · obtain ⟨_, e⟩ := h t'; rw [e] at h₂; simp [Ty.head] at h₂
  · have := h t; generalize g t = y at h₁ this; cases y <;> simp [Ty.head, look] at h₁ this

/-- The constant is determined, and so are the instances of its argument. -/
theorem Cand.same {L : List String} {N : List Kind} {g : Choice S ms → Ty} {x y : Ty} (hx : Cand L N g x) (hy : Cand L N g y) :
    x = y ∨ ∃ c a a', x = .app c a ∧ y = .app c a' ∧ (∀ t : Choice S ms, a.subst (apply N.length t) = a'.subst (apply N.length t)) := by
  obtain ⟨⟨j, hj, hx₁⟩, ⟨k, _, hk, hw⟩, _, e⟩ := hx
  obtain ⟨⟨j', hj', hy₁⟩, ⟨k', _, hk', hw'⟩, _, e'⟩ := hy
  have e : ∀ t : Choice S ms, x.subst (apply N.length t) = y.subst (apply N.length t) := fun t => congrFun (e.symm.trans e') t
  obtain rfl : j' = j := by
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨a, b, ha, hb, h₁, h₂, h₃, h₄⟩ := two (S := S) hj
    let ta : Choice S ms := ⟨choose1 ms j a, choose1_ok ha⟩
    let tb : Choice S ms := ⟨choose1 ms j b, choose1_ok hb⟩
    have ea : ta.1 j = a := by simp [ta, choose1]
    have eb : tb.1 j = b := by simp [tb, choose1]
    have ea' : tb.1 j' = ta.1 j' := by simp [ta, tb, choose1, hne]
    have hx₂ := var_head hx₁ ta (by rw [ea]; exact h₃) (by rw [ea]; omega) hk hw (at_new j)
    have hx₃ := var_head hx₁ tb (by rw [eb]; exact h₄) (by rw [eb]; omega) hk hw (at_new j)
    have o := other_head (a := a) hne hj'
    have hy₂ := var_head hy₁ ta o.1 o.2 hk' hw' (at_new j')
    have hy₃ := var_head hy₁ tb (by rw [ea']; exact o.1) (by rw [ea']; exact o.2) hk' hw' (at_new j')
    rw [e ta, hy₂, ea] at hx₂
    rw [e tb, hy₃, ea', eb] at hx₃
    omega
  have hn := at_new (N := N) (ms := ms) j'
  have notcon : ∀ {i m : Nat} {k : Kind} {o : Option Nat}, k.NC → (Ty.con i).WF (N ++ ms) k o → (N ++ ms)[i]? ≠ some (.con m) := fun {i m k o} hk h h' => by
    cases k with
    | ty => rw [show (N ++ ms)[i]? = _ from h] at h'; cases h'
    | row _ => obtain ⟨_, h, _⟩ := h; rw [h] at h'; cases h'
    | con _ => exact hk.elim
  have iscon : ∀ {i : Nat} {a : Ty} {k : Kind} {o : Option Nat}, (Ty.app i a).WF (N ++ ms) k o → Takes (N ++ ms) i a := fun {i a k o} h => by
    cases k with
    | ty => exact h.1
    | row _ | con _ => exact h.elim
  cases x with
  | con i =>
    cases y with
    | con i' => subst hx₁; subst hy₁; exact .inl rfl
    | app i' a => subst hx₁; subst hy₁; obtain ⟨_, h, _⟩ := iscon hw'; exact absurd h (notcon hk hw)
    | _ => exact hy₁.elim
  | app i a =>
    cases y with
    | con i' => subst hx₁; subst hy₁; obtain ⟨_, h, _⟩ := iscon hw; exact absurd h (notcon hk' hw')
    | app i' a' =>
      subst hx₁; subst hy₁
      refine .inr ⟨_, _, _, rfl, rfl, fun t => ?_⟩
      have h := e t
      simp only [subst, apply, show ¬ N.length + j' < N.length by omega, ite_false, Nat.add_sub_cancel_left] at h
      obtain ⟨m, hm, hs⟩ := iscon hw
      obtain ⟨m', hm', hs'⟩ := iscon hw'
      rw [hm] at hm'; cases hm'
      obtain ⟨h₁, h₂⟩ := t.2 j' (.con m) (hn.symm.trans hm)
      exact appTy_inj h₁ h₂ (shape_subst _ hs) (shape_subst _ hs') h
    | _ => exact hy₁.elim
  | _ => exact hx₁.elim

open Classical in
/-- The answer: a family of replacements stands for the constant that was replaced, or for that constant applied. -/
noncomputable def decode (L : List String) (N : List Kind) (g : Choice S ms → Ty) : Ty :=
  if h : ∃ x, Cand L N g x ∧ ∀ y, Cand L N g y → x.size ≤ y.size then h.choose else g pick

theorem decode_spec {L : List String} {N : List Kind} {g : Choice S ms → Ty} {x : Ty} (h : Cand L N g x) :
    Cand L N g (decode L N g) ∧ (decode L N g).size ≤ x.size := by
  have : ∃ x, Cand L N g x ∧ ∀ y, Cand L N g y → x.size ≤ y.size := by
    obtain ⟨m, ⟨y, hy, rfl⟩, hm⟩ := least (P := fun n => ∃ y, Cand L N g y ∧ y.size = n) x.size ⟨x, h, rfl⟩
    exact ⟨y, hy, fun z hz => hm _ ⟨z, hz, rfl⟩⟩
  unfold decode; rw [dite_eq_left this]
  exact ⟨this.choose_spec.1, this.choose_spec.2 x h⟩

/-- Either such a type, or the family is not of this form. -/
theorem decode_cases (L : List String) (N : List Kind) (g : Choice S ms → Ty) : Cand L N g (decode L N g) ∨ decode L N g = g pick := by
  unfold decode; split
  · next h => exact .inl h.choose_spec.1
  · exact .inr rfl

theorem apply_repl {N : List Kind} (hN : ∃ rest, N = S ++ rest) (t : Choice S ms) : Repl (N ++ ms) N (apply N.length t) := by
  obtain ⟨rest, rfl⟩ := hN
  intro i k hi
  unfold apply
  split
  · next h => rw [List.getElem?_append_left h] at hi; exact con_WF hi
  · next h => rw [List.getElem?_append_right (Nat.le_of_not_lt h)] at hi; exact (t.2 _ _ hi).1.weaken rest

/-- Constants that stay are seen after a replacement. -/
theorem cs_of_apply {N : List Kind} {C : Nat → Prop} (t : Choice S ms) : ∀ {x : Ty} {k : Kind} {o : Option Nat}, x.WF (N ++ ms) k o → (x.subst (apply N.length t)).Cs C →
    x.Cs fun c => C c ∨ (N.length ≤ c ∧ c < N.length + ms.length)
  | .int, _, _, _, _ | .bool, _, _, _, _ | .nil, _, _, _, _ | .bv _ _, _, _, _, _ => trivial
  | .con i, .ty, _, h, h' | .con i, .con _, _, h, h' => var i h h'
  | .con i, .row _, _, ⟨_, h, _⟩, h' => var i h h'
  | .arr _ _, .ty, _, h, h' => ⟨cs_of_apply t h.1 h'.1, cs_of_apply t h.2 h'.2⟩
  | .typ a, .ty, _, h, h' => cs_of_apply (x := a) t h h'
  | .rcd a, .ty, _, h, h' => cs_of_apply (x := a) t h h'
  | .lam _ a, .con _, _, h, h' => cs_of_apply (x := a) t h.2 h'
  | .cons _ _ _, .row _, _, h, h' => by have := cs_insert.mp h'; exact ⟨cs_of_apply t h.2.1 this.1, cs_of_apply t h.2.2.1 this.2⟩
  | .app i a, .ty, _, h, h' => by
    by_cases hi : i < N.length
    · simp only [subst, apply, hi, ite_true] at h'; exact ⟨.inl h'.1, cs_of_apply t h.2 h'.2⟩
    · obtain ⟨⟨m, h₀, hs⟩, h⟩ := h
      have hlt := (List.getElem?_eq_some_iff.mp h₀).1
      simp only [List.length_append] at hlt
      refine ⟨.inr ⟨Nat.le_of_not_lt hi, hlt⟩, cs_of_apply t h ?_⟩
      have hm : ms[i - N.length]? = some (.con m) := by rwa [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h₀
      obtain ⟨h₁, h₂⟩ := t.2 _ _ hm
      simp only [subst, apply, hi, ite_false] at h'
      generalize t.1 (i - N.length) = v at h₁ h₂ h'
      cases v with
      | con c => exact h'.2
      | lam m' b => obtain ⟨rfl, _⟩ := h₁; exact cs_ext (shape_subst _ hs) fun i hi => cs_of_inst (h₂ i hi) h'
      | _ => exact h₁.elim
where
  var (i : Nat) {k : Kind} (h : (N ++ ms)[i]? = some k) (h' : (apply N.length t i).Cs C) : C i ∨ (N.length ≤ i ∧ i < N.length + ms.length) := by
    by_cases hi : i < N.length
    · simp only [apply, hi, ite_true] at h'; exact .inl h'
    · have hlt := (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append] at hlt; exact .inr ⟨Nat.le_of_not_lt hi, hlt⟩

theorem decode_cs {L : List String} {N : List Kind} {p : Nat} (g : Choice S ms → Ty) (h : ∀ t, (g t).Cs (· < p)) :
    (decode L N g).Cs fun c => c < p ∨ (N.length ≤ c ∧ c < N.length + ms.length) := by
  rcases decode_cases L N g with hc | e
  · obtain ⟨_, ⟨k, _, _, hw⟩, _, e⟩ := hc
    exact cs_of_apply pick hw (by have := h pick; rwa [congrFun e pick] at this)
  · rw [e]
    have mono : ∀ {t : Ty}, t.Cs (· < p) → t.Cs fun c => c < p ∨ (N.length ≤ c ∧ c < N.length + ms.length) := by
      intro t
      induction t with
      | con i => exact .inl
      | arr _ _ iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
      | typ _ ih => exact ih
      | rcd _ ih => exact ih
      | lam _ _ ih => exact ih
      | app _ _ ih => exact fun h => ⟨.inl h.1, ih h.2⟩
      | cons _ _ _ iha ihb => exact fun h => ⟨iha h.1, ihb h.2⟩
      | _ => exact fun _ => trivial
    exact mono (h _)

theorem _root_.OneML.Principal.Ty.uses_insert {l : String} {a : Ty} : ∀ {r : Ty}, a.Uses ∨ r.Uses → (r.insert l a).Uses := by
  intro r
  induction r with
  | cons m c r _ ih => intro h; by_cases h' : l < m <;> simp only [Ty.insert, h', ite_true, ite_false, Ty.Uses] at h ⊢ <;> grind
  | _ => intro h; exact h

theorem _root_.OneML.Principal.Ty.uses_inst {a : Ty} {m i : Nat} (ha : (a.nth m i).Uses) : ∀ {b : Ty}, b.At m i → (b.inst a).Uses
  | .bv _ _, ⟨rfl, rfl⟩ => ha
  | .arr _ _, h | .cons _ _ _, h => h.imp (uses_inst ha) (uses_inst ha)
  | .typ b, h | .rcd b, h | .app _ b, h => uses_inst ha (b := b) h

theorem _root_.OneML.Principal.Ty.uses_nth : ∀ {m : Nat} {a : Ty}, a.Shape m → a.Uses → ∃ i, i ≤ m ∧ (a.nth m i).Uses
  | 0, _, _, h => ⟨0, Nat.le_refl _, by rw [Ty.nth_zero]; exact h⟩
  | m + 1, .arr _ c, hs, h => h.elim (fun h => ⟨0, Nat.zero_le _, h⟩) fun h => by
      obtain ⟨i, hi, h⟩ := uses_nth (m := m) (a := c) hs h; exact ⟨i + 1, by omega, h⟩

theorem uses_apply {N : List Kind} (t : Choice S ms) : ∀ {x : Ty} {k : Kind} {o : Option Nat}, x.WF (N ++ ms) k o → x.Uses → (x.subst (apply N.length t)).Uses
  | .bv _ _, _, _, _, _ => trivial
  | .arr _ _, .ty, _, h, h' => h'.imp (uses_apply t h.1) (uses_apply t h.2)
  | .typ a, .ty, _, h, h' => uses_apply (x := a) t h h'
  | .rcd a, .ty, _, h, h' => uses_apply (x := a) t h h'
  | .cons _ _ _, .row _, _, h, h' => Ty.uses_insert (h'.imp (uses_apply t h.2.1) (uses_apply t h.2.2.1))
  | .app i a, .ty, _, h, h' => by
    have ih := uses_apply (x := a) t h.2 h'
    by_cases hi : i < N.length
    · simp only [subst, apply, hi, ite_true]; exact ih
    · obtain ⟨m, h₀, hs⟩ := h.1
      have hm : ms[i - N.length]? = some (.con m) := by rwa [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h₀
      obtain ⟨h₁, h₂⟩ := t.2 _ _ hm
      simp only [subst, apply, hi, ite_false]
      generalize t.1 (i - N.length) = v at h₁ h₂
      cases v with
      | con c => exact ih
      | lam m' b => obtain ⟨rfl, _⟩ := h₁; obtain ⟨j, hj, h⟩ := Ty.uses_nth (shape_subst _ hs) ih; exact Ty.uses_inst h (h₂ j hj)
      | _ => exact h₁.elim
  | .int, _, _, _, h | .bool, _, _, _, h | .nil, _, _, _, h | .con _, _, _, _, h | .lam _ _, _, _, _, h => h.elim

theorem decode_WF {L : List String} {N : List Kind} (g : Choice S ms → Ty) (k : Kind) (hk : k.NC) (h : ∀ t, (g t).WF N k) : (decode L N g).WF (N ++ ms) k := by
  suffices H : ∃ o, (decode L N g).WF (N ++ ms) k o by
    refine H.elim fun _ h' => Ty.WF.tighten h' fun hu => ?_
    rcases decode_cases L N g with ⟨_, ⟨_, _, _, hw⟩, _, e⟩ | e
    · have := h pick; rw [congrFun e pick] at this; exact this.not_uses (uses_apply pick hw hu)
    · rw [e] at hu; exact (h pick).not_uses hu
  rcases decode_cases L N g with hc | e
  · have hh := hc.heads
    obtain ⟨⟨j, hj, hx⟩, ⟨k', o, hk', hw⟩, _, e⟩ := hc
    refine ⟨o, ?_⟩
    generalize decode L N g = x at *
    subst e
    cases x with
    | con i =>
      subst hx
      obtain ⟨k₀, hk₀⟩ : ∃ k, ms[j]? = some k := ⟨_, List.getElem?_eq_getElem hj⟩
      have hget : (N ++ ms)[N.length + j]? = some k₀ := (at_new j).trans hk₀
      have use : ∀ a : Ty, a.WF S k₀ → a.Good → a.WF N k := fun a ha hg => by
        have := h ⟨choose1 ms j a, choose1_ok fun k' h' => by rw [hk₀] at h'; cases h'; exact ⟨ha, hg⟩⟩
        simpa only [subst, apply, show ¬ N.length + j < N.length by omega, ite_false, Nat.add_sub_cancel_left, choose1, ite_true] using this
      cases k₀ with
      | con =>
        cases k' with
        | ty => rw [show (N ++ ms)[N.length + j]? = _ from hw] at hget; cases hget
        | row _ => obtain ⟨_, hw, _⟩ := hw; rw [hw] at hget; cases hget
        | con => exact hk'.elim
      | ty =>
        cases k with
        | ty => exact hget
        | row ls => exact (use .int trivial trivial).elim
        | con => exact hk.elim
      | row ls₀ =>
        cases k with
        | ty => exact (use .nil trivial trivial).elim
        | con => exact hk.elim
        | row ls =>
          refine ⟨ls₀, hget, fun l hl => Classical.byContradiction fun hn => ?_⟩
          exact (use (.cons l .int .nil) ⟨hn, trivial, trivial, trivial⟩ trivial).1 hl
    | app i a =>
      cases k' with
      | row _ | con _ => exact hw.elim
      | ty =>
        cases k with
        | ty => exact hw
        | con => exact hk.elim
        | row ls =>
          exfalso
          obtain ⟨t, t', _, _⟩ := hh
          subst hx
          let t₀ : Choice S ms := ⟨choose1 ms ms.length .nil, choose1_ok fun k h => by simp at h⟩
          have := h t₀
          obtain ⟨m, hm, _⟩ := hw.1
          have hc : ms[j]? = some (.con m) := (at_new j).symm.trans hm
          simp only [subst, apply, show ¬ N.length + j < N.length by omega, ite_false, Nat.add_sub_cancel_left, t₀, choose1, Nat.ne_of_lt hj, hc, appTy, Ty.inst] at this; exact this
    | _ => exact hx.elim
  · rw [e]; exact ⟨none, (h _).weaken ms⟩

end

/-! ## Overlays of substitutions and of instances -/

def Den.LabIn (L : List String) : Den → Prop
  | .sm t => t.LabIn L
  | .tc _ t => t.LabIn L
  | .mod r b => r.LabIn L ∧ b.LabIn L
  | .fct s e Γ => s.All L ∧ e.All L ∧ Γ.LabIn L
  | .poly e Γ a => e.All L ∧ Γ.LabIn L ∧ a.LabIn L
  | .nil | .tail _ => True
  | .bind d Γ => d.LabIn L ∧ Γ.LabIn L
  | .field l d b => l ∈ L ∧ d.LabIn L ∧ b.LabIn L

def Den.labs : Den → List String
  | .sm t => t.labs
  | .tc _ t => t.labs
  | .mod r b => r.labs ++ b.labs
  | .fct s e Γ => s.collect ++ (e.collect ++ Γ.labs)
  | .poly e Γ a => e.collect ++ (Γ.labs ++ a.labs)
  | .nil | .tail _ => []
  | .bind d Γ => d.labs ++ Γ.labs
  | .field l d b => l :: (d.labs ++ b.labs)

theorem Den.labIn_of {L : List String} : ∀ {d : Den}, (∀ l ∈ d.labs, l ∈ L) → d.LabIn L
  | .sm t, h => Ty.labIn_of (t := t) h
  | .tc _ t, h => Ty.labIn_of (t := t) h
  | .mod _ _, h => ⟨Ty.labIn_of fun l hl => h l (List.mem_append_left _ hl), labIn_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .fct _ _ _, h => ⟨SigF.all_of fun l hl => h l (List.mem_append_left _ hl), ExpF.all_of fun l hl => h l (List.mem_append_right _ (List.mem_append_left _ hl)),
      labIn_of fun l hl => h l (List.mem_append_right _ (List.mem_append_right _ hl))⟩
  | .poly _ _ _, h => ⟨ExpF.all_of fun l hl => h l (List.mem_append_left _ hl), labIn_of fun l hl => h l (List.mem_append_right _ (List.mem_append_left _ hl)),
      labIn_of fun l hl => h l (List.mem_append_right _ (List.mem_append_right _ hl))⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨labIn_of fun l hl => h l (List.mem_append_left _ hl), labIn_of fun l hl => h l (List.mem_append_right _ hl)⟩
  | .field _ _ _, h => ⟨h _ List.mem_cons_self, labIn_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_left _ hl)),
      labIn_of fun l hl => h l (List.mem_cons_of_mem _ (List.mem_append_right _ hl))⟩

section
variable {S ms N : List Kind} {L : List String}

/-- The overlay of all replacements gives back the type. -/
theorem merge_decode (hN : ∃ rest, N = S ++ rest) {x : Ty} {k : Kind} {o : Option Nat} (hk : k.NC) (h : x.WF (N ++ ms) k o) (hl : x.LabIn L) :
    merge L (decode L N) (fun t : Choice S ms => x.subst (apply N.length t)) = x := by
  suffices H : ∀ n, ∀ {x : Ty} {k : Kind} {o : Option Nat}, x.size ≤ n → k.NC → x.WF (N ++ ms) k o → x.LabIn L →
      merge L (decode L N) (fun t : Choice S ms => x.subst (apply N.length t)) = x from H _ (Nat.le_refl _) hk h hl
  clear h hl hk
  intro n
  induction n with
  | zero => intro x _ _ h; exact absurd h (by cases x <;> simp [size])
  | succ n ih =>
    intro x k o hs hk h hl
    -- a constant that was replaced, alone or applied
    have var : ∀ {j : Nat}, j < ms.length → IsVar N.length j x → merge L (decode L N) (fun t : Choice S ms => x.subst (apply N.length t)) = x := fun {j} hj hx => by
      have hc : Cand L N (fun t : Choice S ms => x.subst (apply N.length t)) x := ⟨⟨j, hj, hx⟩, ⟨k, o, hk, h⟩, hl, rfl⟩
      rw [merge_differ _ hc.differ]
      obtain ⟨h₁, h₂⟩ := decode_spec hc
      generalize decode L N _ = y at h₁ h₂
      rcases hc.same h₁ with e | ⟨c, a, a', rfl, rfl, e⟩
      · exact e.symm
      · obtain ⟨_, ⟨k', o', hk', hw'⟩, hl', _⟩ := h₁
        simp only [size] at hs h₂
        have hwa : a.WF (N ++ ms) .ty o := by cases k <;> first | exact h.2 | exact h.elim
        have hwa' : a'.WF (N ++ ms) .ty o' := by cases k' <;> first | exact hw'.2 | exact hw'.elim
        have e₁ := ih (x := a) (by omega) (k := .ty) (by simp) hwa hl
        have e₂ := ih (x := a') (by omega) (k := .ty) (by simp) hwa' hl'
        rw [← e₁, ← e₂]; congr 2; funext t; exact (e t).symm
    cases x with
    | int => exact merge_atom _ trivial
    | bool => exact merge_atom _ trivial
    | nil => exact merge_atom _ trivial
    | bv _ _ => exact merge_atom _ trivial
    | unk _ => cases k <;> exact h.elim
    | con i =>
      have hi : i < (N ++ ms).length := by
        cases k with
        | ty | con _ => exact (List.getElem?_eq_some_iff.mp h).1
        | row _ => obtain ⟨_, h, _⟩ := h; exact (List.getElem?_eq_some_iff.mp h).1
      simp only [List.length_append] at hi
      by_cases h' : i < N.length
      · rw [show (fun t : Choice S ms => (Ty.con i).subst (apply N.length t)) = fun _ => .con i from funext fun t => by simp [subst, apply, h']]; exact merge_atom _ trivial
      · exact var (j := i - N.length) (by omega) (show i = _ by omega)
    | app i a =>
      have hw : Takes (N ++ ms) i a ∧ a.WF (N ++ ms) .ty o := by cases k <;> first | exact h | exact h.elim
      have hi := hw.1.lt
      simp only [List.length_append] at hi
      by_cases h' : i < N.length
      · rw [show (fun t : Choice S ms => (Ty.app i a).subst (apply N.length t)) = fun t => .app i (a.subst (apply N.length t)) from funext fun t => by simp [subst, apply, h', appTy], merge_app,
          ih (by simp only [size] at hs; omega) (by simp) hw.2 hl]
      · exact var (j := i - N.length) (by omega) (show i = _ by omega)
    | lam _ b => cases k <;> first | exact hk.elim | exact h.elim
    | arr a b =>
      simp only [size] at hs
      cases k with
      | ty => simp only [subst, merge_arr]; rw [ih (by omega) (by simp) h.1 hl.1, ih (by omega) (by simp) h.2 hl.2]
      | row _ | con _ => exact h.elim
    | typ a =>
      simp only [size] at hs
      cases k with
      | ty => simp only [subst, merge_typ]; rw [ih (x := a) (k := .ty) (by omega) (by simp) h hl]
      | row _ | con _ => exact h.elim
    | rcd a =>
      simp only [size] at hs
      cases k with
      | ty => simp only [subst, merge_rcd]; rw [ih (x := a) (k := .row []) (by omega) (by simp) h hl]
      | row _ | con _ => exact h.elim
    | cons l a r =>
      simp only [size] at hs
      cases k with
      | row ls =>
        simp only [subst]
        rw [merge_insert _ hl.1 fun t => look_of_WF (subst_WF (apply_repl hN t) h.2.2.1) List.mem_cons_self, ih (by omega) (by simp) h.2.1 hl.2.1, ih (by omega) (by simp) h.2.2.1 hl.2.2,
          insert_above h.2.2.1 h.2.2.2]
      | ty | con _ => exact h.elim

variable {I : Type} [Nonempty I] {φ : (I → Ty) → Ty}

theorem merge_self : ∀ {x : Ty} {k : Kind} {o : Option Nat}, x.WF N k o → x.LabIn L → merge L φ (fun _ => x) = x
  | .int, _, _, _, _ | .bool, _, _, _, _ | .nil, _, _, _, _ | .con _, _, _, _, _ | .bv _ _, _, _, _, _ => merge_atom _ trivial
  | .app c a, .ty, _, h, hl => by rw [merge_app φ c (fun _ => a), merge_self h.2 hl]
  | .lam m a, .con _, _, h, hl => by rw [merge_lam φ m (fun _ => a), merge_self (x := a) h.2 hl]
  | .arr a b, .ty, _, h, hl => by rw [merge_arr φ (fun _ => a) (fun _ => b), merge_self h.1 hl.1, merge_self h.2 hl.2]
  | .typ a, .ty, _, h, hl => by rw [merge_typ φ (fun _ => a), merge_self (x := a) h hl]
  | .rcd a, .ty, _, h, hl => by rw [merge_rcd φ (fun _ => a), merge_self (x := a) h hl]
  | .cons l a r, .row ls, _, h, hl => by
    have := merge_insert φ hl.1 (a := fun _ => a) (r := fun _ => r) fun _ => look_of_WF h.2.2.1 List.mem_cons_self
    rw [insert_above h.2.2.1 h.2.2.2, merge_self h.2.1 hl.2.1, merge_self h.2.2.1 hl.2.2, insert_above h.2.2.1 h.2.2.2] at this; exact this

theorem over_self : ∀ {d : Den}, d.WF N → d.LabIn L → Over L φ (fun _ => d) d
  | .sm t, h, hl => by have := Over.sm (L := L) (φ := φ) (fun _ => t) (f := fun _ => .sm t) fun _ => rfl; rwa [merge_self (x := t) (k := .ty) h hl] at this
  | .tc m b, h, hl => by
    have := Over.tc (L := L) (φ := φ) m (fun _ => b) N (f := fun _ => .tc m b) (fun _ => rfl) (Uni.const trivial h hl); rwa [merge_self (x := b) (k := .ty) h hl] at this
  | .mod r b, h, hl => by
    have := Over.mod (L := L) (φ := φ) (fun _ => r) (fun _ => b) (f := fun _ => .mod r b) (fun _ => rfl) (over_self h.2 hl.2); rwa [merge_self h.1 hl.1] at this
  | .fct s e Γ, h, hl => .fct s e _ hl.1 hl.2.1 (fun _ => rfl) (over_self h.2 hl.2.2)
  | .poly e Γ a, h, hl => .poly e _ _ hl.1 (fun _ => rfl) (over_self h.1 hl.2.1) (over_self h.2 hl.2.2)
  | .nil, _, _ => .nil fun _ => rfl
  | .tail k, _, _ => .tail k fun _ => rfl
  | .bind _ _, h, hl => .bind _ _ (fun _ => rfl) (over_self h.1 hl.1) (over_self h.2 hl.2)
  | .field l _ _, h, hl => .field l _ _ hl.1 (fun _ => rfl) (over_self h.2.1 hl.2.1) (over_self h.2.2 hl.2.2)

/-- The overlay of instances is an instance. -/
theorem merge_fillIn {f : I → Nat → Ty} : ∀ {x : Ty} {k : Kind} {o : Option Nat}, (∀ i, (x.fillIn (f i)).WF N k o) → x.LabIn L →
    merge L φ (fun i => x.fillIn (f i)) = x.fillIn fun j => merge L φ fun i => f i j
  | .int, _, _, _, _ => merge_atom _ trivial
  | .bool, _, _, _, _ => merge_atom _ trivial
  | .nil, _, _, _, _ => merge_atom _ trivial
  | .con _, _, _, _, _ => merge_atom _ trivial
  | .bv _ _, _, _, _, _ => merge_atom _ trivial
  | .unk _, _, _, _, _ => rfl
  | .arr a b, .ty, _, h, hl => by simp only [fillIn, merge_arr]; rw [merge_fillIn (fun i => (h i).1) hl.1, merge_fillIn (fun i => (h i).2) hl.2]
  | .typ a, .ty, _, h, hl => by simp only [fillIn, merge_typ]; rw [merge_fillIn (x := a) (k := .ty) h hl]
  | .rcd a, .ty, _, h, hl => by simp only [fillIn, merge_rcd]; rw [merge_fillIn (x := a) (k := .row []) h hl]
  | .app c a, .ty, _, h, hl => by simp only [fillIn, merge_app]; rw [merge_fillIn (fun i => (h i).2) hl]
  | .lam _ a, .con _, _, h, hl => by simp only [fillIn, merge_lam]; rw [merge_fillIn (x := a) (k := .ty) (fun i => (h i).2) hl]
  | .cons l a r, .row ls, o, h, hl => by
    have hi := fun i => WF_of_insert (show ((r.fillIn (f i)).insert l (a.fillIn (f i))).WF N (.row ls) o from h i)
    simp only [fillIn]
    rw [merge_insert _ hl.1 fun i => look_of_WF (hi i).2.2 List.mem_cons_self, merge_fillIn (fun i => (hi i).2.1) hl.2.1, merge_fillIn (fun i => (hi i).2.2) hl.2.2]
  | .arr _ _, .row _, _, h, _ | .typ _, .row _, _, h, _ | .rcd _, .row _, _, h, _ | .app _ _, .row _, _, h, _ | .lam _ _, .row _, _, h, _ => (h pick).elim
  | .arr _ _, .con _, _, h, _ | .typ _, .con _, _, h, _ | .rcd _, .con _, _, h, _ | .app _ _, .con _, _, h, _ | .lam _ _, .ty, _, h, _ => (h pick).elim
  | .cons l a r, .ty, _, h, _ | .cons l a r, .con _, _, h, _ => by
    exfalso
    have : ∀ x : Ty, ∃ m c y, x.insert l (a.fillIn (f pick)) = .cons m c y := fun x => by
      cases x with
      | cons m c y => by_cases h : l < m <;> simp [Ty.insert, h]
      | _ => simp [Ty.insert]
    obtain ⟨_, _, _, e⟩ := this (r.fillIn (f pick))
    have := h pick; rw [fillIn, e] at this; exact this

/-- **Reading back.** If all replacements of `x` are instances of `y`, then `x` is one. -/
theorem ty_read (hN : ∃ rest, N = S ++ rest) {x y : Ty} {ft : Choice S ms → Nat → Ty} {k : Kind} {o : Option Nat} (hk : k.NC)
    (h : ∀ t : Choice S ms, x.subst (apply N.length t) = y.fillIn (ft t)) (hx : x.WF (N ++ ms) k o) (hxl : x.LabIn L) (hyl : y.LabIn L) :
    x = y.fillIn fun j => merge L (decode L N) fun t => ft t j := by
  have h₁ := merge_decode (L := L) hN hk hx hxl
  rw [funext h] at h₁
  rw [← h₁]
  exact merge_fillIn (N := N) (k := k) (o := o) (fun t => by rw [← h]; exact subst_WF (apply_repl hN t) hx) hyl

theorem den_read (hN : ∃ rest, N = S ++ rest) {ft : Choice S ms → Nat → Ty} : ∀ {d D : Den}, (∀ t : Choice S ms, d.subst (apply N.length t) = D.fillIn (ft t)) →
    d.WF (N ++ ms) → d.LabIn L → D.LabIn L → d = D.fillIn fun j => merge L (decode L N) fun t => ft t j := by
  intro d
  induction d with
  | sm x =>
    intro D h hw hl hl'
    cases D with
    | sm y => exact congrArg Den.sm (ty_read hN (k := .ty) (by simp) (fun t => Den.sm.inj (h t)) hw hl hl')
    | _ => cases h pick
  | tc m x =>
    intro D h hw hl hl'
    cases D with
    | tc m' y =>
      obtain rfl := (Den.tc.inj (h pick)).1
      exact congrArg (Den.tc m) (ty_read hN (k := .ty) (by simp) (fun t => (Den.tc.inj (h t)).2) hw hl hl')
    | _ => cases h pick
  | mod r b ih =>
    intro D h hw hl hl'
    cases D with
    | mod r' b' =>
      have h := fun t => Den.mod.inj (h t)
      simp only [Den.fillIn]; exact congr (congrArg Den.mod (ty_read hN (by simp) (fun t => (h t).1) hw.1 hl.1 hl'.1)) (ih (fun t => (h t).2) hw.2 hl.2 hl'.2)
    | _ => cases h pick
  | fct s e Γ ih =>
    intro D h hw hl hl'
    cases D with
    | fct s' e' Γ' =>
      have h := fun t => Den.fct.inj (h t)
      obtain ⟨rfl, rfl, _⟩ := h pick
      exact congrArg (Den.fct s e) (ih (fun t => (h t).2.2) hw.2 hl.2.2 hl'.2.2)
    | _ => cases h pick
  | poly e Γ a ih ih' =>
    intro D h hw hl hl'
    cases D with
    | poly e' Γ' a' =>
      have h := fun t => Den.poly.inj (h t)
      obtain ⟨rfl, _⟩ := h pick
      simp only [Den.fillIn]; exact congr (congrArg (Den.poly e) (ih (fun t => (h t).2.1) hw.1 hl.2.1 hl'.2.1)) (ih' (fun t => (h t).2.2) hw.2 hl.2.2 hl'.2.2)
    | _ => cases h pick
  | nil =>
    intro D h _ _ _
    cases D with
    | nil => rfl
    | _ => cases h pick
  | tail k =>
    intro D h _ _ _
    cases D with
    | tail k' => have := h pick; cases this; rfl
    | _ => cases h pick
  | bind d Γ ih ih' =>
    intro D h hw hl hl'
    cases D with
    | bind d' Γ' =>
      have h := fun t => Den.bind.inj (h t)
      simp only [Den.fillIn]; exact congr (congrArg Den.bind (ih (fun t => (h t).1) hw.1 hl.1 hl'.1)) (ih' (fun t => (h t).2) hw.2 hl.2 hl'.2)
    | _ => cases h pick
  | field l d b ih ih' =>
    intro D h hw hl hl'
    cases D with
    | field l' d' b' =>
      have h := fun t => Den.field.inj (h t)
      obtain ⟨rfl, _⟩ := h pick
      simp only [Den.fillIn]; exact congr (congrArg (Den.field l) (ih (fun t => (h t).2.1) hw.2.1 hl.2.1 hl'.2.1)) (ih' (fun t => (h t).2.2) hw.2.2 hl.2.2 hl'.2.2)
    | _ => cases h pick

end

section
variable {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty}

theorem merge_WF₃ {K K₂ : List Kind} (hφ : ∀ f k, k.NC → (∀ i, (f i).WF K k) → (φ f).WF (K ++ K₂) k) (f : I → Ty) :
    ∀ k, k.NC → (∀ i, (f i).WF K k) → (merge L φ f).WF (K ++ K₂) k := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro k _ h; rw [merge_atom φ hc]; exact (h pick).weaken _
  | arr a b iha ihb =>
    intro k _ h; rw [merge_arr]
    cases k with
    | ty => exact ⟨iha .ty (by simp) fun i => (h i).1, ihb .ty (by simp) fun i => (h i).2⟩
    | row _ | con _ => exact (h pick).elim
  | typ a ih =>
    intro k _ h; rw [merge_typ]
    cases k with
    | ty => exact ih .ty (by simp) h
    | row _ | con _ => exact (h pick).elim
  | rcd a ih =>
    intro k _ h; rw [merge_rcd]
    cases k with
    | ty => exact ih (.row []) (by simp) h
    | row _ | con _ => exact (h pick).elim
  | app c a ih =>
    intro k _ h; rw [merge_app]
    cases k with
    | ty => exact ⟨Takes.merge (fun c m h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h) fun i => (h i).1, ih .ty (by simp) fun i => (h i).2⟩
    | row _ | con _ => exact (h pick).elim
  | lam _ b _ => intro k hk h; cases k <;> first | exact hk.elim | exact (h pick).elim
  | row l hl f hf iha ihr =>
    intro k _ h; rw [merge_look φ hl hf]
    obtain ⟨ls, rfl⟩ := kind_of_look (h pick) (hf pick)
    have hw := fun i => WF_look (h i) (fld_eq (hf i))
    exact WF_insert (hw pick).1 (iha .ty (by simp) fun i => (hw i).2.1) (ihr (.row (l :: ls)) (by simp) fun i => (hw i).2.2)
  | differ f hd => intro k hk h; rw [merge_differ φ hd]; exact hφ f k hk h

theorem Ty.Cs.imp {C C' : Nat → Prop} (h : ∀ i, C i → C' i) : ∀ {t : Ty}, t.Cs C → t.Cs C'
  | .con i, h' => h i h'
  | .arr _ _, h' => ⟨imp h h'.1, imp h h'.2⟩
  | .typ a, h' => imp (t := a) h h'
  | .rcd a, h' => imp (t := a) h h'
  | .cons _ _ _, h' => ⟨imp h h'.1, imp h h'.2⟩
  | .app c _, h' => ⟨h c h'.1, imp h h'.2⟩
  | .lam _ a, h' => imp (t := a) h h'
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

theorem merge_cs₂ {C C' : Nat → Prop} (hC : ∀ i, C i → C' i) (hφ : ∀ f, (∀ i, (f i).Cs C) → (φ f).Cs C') (f : I → Ty) : (∀ i, (f i).Cs C) → (merge L φ f).Cs C' := by
  induction f using family_induct (L := L) with
  | x_1 => infer_instance
  | atom c hc => intro h; rw [merge_atom φ hc]; exact (h pick).imp hC
  | arr a b iha ihb => intro h; rw [merge_arr]; exact ⟨iha fun i => (h i).1, ihb fun i => (h i).2⟩
  | typ a ih => intro h; rw [merge_typ]; exact ih h
  | rcd a ih => intro h; rw [merge_rcd]; exact ih h
  | app c a ih => intro h; rw [merge_app]; exact ⟨hC _ (h pick).1, ih fun i => (h i).2⟩
  | lam _ a ih => intro h; rw [merge_lam]; exact ih h
  | row l hl f hf iha ihr =>
    intro h; rw [merge_look φ hl hf]
    exact cs_insert.mpr ⟨iha fun i => cs_look (h i) (fld_eq (hf i)), ihr fun i => cs_without (h i)⟩
  | differ f hd => intro h; rw [merge_differ φ hd]; exact hφ f h

end

theorem Over.wf₂ {I : Type} [Nonempty I] {L : List String} {φ : (I → Ty) → Ty} {K K₂ : List Kind}
    (hφ : ∀ f k, k.In L → (∀ i, (f i).WF K k) → (merge L φ f).WF K₂ k)
    (hφu : ∀ (o : Option Nat) f k, Uni L K o f k → (merge L φ f).WF K₂ k o) {f : I → Den} {d : Den} (h : Over L φ f d) : (∀ i, (f i).WF K) → d.WF K₂ := by
  induction h with
  | sm t h => intro hw; exact hφ t .ty (by simp [Kind.In]) fun i => by have := hw i; rwa [h i] at this
  | tc m b K₀ h hu => intro hw; exact hφu _ b .ty (hu.scope fun i => by have := hw i; rwa [h i] at this)
  | mod r b h hb ih =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact ⟨hφ r _ hb.labels.2 fun i => by have := (hw i).1; rwa [hb.labels.1 i] at this, ih fun i => (hw i).2⟩
  | fct s e Γ hs he h _ ih => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                              exact ⟨(hw pick).1, ih fun i => (hw i).2⟩
  | poly e Γ a he h _ _ ih iha => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                                  exact ⟨ih fun i => (hw i).1, iha fun i => (hw i).2⟩
  | nil h | tail _ h => exact fun _ => trivial
  | bind d Γ h _ _ ihd ihΓ => intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
                              exact ⟨ihd fun i => (hw i).1, ihΓ fun i => (hw i).2⟩
  | field l d b hl h _ hb ihd ihb =>
    intro hw; have hw := fun i => by have := hw i; rw [h i] at this; exact this
    exact ⟨by have := (hw pick).1; rwa [hb.labels.1 pick] at this, ihd fun i => (hw i).2.1, ihb fun i => (hw i).2.2⟩

/-! ## Signatures -/

/-- The part of a signature after `S →`: new abstract types, open types, and a result that may mention all of them. Open type `j` has a kind `us[j].2`, and may
depend on the constants in scope at the call, and on the first `us[j].1` of the parameters and new types. -/
structure FunSig where
  news : List Kind
  us : List (Nat × Kind)
  res : Den

/-- `b` is a result of the signature, found with `k` constants in scope, at a call with constants `K₂`. The parameters are not filled in yet. -/
def FunSig.Inst (σ : FunSig) (k : Nat) (K₂ ps ns : List Kind) (b : Den) : Prop :=
  ns = σ.news ∧ ∃ f : Nat → Ty, (∀ j n κ, σ.us[j]? = some (n, κ) → (f j).WF (K₂ ++ ps ++ ns) κ ∧ (f j).Below (K₂.length + n)) ∧
    (∀ j, σ.us.length ≤ j → f j = .nil) ∧ b = (σ.res.subst (lift k (K₂.length - k))).fillIn f

/-- `b` is a type of the body of a functor. -/
def Body (s : SigF) (e : ExpF) (Γ : Den) (K : List Kind) (ns : List Kind) (b : Den) : Prop :=
  ∃ p, SelfF s K Γ p ∧ Typing.has e (K ++ s.kinds) (.bind p Γ) ns b

section
variable {K ms ps n : List Kind}

/-- From `K, ps, n, ms` to `K, ms, ps, n`, and back -/
def toCall (k m q i : Nat) : Nat := if i < k then i else if i < k + q then i + m else i - q
def toDef (k m q i : Nat) : Nat := if i < k then i else if i < k + m then i + q else i - m

theorem toDef_toCall {k m q i : Nat} (h : i < k + q + m) : toDef k m q (toCall k m q i) = i := by
  unfold toDef toCall; split <;> (try split) <;> (try split) <;> (try split) <;> omega
theorem toCall_toDef {k m q i : Nat} (h : i < k + m + q) : toCall k m q (toDef k m q i) = i := by
  unfold toDef toCall; split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem toCall_repl : Repl (K ++ ps ++ n ++ ms) (K ++ ms ++ ps ++ n) (ren (toCall K.length ms.length (ps ++ n).length)) := by
  intro i k hi
  refine con_WF ?_
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hl₁ : (ps ++ n).length = ps.length + n.length := List.length_append
  have hl₂ : (ms ++ (ps ++ n)).length = ms.length + (ps.length + n.length) := by simp
  have hl₃ : ((ps ++ n) ++ ms).length = ps.length + n.length + ms.length := by simp; omega
  simp only [List.length_append] at hlt
  have e₁ : K ++ ps ++ n ++ ms = K ++ ((ps ++ n) ++ ms) := by simp
  have e₂ : K ++ ms ++ ps ++ n = K ++ (ms ++ (ps ++ n)) := by simp
  rw [e₁] at hi; rw [e₂]
  unfold toCall
  split
  · next h => rw [List.getElem?_append_left h] at hi ⊢; exact hi
  · next h =>
    rw [List.getElem?_append_right (by omega)] at hi
    split
    · next h' =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← hi]; congr 1; omega
    · next h' =>
      rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), ← hi]; congr 1; omega

theorem toDef_repl : Repl (K ++ ms ++ ps ++ n) (K ++ ps ++ n ++ ms) (ren (toDef K.length ms.length (ps ++ n).length)) := by
  intro i k hi
  refine con_WF ?_
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  have hl₁ : (ps ++ n).length = ps.length + n.length := List.length_append
  have hl₂ : (ms ++ (ps ++ n)).length = ms.length + (ps.length + n.length) := by simp
  have hl₃ : ((ps ++ n) ++ ms).length = ps.length + n.length + ms.length := by simp; omega
  simp only [List.length_append] at hlt
  have e₁ : K ++ ps ++ n ++ ms = K ++ ((ps ++ n) ++ ms) := by simp
  have e₂ : K ++ ms ++ ps ++ n = K ++ (ms ++ (ps ++ n)) := by simp
  rw [e₂] at hi; rw [e₁]
  unfold toDef
  split
  · next h => rw [List.getElem?_append_left h] at hi ⊢; exact hi
  · next h =>
    rw [List.getElem?_append_right (by omega)] at hi
    split
    · next h' =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), ← hi]; congr 1; omega
    · next h' =>
      rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega), ← hi]; congr 1; omega

end

theorem Ty.Cs.and {C C' C'' : Nat → Prop} (h : ∀ i, C i → C' i → C'' i) : ∀ {t : Ty}, t.Cs C → t.Cs C' → t.Cs C''
  | .con i, h₁, h₂ => h i h₁ h₂
  | .arr _ _, h₁, h₂ => ⟨Cs.and h h₁.1 h₂.1, Cs.and h h₁.2 h₂.2⟩
  | .typ a, h₁, h₂ => Cs.and (t := a) h h₁ h₂
  | .rcd a, h₁, h₂ => Cs.and (t := a) h h₁ h₂
  | .cons _ _ _, h₁, h₂ => ⟨Cs.and h h₁.1 h₂.1, Cs.and h h₁.2 h₂.2⟩
  | .app c _, h₁, h₂ => ⟨h c h₁.1 h₂.1, Cs.and h h₁.2 h₂.2⟩
  | .lam _ a, h₁, h₂ => Cs.and (t := a) h h₁ h₂
  | .int, _, _ | .bool, _, _ | .nil, _, _ | .unk _, _, _ | .bv _ _, _, _ => trivial

open Classical in
/-- **Principal signatures.** A functor definition that has a type, with constants `K` in scope, has one signature such that, in every later scope, the types of its body
are exactly the results of the signature. -/
theorem principal_signature {s : SigF} {e : ExpF} {Γ : Den} {K : List Kind} (hs : s.WF) (hΓ : Γ.WF K) (h₀ : ∃ ns b, Body s e Γ K ns b) :
    ∃ σ : FunSig, ∀ ms ns b, Body s e Γ (K ++ ms) ns b ↔ σ.Inst K.length (K ++ ms) s.kinds ns b := by
  obtain ⟨ns₀, b₀, h₀⟩ := h₀
  let I := { q : List Kind × Den // Body s e Γ K q.1 q.2 }
  haveI : Nonempty I := ⟨⟨(ns₀, b₀), h₀⟩⟩
  let L := s.collect ++ (e.collect ++ Γ.labs)
  have hsL : s.All L := SigF.all_of fun l hl => List.mem_append_left _ hl
  have heL : e.All L := ExpF.all_of fun l hl => List.mem_append_right _ (List.mem_append_left _ hl)
  have hΓL : Γ.LabIn L := Den.labIn_of fun l hl => List.mem_append_right _ (List.mem_append_right _ hl)
  obtain ⟨p, hp⟩ := ch fun i : I => i.2
  have hwp : ∀ i, (p i).WF (K ++ s.kinds) := fun i => (hp i).1.choose_spec.2.2
  -- the overlay of all types of the body, where the functor is defined
  let φ₀ : (I → Ty) → Ty := fun f => f pick
  have hv₀ : ∀ K', Valid L φ₀ K' := fun K' => ⟨Nat.zero_le _, fun f k _ h => h pick, fun f n _ h => h pick⟩
  have hΓ₀ : Over L φ₀ (fun _ => Γ) Γ := over_self hΓ hΓL
  obtain ⟨p₀, hp₀, _⟩ := selfC hsL hs (hv₀ K) hΓ₀ (fun _ => hΓ) (hv₀ _) (Agree.refl _ _) (.tail false fun _ => rfl) (fun _ => trivial) fun i => (hp i).1
  obtain ⟨n, hn, hw, h₁⟩ := typing_merges L I e (K ++ s.kinds) φ₀ (fun i => .bind (p i) Γ) _ 0 heL (hv₀ _) (.bind _ _ (fun _ => rfl) hp₀ hΓ₀)
    (fun i => ⟨hwp i, hΓ.weaken _⟩) (fun i => i.1.1) (fun i => i.1.2) fun i => (hp i).2
  obtain ⟨D₀, hD₀, _⟩ := h₁ φ₀ (hv₀ _) (Agree.refl _ _)
  obtain ⟨F, hF, hfill⟩ := hD₀.questions hw
  have hc : ∀ g : I → Ty, ∃ c : Nat × Kind, g ∈ F → (∀ i, (g i).WF (K ++ s.kinds ++ n) c.2 ∧ (g i).Below c.1) ∧
      (∀ m, (∀ i, (g i).Below m) → c.1 ≤ m) ∧ ∀ (k : Kind), k.In L → (∀ i, (g i).WF (K ++ s.kinds ++ n) k) → ∀ (K' : List Kind) (t : Ty), t.WF K' c.2 → t.WF K' k := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨c, hc⟩ := common (L := L) g (hF g hg); exact ⟨c, fun _ => hc⟩
    · exact ⟨(0, .ty), fun h => absurd h hg⟩
  let q : (I → Ty) → Nat × Kind := fun g => (hc g).choose
  have hq := fun g => (hc g).choose_spec
  have hqc : ∀ g ∈ F, (q g).2.NC := fun g hg => by
    obtain ⟨k, hk, hw⟩ := hF g hg
    cases h : (q g).2 with
    | ty | row _ => trivial
    | con m =>
    have := (hq g hg).2.2 k hk hw [.con m] (.con 0) (by rw [show (hc g).choose.2 = _ from h]; rfl)
    cases k with
    | con _ => exact hk.elim
    | ty => cases this
    | row _ => obtain ⟨_, h, _⟩ := this; simp at h
  have hj : ∀ g : I → Ty, ∃ j, g ∈ F → F[j]? = some g := fun g => by
    by_cases hg : g ∈ F
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hg; exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => absurd h hg⟩
  let u : (I → Ty) → Ty := fun g => .unk (hj g).choose
  have hu : ∀ g, ∃ j, u g = .unk j := fun g => ⟨_, rfl⟩
  obtain ⟨D, hD⟩ := hD₀.change u
  let N := K ++ s.kinds ++ n
  have hN : N.length = K.length + (s.kinds ++ n).length := by simp [N]
  have hDC : D.Cs (· < N.length) := hD.cs (fun f _ => by show Ty.Cs _ (.unk _); trivial) fun i => Den.cs_of_WF (hw i)
  refine ⟨⟨n, F.map fun g => ((q g).1 - K.length, (q g).2), D⟩, fun ms ns b => ?_⟩
  let k := K.length; let m := ms.length; let w := (s.kinds ++ n).length
  have hDlift : D.subst (lift K.length ((K ++ ms).length - K.length)) = D.subst (ren (toCall k m w)) := by
    refine Den.subst_congr_cs (fun i hi => ?_) hDC
    rw [hN] at hi
    simp only [lift, ren, toCall, List.length_append, Nat.add_sub_cancel_left]
    by_cases h : i < K.length
    · simp [k, h]
    · simp only [k, m, w, h, ite_false, show i < K.length + (s.kinds ++ n).length from hi, ite_true]
  constructor
  · -- a type of the body in a later scope is a result of the signature
    rintro ⟨p', hself, hty⟩
    have hwp' : p'.WF (K ++ ms ++ s.kinds) := hself.choose_spec.2.2
    have hwb := typing_WF hty ⟨hwp', (hΓ.weaken _).weaken _⟩
    -- all replacements of `ms` by types over `K`
    let s₁ : Choice K ms → Nat → Ty := fun t => apply K.length t
    have hs₁ : ∀ t : Choice K ms, Repl (K ++ ms) K (s₁ t) := fun t => apply_repl (N := K) ⟨[], by simp⟩ t
    have hΓs : ∀ t, Γ.subst (s₁ t) = Γ := fun t => Den.subst_id (K := K) (fun i hi => by simp [s₁, apply, hi]) hΓ
    have mem : ∀ t : Choice K ms, Body s e Γ K ns (b.subst (up (K ++ ms ++ s.kinds).length (K ++ s.kinds).length (up (K ++ ms).length K.length (s₁ t)))) := fun t => by
      have h₂ := SelfF_subst (hs₁ t) (hΓ.weaken ms) hs (β := .tail false) trivial hself
      have h₃ := typing_subst hty ((hs₁ t).up s.kinds) ⟨hwp', (hΓ.weaken _).weaken _⟩
      rw [hΓs] at h₂
      rw [Den.subst, Den.subst_congr up_old (hΓ.weaken ms), hΓs] at h₃
      exact ⟨_, h₂, h₃⟩
    obtain rfl : ns = n := hn ⟨(ns, _), mem pick⟩
    refine ⟨rfl, ?_⟩
    let bd := b.subst (ren (toDef k m w))
    have hwbd : bd.WF (N ++ ms) := Den.subst_WF toDef_repl hwb
    have hKN : ∃ rest, N = K ++ rest := ⟨s.kinds ++ ns, by simp [N]⟩
    have hmem : ∀ t : Choice K ms, bd.subst (apply N.length t) = b.subst (up (K ++ ms ++ s.kinds).length (K ++ s.kinds).length (up (K ++ ms).length K.length (s₁ t))) := fun t => by
      rw [Den.subst_subst toDef_repl (apply_repl hKN t) hwb]
      refine Den.subst_congr (fun i hi => ?_) hwb
      simp only [List.length_append] at hi
      show apply N.length t (toDef k m w i) = _
      have hl : (s.kinds ++ ns).length = s.kinds.length + ns.length := List.length_append
      by_cases h₁ : i < K.length
      · simp only [apply, toDef, up, s₁, hN, List.length_append, k, m, w, h₁, ite_true, show i < K.length + (s.kinds.length + ns.length) by omega,
          show i < K.length + ms.length + s.kinds.length by omega, show i < K.length + ms.length by omega]
      · by_cases h₂ : i < K.length + ms.length
        · simp only [apply, toDef, up, s₁, hN, List.length_append, k, m, w, h₁, h₂, ite_true, ite_false,
            show ¬ i + (s.kinds.length + ns.length) < K.length + (s.kinds.length + ns.length) by omega, show i < K.length + ms.length + s.kinds.length by omega]
          exact congrArg t.1 (by omega)
        · by_cases h₃ : i < K.length + ms.length + s.kinds.length
          · simp only [apply, toDef, up, s₁, hN, List.length_append, k, m, w, h₁, h₂, h₃, ite_true, ite_false, show i - ms.length < K.length + (s.kinds.length + ns.length) by omega]
            congr 1; omega
          · simp only [apply, toDef, up, s₁, hN, List.length_append, k, m, w, h₁, h₂, h₃, ite_true, ite_false, show i - ms.length < K.length + (s.kinds.length + ns.length) by omega]
            congr 1; omega
    let it : Choice K ms → I := fun t => ⟨(ns, bd.subst (apply N.length t)), by rw [hmem]; exact mem t⟩
    let ft : Choice K ms → Nat → Ty := fun t j => match F[j]? with | some g => g (it t) | none => .nil
    have hft : ∀ t, bd.subst (apply N.length t) = D.fillIn (ft t) := fun t =>
      (Over.proj (it t) (hfill u (ft t) (fun f => f (it t)) hu (fun g hg => by
        show (match F[(hj g).choose]? with | some g => g (it t) | none => .nil) = g (it t); rw [(hj g).choose_spec hg]) D hD) hw).symm
    let L' := bd.labs ++ D.labs
    let f' : Nat → Ty := fun j => merge L' (decode L' N) fun t => ft t j
    have eq : bd = D.fillIn f' := by
      exact den_read (S := K) (L := L') hKN hft hwbd (Den.labIn_of fun l hl => List.mem_append_left _ hl) (Den.labIn_of fun l hl => List.mem_append_right _ hl)
    have hb : b = (D.subst (ren (toCall k m w))).fillIn fun j => (f' j).subst (ren (toCall k m w)) := by
      rw [← Den.fillIn_ren (K := N ++ ms) _ (by rw [← eq]; exact hwbd), ← eq, Den.subst_subst toDef_repl toCall_repl hwb]
      refine (Den.subst_id (fun i hi => ?_) hwb).symm
      simp only [List.length_append] at hi
      show Ty.con _ = _; rw [toCall_toDef (by simp only [k, m, w, List.length_append]; omega)]
    refine ⟨_, fun j c κ hjc => ?_, fun j hjl => ?_, by rw [hDlift]; exact hb⟩
    · rw [List.getElem?_map] at hjc
      cases hg : F[j]? with
      | none => rw [hg] at hjc; cases hjc
      | some g =>
        rw [hg] at hjc; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hjc
        obtain ⟨rfl, rfl⟩ := hjc
        have hgF := List.mem_of_getElem? hg
        have hgi := (hq g hgF).1
        have hfj : ∀ t, ft t j = g (it t) := fun t => by simp only [ft, hg]
        have hwf : (f' j).WF (N ++ ms) (q g).2 :=
          merge_WF₃ (fun g κ hκ h => decode_WF g κ hκ h) _ _ (hqc g hgF) fun t => by rw [hfj]; exact (hgi (it t)).1
        refine ⟨Ty.subst_WF toCall_repl hwf, ?_⟩
        have hcs : (f' j).Cs fun c => c < (q g).1 ∨ (N.length ≤ c ∧ c < N.length + ms.length) :=
          merge_cs₂ (fun _ => .inl) (fun g h => decode_cs g h) _ fun t => by rw [hfj]; exact cs_of_below (hgi (it t)).2
        refine below_of_cs (cs_ren (fun c hc => ?_) hcs)
        have hcl : (q g).1 ≤ N.length := (hq g hgF).2.1 _ fun i => below_of_WF (hgi i).1
        simp only [toCall, List.length_append, k, m, w] at *
        split <;> (try split) <;> omega
    · have : F[j]? = none := List.getElem?_eq_none (by simpa using hjl)
      show (merge L' (decode L' N) fun t => ft t j).subst _ = _
      rw [show (fun t => ft t j) = fun _ => .nil from funext fun t => by simp only [ft, this], merge_atom _ (c := .nil) trivial]; rfl
  · -- a result of the signature is a type of the body
    rintro ⟨hns, f, hf, hf₀, rfl⟩
    simp only at hns
    subst hns
    let K₂ := K ++ ms
    -- the types of the body where the functor is defined, in the later scope
    have hcon : Repl K K₂ (fun i => .con i) := fun i k hi => con_WF (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
    have hΓc : Γ.subst (fun i => .con i) = Γ := Den.subst_id (K := K) (fun _ _ => rfl) hΓ
    let p₂ : I → Den := fun i => (p i).subst (up K.length K₂.length fun i => .con i)
    have hp₂ : ∀ i, SelfF s K₂ Γ (p₂ i) := fun i => by have := SelfF_subst hcon hΓ hs (β := .tail false) trivial (hp i).1; rwa [hΓc] at this
    have hwp₂ : ∀ i, (p₂ i).WF (K₂ ++ s.kinds) := fun i => (hp₂ i).choose_spec.2.2
    have hl : (s.kinds ++ ns).length = s.kinds.length + ns.length := List.length_append
    have hb₂ : ∀ i : I, Typing.has e (K₂ ++ s.kinds) (.bind (p₂ i) Γ) i.1.1 (i.1.2.subst (ren (toCall k m w))) := fun i => by
      have h₃ := typing_subst (hp i).2 (hcon.up s.kinds) ⟨hwp i, hΓ.weaken _⟩
      rw [Den.subst, Den.subst_congr up_old hΓ, hΓc] at h₃
      have : i.1.2.subst (up (K ++ s.kinds).length (K₂ ++ s.kinds).length (up K.length K₂.length fun i => .con i)) = i.1.2.subst (ren (toCall k m w)) := by
        refine Den.subst_congr (fun c hc => ?_) (hw i)
        simp only [List.length_append] at hc
        simp only [up, ren, toCall, K₂, List.length_append, k, m, w]
        split <;> split <;> (try split) <;> first | rfl | omega | (congr 1; omega)
      rwa [this] at h₃
    -- the answer for a family: the instance's, if it is one of the open types
    let back : (I → Ty) → I → Ty := fun g i => (g i).subst (ren (toDef k m w))
    let φ : (I → Ty) → Ty := fun g => if back g ∈ F then f (hj (back g)).choose else g pick
    have hf' : ∀ g ∈ F, (f (hj g).choose).WF (K₂ ++ s.kinds ++ ns) (q g).2 ∧ (f (hj g).choose).Below (K₂.length + ((q g).1 - K.length)) := fun g hg =>
      hf _ _ _ (by rw [List.getElem?_map, (hj g).choose_spec hg]; rfl)
    have below : ∀ g ∈ F, ∀ i, (g i).Below N.length := fun g hg i => below_of_WF ((hq g hg).1 i).1
    have hwfφ : ∀ (g : I → Ty) κ, κ.In L → (∀ i, (g i).WF (K₂ ++ s.kinds ++ ns) κ) → (φ g).WF (K₂ ++ s.kinds ++ ns) κ := fun g κ hκ h => by
      show (ite _ _ _ : Ty).WF _ _
      split
      · next hg => exact (hq _ hg).2.2 κ hκ (fun i => (Ty.subst_WF toDef_repl (h i)).strengthen (below _ hg i)) _ _ (hf' _ hg).1
      · exact h pick
    have hvφ : Valid L φ (K₂ ++ s.kinds ++ ns) K₂.length := by
      refine ⟨by simp only [List.length_append]; omega, hwfφ, fun g c hc h => ?_⟩
      show (ite _ _ _ : Ty).Below _
      split
      · next hg =>
        have hle : (q (back g)).1 ≤ c - ms.length := by
          refine (hq _ hg).2.1 _ fun i => below_of_cs ?_
          have h₁ := cs_ren (C' := fun x => ∃ y, y < c ∧ x = toDef k m w y) (r := toDef k m w) (fun y hy => ⟨y, hy, rfl⟩) (cs_of_below (h i))
          refine Ty.Cs.and (fun x hx hx' => ?_) h₁ (cs_of_below (below _ hg i))
          obtain ⟨y, hy, rfl⟩ := hx
          simp only [hN, toDef, k, m, w, K₂, List.length_append] at *
          split at hx' <;> split <;> (try split) <;> (try split at hx') <;> omega
        refine (hf' _ hg).2.mono ?_
        simp only [K₂, List.length_append] at *; omega
      · exact h pick
    have hbase : K₂.length ≤ (K₂ ++ s.kinds).length := by simp
    have hv₂ := hvφ.prefix hbase
    have hΓ' : Over L φ (fun _ => Γ) Γ := over_self hΓ hΓL
    obtain ⟨p', hp', hself'⟩ := selfC hsL hs (hv₂.prefix (Nat.le_refl _)) hΓ' (fun _ => hΓ.weaken ms) hv₂ (Agree.refl _ _) (.tail false fun _ => rfl) (fun _ => trivial) hp₂
    obtain ⟨n', hn', _, h₂⟩ := typing_merges L I e (K₂ ++ s.kinds) φ (fun i => .bind (p₂ i) Γ) _ K₂.length heL hv₂ (.bind _ _ (fun _ => rfl) hp' hΓ')
      (fun i => ⟨hwp₂ i, (hΓ.weaken _).weaken _⟩) (fun i => i.1.1) _ hb₂
    obtain rfl : n' = ns := (hn' pick).symm.trans (hn pick)
    obtain ⟨d', hd', hty⟩ := h₂ φ hvφ (Agree.refl _ _)
    -- the overlay is the instance
    let s₂ : Nat → Ty := fun j => (f j).subst (ren (toDef k m w))
    let ψ : (I → Ty) → Ty := fun g => if g ∈ F then s₂ (hj g).choose else g pick
    have hψ : Over L ψ (fun i : I => i.1.2) (D.fillIn s₂) := hfill u s₂ ψ hu (fun g hg => by show s₂ _ = ite _ _ _; rw [ite_eq_left hg]) D hD
    have hinv : ∀ i, i < N.length → toDef k m w (toCall k m w i) = i := fun i hi => toDef_toCall (by rw [hN] at hi; simp only [k, w]; omega)
    have hinv' : ∀ i, i < (K₂ ++ s.kinds ++ n').length → toCall k m w (toDef k m w i) = i := fun i hi =>
      toCall_toDef (by simp only [K₂, List.length_append] at hi; simp only [k, m, w, hl]; omega)
    have hφψ : ∀ (g : I → Ty) κ, (∀ i, (g i).WF N κ) → φ (fun i => (g i).subst (ren (toCall k m w))) = (ψ g).subst (ren (toCall k m w)) := fun g κ h => by
      have e : back (fun i => (g i).subst (ren (toCall k m w))) = g := funext fun i => ren_back hinv (h i)
      simp only [φ, ψ, e]
      split
      · next hg => exact (ren_back hinv' (hf' g hg).1).symm
      · rfl
    have hψw : ∀ (o : Option Nat) (g : I → Ty) κ, Uni L N o g κ → (merge L ψ g).WF (N ++ ms) κ o := fun o g κ h =>
      merge_uni₂ (K := N) (fun g κ hκ h => by
        show (ite _ _ _ : Ty).WF _ _
        split
        · next hg => exact Ty.subst_WF toDef_repl ((hq g hg).2.2 κ hκ h _ _ (hf' g hg).1)
        · exact (h pick).weaken ms) (fun c κ _ _ h => h.weaken ms) (fun c _ hc => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc) h
    have hover := hψ.ren hinv (by have := toCall_repl (K := K) (ms := ms) (ps := s.kinds) (n := n'); exact fun i k hi => this i k (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)) hφψ hψw hw
    have hres : (D.fillIn s₂).subst (ren (toCall k m w)) = (D.subst (ren (toCall k m w))).fillIn f := by
      have hwD : (D.fillIn s₂).WF (N ++ ms) := by
        have : ∀ {d : Den}, Over L ψ (fun i : I => i.1.2) d → d.WF (N ++ ms) := fun h => h.wf₂ (fun g κ hκ h => merge_WF₂ (K := N) (fun g κ hκ h => by
          show (ite _ _ _ : Ty).WF _ _
          split
          · next hg => exact Ty.subst_WF toDef_repl ((hq g hg).2.2 κ hκ h _ _ (hf' g hg).1)
          · exact (h pick).weaken ms) (fun c κ _ _ h => (h pick).weaken ms) (fun c _ hc => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc) g κ hκ h) hψw hw
        exact this hψ
      rw [Den.fillIn_ren _ hwD]
      congr 1; funext j
      show ((f j).subst _).subst _ = f j
      cases hg : F[j]? with
      | none => rw [hf₀ j (by simpa using List.getElem?_eq_none_iff.mp hg)]; rfl
      | some g =>
        have := (hf j ((q g).1 - K.length) (q g).2 (by simp only [List.getElem?_map, hg, Option.map_some])).1
        exact ren_back hinv' this
    rw [hDlift, ← hres, hover.eq hd']
    exact ⟨p', hself', hty⟩

/-- **Calls by signature.** Checking a call against the signature gives the same results as typing the body again. Not for a large rest, where the body is
typed for the fields that the argument has. -/
theorem call_signature {s : SigF} (hl : s.isLarge = false) {e : ExpF} {Γ : Den} {K : List Kind} (hΓ : Γ.WF K) (h : ∃ d, Typing.has (.fn s e) K Γ [] d) :
    ∃ σ : FunSig, ∀ ms a ns d, Call Typing (.fct s e Γ) (K ++ ms) a ns d ↔
      ∃ own b, Typing.mat s (K ++ ms) Γ a own ∧ σ.Inst K.length (K ++ ms) s.kinds ns b ∧ d = b.subst (fill (K ++ ms).length s.kinds.length own) := by
  obtain ⟨d, h⟩ := h
  obtain ⟨_, _, hs, p, ms, b, h₁, h₂⟩ := typing_elim.1 _ _ _ _ _ h
  obtain ⟨σ, hσ⟩ := principal_signature hs hΓ ⟨ms, b, p, h₁, h₂⟩
  refine ⟨σ, fun ms a ns d => ⟨?_, ?_⟩⟩
  · rw [call_small hl]; rintro ⟨own, p, b, h₁, h₂, h₃, rfl⟩
    exact ⟨own, b, h₁, (hσ ms ns b).mp ⟨p, h₂, h₃⟩, rfl⟩
  · rintro ⟨own, b, h₁, h₂, rfl⟩
    obtain ⟨p, h₃, h₄⟩ := (hσ ms ns b).mpr h₂
    exact (call_small hl).mpr ⟨own, p, b, h₁, h₃, h₄, rfl⟩

/-! ## Example: `id id` next to an abstract type

The body `{f = (fun x => x) (fun x => x)}` in the scope of an abstract type of the parameter: the signature has one open type, which may be that type. -/

private def idF : ExpF := .lam (.var 0)
private def sigTF : SigF := .base sigT
/-- `fun (X : {type t; v : t}) => (fun x => x) (fun x => x)` -/
private def openId : ExpF := .fn sigTF (.app idF idF)

private theorem idF_ty {K : List Kind} {Γ : Den} {a : Ty} (h : a.WF K .ty) : HasDen idF K Γ [] (.sm (.arr a a)) :=
  has_intro ⟨rfl, a, a, [], rfl, h, has_intro ⟨rfl, _, rfl, .inr ⟨fun _ _ _ h => (by cases h), rfl⟩⟩, h⟩

/-- It has the type `a -> a` for every `a` in the scope of the body, so also for the parameter's own type `t`, which is not in scope where the functor is defined. -/
theorem openId_body {a : Ty} (h : a.WF [.ty] .ty) : Body sigTF (.app idF idF) .nil [] [] (.sm (.arr a a)) := by
  refine ⟨.sm (.rcd (.cons "t" (.typ (.con 0)) (.cons "v" (.con 0) .nil))), ?_, ?_⟩
  · refine ⟨_, ⟨.cons "v" (.con 0) .nil, ⟨.con 0, .nil, rfl, rfl, rfl⟩, ?_⟩, .inl ⟨rfl, rfl⟩, ?_⟩
    · simp [sigTF, SigF.sig, sigT, Sig.typeFields, Ty.insert, show "t" < "v" by decide]
    · exact ⟨by simp, rfl, ⟨by decide, rfl, trivial, trivial⟩, show "t" < "v" by decide⟩
  · exact has_intro (.inl ⟨rfl, .arr a a, .arr a a, [], [], rfl, idF_ty (a := .arr a a) ⟨h, h⟩, ⟨⟨h, h⟩, ⟨h, h⟩⟩, idF_ty h⟩)

example : ∃ σ : FunSig, ∀ ms ns b, Body sigTF (.app idF idF) .nil ([] ++ ms) ns b ↔ σ.Inst 0 ([] ++ ms) sigTF.kinds ns b :=
  principal_signature ⟨by decide, by decide, by simp [sigTF, SigF.funLabels], by simp [sigTF, SigF.sig, sigT]⟩ trivial ⟨[], _, openId_body (a := .con 0) rfl⟩

end OneML.Principal
