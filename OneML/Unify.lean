import OneML.FunctorsSig

/-!
# Solving equations between types with unknowns

`solve` returns the most general solution of a list of equations, or a proof that there is none. Unknowns stand for types or rows. Each has a scope, the
constants that it may mention, and a kind; for a row the kind has labels that it lacks. Records are equal up to the order of fields.

No unknowns are made during solving. When `ρ = l : a, …` is learned, `ρ` becomes `l : a, ρ`, where the new `ρ` lacks `l`; and scopes shrink in place.
-/

namespace OneML.Principal

open Ty

/-- Scope and kind of each unknown -/
abbrev Unks := Nat → List Kind × Kind

/-- What `κ'` asks for, `κ` asks for as well. -/
def Kind.Le : Kind → Kind → Prop
  | .ty, .ty => True
  | .row ls, .row ls' => ∀ l ∈ ls, l ∈ ls'
  | .con m, .con m' => m = m'
  | _, _ => False

theorem WF.le {K : List Kind} {t : Ty} : ∀ {κ κ' : Kind}, κ.Le κ' → t.WF K κ' → t.WF K κ
  | .ty, .ty, _, h => h
  | .con _, .con _, h', h => by cases h'; exact h
  | .row _, .row _, h', h => h.mono_row h'

/-- Well-kinded types with unknowns. The order of fields does not matter. -/
def PWF (U : Unks) (K : List Kind) (t : Ty) (κ : Kind) (o : Option Nat := none) : Prop :=
  match t, κ with
  | .int, .ty | .bool, .ty => True
  | .con i, .ty => K[i]? = some .ty
  | .con i, .row ls => ∃ ls', K[i]? = some (.row ls') ∧ ∀ l ∈ ls, l ∈ ls'
  | .con i, .con m => K[i]? = some (.con m)
  | .unk i, κ => (U i).1 <+: K ∧ κ.Le (U i).2
  | .arr a b, .ty => PWF U K a .ty o ∧ PWF U K b .ty o
  | .typ a, .ty => PWF U K a .ty o
  | .rcd r, .ty => PWF U K r (.row []) o
  | .nil, .row _ => True
  | .cons l a r, .row ls => l ∉ ls ∧ PWF U K a .ty o ∧ PWF U K r (.row (l :: ls)) o
  | .app c a, .ty => Takes K c a ∧ PWF U K a .ty o
  | .lam m b, .con m' => m = m' ∧ PWF U K b .ty (some m)
  | .bv m i, .ty => o = some m ∧ i ≤ m
  | _, _ => False

/-- A solution gives each unknown a type in its scope, of its kind. -/
def Sol (U : Unks) (θ : Nat → Ty) : Prop := ∀ i, (θ i).WF (U i).1 (U i).2

structure Eqn where
  scope : List Kind
  kind : Kind
  lhs : Ty
  rhs : Ty

structure Eqn.OK (U : Unks) (e : Eqn) : Prop where
  l : PWF U e.scope e.lhs e.kind
  r : PWF U e.scope e.rhs e.kind
  ne : e.kind.NC
def Eqn.Holds (θ : Nat → Ty) (e : Eqn) : Prop := e.lhs.fillIn θ = e.rhs.fillIn θ
def Eqn.fill (S : Nat → Ty) (e : Eqn) : Eqn := { e with lhs := e.lhs.fillIn S, rhs := e.rhs.fillIn S }

/-! ## Kinding -/

theorem WF_prefix {K K' : List Kind} (h : K <+: K') {t : Ty} {κ : Kind} {o : Option Nat} (h' : t.WF K κ o) : t.WF K' κ o := by
  obtain ⟨ms, rfl⟩ := h; exact h'.weaken ms

theorem get_prefix {K K' : List Kind} (h : K <+: K') {i : Nat} {κ : Kind} (h' : K[i]? = some κ) : K'[i]? = some κ := by
  obtain ⟨ms, rfl⟩ := h; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h').1]; exact h'

theorem fillIn_WF {U : Unks} {K : List Kind} {θ : Nat → Ty} (hθ : Sol U θ) : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → (t.fillIn θ).WF K κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con _, .ty, _, h | .con _, .con _, _, h => h
  | .con _, .row _, _, h => h
  | .unk i, κ, _, h => (WF_prefix h.1 (WF.le h.2 (hθ i))).relax
  | .arr _ _, .ty, _, h => ⟨fillIn_WF hθ h.1, fillIn_WF hθ h.2⟩
  | .typ a, .ty, _, h => fillIn_WF (t := a) (κ := .ty) hθ h
  | .rcd a, .ty, _, h => fillIn_WF (t := a) (κ := .row []) hθ h
  | .cons _ _ _, .row _, _, h => WF_insert h.1 (fillIn_WF hθ h.2.1) (fillIn_WF hθ h.2.2)
  | .app _ _, .ty, _, h => ⟨h.1.imp (fun _ h => h) fun _ => shape_fillIn _, fillIn_WF hθ h.2⟩
  | .lam _ b, .con _, _, h => ⟨h.1, fillIn_WF (t := b) (κ := .ty) hθ h.2⟩
  | .bv _ _, .ty, _, h => h

theorem PWF.relax {U : Unks} {K : List Kind} {o : Option Nat} : ∀ {t : Ty} {κ : Kind}, PWF U K t κ → PWF U K t κ o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con _, .ty, h | .con _, .row _, h | .con _, .con _, h | .unk _, .ty, h | .unk _, .row _, h | .unk _, .con _, h => h
  | .arr _ _, .ty, h => ⟨h.1.relax, h.2.relax⟩
  | .typ a, .ty, h => PWF.relax (t := a) (κ := .ty) h
  | .rcd a, .ty, h => PWF.relax (t := a) (κ := .row []) h
  | .cons _ _ _, .row _, h => ⟨h.1, h.2.1.relax, h.2.2.relax⟩
  | .app _ _, .ty, h => ⟨h.1, h.2.relax⟩
  | .lam _ _, .con _, h => h
  | .bv _ _, .ty, h => by cases h.1

theorem PWF.mono_row {U : Unks} {K : List Kind} {o : Option Nat} : ∀ {r : Ty} {ls ls' : List String}, PWF U K r (.row ls) o → (∀ l ∈ ls', l ∈ ls) → PWF U K r (.row ls') o
  | .con _, _, _, ⟨ls₀, h, h'⟩, hs => ⟨ls₀, h, fun l hl => h' l (hs l hl)⟩
  | .nil, _, _, _, _ => trivial
  | .unk i, _, _, ⟨h, h'⟩, hs => ⟨h, by
      cases hk : (U i).2 with
      | ty | con _ => rw [hk] at h'; exact h'.elim
      | row ls₀ => rw [hk] at h'; exact fun l hl => h' l (hs l hl)⟩
  | .cons l a r, ls, ls', ⟨h₁, h₂, h₃⟩, hs => ⟨fun h => h₁ (hs l h), h₂, h₃.mono_row fun l' h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hs l' h)⟩

theorem PWF.le {U : Unks} {K : List Kind} {t : Ty} {o : Option Nat} : ∀ {κ κ' : Kind}, κ.Le κ' → PWF U K t κ' o → PWF U K t κ o
  | .ty, .ty, _, h => h
  | .con _, .con _, h', h => by cases h'; exact h
  | .row _, .row _, h', h => h.mono_row h'

theorem PWF.of_prefix {U : Unks} {K K' : List Kind} (hK : K <+: K') : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → PWF U K' t κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con i, .ty, _, h | .con i, .con _, _, h => get_prefix hK h
  | .con i, .row ls, _, ⟨ls', h, h'⟩ => ⟨ls', get_prefix hK h, h'⟩
  | .unk i, κ, _, h => ⟨h.1.trans hK, h.2⟩
  | .arr _ _, .ty, _, h => ⟨h.1.of_prefix hK, h.2.of_prefix hK⟩
  | .typ a, .ty, _, h => PWF.of_prefix (t := a) (κ := .ty) hK h
  | .rcd a, .ty, _, h => PWF.of_prefix (t := a) (κ := .row []) hK h
  | .cons _ _ _, .row _, _, h => ⟨h.1, h.2.1.of_prefix hK, h.2.2.of_prefix hK⟩
  | .app _ _, .ty, _, h => ⟨h.1.imp (fun _ => get_prefix hK) fun _ h => h, h.2.of_prefix hK⟩
  | .lam _ b, .con _, _, h => ⟨h.1, PWF.of_prefix (t := b) (κ := .ty) hK h.2⟩
  | .bv _ _, .ty, _, h => h

theorem PWF_insert {U : Unks} {K : List Kind} {l : String} {a : Ty} {o : Option Nat} : ∀ {r : Ty} {ls : List String}, l ∉ ls → PWF U K a .ty o → PWF U K r (.row (l :: ls)) o →
    PWF U K (r.insert l a) (.row ls) o
  | .cons m c r, ls, h₁, h₂, ⟨h₃, h₄, h₅⟩ => by
    have hne : m ≠ l := fun h => h₃ (h ▸ List.mem_cons_self)
    by_cases h : l < m
    · simp only [Ty.insert, h, ite_true]; exact ⟨h₁, h₂, h₃, h₄, h₅⟩
    · simp only [Ty.insert, h, ite_false]
      refine ⟨fun h' => h₃ (List.mem_cons_of_mem _ h'), h₄, PWF_insert ?_ h₂ (h₅.mono_row ?_)⟩
      · intro h'; rcases List.mem_cons.mp h' with h' | h'
        · exact hne h'.symm
        · exact h₁ h'
      · intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with h | h | h <;> simp [h]
  | .con _, _, h₁, h₂, h₃ | .nil, _, h₁, h₂, h₃ | .unk _, _, h₁, h₂, h₃ => ⟨h₁, h₂, h₃⟩

theorem PWF.fill {U U' : Unks} {S : Nat → Ty} (hS : ∀ i, PWF U' (U i).1 (S i) (U i).2) {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → PWF U' K (t.fillIn S) κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con _, .ty, _, h | .con _, .con _, _, h => h
  | .con _, .row _, _, h => h
  | .unk i, κ, _, h => (((hS i).le h.2).of_prefix h.1).relax
  | .arr _ _, .ty, _, h => ⟨h.1.fill hS, h.2.fill hS⟩
  | .typ a, .ty, _, h => PWF.fill (t := a) (κ := .ty) hS h
  | .rcd a, .ty, _, h => PWF.fill (t := a) (κ := .row []) hS h
  | .cons _ _ _, .row _, _, h => PWF_insert h.1 (h.2.1.fill hS) (h.2.2.fill hS)
  | .app _ _, .ty, _, h => ⟨h.1.imp (fun _ h => h) fun _ => shape_fillIn _, h.2.fill hS⟩
  | .lam _ b, .con _, _, h => ⟨h.1, PWF.fill (t := b) (κ := .ty) hS h.2⟩
  | .bv _ _, .ty, _, h => h

theorem look_of_PWF {U : Unks} {K : List Kind} {l : String} {o : Option Nat} : ∀ {r : Ty} {ls : List String}, PWF U K r (.row ls) o → l ∈ ls → r.look l = none
  | .con _, _, _, _ | .nil, _, _, _ | .unk _, _, _, _ => rfl
  | .cons l' a r, ls, ⟨h₁, _, h₃⟩, hl => by
    have : l ≠ l' := fun h => h₁ (h ▸ hl)
    simp [look, this, look_of_PWF h₃ (List.mem_cons_of_mem _ hl)]

theorem fill_fill {U U' : Unks} {S : Nat → Ty} (hS : ∀ i, PWF U' (U i).1 (S i) (U i).2) (θ : Nat → Ty) {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o →
    (t.fillIn S).fillIn θ = t.fillIn fun i => (S i).fillIn θ
  | .int, _, _, _ | .bool, _, _, _ | .nil, _, _, _ | .con _, _, _, _ | .unk _, _, _, _ | .bv _ _, _, _, _ => rfl
  | .app _ _, .ty, _, h => by simp only [fillIn, fill_fill hS θ h.2]
  | .lam _ a, .con _, _, h => by simp only [fillIn, fill_fill (t := a) (κ := .ty) hS θ h.2]
  | .arr _ _, .ty, _, h => by simp only [fillIn, fill_fill hS θ h.1, fill_fill hS θ h.2]
  | .typ a, .ty, _, h => by simp only [fillIn, fill_fill (t := a) (κ := .ty) hS θ h]
  | .rcd a, .ty, _, h => by simp only [fillIn, fill_fill (t := a) (κ := .row []) hS θ h]
  | .cons l a r, .row ls, _, h => by
    rw [fillIn, insert_fillIn θ (look_of_PWF (h.2.2.fill hS) List.mem_cons_self), fill_fill hS θ h.2.1, fill_fill hS θ h.2.2, fillIn]

/-! ## Unknowns, sizes, constants -/

def Ty.unks : Ty → List Nat
  | .unk i => [i]
  | .arr a b => a.unks ++ b.unks
  | .typ a => a.unks
  | .rcd r => r.unks
  | .cons _ a r => a.unks ++ r.unks
  | .app _ a | .lam _ a => a.unks
  | _ => []

namespace Ty

theorem unks_insert {l : String} {a : Ty} {i : Nat} : ∀ {r : Ty}, i ∈ (r.insert l a).unks ↔ i ∈ a.unks ∨ i ∈ r.unks := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h : l < m <;> simp [Ty.insert, h, unks, ih]; grind
  | _ => simp [Ty.insert, unks]

theorem unks_fill {S : Nat → Ty} {i : Nat} : ∀ {t : Ty}, i ∈ (t.fillIn S).unks → ∃ j ∈ t.unks, i ∈ (S j).unks
  | .unk j, h => ⟨j, List.mem_singleton.mpr rfl, h⟩
  | .arr _ _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨j, h₁, h₂⟩ := unks_fill h; exact ⟨j, List.mem_append_left _ h₁, h₂⟩
    · obtain ⟨j, h₁, h₂⟩ := unks_fill h; exact ⟨j, List.mem_append_right _ h₁, h₂⟩
  | .typ a, h => unks_fill (t := a) h
  | .rcd a, h => unks_fill (t := a) h
  | .cons _ _ _, h => by
    rcases unks_insert.mp h with h | h
    · obtain ⟨j, h₁, h₂⟩ := unks_fill h; exact ⟨j, List.mem_append_left _ h₁, h₂⟩
    · obtain ⟨j, h₁, h₂⟩ := unks_fill h; exact ⟨j, List.mem_append_right _ h₁, h₂⟩
  | .app _ a, h | .lam _ a, h => unks_fill (t := a) h
  | .int, h | .bool, h | .nil, h | .con _, h | .bv _ _, h => by simp [fillIn, unks] at h

theorem fill_congr {S S' : Nat → Ty} : ∀ {t : Ty}, (∀ i ∈ t.unks, S i = S' i) → t.fillIn S = t.fillIn S'
  | .unk i, h => h i (List.mem_singleton.mpr rfl)
  | .arr _ _, h => by simp only [fillIn]; rw [fill_congr fun i hi => h i (List.mem_append_left _ hi), fill_congr fun i hi => h i (List.mem_append_right _ hi)]
  | .typ a, h => by simp only [fillIn]; rw [fill_congr (t := a) h]
  | .rcd a, h => by simp only [fillIn]; rw [fill_congr (t := a) h]
  | .cons _ _ _, h => by simp only [fillIn]; rw [fill_congr fun i hi => h i (List.mem_append_left _ hi), fill_congr fun i hi => h i (List.mem_append_right _ hi)]
  | .app _ a, h | .lam _ a, h => by simp only [fillIn]; rw [fill_congr (t := a) h]
  | .int, _ | .bool, _ | .nil, _ | .con _, _ | .bv _ _, _ => rfl

theorem size_insert (l : String) (a : Ty) : ∀ r : Ty, (r.insert l a).size = a.size + r.size + 1 := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h : l < m <;> simp [Ty.insert, h, size, ih]; omega
  | _ => simp [Ty.insert, size]

theorem size_pos (t : Ty) : 0 < t.size := by cases t <;> simp [size]

/-- An unknown is part of the type it occurs in. -/
theorem size_fill {θ : Nat → Ty} {i : Nat} : ∀ {t : Ty}, i ∈ t.unks → (θ i).size ≤ (t.fillIn θ).size ∧ (t ≠ .unk i → (θ i).size < (t.fillIn θ).size)
  | .unk j, h => by obtain rfl := List.mem_singleton.mp h; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩
  | .arr a b, h => by
    have : (θ i).size < ((Ty.arr a b).fillIn θ).size := by
      simp only [fillIn, size]
      rcases List.mem_append.mp h with h | h
      · have := (size_fill (θ := θ) h).1; omega
      · have := (size_fill (θ := θ) h).1; omega
    exact ⟨Nat.le_of_lt this, fun _ => this⟩
  | .typ a, h => by have := (size_fill (t := a) (θ := θ) h).1; simp only [fillIn, size]; exact ⟨by omega, fun _ => by omega⟩
  | .rcd a, h | .app _ a, h | .lam _ a, h => by have := (size_fill (t := a) (θ := θ) h).1; simp only [fillIn, size]; exact ⟨by omega, fun _ => by omega⟩
  | .cons l a r, h => by
    have : (θ i).size < ((Ty.cons l a r).fillIn θ).size := by
      simp only [fillIn, size_insert]
      rcases List.mem_append.mp h with h | h
      · have := (size_fill (θ := θ) h).1; omega
      · have := (size_fill (θ := θ) h).1; omega
    exact ⟨Nat.le_of_lt this, fun _ => this⟩

/-- All constants are below `n`. -/
def belowB (n : Nat) : Ty → Bool
  | con i => decide (i < n)
  | arr a b => a.belowB n && b.belowB n
  | typ a => a.belowB n
  | rcd r => r.belowB n
  | cons _ a r => a.belowB n && r.belowB n
  | app c a => decide (c < n) && a.belowB n
  | lam _ a => a.belowB n
  | _ => true

theorem below_of_fill {θ : Nat → Ty} {n : Nat} : ∀ {t : Ty}, (t.fillIn θ).Below n → t.belowB n = true ∧ ∀ i ∈ t.unks, (θ i).Below n
  | .con _, h => ⟨decide_eq_true h, by simp [unks]⟩
  | .unk j, h => ⟨rfl, fun i hi => by rw [List.mem_singleton.mp hi]; exact h⟩
  | .arr _ _, h => by
    have h₁ := below_of_fill h.1; have h₂ := below_of_fill h.2
    exact ⟨by simp [belowB, h₁.1, h₂.1], fun i hi => (List.mem_append.mp hi).elim (h₁.2 i) (h₂.2 i)⟩
  | .typ a, h => below_of_fill (t := a) h
  | .rcd a, h => below_of_fill (t := a) h
  | .cons _ _ _, h => by
    have h := below_insert.mp h
    have h₁ := below_of_fill h.1; have h₂ := below_of_fill h.2
    exact ⟨by simp [belowB, h₁.1, h₂.1], fun i hi => (List.mem_append.mp hi).elim (h₁.2 i) (h₂.2 i)⟩
  | .app _ _, h => by have h₂ := below_of_fill h.2; exact ⟨by simp [belowB, h.1, h₂.1], h₂.2⟩
  | .lam _ a, h => below_of_fill (t := a) h
  | .int, _ | .bool, _ | .nil, _ | .bv _ _, _ => ⟨rfl, by simp [unks]⟩

/-- The end of a row -/
def tail : Ty → Ty
  | cons _ _ r => r.tail
  | r => r

theorem tail_unk {i : Nat} : ∀ {r : Ty}, r.tail = .unk i → i ∈ r.unks
  | .cons _ a r, h => List.mem_append_right _ (tail_unk (r := r) h)
  | .unk j, h => by cases h; exact List.mem_singleton.mpr rfl

/-- A field that is not in the row may come from its end only. -/
theorem look_fill {θ : Nat → Ty} {l : String} : ∀ {r : Ty}, r.look l = none → (r.fillIn θ).look l = (r.tail.fillIn θ).look l
  | .cons m c r, h => by
    by_cases e : l = m
    · subst e; simp [look] at h
    · rw [fillIn, look_insert_ne e, tail]; exact look_fill (by simpa [look, e] using h)
  | .int, _ | .bool, _ | .nil, _ | .con _, _ | .unk _, _ | .arr _ _, _ | .typ _, _ | .rcd _, _ | .app _ _, _ | .lam _ _, _ | .bv _ _, _ => rfl

theorem size_split {l : String} {a : Ty} : ∀ {r : Ty}, r.look l = some a → (r.without [l]).look l = none → a.size + (r.without [l]).size < r.size
  | .cons m c r, h, _ => by
    by_cases e : l = m
    · subst e; simp only [look, ite_true, Option.some.injEq] at h; subst h
      simp only [without, List.mem_singleton, ite_true, size]; have := size_without_le [l] r; omega
    · have h' : r.look l = some a := by simpa [look, e] using h
      have := size_split h' (by simp [look_without])
      simp only [without, List.mem_singleton, Ne.symm e, ite_false, size]; omega

end Ty

theorem PWF_without {U : Unks} {K : List Kind} {l : String} {a : Ty} {o : Option Nat} : ∀ {r : Ty} {ls : List String}, PWF U K r (.row ls) o → r.look l = some a →
    l ∉ ls ∧ PWF U K a .ty o ∧ PWF U K (r.without [l]) (.row (l :: ls)) o
  | .cons m c r, ls, ⟨h₁, h₂, h₃⟩, h => by
    by_cases e : l = m
    · subst e; simp only [look, ite_true, Option.some.injEq] at h; subst h
      refine ⟨h₁, h₂, ?_⟩
      simp only [without, List.mem_singleton, ite_true]; rw [without_absent (look_of_PWF h₃ List.mem_cons_self)]; exact h₃
    · have := PWF_without h₃ (by simpa [look, e] using h)
      refine ⟨fun h' => this.1 (List.mem_cons_of_mem _ h'), this.2.1, ?_⟩
      simp only [without, List.mem_singleton, Ne.symm e, ite_false]
      refine ⟨?_, h₂, this.2.2.mono_row fun x hx => ?_⟩
      · intro h'; rcases List.mem_cons.mp h' with h' | h'
        · exact e h'.symm
        · exact h₁ h'
      · simp only [List.mem_cons] at hx ⊢; rcases hx with h | h | h <;> simp [h]

theorem fill_split {U : Unks} {K : List Kind} {θ : Nat → Ty} {l : String} {a : Ty} {o : Option Nat} : ∀ {r : Ty} {ls : List String}, PWF U K r (.row ls) o → r.look l = some a →
    r.fillIn θ = ((r.without [l]).fillIn θ).insert l (a.fillIn θ)
  | .cons m c r, ls, h, h' => by
    by_cases e : l = m
    · subst e; simp only [look, ite_true, Option.some.injEq] at h'; subst h'
      simp only [without, List.mem_singleton, ite_true, fillIn]; rw [without_absent (look_of_PWF h.2.2 List.mem_cons_self)]
    · have := fill_split (θ := θ) h.2.2 (by simpa [look, e] using h')
      simp only [without, List.mem_singleton, Ne.symm e, ite_false, fillIn, this]; exact insert_comm e _ _ _

theorem tail_PWF {U : Unks} {K : List Kind} : ∀ {r : Ty} {ls : List String}, PWF U K r (.row ls) → PWF U K r.tail (.row ls)
  | .cons _ _ _, _, h => (tail_PWF h.2.2).mono_row fun _ h => List.mem_cons_of_mem _ h
  | .con _, _, h | .nil, _, h | .unk _, _, h => h

theorem insert_inj {l : String} {a b r r' : Ty} (h : r.look l = none) (h' : r'.look l = none) (e : r.insert l a = r'.insert l b) : a = b ∧ r = r' := by
  have h₁ := congrArg (Ty.look l) e
  rw [look_insert h, look_insert h'] at h₁
  have h₂ := congrArg (Ty.without [l]) e
  rw [without_insert h, without_insert h'] at h₂
  exact ⟨Option.some.inj h₁, h₂⟩

theorem labs_insert {l : String} {a : Ty} {m : String} : ∀ {r : Ty}, m ∈ (r.insert l a).labs → m = l ∨ m ∈ a.labs ∨ m ∈ r.labs := by
  intro r
  induction r with
  | cons m' c r _ ih =>
    intro h
    by_cases h' : l < m'
    · simp only [Ty.insert, h', ite_true, Ty.labs, List.mem_cons, List.mem_append] at h ⊢; grind
    · simp only [Ty.insert, h', ite_false, Ty.labs, List.mem_cons, List.mem_append] at h ⊢; grind
  | _ => intro h; simp only [Ty.insert, Ty.labs, List.mem_cons, List.mem_append] at h ⊢; grind

theorem labs_fill {S : Nat → Ty} {l : String} : ∀ {t : Ty}, l ∈ (t.fillIn S).labs → l ∈ t.labs ∨ ∃ j ∈ t.unks, l ∈ (S j).labs
  | .unk j, h => .inr ⟨j, List.mem_singleton.mpr rfl, h⟩
  | .arr _ _, h => by
    rcases List.mem_append.mp h with h | h
    · rcases labs_fill h with h | ⟨j, h₁, h₂⟩
      · exact .inl (List.mem_append_left _ h)
      · exact .inr ⟨j, List.mem_append_left _ h₁, h₂⟩
    · rcases labs_fill h with h | ⟨j, h₁, h₂⟩
      · exact .inl (List.mem_append_right _ h)
      · exact .inr ⟨j, List.mem_append_right _ h₁, h₂⟩
  | .typ a, h => labs_fill (t := a) h
  | .rcd a, h => labs_fill (t := a) h
  | .cons _ _ _, h => by
    rcases labs_insert h with h | h | h
    · exact .inl (h ▸ List.mem_cons_self)
    · rcases labs_fill h with h | ⟨j, h₁, h₂⟩
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      · exact .inr ⟨j, List.mem_append_left _ h₁, h₂⟩
    · rcases labs_fill h with h | ⟨j, h₁, h₂⟩
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      · exact .inr ⟨j, List.mem_append_right _ h₁, h₂⟩
  | .app _ a, h | .lam _ a, h => labs_fill (t := a) h
  | .int, h | .bool, h | .nil, h | .con _, h | .bv _ _, h => by simp [fillIn, Ty.labs] at h

theorem labs_without {ls : List String} {m : String} : ∀ {r : Ty}, m ∈ (r.without ls).labs → m ∈ r.labs
  | .cons l a r, h => by
    by_cases e : l ∈ ls
    · simp only [without, e, ite_true] at h; exact List.mem_cons_of_mem _ (List.mem_append_right _ (labs_without h))
    · simp only [without, e, ite_false, Ty.labs, List.mem_cons, List.mem_append] at h ⊢
      exact h.imp id (Or.imp id labs_without)
  | .int, h | .bool, h | .nil, h | .con _, h | .unk _, h | .arr _ _, h | .typ _, h | .rcd _, h | .app _ _, h | .lam _ _, h | .bv _ _, h => h

theorem unks_without {ls : List String} {i : Nat} : ∀ {r : Ty}, i ∈ (r.without ls).unks → i ∈ r.unks
  | .cons l a r, h => by
    by_cases e : l ∈ ls
    · simp only [without, e, ite_true] at h; exact List.mem_append_right _ (unks_without h)
    · simp only [without, e, ite_false, Ty.unks, List.mem_append] at h ⊢; exact h.imp id unks_without
  | .int, h | .bool, h | .nil, h | .con _, h | .unk _, h | .arr _ _, h | .typ _, h | .rcd _, h | .app _ _, h | .lam _ _, h | .bv _ _, h => h

theorem look_parts {l m : String} {a : Ty} {i : Nat} : ∀ {r : Ty}, r.look l = some a → (i ∈ a.unks → i ∈ r.unks) ∧ (m ∈ a.labs → m ∈ r.labs)
  | .cons l' c r, h => by
    by_cases e : l = l'
    · simp only [look, e, ite_true, Option.some.injEq] at h; subst h
      exact ⟨fun h => List.mem_append_left _ h, fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h)⟩
    · simp only [look, e, ite_false] at h
      have := look_parts (i := i) (m := m) h
      exact ⟨fun h => List.mem_append_right _ (this.1 h), fun h => List.mem_cons_of_mem _ (List.mem_append_right _ (this.2 h))⟩

/-! ## Results -/

structure MGU (U : Unks) (E : List Eqn) (U' : Unks) (S : Nat → Ty) : Prop where
  wf : ∀ i, PWF U' (U i).1 (S i) (U i).2
  sound : ∀ θ, Sol U' θ → ∀ e ∈ E, e.Holds fun i => (S i).fillIn θ
  complete : ∀ θ, Sol U θ → (∀ e ∈ E, e.Holds θ) → ∃ θ', Sol U' θ' ∧ ∀ i, θ i = (S i).fillIn θ'
  /-- Only unknowns of the equations are used. -/
  bound : ∀ i, ∀ k ∈ (S i).unks, k = i ∨ ∃ e ∈ E, k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks

/-- The most general solution, or a proof that there is none -/
inductive Result (U : Unks) (E : List Eqn) where
  | sol (U' : Unks) (S : Nat → Ty) (h : MGU U E U' S)
  | none (h : ∀ θ, Sol U θ → (∀ e ∈ E, e.Holds θ) → False)

theorem Le_refl : ∀ κ : Kind, κ.Le κ
  | .ty => trivial
  | .con _ => rfl
  | .row _ => fun _ h => h

def Result.nil (U : Unks) : Result U [] :=
  .sol U .unk ⟨fun i => ⟨List.prefix_refl _, Le_refl _⟩, fun _ _ _ h => by simp at h, fun θ h _ => ⟨θ, h, fun _ => rfl⟩, fun i k hk => .inl (List.mem_singleton.mp hk)⟩

def Result.same {U : Unks} {E E' : List Eqn} (hb : ∀ e ∈ E', ∀ k, k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks → ∃ e ∈ E, k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks)
    (h : ∀ θ, Sol U θ → ((∀ e ∈ E, e.Holds θ) ↔ ∀ e ∈ E', e.Holds θ)) : Result U E' → Result U E
  | .sol U' S g => .sol U' S ⟨g.wf, fun θ hθ => (h _ fun i => fillIn_WF hθ (g.wf i)).mpr (g.sound θ hθ), fun θ hθ he => g.complete θ hθ ((h θ hθ).mp he),
      fun i k hk => (g.bound i k hk).imp id fun ⟨e, he, hk⟩ => hb e he k hk⟩
  | .none g => .none fun θ hθ he => g θ hθ ((h θ hθ).mp he)

theorem holds_fill {U U₁ : Unks} {S₁ : Nat → Ty} (hS : ∀ i, PWF U₁ (U i).1 (S₁ i) (U i).2) {e : Eqn} (he : e.OK U) (θ : Nat → Ty) :
    (e.fill S₁).Holds θ ↔ e.Holds fun i => (S₁ i).fillIn θ := by
  unfold Eqn.Holds Eqn.fill; simp only [fill_fill hS θ he.1, fill_fill hS θ he.2]

/-- One step that learns something about an unknown -/
def Result.learn {U U₁ : Unks} {E : List Eqn} {S₁ : Nat → Ty} (hE : ∀ e ∈ E, e.OK U) (hS : ∀ i, PWF U₁ (U i).1 (S₁ i) (U i).2)
    (hc : ∀ θ, Sol U θ → (∀ e ∈ E, e.Holds θ) → ∃ θ', Sol U₁ θ' ∧ ∀ i, θ i = (S₁ i).fillIn θ')
    (hb : ∀ i, ∀ k ∈ (S₁ i).unks, k = i ∨ ∃ e ∈ E, k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks) : Result U₁ (E.map (Eqn.fill S₁)) → Result U E
  | .sol U' S g => .sol U' (fun i => (S₁ i).fillIn S) ⟨fun i => (hS i).fill g.wf, fun θ hθ e he => by
      have := g.sound θ hθ (e.fill S₁) (List.mem_map_of_mem he)
      rw [holds_fill hS (hE e he)] at this
      rw [show (fun i => ((S₁ i).fillIn S).fillIn θ) = fun i => (S₁ i).fillIn fun i => (S i).fillIn θ from funext fun i => fill_fill g.wf θ (hS i)]; exact this,
    fun θ hθ he => by
      obtain ⟨θ₁, h₁, h₂⟩ := hc θ hθ he
      obtain ⟨θ₂, h₃, h₄⟩ := g.complete θ₁ h₁ fun e he' => by
        obtain ⟨e₀, h₅, rfl⟩ := List.mem_map.mp he'
        rw [holds_fill hS (hE e₀ h₅), ← funext h₂]; exact he e₀ h₅
      exact ⟨θ₂, h₃, fun i => by rw [h₂ i, fill_fill g.wf θ₂ (hS i), ← funext h₄]⟩,
    fun i k hk => by
      have old : ∀ j k, k ∈ (S j).unks → k = j ∨ ∃ e ∈ E, k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks := fun j k hk => by
        rcases g.bound j k hk with rfl | ⟨e, he, hk⟩
        · exact .inl rfl
        · obtain ⟨e₀, h₅, rfl⟩ := List.mem_map.mp he
          have : ∃ m, (m ∈ e₀.lhs.unks ∨ m ∈ e₀.rhs.unks) ∧ k ∈ (S₁ m).unks := by
            rcases hk with hk | hk
            · obtain ⟨m, h₁, h₂⟩ := unks_fill hk; exact ⟨m, .inl h₁, h₂⟩
            · obtain ⟨m, h₁, h₂⟩ := unks_fill hk; exact ⟨m, .inr h₁, h₂⟩
          obtain ⟨m, h₁, h₂⟩ := this
          rcases hb m k h₂ with rfl | h
          · exact .inr ⟨e₀, h₅, h₁⟩
          · exact .inr h
      obtain ⟨j, h₁, h₂⟩ := unks_fill hk
      rcases old j k h₂ with rfl | h
      · exact hb i k h₁
      · exact .inr h⟩
  | .none g => .none fun θ hθ he => by
      obtain ⟨θ₁, h₁, h₂⟩ := hc θ hθ he
      refine g θ₁ h₁ fun e he' => ?_
      obtain ⟨e₀, h₅, rfl⟩ := List.mem_map.mp he'
      rw [holds_fill hS (hE e₀ h₅), ← funext h₂]; exact he e₀ h₅

/-! ## Learning `i = t` -/

def shorter (K K' : List Kind) : List Kind := if K.length ≤ K'.length then K else K'

theorem shorter_left {K₁ K₂ K : List Kind} (h₁ : K₁ <+: K) (h₂ : K₂ <+: K) : shorter K₁ K₂ <+: K₁ := by
  unfold shorter; split
  · exact List.prefix_refl _
  · next h => exact List.prefix_of_prefix_length_le h₂ h₁ (by omega)
theorem shorter_right {K₁ K₂ K : List Kind} (h₁ : K₁ <+: K) (h₂ : K₂ <+: K) : shorter K₁ K₂ <+: K₂ := by
  unfold shorter; split
  · next h => exact List.prefix_of_prefix_length_le h₁ h₂ h
  · exact List.prefix_refl _

theorem WF_shorter {K₁ K₂ : List Kind} {t : Ty} {κ : Kind} (h : t.WF K₁ κ) (h' : t.Below K₂.length) (hp : shorter K₁ K₂ <+: K₁) : t.WF (shorter K₁ K₂) κ := by
  obtain ⟨ms, e⟩ := hp
  rw [← e] at h
  refine h.strengthen ?_
  unfold shorter
  split
  · next hl => have := below_of_WF (K := K₁) (by rw [e] at h; exact h); exact this
  · exact h'

def Kind.join : Kind → Kind → Kind
  | .row ls, .row ls' => .row (ls ++ ls')
  | κ, _ => κ

theorem join_left : ∀ (κ κ' : Kind), κ.Le (κ.join κ')
  | .row _, .row _ => fun _ h => List.mem_append_left _ h
  | .ty, .ty | .ty, .row _ | .ty, .con _ => trivial
  | .con _, .ty | .con _, .row _ | .con _, .con _ => rfl
  | .row _, .ty | .row _, .con _ => fun _ h => h
theorem join_right {κ₀ : Kind} : ∀ {κ κ' : Kind}, κ₀.Le κ → κ₀.Le κ' → κ'.Le (κ.join κ')
  | .row _, .row _, _, _ => fun _ h => List.mem_append_right _ h
  | .ty, .ty, _, _ => trivial
  | .con _, .con _, h, h' => by cases κ₀ <;> first | exact h.elim | exact h'.symm.trans h
  | .ty, .row _, h, h' | .ty, .con _, h, h' | .con _, .ty, h, h' | .con _, .row _, h, h' | .row _, .con _, h, h' => by cases κ₀ <;> first | exact h.elim | exact h'.elim
  | .row _, .ty, h, h' => by cases κ₀ <;> first | exact h.elim | exact h'.elim
theorem WF_join {K : List Kind} {t : Ty} : ∀ {κ κ' : Kind}, t.WF K κ → t.WF K κ' → t.WF K (κ.join κ')
  | .row ls, .row ls', h, h' => WF_row_all _ h fun l hl => (List.mem_append.mp hl).elim (fun hl => h.mono_row (by simpa using hl)) fun hl => h'.mono_row (by simpa using hl)
  | .ty, _, h, _ | .con _, _, h, _ => h
  | .row _, .ty, h, _ | .row _, .con _, h, _ => h

def bindS (i : Nat) (t : Ty) (k : Nat) : Ty := if k = i then t else .unk k
def bindU (U : Unks) (i : Nat) (t : Ty) (k : Nat) : List Kind × Kind :=
  if k ∈ t.unks then (shorter (U k).1 (U i).1, if t = .unk k then (U k).2.join (U i).2 else (U k).2) else U k

/-- `i` is not in `t`. The equation has scope `K` and kind `κ`. -/
structure CanBind (U : Unks) (K : List Kind) (κ : Kind) (i : Nat) (t : Ty) : Prop where
  occurs : i ∉ t.unks
  scope : t.belowB (U i).1.length = true
  unk : (U i).1 <+: K ∧ κ.Le (U i).2
  wf : PWF U K t κ
  /-- A type, or a row without fields whose end lacks enough -/
  shape : κ = .ty ∨ t = .nil ∨ (∃ k, t = .unk k) ∨ ∃ c, t = .con c ∧ (Ty.con c).WF (U i).1 (U i).2

theorem unk_info {U : Unks} {K : List Kind} {k : Nat} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → k ∈ t.unks → (U k).1 <+: K ∧ (t = .unk k → κ.Le (U k).2)
  | .unk j, κ, _, h, h' => by obtain rfl := List.mem_singleton.mp h'; exact ⟨h.1, fun _ => h.2⟩
  | .arr _ _, .ty, _, h, h' => ⟨(List.mem_append.mp h').elim (fun h' => (unk_info h.1 h').1) fun h' => (unk_info h.2 h').1, fun e => by cases e⟩
  | .typ a, .ty, _, h, h' => ⟨(unk_info (t := a) (κ := .ty) h h').1, fun e => by cases e⟩
  | .rcd a, .ty, _, h, h' => ⟨(unk_info (t := a) (κ := .row []) h h').1, fun e => by cases e⟩
  | .app _ _, .ty, _, h, h' => ⟨(unk_info h.2 h').1, fun e => by cases e⟩
  | .lam _ a, .con _, _, h, h' => ⟨(unk_info (t := a) (κ := .ty) h.2 h').1, fun e => by cases e⟩
  | .cons _ _ _, .row _, _, h, h' => ⟨(List.mem_append.mp h').elim (fun h' => (unk_info h.2.1 h').1) fun h' => (unk_info h.2.2 h').1, fun e => by cases e⟩

/-- Shrinking scopes to those of `K'` -/
theorem PWF.shrink {U U' : Unks} {K K' : List Kind} (hK : K' <+: K) : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → t.belowB K'.length = true →
    (∀ k ∈ t.unks, (U' k).1 <+: K' ∧ (U k).2.Le (U' k).2) → PWF U' K' t κ o
  | .int, .ty, _, _, _, _ | .bool, .ty, _, _, _, _ | .nil, .row _, _, _, _, _ => trivial
  | .con i, .ty, _, h, hb, _ | .con i, .con _, _, h, hb, _ => old (by simpa [belowB] using hb) h
  | .con i, .row ls, _, ⟨ls', h, h'⟩, hb, _ => ⟨ls', old (by simpa [belowB] using hb) h, h'⟩
  | .unk i, κ, _, h, _, hu => ⟨(hu i (List.mem_singleton.mpr rfl)).1, by
      have h₁ := h.2; have h₂ := (hu i (List.mem_singleton.mpr rfl)).2
      revert h₁ h₂; cases κ <;> cases (U i).2 <;> cases (U' i).2 <;> simp only [Kind.Le] <;> first | exact fun h _ => h.elim | exact fun _ h => h.elim | exact fun h h' l hl => h' l (h l hl) | exact fun _ _ => trivial | exact fun h h' => h.trans h'⟩
  | .arr _ _, .ty, _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true] at hb
    exact ⟨h.1.shrink hK hb.1 fun k hk => hu k (List.mem_append_left _ hk), h.2.shrink hK hb.2 fun k hk => hu k (List.mem_append_right _ hk)⟩
  | .typ a, .ty, _, h, hb, hu => PWF.shrink (t := a) (κ := .ty) hK h hb hu
  | .rcd a, .ty, _, h, hb, hu => PWF.shrink (t := a) (κ := .row []) hK h hb hu
  | .cons _ _ _, .row _, _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true] at hb
    exact ⟨h.1, h.2.1.shrink hK hb.1 fun k hk => hu k (List.mem_append_left _ hk), h.2.2.shrink hK hb.2 fun k hk => hu k (List.mem_append_right _ hk)⟩
  | .app _ _, .ty, _, h, hb, hu => by
    simp only [belowB, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨h.1.imp (fun _ => old hb.1) fun _ h => h, h.2.shrink hK hb.2 hu⟩
  | .lam _ a, .con _, _, h, hb, hu => ⟨h.1, PWF.shrink (t := a) (κ := .ty) hK h.2 hb hu⟩
  | .bv _ _, .ty, _, h, _, _ => h
where
  old {i : Nat} {κ : Kind} (hi : i < K'.length) (h : K[i]? = some κ) : K'[i]? = some κ := by
    obtain ⟨ms, rfl⟩ := hK; rwa [List.getElem?_append_left hi] at h

theorem bind_wf {U : Unks} {K : List Kind} {κ : Kind} {i : Nat} {t : Ty} (h : CanBind U K κ i t) : ∀ k, PWF (bindU U i t) (U k).1 (bindS i t k) (U k).2 := by
  intro k
  unfold bindS
  have hin : ∀ k ∈ t.unks, (bindU U i t k).1 <+: (U i).1 ∧ (U k).2.Le (bindU U i t k).2 := fun k hk => by
    have hi := unk_info h.wf hk
    simp only [bindU, hk, ite_true]
    refine ⟨shorter_right hi.1 h.unk.1, ?_⟩
    split
    · exact join_left _ _
    · exact Le_refl _
  split
  · next e =>
    subst e
    rcases h.shape with rfl | rfl | ⟨j, rfl⟩ | ⟨c, rfl, hc⟩
    · have hk : (U k).2 = .ty := by have := h.unk.2; cases hk : (U k).2 with
        | ty => rfl
        | row _ | con _ => rw [hk] at this; exact this.elim
      rw [hk]; exact h.wf.shrink h.unk.1 h.scope hin
    · have := h.wf
      cases κ with
      | ty | con _ => exact this.elim
      | row _ => have := h.unk.2; cases hk : (U k).2 with
        | ty | con _ => rw [hk] at this; exact this.elim
        | row _ => trivial
    · have hj := List.mem_singleton.mpr (rfl : j = j)
      refine ⟨(hin j hj).1, ?_⟩
      simp only [bindU, Ty.unks, hj, ite_true]; exact join_right h.wf.2 h.unk.2
    · cases hk : (U k).2 with
      | ty | con _ => rw [hk] at hc; exact hc
      | row _ => rw [hk] at hc; exact hc
  · next e =>
    by_cases hk : k ∈ t.unks
    · have hi := unk_info h.wf hk
      have eq : bindU U i t k = (shorter (U k).1 (U i).1, if t = .unk k then (U k).2.join (U i).2 else (U k).2) := by simp only [bindU, hk, ite_true]
      refine ⟨by rw [eq]; exact shorter_left hi.1 h.unk.1, ?_⟩
      rw [eq]; show (U k).2.Le (if t = .unk k then _ else _)
      split
      · exact join_left _ _
      · exact Le_refl _
    · have eq : bindU U i t k = U k := by simp only [bindU, hk, ite_false]
      exact ⟨by rw [eq]; exact List.prefix_refl _, by rw [eq]; exact Le_refl _⟩

theorem bind_complete {U : Unks} {K : List Kind} {κ : Kind} {i : Nat} {t : Ty} (h : CanBind U K κ i t) {θ : Nat → Ty} (hθ : Sol U θ) (he : θ i = t.fillIn θ) :
    ∃ θ', Sol (bindU U i t) θ' ∧ ∀ k, θ k = (bindS i t k).fillIn θ' := by
  refine ⟨θ, fun k => ?_, fun k => ?_⟩
  · unfold bindU
    split
    · next hk =>
      have hi := unk_info h.wf hk
      have hb : (θ k).Below (U i).1.length := (below_of_fill (t := t) (by rw [← he]; exact below_of_WF (hθ i))).2 k hk
      refine WF_shorter ?_ hb (shorter_left hi.1 h.unk.1)
      show (θ k).WF (U k).1 (if t = .unk k then _ else _)
      split
      · next e =>
        subst e
        -- `θ k` is `θ i`, which lacks more
        have hii := hθ i
        rw [show θ i = θ k from he] at hii
        have hs : (θ k).WF (U k).1 (U i).2 := by
          rcases Nat.le_total (U k).1.length (U i).1.length with hl | hl
          · obtain ⟨ms, e⟩ := List.prefix_of_prefix_length_le hi.1 h.unk.1 hl
            rw [← e] at hii; exact hii.strengthen (below_of_WF (hθ k))
          · exact WF_prefix (List.prefix_of_prefix_length_le h.unk.1 hi.1 hl) hii
        exact WF_join (hθ k) hs
      · exact hθ k
    · exact hθ k
  · unfold bindS; split
    · next e => rw [e]; exact he
    · rfl

/-! ## Learning that a rest has a field -/

def Kind.lack (l : String) : Kind → Kind
  | .row ls => .row (l :: ls)
  | κ => κ

def fieldS (j : Nat) (l : String) (a : Ty) (k : Nat) : Ty := if k = j then .cons l a (.unk j) else .unk k
def fieldU (U : Unks) (j : Nat) (l : String) (a : Ty) (k : Nat) : List Kind × Kind :=
  if k = j then ((U j).1, (U j).2.lack l) else if k ∈ a.unks then (shorter (U k).1 (U j).1, (U k).2) else U k

structure CanField (U : Unks) (K : List Kind) (j : Nat) (l : String) (a : Ty) : Prop where
  occurs : j ∉ a.unks
  scope : a.belowB (U j).1.length = true
  unk : (U j).1 <+: K
  row : ∃ ls, (U j).2 = .row ls ∧ l ∉ ls
  wf : PWF U K a .ty

theorem field_wf {U : Unks} {K : List Kind} {j : Nat} {l : String} {a : Ty} (h : CanField U K j l a) : ∀ k, PWF (fieldU U j l a) (U k).1 (fieldS j l a k) (U k).2 := by
  intro k
  obtain ⟨ls, hls, hl⟩ := h.row
  have hne : ∀ k ∈ a.unks, k ≠ j := fun k hk e => h.occurs (e ▸ hk)
  unfold fieldS
  split
  · next e =>
    subst e
    have eq : fieldU U k l a k = ((U k).1, .row (l :: ls)) := by simp [fieldU, hls, Kind.lack]
    rw [hls]
    refine ⟨hl, h.wf.shrink h.unk h.scope fun k' hk' => ?_, ?_⟩
    · have hi := unk_info h.wf hk'
      simp only [fieldU, hne k' hk', hk', ite_true, ite_false]; exact ⟨shorter_right hi.1 h.unk, Le_refl _⟩
    · refine ⟨by rw [eq]; exact List.prefix_refl _, by rw [eq]; exact fun _ h => h⟩
  · next e =>
    by_cases hk : k ∈ a.unks
    · have hi := unk_info h.wf hk
      have eq : fieldU U j l a k = (shorter (U k).1 (U j).1, (U k).2) := by simp only [fieldU, e, hk, ite_true, ite_false]
      exact ⟨by rw [eq]; exact shorter_left hi.1 h.unk, by rw [eq]; exact Le_refl _⟩
    · have eq : fieldU U j l a k = U k := by simp only [fieldU, e, hk, ite_false]
      exact ⟨by rw [eq]; exact List.prefix_refl _, by rw [eq]; exact Le_refl _⟩

theorem field_complete {U : Unks} {K : List Kind} {j : Nat} {l : String} {a : Ty} (h : CanField U K j l a) {θ : Nat → Ty} (hθ : Sol U θ)
    (he : (θ j).look l = some (a.fillIn θ)) : ∃ θ', Sol (fieldU U j l a) θ' ∧ ∀ k, θ k = (fieldS j l a k).fillIn θ' := by
  obtain ⟨ls, hls, hl⟩ := h.row
  have hj := hθ j
  rw [hls] at hj
  have hw := WF_look hj he
  have ha : a.fillIn (fun k => if k = j then (θ j).without [l] else θ k) = a.fillIn θ := fill_congr fun k hk => by
    simp only [show k ≠ j from fun e => h.occurs (e ▸ hk), ite_false]
  refine ⟨fun k => if k = j then (θ j).without [l] else θ k, fun k => ?_, fun k => ?_⟩
  · unfold fieldU
    split
    · next e => show (if k = j then _ else _ : Ty).WF _ _; rw [ite_eq_left e]; simp only [hls, Kind.lack]; exact hw.2.2
    · next e =>
      split
      · next hk =>
        show (if k = j then _ else _ : Ty).WF _ _; rw [ite_eq_right e]
        exact WF_shorter (hθ k) ((below_of_fill (t := a) (below_of_WF hw.2.1)).2 k hk) (shorter_left (unk_info h.wf hk).1 h.unk)
      · show (if k = j then _ else _ : Ty).WF _ _; rw [ite_eq_right e]; exact hθ k
  · unfold fieldS; split
    · next e => subst e; rw [fillIn, ha]; simp only [fillIn, ite_true]; exact (insert_look_without hj he).symm
    · next e => simp only [fillIn, e, ite_false]

/-! ## What to do with an equation -/

inductive Act where
  | drop
  | fail
  | split (es : List Eqn)
  | bind (i : Nat) (t : Ty)
  | field (j : Nat) (l : String) (a : Ty)

def lacksB (l : String) : Kind → Bool
  | .row ls => decide (l ∈ ls)
  | _ => true

/-- The row that ends in `t` gets the field `l : a`. -/
def tryField (U : Unks) (t : Ty) (l : String) (a : Ty) : Act :=
  match t with
  | .unk j => if lacksB l (U j).2 || decide (j ∈ a.unks) || !(a.belowB (U j).1.length) then .fail else .field j l a
  | _ => .fail

def endOK (K : List Kind) : Kind → Ty → Bool
  | .row ls, .con c => match K[c]? with | some (.row ls') => decide (∀ l ∈ ls, l ∈ ls') | _ => false
  | _, _ => true

def tryBind (U : Unks) (i : Nat) (t : Ty) : Act :=
  if t = .unk i then .drop else if decide (i ∈ t.unks) || !(t.belowB (U i).1.length) || !(endOK (U i).1 (U i).2 t) then .fail else .bind i t

def act (U : Unks) (e : Eqn) : Act :=
  match e.lhs, e.rhs with
  | .unk i, .cons l a _ => tryField U (.unk i) l a
  | .cons l a _, .unk i => tryField U (.unk i) l a
  | .unk i, t => tryBind U i t
  | t, .unk i => tryBind U i t
  | .int, .int | .bool, .bool | .nil, .nil => .drop
  | .con i, .con j => if i = j then .drop else .fail
  | .arr a b, .arr a' b' => .split [⟨e.scope, .ty, a, a'⟩, ⟨e.scope, .ty, b, b'⟩]
  | .typ a, .typ a' => .split [⟨e.scope, .ty, a, a'⟩]
  | .rcd r, .rcd r' => .split [⟨e.scope, .row [], r, r'⟩]
  | .app c a, .app c' a' => if c = c' then .split [⟨e.scope, .ty, a, a'⟩] else .fail
  | .cons l a r, r' =>
    match r'.look l with
    | some a' => .split [⟨e.scope, .ty, a, a'⟩, ⟨e.scope, e.kind.lack l, r, r'.without [l]⟩]
    | none => tryField U r'.tail l a
  | _, _ => .fail

def sizeE (E : List Eqn) : Nat := (E.map fun e => e.lhs.size + e.rhs.size).sum

/-- What an action says about the equation `a = b`, which holds for `θ` if `P θ` -/
def Spec (U : Unks) (a b : Ty) (P : (Nat → Ty) → Prop) : Act → Prop
  | .drop => ∀ θ, P θ
  | .fail => ∀ θ, Sol U θ → ¬ P θ
  | .split es => (∀ θ, Sol U θ → (P θ ↔ ∀ e ∈ es, e.Holds θ)) ∧
      (∀ e ∈ es, e.OK U ∧ (∀ i, i ∈ e.lhs.unks ∨ i ∈ e.rhs.unks → i ∈ a.unks ∨ i ∈ b.unks) ∧ ∀ l, l ∈ e.lhs.labs ∨ l ∈ e.rhs.labs → l ∈ a.labs ∨ l ∈ b.labs) ∧
      sizeE es < a.size + b.size
  | .bind i t => (∃ K κ, CanBind U K κ i t) ∧ (∀ θ, P θ → θ i = t.fillIn θ) ∧ (∀ k, k = i ∨ k ∈ t.unks → k ∈ a.unks ∨ k ∈ b.unks) ∧ ∀ l ∈ t.labs, l ∈ a.labs ∨ l ∈ b.labs
  | .field j l c => (∃ K, CanField U K j l c) ∧ (∀ θ, Sol U θ → P θ → (θ j).look l = some (c.fillIn θ)) ∧ (∀ k, k = j ∨ k ∈ c.unks → k ∈ a.unks ∨ k ∈ b.unks) ∧
      ∀ m, m = l ∨ m ∈ c.labs → m ∈ a.labs ∨ m ∈ b.labs

theorem tryBind_spec {U : Unks} {K : List Kind} {κ : Kind} {i : Nat} {t a b : Ty} {P : (Nat → Ty) → Prop} (hκ : κ.NC) (hi : (U i).1 <+: K ∧ κ.Le (U i).2) (ht : PWF U K t κ)
    (hP : ∀ θ, P θ ↔ θ i = t.fillIn θ) (hshape : κ = .ty ∨ t = .nil ∨ (∃ k, t = .unk k) ∨ ∃ c, t = .con c)
    (hu : ∀ k, k = i ∨ k ∈ t.unks → k ∈ a.unks ∨ k ∈ b.unks) (hl : ∀ l ∈ t.labs, l ∈ a.labs ∨ l ∈ b.labs) : Spec U a b P (tryBind U i t) := by
  unfold tryBind
  split
  · next e => subst e; exact fun θ => (hP θ).mpr rfl
  · next e =>
    split
    · next h =>
      intro θ hθ hp
      have he := (hP θ).mp hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc] at h
      rcases h with h | h | h
      · have := (size_fill (θ := θ) h).2 e; rw [he] at this; omega
      · have := (below_of_fill (t := t) (by rw [← he]; exact below_of_WF (hθ i))).1; rw [h] at this; cases this
      · -- the end of the row does not lack enough
        have hw := hθ i
        rw [he] at hw
        cases t with
        | con c =>
          cases hk : (U i).2 with
          | ty | con _ => rw [hk] at h; simp [endOK] at h
          | row ls =>
            rw [hk] at h hw
            obtain ⟨ls', h₁, h₂⟩ := hw
            simp only [endOK, h₁, decide_eq_false_iff_not] at h; exact h h₂
        | _ => simp [endOK] at h
    · next h =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
      refine ⟨⟨K, κ, h.1.1, h.1.2, hi, ht, ?_⟩, fun θ => (hP θ).mp, hu, hl⟩
      rcases hshape with h' | h' | h' | ⟨c, rfl⟩
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · cases hk : (U i).2 with
        | con => have := hi.2; rw [hk] at this; cases κ <;> first | exact hκ.elim | exact this.elim
        | ty => have := hi.2; rw [hk] at this; cases κ <;> first | exact .inl rfl | exact this.elim
        | row ls =>
          refine .inr (.inr (.inr ⟨c, rfl, ?_⟩))
          have h₂ := h.2; rw [hk] at h₂; simp only [endOK] at h₂
          cases hc : (U i).1[c]? with
          | none => rw [hc] at h₂; cases h₂
          | some κ' =>
            cases κ' with
            | ty | con _ => rw [hc] at h₂; cases h₂
            | row ls' => rw [hc] at h₂; exact ⟨ls', hc, of_decide_eq_true h₂⟩

theorem tryField_spec {U : Unks} {K : List Kind} {ls : List String} {t c a b : Ty} {l : String} {P : (Nat → Ty) → Prop} (ht : PWF U K t (.row ls)) (hc : PWF U K c .ty)
    (hnc : ∀ l c r, t ≠ .cons l c r) (hP : ∀ θ, Sol U θ → P θ → (t.fillIn θ).look l = some (c.fillIn θ))
    (hu : ∀ k, k ∈ t.unks ∨ k ∈ c.unks → k ∈ a.unks ∨ k ∈ b.unks) (hl : ∀ m, m = l ∨ m ∈ c.labs → m ∈ a.labs ∨ m ∈ b.labs) : Spec U a b P (tryField U t l c) := by
  cases t with
  | unk j =>
    simp only [tryField]
    split
    · next h =>
      intro θ hθ hp
      have he := hP θ hθ hp
      have hj := hθ j
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      rcases h with (h | h) | h
      · cases hk : (U j).2 with
        | ty | con _ => have := ht.2; rw [hk] at this; exact this
        | row ls' =>
          rw [hk] at h hj; simp only [lacksB, decide_eq_true_eq] at h
          have := look_of_WF hj h; rw [show (θ j).look l = _ from he] at this; cases this
      · have h₁ := (size_fill (θ := θ) h).1
        have h₂ := size_look (show (θ j).look l = _ from he); omega
      · have := (below_of_fill (t := c) (below_look (below_of_WF hj) he)).1; rw [h] at this; cases this
    · next h =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
      refine ⟨⟨K, h.1.2, h.2, ht.1, ?_, hc⟩, hP, fun k hk => hu k (hk.imp (fun e => by rw [e]; exact List.mem_singleton.mpr rfl) id), hl⟩
      cases hk : (U j).2 with
      | ty | con _ => have := h.1.1; rw [hk] at this; exact absurd rfl this
      | row ls' => refine ⟨ls', rfl, fun h' => ?_⟩; have := h.1.1; rw [hk] at this; exact this (by simp [lacksB, h'])
  | cons l c r => exact absurd rfl (hnc l c r)
  | con i => intro θ hθ hp; have := hP θ hθ hp; cases this
  | nil => intro θ hθ hp; have := hP θ hθ hp; cases this
  | _ => exact ht.elim

theorem row_of_cons {U : Unks} {K : List Kind} {l : String} {a r : Ty} : ∀ {κ : Kind}, PWF U K (.cons l a r) κ → ∃ ls, κ = .row ls
  | .row ls, _ => ⟨ls, rfl⟩

theorem act_spec {U : Unks} {e : Eqn} (he : e.OK U) : Spec U e.lhs e.rhs (fun θ => e.Holds θ) (act U e) := by
  obtain ⟨K, κ, a, b⟩ := e
  obtain ⟨ha, hb, hκ⟩ := he
  simp only at ha hb hκ
  unfold act
  simp only
  split
  · -- `ρ = l : a, r`
    next i l c r =>
    obtain ⟨ls, rfl⟩ := row_of_cons hb
    refine tryField_spec ha hb.2.1 (by simp) (fun θ hθ (hp : θ i = _) => ?_) (fun k hk => ?_) fun m hm => ?_
    · show (θ i).look l = _; rw [hp, fillIn, look_insert (look_of_WF (fillIn_WF hθ hb.2.2) List.mem_cons_self)]
    · exact hk.imp id fun h => List.mem_append_left _ h
    · exact .inr (hm.elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
  · next l c r i =>
    obtain ⟨ls, rfl⟩ := row_of_cons ha
    refine tryField_spec hb ha.2.1 (by simp) (fun θ hθ (hp : _ = θ i) => ?_) (fun k hk => ?_) fun m hm => ?_
    · show (θ i).look l = _; rw [← hp, fillIn, look_insert (look_of_WF (fillIn_WF hθ ha.2.2) List.mem_cons_self)]
    · exact hk.symm.imp (fun h => List.mem_append_left _ h) id
    · exact .inl (hm.elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
  · next i t hn =>
    refine tryBind_spec hκ ha hb (fun θ => Iff.rfl) ?_ (fun k hk => hk.imp (fun e => by rw [e]; exact List.mem_singleton.mpr rfl) id) fun l hl => .inr hl
    cases κ with
    | con => exact hκ.elim
    | ty => exact .inl rfl
    | row ls =>
      cases b with
      | nil => exact .inr (.inl rfl)
      | unk k => exact .inr (.inr (.inl ⟨k, rfl⟩))
      | con c => exact .inr (.inr (.inr ⟨c, rfl⟩))
      | cons l c r => exact absurd rfl (hn l c r)
      | _ => exact hb.elim
  · next t i hn hn' =>
    refine tryBind_spec hκ hb ha (fun θ => ⟨Eq.symm, Eq.symm⟩) ?_ (fun k hk => hk.symm.imp id fun e => by rw [e]; exact List.mem_singleton.mpr rfl) fun l hl => .inl hl
    cases κ with
    | con => exact hκ.elim
    | ty => exact .inl rfl
    | row ls =>
      cases a with
      | nil => exact .inr (.inl rfl)
      | unk k => exact .inr (.inr (.inl ⟨k, rfl⟩))
      | con c => exact .inr (.inr (.inr ⟨c, rfl⟩))
      | cons l c r => exact absurd rfl (hn l c r)
      | _ => exact ha.elim
  · exact fun _ => rfl
  · exact fun _ => rfl
  · exact fun _ => rfl
  · next i j =>
    split
    · next h => subst h; exact fun _ => rfl
    · next h => intro θ _ hp; exact h (Ty.con.inj hp)
  · next a b a' b' =>
    cases κ with
    | row _ | con _ => exact ha.elim
    | ty =>
      refine ⟨fun θ _ => ?_, fun e he => ?_, by simp [sizeE, size]; omega⟩
      · simp [Eqn.Holds, fillIn]
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨⟨ha.1, hb.1, by simp⟩, fun i hi => hi.imp (List.mem_append_left _) (List.mem_append_left _), fun i hi => hi.imp (List.mem_append_left _) (List.mem_append_left _)⟩
        · obtain rfl := List.mem_singleton.mp he
          exact ⟨⟨ha.2, hb.2, by simp⟩, fun i hi => hi.imp (List.mem_append_right _) (List.mem_append_right _), fun i hi => hi.imp (List.mem_append_right _) (List.mem_append_right _)⟩
  · next a a' =>
    cases κ with
    | row _ | con _ => exact ha.elim
    | ty =>
      refine ⟨fun θ _ => by simp [Eqn.Holds, fillIn], fun e he => ?_, by simp [sizeE, size]; omega⟩
      obtain rfl := List.mem_singleton.mp he
      exact ⟨⟨ha, hb, by simp⟩, fun i hi => hi, fun i hi => hi⟩
  · next r r' =>
    cases κ with
    | row _ | con _ => exact ha.elim
    | ty =>
      refine ⟨fun θ _ => by simp [Eqn.Holds, fillIn], fun e he => ?_, by simp [sizeE, size]; omega⟩
      obtain rfl := List.mem_singleton.mp he
      exact ⟨⟨ha, hb, by simp⟩, fun i hi => hi, fun i hi => hi⟩
  · next c a c' a' =>
    split
    · next h =>
      subst h
      cases κ with
      | row _ | con _ => exact ha.elim
      | ty =>
        refine ⟨fun θ _ => by simp [Eqn.Holds, fillIn], fun e he => ?_, by simp [sizeE, size]; omega⟩
        obtain rfl := List.mem_singleton.mp he
        exact ⟨⟨ha.2, hb.2, by simp⟩, fun i hi => hi, fun i hi => hi⟩
    · next h => intro θ _ hp; exact h (Ty.app.inj hp).1
  · next _ _ l a r h₂ =>
    obtain ⟨ls, rfl⟩ := row_of_cons ha
    split
    · next a' hlook =>
      have hw := PWF_without hb hlook
      refine ⟨fun θ hθ => ?_, fun e he => ?_, ?_⟩
      · have hn₁ := look_of_WF (fillIn_WF hθ ha.2.2) (l := l) List.mem_cons_self
        have hn₂ := look_of_WF (fillIn_WF hθ hw.2.2) (l := l) List.mem_cons_self
        show (r.fillIn θ).insert l (a.fillIn θ) = b.fillIn θ ↔ _
        rw [fill_split hb hlook]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Eqn.Holds]
        exact ⟨insert_inj hn₁ hn₂, fun ⟨h, h'⟩ => by rw [h, h']⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨⟨ha.2.1, hw.2.1, by simp⟩, fun i hi => hi.imp (List.mem_append_left _) (look_parts (m := l) hlook).1,
            fun m hm => hm.imp (fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) (look_parts (i := 0) hlook).2⟩
        · obtain rfl := List.mem_singleton.mp he
          exact ⟨⟨ha.2.2, hw.2.2, by simp [Kind.lack]⟩, fun i hi => hi.imp (List.mem_append_right _) unks_without,
            fun m hm => hm.imp (fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) labs_without⟩
      · have := size_split hlook (by simp [look_without]); simp [sizeE, size]; omega
    · next hlook =>
      refine tryField_spec (tail_PWF hb) ha.2.1 (fun l c x h => ?_) (fun θ hθ (hp : _ = _) => ?_) (fun k hk => ?_) fun m hm => ?_
      · have : ∀ y : Ty, y.tail ≠ .cons l c x := fun y => by induction y <;> simp_all [Ty.tail]
        exact this b h
      · rw [← look_fill hlook, ← hp, fillIn, look_insert (look_of_WF (fillIn_WF hθ ha.2.2) List.mem_cons_self)]
      · refine hk.symm.imp (List.mem_append_left _) fun h => ?_
        have : ∀ y : Ty, k ∈ y.tail.unks → k ∈ y.unks := fun y => by
          induction y with
          | cons _ _ _ _ ih => exact fun h => List.mem_append_right _ (ih h)
          | _ => exact id
        exact this b h
      · exact .inl (hm.elim (fun e => e ▸ List.mem_cons_self) fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
  · -- different constructors
    intro θ hθ hp
    have hq : a.fillIn θ = b.fillIn θ := hp
    clear hp
    cases κ with
    | con => exact hκ.elim
    | ty => cases a <;> cases b <;> first | exact ha.elim | exact hb.elim | (simp [fillIn] at hq; done) | (simp_all; done) | (cases ha.1; done) | (cases hb.1; done) | (rename_i h₁ h₂ h₃ h₄; first | exact h₁ _ _ _ _ rfl rfl | exact h₂ _ _ rfl rfl | exact h₃ _ _ rfl rfl | exact h₄ _ _ _ _ rfl rfl)
    | row ls =>
      have hne : ∀ l c r, b = .cons l c r → ∀ x : Ty, (∀ l, x.look l = none) → x ≠ b.fillIn θ := fun l c r e x hx h => by
        subst e
        have := look_insert_isSome l (c.fillIn θ) (r.fillIn θ)
        rw [show (r.fillIn θ).insert l (c.fillIn θ) = x from h.symm, hx] at this; cases this
      cases a <;> cases b <;> first
        | exact ha.elim | exact hb.elim | (simp [fillIn] at hq; done) | (simp_all; done) | exact hne _ _ _ rfl _ (fun _ => rfl) hq

/-! ## The solver -/

/-- What is kept about the equations: they are well-kinded, their unknowns are in `A`, and their labels in `Λ`. -/
def Inv (Λ : List String) (A : List Nat) (U : Unks) (e : Eqn) : Prop :=
  e.OK U ∧ (∀ i, i ∈ e.lhs.unks ∨ i ∈ e.rhs.unks → i ∈ A) ∧ ∀ l, l ∈ e.lhs.labs ∨ l ∈ e.rhs.labs → l ∈ Λ

/-- How many labels of the program the unknowns do not lack yet -/
def openLabels (Λ : List String) (U : Unks) (A : List Nat) : Nat := (A.map fun j => (Λ.filter fun l => !lacksB l (U j).2).length).sum

theorem fill_inv {Λ : List String} {A A' : List Nat} {U U' : Unks} {S : Nat → Ty} (hS : ∀ i, PWF U' (U i).1 (S i) (U i).2)
    (hA : ∀ j ∈ A, ∀ i ∈ (S j).unks, i ∈ A') (hΛ : ∀ j ∈ A, ∀ l ∈ (S j).labs, l ∈ Λ) {e : Eqn} (h : Inv Λ A U e) : Inv Λ A' U' (e.fill S) := by
  refine ⟨⟨h.1.1.fill hS, h.1.2.fill hS, h.1.3⟩, fun i hi => ?_, fun l hl => ?_⟩
  · rcases hi with hi | hi
    · obtain ⟨j, h₁, h₂⟩ := unks_fill hi; exact hA j (h.2.1 j (.inl h₁)) i h₂
    · obtain ⟨j, h₁, h₂⟩ := unks_fill hi; exact hA j (h.2.1 j (.inr h₁)) i h₂
  · rcases hl with hl | hl
    · rcases labs_fill hl with h' | ⟨j, h₁, h₂⟩
      · exact h.2.2 l (.inl h')
      · exact hΛ j (h.2.1 j (.inl h₁)) l h₂
    · rcases labs_fill hl with h' | ⟨j, h₁, h₂⟩
      · exact h.2.2 l (.inr h')
      · exact hΛ j (h.2.1 j (.inr h₁)) l h₂

theorem sum_lt {f g : Nat → Nat} : ∀ {A : List Nat} {j : Nat}, j ∈ A → (∀ i ∈ A, f i ≤ g i) → f j < g j → (A.map f).sum < (A.map g).sum
  | a :: A, j, hj, hle, hlt => by
    simp only [List.map_cons, List.sum_cons]
    have hA : (A.map f).sum ≤ (A.map g).sum := by
      have : ∀ B : List Nat, (∀ i ∈ B, f i ≤ g i) → (B.map f).sum ≤ (B.map g).sum := by
        intro B
        induction B with
        | nil => intro _; simp
        | cons b B ih => intro h; have := h b List.mem_cons_self; have := ih fun i hi => h i (List.mem_cons_of_mem _ hi); simp only [List.map_cons, List.sum_cons]; omega
      exact this A fun i hi => hle i (List.mem_cons_of_mem _ hi)
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · have := sum_lt hj (fun i hi => hle i (List.mem_cons_of_mem _ hi)) hlt
      have := hle a List.mem_cons_self; omega

theorem filter_lt {l : String} {p q : String → Bool} (hle : ∀ x, q x = true → p x = true) (hp : p l = true) (hq : q l = false) : ∀ {Λ : List String}, l ∈ Λ →
    (Λ.filter q).length < (Λ.filter p).length
  | x :: Λ, h => by
    have hmono : ∀ Λ : List String, (Λ.filter q).length ≤ (Λ.filter p).length := by
      intro Λ
      induction Λ with
      | nil => simp
      | cons y Λ ih =>
        cases hy : q y with
        | true => simp only [List.filter_cons, hy, hle y hy, ite_true, List.length_cons]; omega
        | false => cases hp' : p y <;> simp [hy, hp'] <;> omega
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.filter_cons, hp, hq, ite_true]; have := hmono Λ; simp; omega
    · have ih := filter_lt hle hp hq h
      cases hy : q x with
      | true => simp only [List.filter_cons, hy, hle x hy, ite_true, List.length_cons]; omega
      | false => cases hp' : p x <;> simp [hy, hp'] <;> omega

/-- **Solving.** The result says that it is the most general solution, or that there is none. -/
def solve (Λ : List String) (A : List Nat) (U : Unks) (E : List Eqn) (hE : ∀ e ∈ E, Inv Λ A U e) : Result U E :=
  match E, hE with
  | [], _ => .nil U
  | e :: E, hE =>
    have he := hE e List.mem_cons_self
    have hs := act_spec he.1
    match h : act U e with
    | .drop => .same (fun e' he' k hk => ⟨e', List.mem_cons_of_mem _ he', hk⟩) (fun θ hθ => by
        have := hs; rw [h] at this
        exact ⟨fun h' e' he' => h' e' (List.mem_cons_of_mem _ he'), fun h' e' he' => (List.mem_cons.mp he').elim (fun h'' => h'' ▸ this θ) (h' e')⟩)
        (solve Λ A U E fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
    | .fail => .none fun θ hθ h' => by rw [h] at hs; exact hs θ hθ (h' e List.mem_cons_self)
    | .split es =>
      .same (fun e' he' k hk => (List.mem_append.mp he').elim (fun he' => ⟨e, List.mem_cons_self, by have := hs; rw [h] at this; exact (this.2.1 e' he').2.1 k hk⟩)
        fun he' => ⟨e', List.mem_cons_of_mem _ he', hk⟩) (fun θ hθ => by
        have := hs; rw [h] at this
        have h₁ := this.1 θ hθ
        exact ⟨fun h' e' he' => (List.mem_append.mp he').elim (h₁.mp (h' e List.mem_cons_self) e') fun he' => h' e' (List.mem_cons_of_mem _ he'),
          fun h' e' he' => (List.mem_cons.mp he').elim (fun h'' => h'' ▸ h₁.mpr fun x hx => h' x (List.mem_append_left _ hx)) fun he' => h' e' (List.mem_append_right _ he')⟩)
        (solve Λ A U (es ++ E) fun e' he' => (List.mem_append.mp he').elim (fun he' => by
          have := hs; rw [h] at this
          obtain ⟨h₁, h₂, h₃⟩ := this.2.1 e' he'
          exact ⟨h₁, fun i hi => he.2.1 i (h₂ i hi), fun l hl => he.2.2 l (h₃ l hl)⟩) fun he' => hE e' (List.mem_cons_of_mem _ he'))
    | .bind i t =>
      have hb : (∃ K κ, CanBind U K κ i t) ∧ (∀ θ, e.Holds θ → θ i = t.fillIn θ) ∧ (∀ k, k = i ∨ k ∈ t.unks → k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks) ∧
        ∀ l ∈ t.labs, l ∈ e.lhs.labs ∨ l ∈ e.rhs.labs := by have := hs; rw [h] at this; exact this
      have hw : ∀ k, PWF (bindU U i t) (U k).1 (bindS i t k) (U k).2 := by obtain ⟨⟨_, _, hc⟩, _⟩ := hb; exact bind_wf hc
      have hiA : i ∈ A := he.2.1 i (hb.2.2.1 i (.inl rfl))
      .learn (fun e' he' => (hE e' he').1) hw
        (fun θ hθ h' => by obtain ⟨⟨_, _, hc⟩, h₂, _⟩ := hb; exact bind_complete hc hθ (h₂ θ (h' e List.mem_cons_self)))
        (fun j k hk => by
          unfold bindS at hk; split at hk
          · exact .inr ⟨e, List.mem_cons_self, hb.2.2.1 k (.inr hk)⟩
          · exact .inl (List.mem_singleton.mp hk))
        (solve Λ (A.filter (· ≠ i)) (bindU U i t) ((e :: E).map (Eqn.fill (bindS i t))) fun e' he' => by
          obtain ⟨e₀, h₁, rfl⟩ := List.mem_map.mp he'
          have occ : i ∉ t.unks := by obtain ⟨⟨_, _, hc⟩, _⟩ := hb; exact hc.occurs
          refine fill_inv hw (fun j hj k hk => ?_) (fun j _ l hl => ?_) (hE e₀ h₁)
          · unfold bindS at hk; split at hk
            · exact List.mem_filter.mpr ⟨he.2.1 k (hb.2.2.1 k (.inr hk)), by have : k ≠ i := fun h => occ (h ▸ hk); simpa using this⟩
            · next hne => obtain rfl := List.mem_singleton.mp hk; exact List.mem_filter.mpr ⟨hj, by simpa using hne⟩
          · unfold bindS at hl; split at hl
            · exact he.2.2 l (hb.2.2.2 l hl)
            · simp [Ty.labs] at hl)
    | .field j l c =>
      have hb : (∃ K, CanField U K j l c) ∧ (∀ θ, Sol U θ → e.Holds θ → (θ j).look l = some (c.fillIn θ)) ∧ (∀ k, k = j ∨ k ∈ c.unks → k ∈ e.lhs.unks ∨ k ∈ e.rhs.unks) ∧
        ∀ m, m = l ∨ m ∈ c.labs → m ∈ e.lhs.labs ∨ m ∈ e.rhs.labs := by have := hs; rw [h] at this; exact this
      have hw : ∀ k, PWF (fieldU U j l c) (U k).1 (fieldS j l c k) (U k).2 := by obtain ⟨⟨_, hc⟩, _⟩ := hb; exact field_wf hc
      have hjA : j ∈ A := he.2.1 j (hb.2.2.1 j (.inl rfl))
      have hlt : openLabels Λ (fieldU U j l c) A < openLabels Λ U A := by
        obtain ⟨_, hc⟩ := hb.1
        obtain ⟨ls, hls, hl⟩ := hc.row
        have hj₂ : (fieldU U j l c j).2 = .row (l :: ls) := by simp [fieldU, hls, Kind.lack]
        refine sum_lt hjA (fun i _ => ?_) ?_
        · by_cases hij : i = j
          · subst hij; rw [hj₂, hls]
            exact Nat.le_of_lt (filter_lt (l := l) (fun x hx => by simp only [lacksB, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, not_or] at hx ⊢; exact hx.2)
              (by simp [lacksB, hl]) (by simp [lacksB]) (he.2.2 l (hb.2.2.2 l (.inl rfl))))
          · rw [show (fieldU U j l c i).2 = (U i).2 by simp only [fieldU, hij, ite_false]; split <;> rfl]; exact Nat.le_refl _
        · rw [hj₂, hls]
          exact filter_lt (l := l) (fun x hx => by simp only [lacksB, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, not_or] at hx ⊢; exact hx.2)
              (by simp [lacksB, hl]) (by simp [lacksB]) (he.2.2 l (hb.2.2.2 l (.inl rfl)))
      .learn (fun e' he' => (hE e' he').1) hw
        (fun θ hθ h' => by obtain ⟨⟨_, hc⟩, h₂, _⟩ := hb; exact field_complete hc hθ (h₂ θ hθ (h' e List.mem_cons_self)))
        (fun j' k hk => by
          unfold fieldS at hk; split at hk
          · rcases List.mem_append.mp hk with hk | hk
            · exact .inr ⟨e, List.mem_cons_self, hb.2.2.1 k (.inr hk)⟩
            · exact .inr ⟨e, List.mem_cons_self, hb.2.2.1 k (.inl (List.mem_singleton.mp hk))⟩
          · exact .inl (List.mem_singleton.mp hk))
        (solve Λ A (fieldU U j l c) ((e :: E).map (Eqn.fill (fieldS j l c))) fun e' he' => by
          obtain ⟨e₀, h₁, rfl⟩ := List.mem_map.mp he'
          refine fill_inv hw (fun j' hj' k hk => ?_) (fun j' _ m hm => ?_) (hE e₀ h₁)
          · unfold fieldS at hk; split at hk
            · rcases List.mem_append.mp hk with hk | hk
              · exact he.2.1 k (hb.2.2.1 k (.inr hk))
              · obtain rfl := List.mem_singleton.mp hk; exact hjA
            · obtain rfl := List.mem_singleton.mp hk; exact hj'
          · unfold fieldS at hm; split at hm
            · refine he.2.2 m (hb.2.2.2 m ?_)
              rcases List.mem_cons.mp hm with hm | hm
              · exact .inl hm
              · exact .inr ((List.mem_append.mp hm).elim id fun h => by simp [Ty.labs] at h)
            · simp [Ty.labs] at hm)
termination_by (A.length, openLabels Λ U A, sizeE E)
decreasing_by
  · apply Prod.Lex.right; apply Prod.Lex.right
    have := size_pos e.lhs; simp only [sizeE, List.map_cons, List.sum_cons]; omega
  · apply Prod.Lex.right; apply Prod.Lex.right
    have := hs; rw [h] at this; have := this.2.2
    simp only [sizeE, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at this ⊢; omega
  · apply Prod.Lex.left
    have : ∀ B : List Nat, i ∈ B → (B.filter (· ≠ i)).length < B.length := fun B => by
      induction B with
      | nil => intro h; simp at h
      | cons b B ih =>
        intro h'
        have hle := List.length_filter_le (fun x => decide (x ≠ i)) B
        by_cases hb : b = i
        · subst hb; simp only [List.filter_cons, ne_eq, decide_not, decide_true, Bool.not_true]; simp at hle ⊢; omega
        · have := ih ((List.mem_cons.mp h').resolve_left (Ne.symm hb)); simp [hb] at this ⊢; omega
    exact this A hiA
  · apply Prod.Lex.right; apply Prod.Lex.left; exact hlt

end OneML.Principal
