import OneML.Principal

/-!
# Overlaying types (for `OneML/PrincipalProof.lean`)

`merge L φ f` overlays a family of types `f i`: it keeps what is the same in all of them, and where they differ it asks `φ` for a type. This is
anti-unification (Reynolds, Plotkin). Rows are overlaid label by label, but only for the labels in `L`, those of the program.
-/

namespace OneML.Principal

theorem slt_trans {a b c : String} (h : a < b) (h' : b < c) : a < c := String.lt_trans h h'
theorem slt_irrefl (a : String) : ¬ a < a := String.lt_irrefl a
theorem slt_asymm {a b : String} (h : a < b) : ¬ b < a := fun h' => slt_irrefl _ (slt_trans h h')
theorem slt_total {a b : String} (h : ¬ a < b) (h' : a ≠ b) : b < a := by
  rcases Std.lt_trichotomy a b with h₁ | h₁ | h₁
  · exact absurd h₁ h
  · exact absurd h₁ h'
  · exact h₁

namespace Ty

def size : Ty → Nat
  | arr a b => a.size + b.size + 1
  | typ a => a.size + 1
  | rcd r => r.size + 1
  | cons _ a r => a.size + r.size + 1
  | app _ a => a.size + 1
  | lam b => b.size + 1
  | _ => 1

/-! ## Rows -/

theorem insert_comm {l l' : String} (h : l ≠ l') (a b : Ty) : ∀ r : Ty, (r.insert l a).insert l' b = (r.insert l' b).insert l a := by
  have base : (cons l a nil).insert l' b = (cons l' b nil).insert l a := by
    by_cases h₁ : l < l'
    · have h₂ := slt_asymm h₁; simp [insert, h₁, h₂]
    · have h₂ := slt_total h₁ h; simp [insert, h₁, h₂]
  intro r
  induction r with
  | cons m c r _ ih =>
    by_cases h₁ : l < m <;> by_cases h₂ : l' < m
    · by_cases h₃ : l < l'
      · have h₄ := slt_asymm h₃; simp [insert, h₁, h₂, h₃, h₄]
      · have h₄ := slt_total h₃ h; simp [insert, h₁, h₂, h₃, h₄]
    · have h₃ : ¬ l' < l := fun h => h₂ (slt_trans h h₁)
      simp [insert, h₁, h₂, h₃]
    · have h₃ : ¬ l < l' := fun h => h₁ (slt_trans h h₂)
      simp [insert, h₁, h₂, h₃]
    · simp [insert, h₁, h₂, ih]
  | _ =>
    by_cases h₁ : l < l'
    · have h₂ := slt_asymm h₁; simp [insert, h₁, h₂]
    · have h₂ := slt_total h₁ h; simp [insert, h₁, h₂]

theorem look_insert_self (l : String) (a : Ty) : ∀ r : Ty, (r.insert l a).look l = some a ∨ (r.look l).isSome := by
  intro r
  induction r with
  | cons m c r _ ih =>
    by_cases h : l < m
    · simp [insert, h, look]
    · by_cases h' : l = m
      · simp [look, h']
      · simpa [insert, h, look, h'] using ih
  | _ => simp [insert, look]

theorem look_insert {l : String} {a r : Ty} (h : r.look l = none) : (r.insert l a).look l = some a := by
  rcases look_insert_self l a r with h' | h'
  · exact h'
  · rw [h] at h'; cases h'

theorem look_insert_ne {l l' : String} (h : l ≠ l') (a : Ty) : ∀ r : Ty, (r.insert l' a).look l = r.look l := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h₁ : l' < m <;> by_cases h₂ : l = m <;> simp_all [insert, look]
  | _ => simp [insert, look, h]

theorem without_absent {l : String} : ∀ {r : Ty}, r.look l = none → r.without [l] = r := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₂ : l = m
    · subst h₂; simp [look] at h
    · simp [without, Ne.symm h₂, ih (by simpa [look, h₂] using h)]
  | _ => intro _; simp [without]

theorem without_insert {l : String} {a : Ty} : ∀ {r : Ty}, r.look l = none → (r.insert l a).without [l] = r := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₂ : l = m
    · subst h₂; simp [look] at h
    · have hr : r.look l = none := by simpa [look, h₂] using h
      have hw := without_absent hr
      by_cases h₁ : l < m
      · simp [insert, h₁, without, Ne.symm h₂, hw]
      · simp [insert, h₁, without, Ne.symm h₂, ih hr]
  | _ => intro _; simp [insert, without]

theorem look_without {l : String} {ls : List String} : ∀ {r : Ty}, (r.without ls).look l = if l ∈ ls then none else r.look l := by
  intro r
  induction r with
  | cons m c r _ ih =>
    by_cases h₁ : m ∈ ls <;> by_cases h₂ : l = m
    · subst h₂; simp [without, h₁, ih]
    · simp [without, h₁, ih, look, h₂]
    · subst h₂; simp [without, h₁, look]
    · simp [without, h₁, look, h₂, ih]
  | _ => simp [without, look]

theorem without_without {ls ls' : List String} : ∀ {r : Ty}, (r.without ls).without ls' = r.without (ls ++ ls') := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h₁ : m ∈ ls <;> by_cases h₂ : m ∈ ls' <;> simp [without, h₁, h₂, ih]
  | _ => simp [without]

theorem without_congr {ls ls' : List String} (h : ∀ l, l ∈ ls ↔ l ∈ ls') : ∀ r : Ty, r.without ls = r.without ls' := by
  intro r
  induction r with
  | cons m c r _ ih => simp [without, h m, ih]
  | _ => simp [without]

theorem without_nil : ∀ r : Ty, r.without [] = r := by
  intro r
  induction r with
  | cons m c r _ ih => simp [without, ih]
  | _ => simp [without]

theorem size_look {l : String} {a : Ty} : ∀ {r : Ty}, r.look l = some a → a.size < r.size := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₁ : l = m
    · simp [look, h₁] at h; subst h; simp [size]; omega
    · have := ih (by simpa [look, h₁] using h); simp [size]; omega
  | _ => simp [look]

theorem size_without_le (ls : List String) : ∀ r : Ty, (r.without ls).size ≤ r.size := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h : m ∈ ls <;> simp [without, h, size] <;> omega
  | _ => simp [without]

theorem size_without {l : String} : ∀ {r : Ty}, (r.look l).isSome → (r.without [l]).size < r.size := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₁ : l = m
    · have := size_without_le [l] r; simp [without, h₁, size] at *; omega
    · have := ih (by simpa [look, h₁] using h); simp [without, Ne.symm h₁, size]; omega
  | _ => simp [look]

/-! ## Well-formed rows -/

theorem WF.mono_row {K : List Kind} {o : Bool} : ∀ {r : Ty} {ls ls' : List String}, r.WF K (.row ls) o → (∀ l ∈ ls', l ∈ ls) → r.WF K (.row ls') o
  | .con _, _, _, ⟨ls₀, h, h'⟩, hs => ⟨ls₀, h, fun l hl => h' l (hs l hl)⟩
  | .nil, _, _, _, _ => trivial
  | .cons l a r, ls, ls', ⟨h₁, h₂, h₃, h₄⟩, hs =>
    ⟨fun h => h₁ (hs l h), h₂, h₃.mono_row fun l' h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hs l' h), h₄⟩

theorem look_of_WF {K : List Kind} {o : Bool} {l : String} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) o → l ∈ ls → r.look l = none
  | .con _, _, _, _ => rfl
  | .nil, _, _, _ => rfl
  | .cons l' a r, ls, ⟨h₁, _, h₃, _⟩, hl => by
    have : l ≠ l' := fun h => h₁ (h ▸ hl)
    simp [look, this, look_of_WF h₃ (List.mem_cons_of_mem _ hl)]

theorem above_insert {l l' : String} {a r : Ty} (h : l < l') (h' : r.Above l) : (r.insert l' a).Above l := by
  cases r with
  | cons m c r => by_cases h₁ : l' < m <;> simp [insert, h₁, Above, h] <;> exact h'
  | _ => simpa [insert, Above] using h

theorem WF_insert {K : List Kind} {o : Bool} {l : String} {a : Ty} : ∀ {r : Ty} {ls : List String},
    l ∉ ls → a.WF K .ty o → r.WF K (.row (l :: ls)) o → (r.insert l a).WF K (.row ls) o
  | .con _, _, h₁, h₂, h₃ => ⟨h₁, h₂, h₃, trivial⟩
  | .nil, _, h₁, h₂, h₃ => ⟨h₁, h₂, h₃, trivial⟩
  | .cons m c r, ls, h₁, h₂, ⟨h₃, h₄, h₅, h₆⟩ => by
    have hne : m ≠ l := fun h => h₃ (h ▸ List.mem_cons_self)
    by_cases h : l < m
    · simp only [insert, h, ite_true]
      exact ⟨h₁, h₂, ⟨h₃, h₄, h₅, h₆⟩, h⟩
    · simp only [insert, h, ite_false]
      refine ⟨fun h' => h₃ (List.mem_cons_of_mem _ h'), h₄, WF_insert ?_ h₂ (h₅.mono_row ?_), above_insert (slt_total h (Ne.symm hne)) h₆⟩
      · intro h'; rcases List.mem_cons.mp h' with h' | h'
        · exact hne h'.symm
        · exact h₁ h'
      · intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with h | h | h <;> simp [h]

theorem WF_of_insert {K : List Kind} {o : Bool} {l : String} {a : Ty} : ∀ {r : Ty} {ls : List String},
    (r.insert l a).WF K (.row ls) o → l ∉ ls ∧ a.WF K .ty o ∧ r.WF K (.row (l :: ls)) o
  | .cons m c r, ls, h => by
    by_cases h₁ : l < m
    · simp only [insert, h₁, ite_true] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · simp only [insert, h₁, ite_false] at h
      obtain ⟨h₂, h₃, h₄, h₅⟩ := h
      obtain ⟨h₆, h₇, h₈⟩ := WF_of_insert h₄
      have hne : l ≠ m := fun h => h₆ (h ▸ List.mem_cons_self)
      refine ⟨fun h => h₆ (List.mem_cons_of_mem _ h), h₇, ?_, h₃, h₈.mono_row ?_, ?_⟩
      · intro h; rcases List.mem_cons.mp h with h | h
        · exact hne h.symm
        · exact h₂ h
      · intro x hx; simp only [List.mem_cons] at hx ⊢; rcases hx with h | h | h <;> simp [h]
      · cases r with
        | cons m' c' r' =>
          by_cases h₉ : l < m'
          · simp only [insert, h₉, ite_true] at h₅; exact slt_trans h₅ h₉
          · simp only [insert, h₉, ite_false] at h₅; exact h₅
        | _ => trivial
  | .con _, _, h | .nil, _, h | .int, _, h | .bool, _, h | .unk _, _, h | .arr _ _, _, h | .typ _, _, h | .rcd _, _, h | .app _ _, _, h | .lam _, _, h | .bv, _, h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem lt_of_look {K : List Kind} {o : Bool} {l : String} {a : Ty} : ∀ {r : Ty} {m : String} {ls : List String},
    r.WF K (.row ls) o → r.Above m → r.look l = some a → m < l
  | .cons m' c r, m, ls, ⟨_, _, h₃, h₄⟩, h, h' => by
    by_cases hl : l = m'
    · subst hl; exact h
    · exact slt_trans h (lt_of_look h₃ h₄ (by simpa [look, hl] using h'))

/-- A well-formed row is put together again from a field and the rest. -/
theorem insert_look_without {K : List Kind} {o : Bool} {l : String} {a : Ty} : ∀ {r : Ty} {ls : List String},
    r.WF K (.row ls) o → r.look l = some a → (r.without [l]).insert l a = r
  | .cons m c r, ls, ⟨h₁, h₂, h₃, h₄⟩, h => by
    by_cases hl : l = m
    · subst hl
      have hn := look_of_WF h₃ List.mem_cons_self
      have hw := without_absent hn
      simp only [look, ite_true, Option.some.injEq] at h; subst h
      simp only [without, List.mem_singleton, ite_true, hw]
      cases r with
      | cons m' c' r' => simp only [insert, show l < m' from h₄, ite_true]
      | _ => rfl
    · have h' : r.look l = some a := by simpa [look, hl] using h
      have hlt := lt_of_look h₃ h₄ h'
      have := insert_look_without h₃ h'
      simp only [without, List.mem_singleton, Ne.symm hl, ite_false, insert, slt_asymm hlt, this]

theorem WF_look {K : List Kind} {o : Bool} {l : String} {a r : Ty} {ls : List String} (h : r.WF K (.row ls) o) (h' : r.look l = some a) :
    l ∉ ls ∧ a.WF K .ty o ∧ (r.without [l]).WF K (.row (l :: ls)) o :=
  WF_of_insert (by rw [insert_look_without h h']; exact h)

theorem below_insert {n : Nat} {l : String} {a : Ty} : ∀ {r : Ty}, (r.insert l a).Below n ↔ a.Below n ∧ r.Below n := by
  intro r
  induction r with
  | cons m c r _ ih => by_cases h : l < m <;> simp [insert, h, Below, ih]; grind
  | _ => simp [insert, Below]

theorem below_look {n : Nat} {l : String} {a : Ty} : ∀ {r : Ty}, r.Below n → r.look l = some a → a.Below n := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h h'
    by_cases h₁ : l = m
    · simp [look, h₁] at h'; subst h'; exact h.1
    · exact ih h.2 (by simpa [look, h₁] using h')
  | _ => simp [look]

theorem below_without {n : Nat} {ls : List String} : ∀ {r : Ty}, r.Below n → (r.without ls).Below n := by
  intro r
  induction r with
  | cons m c r _ ih =>
    intro h
    by_cases h₁ : m ∈ ls
    · simp only [without, h₁, ite_true]; exact ih h.2
    · simp only [without, h₁, ite_false]; exact ⟨h.1, ih h.2⟩
  | _ => simp [without]

/-! ## Type constructors -/

theorem inst_insert {K : List Kind} {o : Bool} {l : String} {a c : Ty} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) o → (r.insert l c).inst a = (r.inst a).insert l (c.inst a)
  | .cons m b r, _, h => by
    by_cases h' : l < m
    · simp [Ty.insert, h', inst]
    · simp only [Ty.insert, h', ite_false, inst]; rw [inst_insert h.2.2.1]
  | .nil, _, _ | .con _, _, _ => rfl

theorem inst_inst (a c : Ty) : ∀ b : Ty, (b.inst c).inst a = b.inst (c.inst a)
  | .arr b b' => by simp only [inst, inst_inst a c b, inst_inst a c b']
  | .typ b => by simp only [inst, inst_inst a c b]
  | .rcd b => by simp only [inst, inst_inst a c b]
  | .cons _ b b' => by simp only [inst, inst_inst a c b, inst_inst a c b']
  | .app _ b => by simp only [inst, inst_inst a c b]
  | .int | .bool | .con _ | .unk _ | .nil | .lam _ | .bv => rfl

/-- A type that does not mention the parameter may be used where it may be mentioned. -/
theorem WF.relax {K : List Kind} {o : Bool} : ∀ {t : Ty} {k : Kind}, t.WF K k → t.WF K k o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con _, .ty, h | .con _, .row _, h | .con _, .con, h => h
  | .arr _ _, .ty, h => ⟨h.1.relax, h.2.relax⟩
  | .typ a, .ty, h => WF.relax (t := a) (k := .ty) h
  | .rcd a, .ty, h => WF.relax (t := a) (k := .row []) h
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂.relax, h₃.relax, h₄⟩
  | .app _ _, .ty, h => ⟨h.1, h.2.relax⟩
  | .lam _, .con, h => h
  | .bv, .ty, h => by cases h

theorem inst_closed {K : List Kind} {a : Ty} : ∀ {t : Ty} {k : Kind}, t.WF K k → t.inst a = t
  | .int, _, _ | .bool, _, _ | .nil, _, _ | .con _, _, _ | .lam _, _, _ => rfl
  | .arr _ _, .ty, h => by simp only [inst, inst_closed h.1, inst_closed h.2]
  | .typ b, .ty, h => by simp only [inst, inst_closed (t := b) (k := .ty) h]
  | .rcd b, .ty, h => by simp only [inst, inst_closed (t := b) (k := .row []) h]
  | .cons _ _ _, .row _, h => by simp only [inst, inst_closed h.2.1, inst_closed h.2.2.1]
  | .app _ _, .ty, h => by simp only [inst, inst_closed h.2]
  | .bv, .ty, h => by cases h

theorem inst_above {K : List Kind} {o : Bool} {a : Ty} {l : String} : ∀ {r : Ty} {ls : List String}, r.WF K (.row ls) o → r.Above l → (r.inst a).Above l
  | .cons _ _ _, _, _, h => h
  | .nil, _, _, _ | .con _, _, _, _ => trivial

theorem inst_WF {K : List Kind} {o : Bool} {a : Ty} (ha : a.WF K .ty o) : ∀ {b : Ty} {k : Kind}, b.WF K k true → (b.inst a).WF K k o
  | .int, .ty, _ | .bool, .ty, _ | .nil, .row _, _ => trivial
  | .con _, .ty, h | .con _, .row _, h | .con _, .con, h => h
  | .arr _ _, .ty, h => ⟨inst_WF ha h.1, inst_WF ha h.2⟩
  | .typ b, .ty, h => inst_WF ha (b := b) (k := .ty) h
  | .rcd b, .ty, h => inst_WF ha (b := b) (k := .row []) h
  | .cons _ _ _, .row _, ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, inst_WF ha h₂, inst_WF ha h₃, inst_above h₃ h₄⟩
  | .app _ _, .ty, h => ⟨h.1, inst_WF ha h.2⟩
  | .lam _, .con, h => h
  | .bv, .ty, _ => ha

theorem appTy_WF {K : List Kind} {o : Bool} {h a : Ty} (hh : h.WF K .con) (ha : a.WF K .ty o) : (appTy h a).WF K .ty o := by
  cases h with
  | con i => exact ⟨hh, ha⟩
  | lam b => exact inst_WF ha hh
  | _ => exact hh.elim

theorem inst_appTy {K : List Kind} {h : Ty} (hh : h.WF K .con) (c a : Ty) : (appTy h c).inst a = appTy h (c.inst a) := by
  cases h with
  | con i => rfl
  | lam b => exact inst_inst a c b
  | _ => exact hh.elim

theorem below_inst {n : Nat} {a : Ty} (ha : a.Below n) : ∀ {b : Ty}, b.Below n → (b.inst a).Below n
  | .arr _ _, h => ⟨below_inst ha h.1, below_inst ha h.2⟩
  | .typ b, h => below_inst ha (b := b) h
  | .rcd b, h => below_inst ha (b := b) h
  | .cons _ _ _, h => ⟨below_inst ha h.1, below_inst ha h.2⟩
  | .app _ _, h => ⟨h.1, below_inst ha h.2⟩
  | .lam _, h => h
  | .con _, h => h
  | .bv, _ => ha
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ => trivial

theorem below_appTy {n : Nat} {h a : Ty} (hh : h.Below n) (ha : a.Below n) : (appTy h a).Below n := by
  cases h with
  | lam b => exact below_inst ha hh
  | con c => exact ⟨hh, ha⟩
  | _ => trivial

end Ty

/-! ## The overlay -/

open Ty

/-- Types without parts. -/
def Atom : Ty → Prop
  | .int | .bool | .con _ | .nil | .bv => True
  | _ => False

section
variable {I : Type} [Nonempty I] (L : List String)

def dom : Ty → Ty | .arr a _ => a | t => t
def cod : Ty → Ty | .arr _ b => b | t => t
def arg : Ty → Ty | .typ a => a | .rcd r => r | .app _ a => a | .lam b => b | t => t
/-- The field `l`, if there is one -/
def fld (l : String) (r : Ty) : Ty := (r.look l).getD .nil

theorem fld_eq {l : String} {r : Ty} (h : (r.look l).isSome) : r.look l = some (fld l r) := by
  obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp h; simp [fld, h]

noncomputable def pick : I := Classical.choice inferInstance

open Classical in
noncomputable def merge (φ : (I → Ty) → Ty) (f : I → Ty) : Ty :=
  if _ : ∃ c, Atom c ∧ ∀ i, f i = c then f pick
  else if _ : ∀ i, ∃ a b, f i = .arr a b then .arr (merge φ fun i => dom (f i)) (merge φ fun i => cod (f i))
  else if _ : ∀ i, ∃ a, f i = .typ a then .typ (merge φ fun i => arg (f i))
  else if _ : ∀ i, ∃ r, f i = .rcd r then .rcd (merge φ fun i => arg (f i))
  else if h : ∃ c, ∀ i, ∃ a, f i = .app c a then .app h.choose (merge φ fun i => arg (f i))
  else if _ : ∀ i, ∃ b, f i = .lam b then .lam (merge φ fun i => arg (f i))
  else if h : ∃ l ∈ L, ∀ i, ((f i).look l).isSome then
    (merge φ fun i => (f i).without [h.choose]).insert h.choose (merge φ fun i => fld h.choose (f i))
  else φ f
termination_by (f pick).size
decreasing_by
  · obtain ⟨a, b, h⟩ := ‹∀ i, ∃ a b, f i = .arr a b› pick; rw [h]; simp [dom, size]; omega
  · obtain ⟨a, b, h⟩ := ‹∀ i, ∃ a b, f i = .arr a b› pick; rw [h]; simp [cod, size]; omega
  · obtain ⟨a, h⟩ := ‹∀ i, ∃ a, f i = .typ a› pick; rw [h]; simp [arg, size]
  · obtain ⟨a, h⟩ := ‹∀ i, ∃ a, f i = .rcd a› pick; rw [h]; simp [arg, size]
  · obtain ⟨a, h⟩ := h.choose_spec pick; rw [h]; simp [arg, size]
  · obtain ⟨a, h⟩ := ‹∀ i, ∃ a, f i = .lam a› pick; rw [h]; simp [arg, size]
  · exact size_without (h.choose_spec.2 pick)
  · exact size_look (fld_eq (h.choose_spec.2 pick))

/-- Nothing in common. -/
def Differ (f : I → Ty) : Prop :=
  (¬ ∃ c, Atom c ∧ ∀ i, f i = c) ∧ (¬ ∀ i, ∃ a b, f i = .arr a b) ∧ (¬ ∀ i, ∃ a, f i = .typ a) ∧ (¬ ∀ i, ∃ r, f i = .rcd r) ∧
    (¬ ∃ c, ∀ i, ∃ a, f i = .app c a) ∧ (¬ ∀ i, ∃ b, f i = .lam b) ∧ ¬ ∃ l ∈ L, ∀ i, ((f i).look l).isSome

variable {L}

theorem merge_atom (φ : (I → Ty) → Ty) {c : Ty} (h : Atom c) : merge L φ (fun _ => c) = c := by
  rw [merge, dite_eq_left ⟨c, h, fun _ => rfl⟩]

private theorem not_atom {f : I → Ty} (h : ∀ i, ¬ Atom (f i)) : ¬ ∃ c, Atom c ∧ ∀ i, f i = c :=
  fun ⟨_, hc, h'⟩ => h pick (h' pick ▸ hc)

theorem merge_arr (φ : (I → Ty) → Ty) (a b : I → Ty) : merge L φ (fun i => .arr (a i) (b i)) = .arr (merge L φ a) (merge L φ b) := by
  rw [merge, dite_eq_right (not_atom fun _ => id), dite_eq_left fun i => ⟨a i, b i, rfl⟩]; rfl

theorem merge_typ (φ : (I → Ty) → Ty) (a : I → Ty) : merge L φ (fun i => .typ (a i)) = .typ (merge L φ a) := by
  rw [merge, dite_eq_right (not_atom fun _ => id), dite_eq_right (fun h => by obtain ⟨_, _, h⟩ := h pick; cases h), dite_eq_left fun i => ⟨a i, rfl⟩]; rfl

theorem merge_rcd (φ : (I → Ty) → Ty) (a : I → Ty) : merge L φ (fun i => .rcd (a i)) = .rcd (merge L φ a) := by
  rw [merge, dite_eq_right (not_atom fun _ => id), dite_eq_right (fun h => by obtain ⟨_, _, h⟩ := h pick; cases h),
    dite_eq_right (fun h => by obtain ⟨_, h⟩ := h pick; cases h), dite_eq_left fun i => ⟨a i, rfl⟩]; rfl

theorem merge_app (φ : (I → Ty) → Ty) (c : Nat) (a : I → Ty) : merge L φ (fun i => .app c (a i)) = .app c (merge L φ a) := by
  have h : ∃ c', ∀ i, ∃ a', (fun i => Ty.app c (a i)) i = .app c' a' := ⟨c, fun i => ⟨a i, rfl⟩⟩
  have hc : h.choose = c := by obtain ⟨_, h'⟩ := h.choose_spec pick; injection h' with h' _; exact h'.symm
  rw [merge, dite_eq_right (not_atom fun _ => id), dite_eq_right (fun h => by obtain ⟨_, _, h⟩ := h pick; cases h),
    dite_eq_right (fun h => by obtain ⟨_, h⟩ := h pick; cases h), dite_eq_right (fun h => by obtain ⟨_, h⟩ := h pick; cases h), dite_eq_left h, hc]; rfl

theorem merge_lam (φ : (I → Ty) → Ty) (b : I → Ty) : merge L φ (fun i => .lam (b i)) = .lam (merge L φ b) := by
  rw [merge, dite_eq_right (not_atom fun _ => id), dite_eq_right (fun h => by obtain ⟨_, _, h⟩ := h pick; cases h),
    dite_eq_right (fun h => by obtain ⟨_, h⟩ := h pick; cases h), dite_eq_right (fun h => by obtain ⟨_, h⟩ := h pick; cases h),
    dite_eq_right (fun h => by obtain ⟨_, h⟩ := h; obtain ⟨_, h⟩ := h pick; cases h), dite_eq_left fun i => ⟨b i, rfl⟩]; rfl

theorem merge_differ (φ : (I → Ty) → Ty) {f : I → Ty} (h : Differ L f) : merge L φ f = φ f := by
  obtain ⟨h₁, h₂, h₃, h₄, h₆, h₇, h₅⟩ := h
  rw [merge, dite_eq_right h₁, dite_eq_right h₂, dite_eq_right h₃, dite_eq_right h₄, dite_eq_right h₆, dite_eq_right h₇, dite_eq_right h₅]

private theorem is_cons {l : String} : ∀ {r : Ty}, (r.look l).isSome → ∃ m a r', r = .cons m a r'
  | .cons m a r', _ => ⟨m, a, r', rfl⟩

private theorem merge_some (φ : (I → Ty) → Ty) {f : I → Ty} (h : ∃ l ∈ L, ∀ i, ((f i).look l).isSome) :
    merge L φ f = (merge L φ fun i => (f i).without [h.choose]).insert h.choose (merge L φ fun i => fld h.choose (f i)) := by
  have hc := fun i => is_cons (h.choose_spec.2 i)
  rw [merge, dite_eq_right (not_atom fun i => by obtain ⟨_, _, _, h⟩ := hc i; rw [h]; exact id),
    dite_eq_right (fun h' => by obtain ⟨_, _, _, h⟩ := hc pick; obtain ⟨_, _, h'⟩ := h' pick; rw [h] at h'; cases h'),
    dite_eq_right (fun h' => by obtain ⟨_, _, _, h⟩ := hc pick; obtain ⟨_, h'⟩ := h' pick; rw [h] at h'; cases h'),
    dite_eq_right (fun h' => by obtain ⟨_, _, _, h⟩ := hc pick; obtain ⟨_, h'⟩ := h' pick; rw [h] at h'; cases h'),
    dite_eq_right (fun h' => by obtain ⟨_, _, _, h⟩ := hc pick; obtain ⟨_, h'⟩ := h'; obtain ⟨_, h'⟩ := h' pick; rw [h] at h'; cases h'),
    dite_eq_right (fun h' => by obtain ⟨_, _, _, h⟩ := hc pick; obtain ⟨_, h'⟩ := h' pick; rw [h] at h'; cases h'), dite_eq_left h]

/-- The label may be chosen freely. -/
theorem merge_look (φ : (I → Ty) → Ty) {l : String} (hl : l ∈ L) : ∀ {f : I → Ty}, (∀ i, ((f i).look l).isSome) →
    merge L φ f = (merge L φ fun i => (f i).without [l]).insert l (merge L φ fun i => fld l (f i)) := by
  suffices H : ∀ n, ∀ {l : String}, l ∈ L → ∀ {f : I → Ty}, (f pick).size ≤ n → (∀ i, ((f i).look l).isSome) →
      merge L φ f = (merge L φ fun i => (f i).without [l]).insert l (merge L φ fun i => fld l (f i)) from
    fun {_} h => H _ hl (Nat.le_refl _) h
  intro n
  induction n with
  | zero => intro l _ f h h'; have := size_look (fld_eq (h' pick)); omega
  | succ n ih =>
    intro l hl f hs hf
    have h : ∃ l ∈ L, ∀ i, ((f i).look l).isSome := ⟨l, hl, hf⟩
    rw [merge_some φ h]
    obtain ⟨hm, hfm⟩ := h.choose_spec
    generalize h.choose = m at hm hfm
    by_cases hlm : l = m
    · subst hlm; rfl
    · have s₁ := size_without (hf pick)
      have s₂ := size_without (hfm pick)
      have e₁ : ∀ i, ((f i).without [m]).look l = (f i).look l := fun i => by simp [look_without, hlm]
      have e₂ : ∀ i, ((f i).without [l]).look m = (f i).look m := fun i => by simp [look_without, Ne.symm hlm]
      rw [ih hl (f := fun i => (f i).without [m]) (by omega) (fun i => by rw [e₁]; exact hf i),
        ih hm (f := fun i => (f i).without [l]) (by omega) (fun i => by rw [e₂]; exact hfm i), insert_comm hlm]
      simp only [fld, e₁, e₂, without_without]
      congr 3
      funext i
      exact without_congr (by simp [or_comm]) _

theorem merge_insert (φ : (I → Ty) → Ty) {l : String} (hl : l ∈ L) {a r : I → Ty} (h : ∀ i, (r i).look l = none) :
    merge L φ (fun i => (r i).insert l (a i)) = (merge L φ r).insert l (merge L φ a) := by
  rw [merge_look φ hl fun i => by rw [look_insert (h i)]; rfl]
  simp only [fld, without_insert (h _), look_insert (h _), Option.getD_some]

/-- Induction over the parts that a family has in common. -/
theorem family_induct {P : (I → Ty) → Prop} (atom : ∀ c, Atom c → P fun _ => c) (arr : ∀ a b, P a → P b → P fun i => .arr (a i) (b i))
    (typ : ∀ a, P a → P fun i => .typ (a i)) (rcd : ∀ a, P a → P fun i => .rcd (a i))
    (app : ∀ c a, P a → P fun i => .app c (a i)) (lam : ∀ b, P b → P fun i => .lam (b i))
    (row : ∀ l ∈ L, ∀ f, (∀ i, ((f i).look l).isSome) → P (fun i => fld l (f i)) → P (fun i => (f i).without [l]) → P f)
    (differ : ∀ f, Differ L f → P f) : ∀ f, P f := by
  suffices H : ∀ n, ∀ f : I → Ty, (f pick).size ≤ n → P f from fun f => H _ f (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro f h; exact absurd h (by cases f pick <;> simp [size])
  | succ n ih =>
    intro f hs
    by_cases h₁ : ∃ c, Atom c ∧ ∀ i, f i = c
    · obtain ⟨c, hc, h⟩ := h₁; rw [show f = fun _ => c from funext h]; exact atom c hc
    by_cases h₂ : ∀ i, ∃ a b, f i = .arr a b
    · have e : f = fun i => .arr (dom (f i)) (cod (f i)) := funext fun i => by obtain ⟨a, b, h⟩ := h₂ i; rw [h]; rfl
      rw [e] at hs ⊢; simp only [size] at hs; exact arr _ _ (ih _ (by omega)) (ih _ (by omega))
    by_cases h₃ : ∀ i, ∃ a, f i = .typ a
    · have e : f = fun i => .typ (arg (f i)) := funext fun i => by obtain ⟨a, h⟩ := h₃ i; rw [h]; rfl
      rw [e] at hs ⊢; simp only [size] at hs; exact typ _ (ih _ (by omega))
    by_cases h₄ : ∀ i, ∃ a, f i = .rcd a
    · have e : f = fun i => .rcd (arg (f i)) := funext fun i => by obtain ⟨a, h⟩ := h₄ i; rw [h]; rfl
      rw [e] at hs ⊢; simp only [size] at hs; exact rcd _ (ih _ (by omega))
    by_cases h₆ : ∃ c, ∀ i, ∃ a, f i = .app c a
    · obtain ⟨c, h₆⟩ := h₆
      have e : f = fun i => .app c (arg (f i)) := funext fun i => by obtain ⟨a, h⟩ := h₆ i; rw [h]; rfl
      rw [e] at hs ⊢; simp only [size] at hs; exact app _ _ (ih _ (by omega))
    by_cases h₇ : ∀ i, ∃ b, f i = .lam b
    · have e : f = fun i => .lam (arg (f i)) := funext fun i => by obtain ⟨a, h⟩ := h₇ i; rw [h]; rfl
      rw [e] at hs ⊢; simp only [size] at hs; exact lam _ (ih _ (by omega))
    by_cases h₅ : ∃ l ∈ L, ∀ i, ((f i).look l).isSome
    · obtain ⟨l, hl, h⟩ := h₅
      have s₁ := size_look (fld_eq (h pick)); have s₂ := size_without (h pick)
      exact row l hl f h (ih _ (by omega)) (ih _ (by omega))
    exact differ f ⟨h₁, h₂, h₃, h₄, h₆, h₇, h₅⟩

end

end OneML.Principal
