import RowModules.UndecidableU

/-!
# Equivalence with the encoding is free (step 3 of `docs/levels.md`, 2026-12-23)

`Good` signatures: records, row components, and functors into `{}` whose row parameters are each shown by a
component `⟨..ρ⟩`. The encoding of rowing machines consists of them. `free_equiv`: a well-formed signature that
is equivalent to a good one is so at cost 0, that is, without putting a row with content for a parameter.

The equivalent signature may bind further parameters, which do not matter. The induction (`core`) compares
`t` with `Y` under two readings of the variables of `Y`, one for each direction. A row variable of `Y` is
*linked* to one of `t`; or *plus*: a rigid variable, unknown to `t`, in the direction `Y ≤ t`; or
*minus*: the same for `t ≤ Y`. Whatever was put for the others, the empty row does.
-/

open RowModules

namespace RowMachine

/-! ## Good signatures -/

/-- The row variable `i` is shown by a component `⟨..i⟩`, in the record or in a record inside it. -/
inductive Root (i : Nat) : Row2 → Prop
  | here {r : Row2} {l : Label} : (l, .rcomp (.tail (.var i))) ∈ r.fields → Root i r
  | there {r r' : Row2} {l : Label} : (l, .str r') ∈ r.fields → Root i r' → Root i r

inductive Good : Sig2 → Prop
  | str {r : Row2} : r.labels.Nodup → (∀ p ∈ r.fields, Good p.2) → Good (.str r)
  | rcomp {r : Row2} : Good (.str r) → Good (.rcomp r)
  | fct {N : Nat} {r : Row2} : Good (.str r) → (∀ i < N, Root i r) → Good (negEx N (.str r))

/-! ## Rows without content -/

/-- The row is just the variable `v`. -/
def IsVar (w : Tail2) (v : Nat) : Prop := w.fields = [] ∧ w.tailVar = some v
/-- The row is empty. -/
def IsNil (w : Tail2) : Prop := w.fields = [] ∧ w.tailVar = none

theorem isVar_var (v : Nat) : IsVar (.var v) v := ⟨rfl, rfl⟩
theorem isNil_nil : IsNil (.nest .nil) := ⟨rfl, rfl⟩

theorem IsVar.sub {w : Tail2} {v u : Nat} {σ : Subst2} (h : IsVar w v) (hσ : IsVar (σ.row v) u) :
    IsVar (w.subst σ) u :=
  ⟨by rw [Tail2.subst_fields, h.1, h.2]; simp [hσ.1], by rw [Tail2.subst_tailVar, h.2]; simp [hσ.2]⟩

theorem IsVar.sub_nil {w : Tail2} {v : Nat} {σ : Subst2} (h : IsVar w v) (hσ : IsNil (σ.row v)) :
    IsNil (w.subst σ) :=
  ⟨by rw [Tail2.subst_fields, h.1, h.2]; simp [hσ.1], by rw [Tail2.subst_tailVar, h.2]; simp [hσ.2]⟩

theorem IsNil.sub {w : Tail2} {σ : Subst2} (h : IsNil w) : IsNil (w.subst σ) :=
  ⟨by rw [Tail2.subst_fields, h.1, h.2]; rfl, by rw [Tail2.subst_tailVar, h.2]; rfl⟩

theorem IsVar.shift {w : Tail2} {v : Nat} (h : IsVar w v) (m : Nat) : IsVar (w.shift m) (v + m) :=
  ⟨by rw [Tail2.shift, Tail2.rename_fields, h.1]; rfl, by rw [Tail2.shift, Tail2.rename_tailVar, h.2]; rfl⟩
theorem IsNil.shift {w : Tail2} (h : IsNil w) (m : Nat) : IsNil (w.shift m) :=
  ⟨by rw [Tail2.shift, Tail2.rename_fields, h.1]; rfl, by rw [Tail2.shift, Tail2.rename_tailVar, h.2]; rfl⟩

theorem IsVar.uniq {w : Tail2} {u v : Nat} (h : IsVar w u) (h' : IsVar w v) : u = v := by
  have := h.2; rw [h'.2] at this; exact (Option.some.inj this).symm

theorem mem_sub {σ : Subst2} {r : Row2} {l : Label} {s : Sig2} : (l, s) ∈ (r.subst σ).fields ↔
    (∃ s₀, (l, s₀) ∈ r.fields ∧ s = s₀.subst σ) ∨ ∃ z, r.tailVar = some z ∧ (l, s) ∈ (σ.row z).fields := by
  rw [Row2.subst_fields, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨⟨l', s₀⟩, hm, e⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact .inl ⟨s₀, hm, rfl⟩
    · cases ht : r.tailVar with
      | none => rw [ht] at h; cases h
      | some z => rw [ht] at h; exact .inr ⟨z, rfl, h⟩
  · rintro (⟨s₀, h, rfl⟩ | ⟨z, ht, h⟩)
    · exact .inl (List.mem_map.mpr ⟨(l, s₀), h, rfl⟩)
    · exact .inr (by rw [ht]; exact h)

/-! ## Inversion -/

theorem CH.str_inv {Γ : Ctx2} {n c : Nat} {a b : Row2} (h : CH Γ n c (.str a) (.str b)) :
    a.TailLe b ∧ ∀ {l s₂}, (l, s₂) ∈ b.fields → ∃ s₁, (l, s₁) ∈ a.fields ∧ CH Γ n c s₁ s₂ := by
  cases h with
  | refl => exact ⟨.inr rfl, fun h => ⟨_, h, .refl⟩⟩
  | str g t => exact ⟨t, fun h => by obtain ⟨s, h₁, h₂⟩ := g.inv h; exact ⟨s, h₁, h₂.mono (by omega) (by omega)⟩⟩

theorem CH.rcomp_inv {Γ : Ctx2} {n c : Nat} {a b : Row2} (h : CH Γ n c (.rcomp a) (.rcomp b)) :
    CH Γ n c (.str a) (.str b) ∧ CH Γ n c (.str b) (.str a) := by
  cases h with
  | refl => exact ⟨.refl, .refl⟩
  | rcomp h₁ h₂ => exact ⟨h₁.mono (by omega) (by omega), h₂.mono (by omega) (by omega)⟩

/-- Row witnesses as they are used below. -/
theorem WOk.row {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} (h : WOk Γ ks ts rs)
    {i : Nat} (hi : i < ks.length) {L : RowK} (hk : ks[i] = .row L) :
    (rs i).WK Γ ∧ (rs i).WF Γ ∧ (rs i).Fits Γ L.lacks := by
  have := h i hi; rw [hk] at this; exact this

theorem WOk.self (Γ : Ctx2) (ks : List Kind2) : WOk (ks ++ Γ) ks Ty.var Tail2.var := by
  intro i hi
  have hg : (ks ++ Γ)[i]? = some ks[i] := by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  split
  · rename_i hk; rw [hk] at hg; exact hg
  · rename_i L hk; rw [hk] at hg; exact ⟨⟨L, hg⟩, trivial, Tail2.var_fits hg⟩

theorem CH.fct_inv {Γ : Ctx2} {n c : Nat} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : CH Γ n c (.fct ks s x) (.fct ks' s' x')) : ∃ ts rs, WOk (ks' ++ Γ) ks ts rs ∧
      CH (ks' ++ Γ) n c s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
      ∃ m, CA (ks' ++ Γ) m c (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' := by
  cases h with
  | refl =>
    refine ⟨Ty.var, Tail2.var, WOk.self Γ ks, ?_, 1, ?_⟩
    · rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact .refl
    · rw [ASig2.subst_ext (Subst2.inst_self _), ASig2.subst_id]
      obtain ⟨kx, X⟩ := x
      exact .ex Ty.var Tail2.var (WOk.self _ kx) (by
        rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact .refl)
  | fct ts rs w hc d e =>
    exact ⟨ts, rs, w, d.mono (by omega) (by omega), _, e.mono (Nat.le_refl _) (by omega)⟩

/-- Fields, each at its own height. -/
theorem CF.of_all {Γ : Ctx2} {c : Nat} {r : Row2} : ∀ {fs : List (Label × Sig2)},
    (∀ l s₂, (l, s₂) ∈ fs → ∃ s₁ m, (l, s₁) ∈ r.fields ∧ CH Γ m c s₁ s₂) → ∃ m, CF Γ m c r fs
  | [], _ => ⟨0, .nil⟩
  | (l, s) :: fs, h => by
      obtain ⟨s₁, m₁, h₁, d⟩ := h l s (List.mem_cons_self ..)
      obtain ⟨m₂, g⟩ := CF.of_all (fs := fs) fun l s hm => h l s (List.mem_cons_of_mem _ hm)
      exact ⟨max m₁ m₂, .cons h₁ (d.mono (by omega) (Nat.le_refl _)) (g.mono (by omega) (Nat.le_refl _))⟩

theorem CH.of_all {Γ : Ctx2} {c : Nat} {a b : Row2} (t : a.TailLe b)
    (h : ∀ l s₂, (l, s₂) ∈ b.fields → ∃ s₁ m, (l, s₁) ∈ a.fields ∧ CH Γ m c s₁ s₂) :
    ∃ m, CH Γ m c (.str a) (.str b) := by
  obtain ⟨m, g⟩ := CF.of_all h; exact ⟨m + 1, .str g t⟩

/-- Shapes. -/
theorem shape_str {Γ : Ctx2} {n c : Nat} {a : Row2} {Y : Sig2} {σ : Subst2}
    (h : CH Γ n c (.str a) (Y.subst σ) ∨ CH Γ n c (Y.subst σ) (.str a)) : ∃ y, Y = .str y := by
  cases Y with
  | str y => exact ⟨y, rfl⟩
  | _ => rcases h with h | h <;> simp only [Sig2.subst] at h <;> cases h
theorem shape_rcomp {Γ : Ctx2} {n c : Nat} {a : Row2} {Y : Sig2} {σ : Subst2}
    (h : CH Γ n c (.rcomp a) (Y.subst σ) ∨ CH Γ n c (Y.subst σ) (.rcomp a)) : ∃ y, Y = .rcomp y := by
  cases Y with
  | rcomp y => exact ⟨y, rfl⟩
  | _ => rcases h with h | h <;> simp only [Sig2.subst] at h <;> cases h
theorem shape_fct {Γ : Ctx2} {n c : Nat} {ks : List Kind2} {s : Sig2} {x : ASig2} {Y : Sig2} {σ : Subst2}
    (h : CH Γ n c (.fct ks s x) (Y.subst σ)) : ∃ g y z, Y = .fct g y z := by
  cases Y with
  | fct g y z => exact ⟨g, y, z, rfl⟩
  | _ => simp only [Sig2.subst] at h; cases h

/-! ## Matching the fields of two records -/

/-- `t ≤ Y` in one reading and `Y ≤ t` in another give, for each field of `t`, the one of `Y`, with both
comparisons. `hz`: no field of `Y` comes from its tail in the second reading, or the first excludes it. -/
theorem match_fields {Θa Θb Λ : Ctx2} {n c n' c' : Nat} {r y : Row2} {α β σa σb : Subst2}
    (nr : r.labels.Nodup) (wy : (Sig2.str y).WF Λ) (hα : ∀ φ, (α.row φ).fields = [])
    (hz : ∀ z, (σb.row z).fields = [] ∨ ∃ v, (σa.row z).tailVar = some v ∧ ∀ φ, (α.row φ).tailVar ≠ some v)
    (ha : CH Θa n c (.str (r.subst α)) (.str (y.subst σa)))
    (hb : CH Θb n' c' (.str (y.subst σb)) (.str (r.subst β))) :
    (∀ {l t}, (l, t) ∈ r.fields → ∃ s, (l, s) ∈ y.fields ∧ CH Θa n c (t.subst α) (s.subst σa) ∧
      CH Θb n' c' (s.subst σb) (t.subst β)) ∧
    ∀ {l s}, (l, s) ∈ y.fields → ∃ t, (l, t) ∈ r.fields ∧ CH Θa n c (t.subst α) (s.subst σa) := by
  obtain ⟨ta, fa⟩ := ha.str_inv
  obtain ⟨tb, fb⟩ := hb.str_inv
  have back : ∀ {l s}, (l, s) ∈ y.fields → ∃ t, (l, t) ∈ r.fields ∧ CH Θa n c (t.subst α) (s.subst σa) := by
    intro l s hs
    obtain ⟨s₁, h₁, d⟩ := fa (mem_sub.mpr (.inl ⟨s, hs, rfl⟩))
    rcases mem_sub.mp h₁ with ⟨t, ht, rfl⟩ | ⟨z, -, h⟩
    · exact ⟨t, ht, d⟩
    · rw [hα] at h; cases h
  refine ⟨fun {l t} ht => ?_, back⟩
  obtain ⟨s₁, h₁, d⟩ := fb (mem_sub.mpr (.inl ⟨t, ht, rfl⟩))
  rcases mem_sub.mp h₁ with ⟨s, hs, rfl⟩ | ⟨z, hy, h⟩
  · obtain ⟨t', ht', d'⟩ := back hs
    have : t' = t := by
      have e₁ := Row2.lookup_of_mem nr ht
      have e₂ := Row2.lookup_of_mem nr ht'
      rw [e₁] at e₂; exact (Option.some.inj e₂).symm
    exact ⟨s, hs, this ▸ d', d⟩
  · -- the tail of `Y` would be a variable that `t` does not have
    rcases hz z with e | ⟨v, hv, hf⟩
    · rw [e] at h; cases h
    · exfalso
      have e : (y.subst σa).tailVar = some v := by rw [Row2.subst_tailVar, hy]; exact hv
      rcases ta with h' | h'
      · rw [e] at h'; cases h'
      · rw [e, Row2.subst_tailVar] at h'
        cases ht : r.tailVar with
        | none => rw [ht] at h'; cases h'
        | some φ => rw [ht] at h'; exact hf φ h'.symm

/-! ## Readings -/

/-- How a row variable of `Y` relates to those of `t`. -/
inductive Cls where
  | linked (φ : Nat)
  | plus
  | minus

def Cls.swap : Cls → Cls
  | .linked φ => .linked φ
  | .plus => .minus
  | .minus => .plus

/-- The two readings: `α, β` of the variables of `t`, as `va, vb`; `σa, σb` of those of `Y`. -/
structure Reads (α β σa σb : Subst2) (va vb : Nat → Nat) (cls : Nat → Cls) : Prop where
  a : ∀ φ, IsVar (α.row φ) (va φ)
  b : ∀ φ, IsVar (β.row φ) (vb φ)
  y : ∀ z, match cls z with
    | .linked φ => IsVar (σa.row z) (va φ) ∧ IsVar (σb.row z) (vb φ)
    | .plus => ∃ v, IsVar (σb.row z) v ∧ ∀ φ, v ≠ vb φ
    | .minus => ∃ v, IsVar (σa.row z) v ∧ ∀ φ, v ≠ va φ

theorem Reads.swap {α β σa σb : Subst2} {va vb : Nat → Nat} {cls : Nat → Cls}
    (h : Reads α β σa σb va vb cls) : Reads β α σb σa vb va fun z => (cls z).swap :=
  ⟨h.b, h.a, fun z => by
    have := h.y z
    cases hc : cls z with
    | linked φ => simp only [hc, Cls.swap] at this ⊢; exact ⟨this.2, this.1⟩
    | plus => simp only [hc, Cls.swap] at this ⊢; exact this
    | minus => simp only [hc, Cls.swap] at this ⊢; exact this⟩

/-- A choice for the variables of `Y` in the direction `t ≤ Y`: any for *minus*. -/
def FitsA (va : Nat → Nat) (cls : Nat → Cls) (τ : Subst2) : Prop := ∀ z, match cls z with
  | .linked φ => IsVar (τ.row z) (va φ)
  | .plus => IsNil (τ.row z)
  | .minus => True
/-- In the direction `Y ≤ t`: any for *plus*. -/
def FitsB (vb : Nat → Nat) (cls : Nat → Cls) (τ : Subst2) : Prop := ∀ z, match cls z with
  | .linked φ => IsVar (τ.row z) (vb φ)
  | .plus => True
  | .minus => IsNil (τ.row z)

theorem Reads.hz {α β σa σb : Subst2} {va vb : Nat → Nat} {cls : Nat → Cls}
    (h : Reads α β σa σb va vb cls) (z : Nat) :
    (σb.row z).fields = [] ∨ ∃ v, (σa.row z).tailVar = some v ∧ ∀ φ, (α.row φ).tailVar ≠ some v := by
  have := h.y z
  cases hc : cls z with
  | linked φ => simp only [hc] at this; exact .inl this.2.1
  | plus => simp only [hc] at this; obtain ⟨v, hv, -⟩ := this; exact .inl hv.1
  | minus =>
    simp only [hc] at this
    obtain ⟨v, hv, hf⟩ := this
    exact .inr ⟨v, hv.2, fun φ e => hf φ (by rw [(h.a φ).2] at e; exact (Option.some.inj e).symm)⟩

/-- What is to be shown of a good `t`: for any `Y`, in any readings, the comparisons can be had for
free. -/
def Claim (t : Sig2) : Prop :=
  ∀ {Θa Θb Λ : Ctx2} {n c n' c' : Nat} {Y : Sig2} {α β σa σb : Subst2} {va vb : Nat → Nat} {cls : Nat → Cls},
    Reads α β σa σb va vb cls → Y.WF Λ → CH Θa n c (t.subst α) (Y.subst σa) →
    CH Θb n' c' (Y.subst σb) (t.subst β) →
    (∀ τ, FitsA va cls τ → ∃ m, CH Θa m 0 (t.subst α) (Y.subst τ)) ∧
    ∀ τ, FitsB vb cls τ → ∃ m, CH Θb m 0 (Y.subst τ) (t.subst β)

theorem claim_str {r : Row2} (nr : r.labels.Nodup) (ih : ∀ p ∈ r.fields, Claim p.2) : Claim (.str r) := by
  intro Θa Θb Λ n c n' c' Y α β σa σb va vb cls R wY ha hb
  obtain ⟨y, rfl⟩ := shape_str (.inl ha)
  have ha : CH Θa n c (.str (r.subst α)) (.str (y.subst σa)) := ha
  have hb : CH Θb n' c' (.str (y.subst σb)) (.str (r.subst β)) := hb
  obtain ⟨m₁, m₂⟩ := match_fields nr wY (fun φ => (R.a φ).1) R.hz ha hb
  have wy : ∀ {l s}, (l, s) ∈ y.fields → s.WF Λ := fun h => Row2.WF_of_fields wY.2.2 _ h
  have same : ∀ {l s t}, (l, s) ∈ y.fields → (l, t) ∈ r.fields →
      CH Θa n c (t.subst α) (s.subst σa) ∧ CH Θb n' c' (s.subst σb) (t.subst β) := by
    intro l s t hs ht
    obtain ⟨s', hs', d₁, d₂⟩ := m₁ ht
    have e₁ := Row2.lookup_of_mem wY.1.1 hs
    rw [Row2.lookup_of_mem wY.1.1 hs'] at e₁
    cases e₁; exact ⟨d₁, d₂⟩
  -- the tail of `Y` is not *minus*
  have notMinus : ∀ {z}, y.tailVar = some z → cls z ≠ .minus := by
    intro z hz hc
    have := R.y z
    simp only [hc] at this
    obtain ⟨v, hv, hf⟩ := this
    rcases ha.str_inv.1 with h' | h' <;> rw [Row2.subst_tailVar, hz] at h'
    · simp only [Option.bind_some] at h'; rw [hv.2] at h'; cases h'
    · simp only [Option.bind_some] at h'
      rw [hv.2, Row2.subst_tailVar] at h'
      cases ht : r.tailVar with
      | none => rw [ht] at h'; cases h'
      | some φ =>
        rw [ht] at h'; simp only [Option.bind_some] at h'
        rw [(R.a φ).2] at h'; exact hf φ (Option.some.inj h')
  refine ⟨fun τ hτ => CH.of_all ?_ fun l s hs => ?_, fun τ hτ => CH.of_all ?_ fun l s hs => ?_⟩
  · -- tails, `t ≤ Y`
    unfold Row2.TailLe
    cases hz : y.tailVar with
    | none => left; rw [Row2.subst_tailVar, hz]; rfl
    | some z =>
      have hc := notMinus hz
      have t := hτ z
      have t' := R.y z
      cases hcz : cls z with
      | minus => exact absurd hcz hc
      | plus => left; simp only [hcz] at t; rw [Row2.subst_tailVar, hz]; exact t.2
      | linked φ =>
        right
        simp only [hcz] at t t'
        rcases ha.str_inv.1 with h' | h' <;> rw [Row2.subst_tailVar, hz] at h'
        · simp only [Option.bind_some] at h'; rw [t'.1.2] at h'; cases h'
        · simp only [Option.bind_some] at h'
          rw [← h', t'.1.2, Row2.subst_tailVar, hz]; exact t.2
  · rcases mem_sub.mp hs with ⟨s₀, h₀, rfl⟩ | ⟨z, hz, h⟩
    · obtain ⟨t, ht, -⟩ := m₂ h₀
      obtain ⟨d₁, d₂⟩ := same h₀ ht
      obtain ⟨m, d⟩ := (ih _ ht R (wy h₀) d₁ d₂).1 τ hτ
      exact ⟨_, m, mem_sub.mpr (.inl ⟨t, ht, rfl⟩), d⟩
    · have t := hτ z
      cases hcz : cls z with
      | minus => exact absurd hcz (notMinus hz)
      | plus => simp only [hcz] at t; rw [t.1] at h; cases h
      | linked φ => simp only [hcz] at t; rw [t.1] at h; cases h
  · -- tails, `Y ≤ t`
    unfold Row2.TailLe
    cases ht : r.tailVar with
    | none => left; rw [Row2.subst_tailVar, ht]; rfl
    | some φ =>
      right
      have e : (r.subst β).tailVar = some (vb φ) := by rw [Row2.subst_tailVar, ht]; exact (R.b φ).2
      rcases hb.str_inv.1 with h' | h'
      · rw [e] at h'; cases h'
      · rw [e, Row2.subst_tailVar] at h'
        cases hz : y.tailVar with
        | none => rw [hz] at h'; cases h'
        | some z =>
          rw [hz] at h'; simp only [Option.bind_some] at h'
          have t := hτ z
          have t' := R.y z
          rw [e, Row2.subst_tailVar, hz]
          cases hcz : cls z with
          | minus => exact absurd hcz (notMinus hz)
          | plus =>
            simp only [hcz] at t'
            obtain ⟨v, hv, hf⟩ := t'
            rw [hv.2] at h'; exact absurd (Option.some.inj h').symm (hf φ)
          | linked φ' =>
            simp only [hcz] at t t'
            rw [t'.2.2] at h'
            simp only [Option.bind_some, t.2]; exact h'
  · rcases mem_sub.mp hs with ⟨t, ht, rfl⟩ | ⟨z, -, h⟩
    · obtain ⟨s₀, h₀, d₁, d₂⟩ := m₁ ht
      obtain ⟨m, d⟩ := (ih _ ht R (wy h₀) d₁ d₂).2 τ hτ
      exact ⟨_, m, mem_sub.mpr (.inl ⟨s₀, h₀, rfl⟩), d⟩
    · rw [(R.b z).1] at h; cases h

theorem claim_rcomp {r : Row2} (ih : Claim (.str r)) : Claim (.rcomp r) := by
  intro Θa Θb Λ n c n' c' Y α β σa σb va vb cls R wY ha hb
  obtain ⟨y, rfl⟩ := shape_rcomp (.inl ha)
  obtain ⟨a₁, a₂⟩ := CH.rcomp_inv (a := r.subst α) (b := y.subst σa) ha
  obtain ⟨b₁, b₂⟩ := CH.rcomp_inv (a := y.subst σb) (b := r.subst β) hb
  have w : (Sig2.str y).WF Λ := wY
  obtain ⟨X₁, X₂⟩ := ih (Y := .str y) R w a₁ b₁
  obtain ⟨Z₁, Z₂⟩ := ih (Y := .str y) R.swap w b₂ a₂
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨m, d⟩ := X₁ τ hτ
    obtain ⟨k, e⟩ := Z₂ τ fun z => by
      have := hτ z
      cases hc : cls z <;> simp only [hc, Cls.swap] at this ⊢ <;> exact this
    exact ⟨max m k + 1, .rcomp (d.mono (by omega) (Nat.le_refl _)) (e.mono (by omega) (Nat.le_refl _))⟩
  · obtain ⟨m, d⟩ := X₂ τ hτ
    obtain ⟨k, e⟩ := Z₁ τ fun z => by
      have := hτ z
      cases hc : cls z <;> simp only [hc, Cls.swap] at this ⊢ <;> exact this
    exact ⟨max m k + 1, .rcomp (d.mono (by omega) (Nat.le_refl _)) (e.mono (by omega) (Nat.le_refl _))⟩

/-! ## Functors -/

theorem lift_inst_row (σ : Subst2) (k m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) (i : Nat) :
    ((σ.lift k).comp (Subst2.inst k m ts rs)).row i = if i < k then rs i else (σ.row (i - k)).shift m := by
  simp only [Subst2.comp, Subst2.lift]
  split
  · rename_i h; simp [Tail2.subst, Subst2.inst, h]
  · rw [Tail2.shift_subst_inst]

theorem lift_row' (σ : Subst2) (k i : Nat) :
    (σ.lift k).row i = if i < k then .var i else (σ.row (i - k)).shift k := rfl

theorem fields_nil {w : Tail2} (h : ∀ l s, (l, s) ∉ w.fields) : w.fields = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun ⟨l, s⟩ => h l s

/-- **Parameters are matched.** The component `⟨..i⟩` of `t` meets a component `⟨..z⟩` of `Y`, for a parameter
`z` that stands for `i` one way, and that `i` stands for the other way. -/
theorem root_match {Θa Θb : Ctx2} {N G : Nat} {i : Nat} (hi : i < N) {α₂ β₂ σa₂ σb₂ : Subst2}
    (hα : ∀ φ, (α₂.row φ).fields = []) (hαi : α₂.row i = .var i)
    (hz : ∀ z, (σb₂.row z).fields = [] ∨ ∃ v, (σa₂.row z).tailVar = some v ∧ ∀ φ, (α₂.row φ).tailVar ≠ some v)
    (hb : ∀ z < G, σb₂.row z = .var z) (ha : ∀ z, ¬ z < G → ∀ v, (σa₂.row z).tailVar = some v → N ≤ v)
    {r : Row2} (hr : Root i r) : Good (.str r) → ∀ {Λ : Ctx2} {y : Row2} {n c n' c' : Nat},
    (Sig2.str y).WF Λ → CH Θa n c (.str (r.subst α₂)) (.str (y.subst σa₂)) →
    CH Θb n' c' (.str (y.subst σb₂)) (.str (r.subst β₂)) →
    ∃ z < G, IsVar (β₂.row i) z ∧ IsVar (σa₂.row z) i := by
  induction hr with
  | @here r l hl =>
    intro hg Λ y n c n' c' wy h₁ h₂
    cases hg with
    | str nr _ =>
    obtain ⟨s, -, d₁, d₂⟩ := (match_fields nr wy hα hz h₁ h₂).1 hl
    obtain ⟨q, rfl⟩ := shape_rcomp (.inl d₁)
    simp only [Sig2.subst, Row2.subst, Tail2.subst, hαi] at d₁ d₂
    obtain ⟨a₁, a₂⟩ := d₁.rcomp_inv
    obtain ⟨b₁, b₂⟩ := d₂.rcomp_inv
    -- no fields
    have f₁ : ∀ l s, (l, s) ∉ (q.subst σa₂).fields := fun l s h => by
      obtain ⟨_, h', -⟩ := a₁.str_inv.2 h; simp [Row2.fields, Tail2.fields] at h'
    -- its tail is `i`
    have t₁ : (q.subst σa₂).tailVar = some i := by
      rcases a₂.str_inv.1 with h | h
      · simp [Row2.tailVar, Tail2.tailVar] at h
      · rw [← h]; rfl
    rw [Row2.subst_tailVar] at t₁
    cases hq : q.tailVar with
    | none => rw [hq] at t₁; cases t₁
    | some z =>
      rw [hq] at t₁; simp only [Option.bind_some] at t₁
      by_cases hzG : z < G
      case neg => exact absurd (ha z hzG i t₁) (by omega)
      have f₂ : ∀ l s, (l, s) ∉ (q.subst σb₂).fields := fun l s h => by
        rcases mem_sub.mp h with ⟨s₀, h₀, -⟩ | ⟨z', hz', h₀⟩
        · exact f₁ l _ (mem_sub.mpr (.inl ⟨s₀, h₀, rfl⟩))
        · rw [hq] at hz'; cases hz'
          rw [hb z hzG] at h₀; simp [Tail2.fields] at h₀
      refine ⟨z, hzG, ⟨fields_nil fun l s h => ?_, ?_⟩, fields_nil fun l s h => ?_, t₁⟩
      · obtain ⟨_, h', -⟩ := b₁.str_inv.2 (l := l) (s₂ := s) h; exact f₂ _ _ h'
      · have e : (q.subst σb₂).tailVar = some z := by rw [Row2.subst_tailVar, hq]; simp [hb z hzG, Tail2.tailVar]
        rcases b₂.str_inv.1 with h | h
        · rw [e] at h; cases h
        · rw [e] at h; exact h.symm
      · exact f₁ l s (mem_sub.mpr (.inr ⟨z, hq, h⟩))
  | @there r r' l hl _ ih =>
    intro hg Λ y n c n' c' wy h₁ h₂
    cases hg with
    | str nr hg =>
    obtain ⟨s, hs, d₁, d₂⟩ := (match_fields nr wy hα hz h₁ h₂).1 hl
    obtain ⟨y', rfl⟩ := shape_str (.inl d₁)
    exact ih (hg _ hl) (Row2.WF_of_fields wy.2.2 _ hs) d₁ d₂

theorem unitA_subst (σ : Subst2) : unitA.subst σ = unitA := rfl

/-- `{} ≤ x`: the result has no field, and its tail is empty in this reading. -/
theorem unit_inv {Γ : Ctx2} {n c : Nat} {x : ASig2} {σ : Subst2} (h : CA Γ n c unitA (x.subst σ)) :
    ∃ kx X, x = .ex kx (.str X) ∧ X.fields = [] ∧ ∀ u, X.tailVar = some u → ¬ u < kx.length →
      IsNil (σ.row (u - kx.length)) := by
  obtain ⟨kx, X₀⟩ := x
  cases h with
  | ex ts κ w d =>
  rw [Sig2.subst_comp] at d
  obtain ⟨X, rfl⟩ := shape_str (.inl d)
  obtain ⟨t, f⟩ := CH.str_inv (b := X.subst _) d
  have nf : ∀ l s, (l, s) ∉ (X.subst ((σ.lift kx.length).comp (Subst2.inst kx.length ([] : List Kind2).length ts κ))).fields :=
    fun l s h => by obtain ⟨_, h', -⟩ := f h; simp [Row2.fields] at h'
  refine ⟨kx, X, rfl, List.eq_nil_iff_forall_not_mem.mpr fun ⟨l, s⟩ h => nf l _ (mem_sub.mpr (.inl ⟨s, h, rfl⟩)),
    fun u hu hk => ?_⟩
  have row := lift_inst_row σ kx.length ([] : List Kind2).length ts κ u
  simp only [hk, ite_false] at row
  have e₁ : ((σ.row (u - kx.length)).shift ([] : List Kind2).length).fields = [] := by
    rw [← row]; exact fields_nil fun l s h => nf l s (mem_sub.mpr (.inr ⟨u, hu, h⟩))
  have e₂ : ((σ.row (u - kx.length)).shift ([] : List Kind2).length).tailVar = none := by
    rw [← row]
    rcases t with h | h <;> rw [Row2.subst_tailVar, hu] at h <;> simpa [Row2.tailVar] using h
  rw [Tail2.shift, Tail2.rename_fields] at e₁
  rw [Tail2.shift, Tail2.rename_tailVar] at e₂
  exact ⟨by simpa using e₁, by simpa using e₂⟩

theorem nil_wok (Γ : Ctx2) (ks : List Kind2) : WOk Γ ks (fun _ => .int) (fun _ => .nest .nil) := by
  intro i hi
  split
  · trivial
  · rename_i L _; exact ⟨trivial, trivial, (Interp.nil_fits Γ L).1⟩

/-- `{} ≤ x` for free, when the tail of `x` is read as empty. -/
theorem unit_free {Γ : Ctx2} {kx : List Kind2} {X : Row2} {σ : Subst2} (hf : X.fields = [])
    (ht : ∀ u, X.tailVar = some u → ¬ u < kx.length → IsNil (σ.row (u - kx.length))) :
    CA Γ 2 0 unitA ((ASig2.ex kx (.str X)).subst σ) := by
  refine .ex (ks := []) (ks' := kx) (fun _ => .int) (fun _ => .nest .nil) (nil_wok _ _) ?_
  rw [Sig2.subst_comp]
  have row : ∀ u, X.tailVar = some u → IsNil (((σ.lift kx.length).comp
      (Subst2.inst kx.length ([] : List Kind2).length (fun _ => .int) fun _ => .nest .nil)).row u) := by
    intro u hu
    rw [lift_inst_row]; split
    · exact isNil_nil
    · rename_i h; exact (ht u hu h).shift _
  have none : ∀ l s, (l, s) ∉ (X.subst ((σ.lift kx.length).comp
      (Subst2.inst kx.length ([] : List Kind2).length (fun _ => .int) fun _ => .nest .nil))).fields := by
    intro l s h
    rcases mem_sub.mp h with ⟨s₀, h, -⟩ | ⟨u, hu, h⟩
    · rw [hf] at h; cases h
    · rw [(row u hu).1] at h; cases h
  have e := List.eq_nil_iff_forall_not_mem.mpr fun (p : Label × Sig2) => none p.1 p.2
  refine .str (r₂ := X.subst _) (by rw [e]; exact .nil) (.inl ?_)
  rw [Row2.subst_tailVar]
  cases hu : X.tailVar with
  | none => rfl
  | some u => exact (row u hu).2

theorem unit_top {Γ : Ctx2} {kx : List Kind2} {X : Row2} {σ : Subst2} :
    CA Γ 2 0 ((ASig2.ex kx (.str X)).subst σ) unitA := by
  refine .ex (ks := kx) (ks' := []) (fun _ => .int) (fun _ => .nest .nil)
    (fun i hi => absurd hi (Nat.not_lt_zero i)) ?_
  exact .str .nil (.inl rfl)

theorem claim_fct {N : Nat} {r : Row2} (hg : Good (.str r)) (hroot : ∀ i < N, Root i r)
    (ih : Claim (.str r)) : Claim (negEx N (.str r)) := by
  intro Θa Θb Λ n c n' c' Y α β σa σb va vb cls R wY ha hb
  rw [negEx_subst] at ha hb
  obtain ⟨g, D, x, rfl⟩ := shape_fct ha
  obtain ⟨tsω, ω, wω, dω, _, cω⟩ := CH.fct_inv (s' := D.subst (σa.lift g.length))
    (x' := x.subst (σa.lift g.length)) (ks' := g) ha
  obtain ⟨tsθ, θ, wθ, dθ, -⟩ := CH.fct_inv (s := D.subst (σb.lift g.length))
    (x := x.subst (σb.lift g.length)) (ks := g) hb
  rw [unitA_subst] at cω
  obtain ⟨kx, X, rfl, hXf, hXt⟩ := unit_inv cω
  simp only [kinds_len] at dω dθ
  have dω' := dω
  have dθ' := dθ
  rw [Sig2.subst_comp] at dω' dθ'
  -- the readings one level down, with the directions exchanged
  let α₂ : Subst2 := β.lift N
  let β₂ : Subst2 := (α.lift N).comp (Subst2.inst N g.length tsω ω)
  let σa₂ : Subst2 := (σb.lift g.length).comp (Subst2.inst g.length N tsθ θ)
  let σb₂ : Subst2 := σa.lift g.length
  have rα : ∀ φ, α₂.row φ = if φ < N then .var φ else (β.row (φ - N)).shift N := fun φ => rfl
  have rβ : ∀ φ, β₂.row φ = if φ < N then ω φ else (α.row (φ - N)).shift g.length :=
    lift_inst_row α N g.length tsω ω
  have ra : ∀ z, σa₂.row z = if z < g.length then θ z else (σb.row (z - g.length)).shift N :=
    lift_inst_row σb g.length N tsθ θ
  have rb : ∀ z, σb₂.row z = if z < g.length then .var z else (σa.row (z - g.length)).shift g.length :=
    fun z => rfl
  have wD : D.WF (g ++ Λ) := wY.2.1
  obtain ⟨y, rfl⟩ := shape_str (.inl dθ')
  -- parameters are matched
  have hαf : ∀ φ, (α₂.row φ).fields = [] := fun φ => by
    rw [rα]; split
    · rfl
    · exact ((R.b _).shift N).1
  have hz₂ : ∀ z, (σb₂.row z).fields = [] ∨ ∃ v, (σa₂.row z).tailVar = some v ∧
      ∀ φ, (α₂.row φ).tailVar ≠ some v := fun z => by
    rw [rb, ra]
    by_cases hz : z < g.length
    · left; simp only [hz, ite_true]; rfl
    · simp only [hz, ite_false]
      have := R.y (z - g.length)
      cases hc : cls (z - g.length) with
      | linked φ => simp only [hc] at this; exact .inl (this.1.shift _).1
      | minus => simp only [hc] at this; obtain ⟨v, hv, -⟩ := this; exact .inl (hv.shift _).1
      | plus =>
        simp only [hc] at this
        obtain ⟨v, hv, hf⟩ := this
        refine .inr ⟨v + N, (hv.shift N).2, fun φ e => ?_⟩
        rw [rα] at e; split at e
        · simp only [Tail2.tailVar, Option.some.injEq] at e; omega
        · rw [((R.b _).shift N).2] at e
          have := hf (φ - N); simp only [Option.some.injEq] at e; omega
  have M : ∀ i < N, ∃ z < g.length, IsVar (ω i) z ∧ IsVar (θ z) i := fun i hi => by
    obtain ⟨z, hz, h₁, h₂⟩ := root_match (G := g.length) hi hαf (by rw [rα]; simp [hi]) hz₂
      (fun z hz => by rw [rb]; simp [hz])
      (fun z hz v hv => by
        rw [ra] at hv; simp only [hz, ite_false, Tail2.shift, Tail2.rename_tailVar] at hv
        obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp hv; omega)
      (hroot i hi) hg wD dθ' dω'
    rw [rβ] at h₁; rw [ra] at h₂
    simp only [hi, hz, ite_true] at h₁ h₂
    exact ⟨z, hz, h₁, h₂⟩
  let zf : Nat → Nat := fun i => if h : i < N then (M i h).choose else 0
  have zs : ∀ i < N, zf i < g.length ∧ IsVar (ω i) (zf i) ∧ IsVar (θ (zf i)) i := fun i hi => by
    have := (M i hi).choose_spec
    simp only [zf, hi, dite_true]; exact this
  let P : Nat → Prop := fun z => ∃ i, i < N ∧ zf i = z
  have dec : ∀ z, Decidable (P z) := fun z => Classical.propDecidable _
  let lk : Nat → Nat := fun z => match dec z with | .isTrue h => h.choose | .isFalse _ => 0
  have lks : ∀ {z}, P z → lk z < N ∧ zf (lk z) = z := fun {z} h => by
    simp only [lk]; split
    · rename_i h' _; exact h'.choose_spec
    · rename_i h' _; exact absurd h h'
  let cls₂ : Nat → Cls := fun z =>
    if z < g.length then (match dec z with | .isTrue _ => .linked (lk z) | .isFalse _ => .plus)
    else match cls (z - g.length) with
      | .linked φ => .linked (φ + N)
      | .plus => .minus
      | .minus => .plus
  let va₂ : Nat → Nat := fun φ => if φ < N then φ else vb (φ - N) + N
  let vb₂ : Nat → Nat := fun φ => if φ < N then zf φ else va (φ - N) + g.length
  -- cases for a variable of `Y` one level down
  have cl : ∀ z, (z < g.length ∧ P z ∧ cls₂ z = .linked (lk z)) ∨ (z < g.length ∧ ¬ P z ∧ cls₂ z = .plus) ∨
      (¬ z < g.length ∧ cls₂ z = match cls (z - g.length) with
        | .linked φ => .linked (φ + N) | .plus => .minus | .minus => .plus) := fun z => by
    by_cases hz : z < g.length
    · by_cases hP : P z
      · left; refine ⟨hz, hP, ?_⟩
        simp only [cls₂, hz, ite_true]; split
        · rfl
        · rename_i h _; exact absurd hP h
      · right; left; refine ⟨hz, hP, ?_⟩
        simp only [cls₂, hz, ite_true]; split
        · rename_i h _; exact absurd h hP
        · rfl
    · right; right; exact ⟨hz, by simp only [cls₂, hz, ite_false]⟩
  have R₂ : Reads α₂ β₂ σa₂ σb₂ va₂ vb₂ cls₂ := by
    refine ⟨fun φ => ?_, fun φ => ?_, fun z => ?_⟩
    · rw [rα]; simp only [va₂]; split
      · exact isVar_var _
      · exact (R.b _).shift N
    · rw [rβ]; simp only [vb₂]; split
      · rename_i h; exact (zs φ h).2.1
      · exact (R.a _).shift _
    · rcases cl z with ⟨hz, hP, e⟩ | ⟨hz, hP, e⟩ | ⟨hz, e⟩
      · obtain ⟨h₁, h₂⟩ := lks hP
        simp only [e, va₂, vb₂, h₁, ite_true]
        rw [ra, rb]; simp only [hz, ite_true]
        have := (zs _ h₁).2.2
        rw [h₂] at this ⊢
        exact ⟨this, isVar_var z⟩
      · simp only [e]
        rw [rb]; simp only [hz, ite_true]
        refine ⟨z, isVar_var z, fun φ h => ?_⟩
        simp only [vb₂] at h; split at h
        · rename_i hφ; exact hP ⟨φ, hφ, h.symm⟩
        · omega
      · have := R.y (z - g.length)
        rw [e, ra, rb]; simp only [hz, ite_false]
        cases hc : cls (z - g.length) with
        | linked φ =>
          simp only [hc] at this ⊢
          simp only [va₂, vb₂, show ¬ φ + N < N by omega, ite_false, Nat.add_sub_cancel]
          exact ⟨this.2.shift N, this.1.shift _⟩
        | plus =>
          simp only [hc] at this ⊢
          obtain ⟨v, hv, hf⟩ := this
          refine ⟨v + N, hv.shift N, fun φ h => ?_⟩
          simp only [va₂] at h; split at h
          · omega
          · exact hf (φ - N) (by omega)
        | minus =>
          simp only [hc] at this ⊢
          obtain ⟨v, hv, hf⟩ := this
          refine ⟨v + g.length, hv.shift _, fun φ h => ?_⟩
          simp only [vb₂] at h; split at h
          · rename_i hφ; have := (zs φ hφ).1; omega
          · exact hf (φ - N) (by omega)
  obtain ⟨A, B⟩ := ih (Y := .str y) R₂ wD dθ' dω'
  have kw : ∀ (i : Nat) (hi : i < (kinds N).length), (kinds N)[i] = .row ⟨[], 0⟩ := fun i hi => by simp [kinds]
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩
  · -- `t ≤ Y`
    obtain ⟨m, d⟩ := B (τ.lift g.length) fun z => by
      rcases cl z with ⟨hz, hP, e⟩ | ⟨hz, hP, e⟩ | ⟨hz, e⟩
      · obtain ⟨h₁, h₂⟩ := lks hP
        simp only [e, vb₂, h₁, ite_true, h₂]
        rw [lift_row']; simp only [hz, ite_true]; exact isVar_var z
      · simp only [e]
      · have := hτ (z - g.length)
        rw [e, lift_row']; simp only [hz, ite_false]
        cases hc : cls (z - g.length) with
        | linked φ =>
          simp only [hc] at this ⊢
          simp only [vb₂, show ¬ φ + N < N by omega, ite_false, Nat.add_sub_cancel]
          exact this.shift _
        | plus => simp only [hc] at this ⊢; exact this.shift _
        | minus => simp only
    have cod : CA (g ++ Θa) 2 0 unitA ((ASig2.ex kx (.str X)).subst (τ.lift g.length)) := by
      refine unit_free hXf fun u hu hk => ?_
      have h := hXt u hu hk
      rw [lift_row'] at h ⊢
      split at h
      · cases h.2
      · rename_i hg'
        simp only [hg', ite_false]
        have t := hτ (u - kx.length - g.length)
        have t' := R.y (u - kx.length - g.length)
        cases hc : cls (u - kx.length - g.length) with
        | plus => simp only [hc] at t; exact t.shift _
        | linked φ =>
          simp only [hc] at t'
          have := (t'.1.shift g.length).2; rw [h.2] at this; cases this
        | minus =>
          simp only [hc] at t'; obtain ⟨v, hv, -⟩ := t'
          have := (hv.shift g.length).2; rw [h.2] at this; cases this
    rw [negEx_subst]
    refine ⟨max m 2 + 1, .fct (ks := kinds N) (ks' := g) tsω ω wω (.inr ⟨fun i hi L _ => ?_, rfl⟩) ?_ ?_⟩
    · have hi' : i < N := by simpa [kinds] using hi
      obtain ⟨h₁, h₂, -⟩ := zs i hi'
      exact ⟨h₂.1, fun j hj => by rw [h₂.2] at hj; cases hj; exact h₁⟩
    · rw [kinds_len, Sig2.subst_comp]; exact d.mono (by omega) (Nat.le_refl _)
    · rw [unitA_subst]; exact cod.mono (by omega) (Nat.le_refl _)
  · -- `Y ≤ t`
    let θ' : Nat → Tail2 := fun z => match dec z with | .isTrue _ => .var (lk z) | .isFalse _ => .nest .nil
    have θt : ∀ {z}, P z → θ' z = .var (lk z) := fun {z} h => by
      simp only [θ']; split
      · rfl
      · rename_i h' _; exact absurd h h'
    have θf : ∀ {z}, ¬ P z → θ' z = .nest .nil := fun {z} h => by
      simp only [θ']; split
      · rename_i h' _; exact absurd h' h
      · rfl
    have wθ' : WOk (kinds N ++ Θb) g tsθ θ' := fun z hz => by
      have w := wθ z hz
      split
      · rename_i hk; rw [hk] at w; exact w
      · rename_i L hk
        rw [hk] at w
        by_cases hP : P z
        · obtain ⟨h₁, h₂⟩ := lks hP
          rw [θt hP]
          have hv := (zs _ h₁).2.2
          rw [h₂] at hv
          have l := w.2.2.2.2.2 _ hv.2
          have hget : (kinds N ++ Θb)[lk z]? = some (.row ⟨[], 0⟩) := by
            rw [List.getElem?_append_left (by simpa [kinds] using h₁)]; simp [kinds, h₁]
          refine ⟨⟨_, hget⟩, trivial, by simp [Tail2.labels, Tail2.fields], by simp [Tail2.labels, Tail2.fields],
            by simp [Tail2.labels, Tail2.fields], fun j hj => ?_⟩
          simp only [Tail2.tailVar, Option.some.injEq] at hj; subst hj
          exact ⟨l.1, by simpa [Tail2.labels, Tail2.fields] using ⟨_, hget, by simp⟩⟩
        · rw [θf hP]; exact ⟨trivial, trivial, (Interp.nil_fits _ L).1⟩
    obtain ⟨m, d⟩ := A ((τ.lift g.length).comp (Subst2.inst g.length N tsθ θ')) fun z => by
      rw [lift_inst_row]
      rcases cl z with ⟨hz, hP, e⟩ | ⟨hz, hP, e⟩ | ⟨hz, e⟩
      · obtain ⟨h₁, -⟩ := lks hP
        simp only [e, va₂, h₁, ite_true, hz, θt hP]; exact isVar_var _
      · simp only [e, hz, ite_true, θf hP]; exact isNil_nil
      · have := hτ (z - g.length)
        rw [e]; simp only [hz, ite_false]
        cases hc : cls (z - g.length) with
        | linked φ =>
          simp only [hc] at this ⊢
          simp only [va₂, show ¬ φ + N < N by omega, ite_false, Nat.add_sub_cancel]
          exact this.shift _
        | plus => simp only
        | minus => simp only [hc] at this ⊢; exact this.shift _
    rw [negEx_subst]
    refine ⟨max m 2 + 1, .fct (ks := g) (ks' := kinds N) tsθ θ' wθ' (.inr ⟨fun z hz L _ => ?_, rfl⟩) ?_ ?_⟩
    · by_cases hP : P z
      · rw [θt hP]
        exact ⟨rfl, fun j hj => by
          simp only [Tail2.tailVar, Option.some.injEq] at hj; subst hj; rw [kinds_len]; exact (lks hP).1⟩
      · rw [θf hP]; exact ⟨rfl, fun j hj => by simp [Tail2.tailVar, Row2.tailVar] at hj⟩
    · rw [kinds_len, Sig2.subst_comp]; exact d.mono (by omega) (Nat.le_refl _)
    · rw [ASig2.subst_comp]; exact unit_top.mono (by omega) (Nat.le_refl _)

/-- Every good signature. -/
theorem core {t : Sig2} (h : Good t) : Claim t := by
  induction h with
  | str nr _ ih => exact claim_str nr ih
  | rcomp _ ih => exact claim_rcomp ih
  | fct hg hr ih => exact claim_fct hg hr ih

/-- **Equivalence with a good signature is free.** -/
theorem free_equiv {Γ Λ : Ctx2} {t X : Sig2} (ht : Good t) (wX : X.WF Λ) {n c n' c' : Nat}
    (h₁ : CH Γ n c t X) (h₂ : CH Γ n' c' X t) : (∃ m, CH Γ m 0 t X) ∧ ∃ m, CH Γ m 0 X t := by
  have R : Reads Subst2.id Subst2.id Subst2.id Subst2.id id id .linked :=
    ⟨isVar_var, isVar_var, fun z => ⟨isVar_var z, isVar_var z⟩⟩
  obtain ⟨A, B⟩ := core ht (Y := X) R wX (by rwa [Sig2.subst_id, Sig2.subst_id])
    (by rwa [Sig2.subst_id, Sig2.subst_id])
  have a := A Subst2.id isVar_var
  have b := B Subst2.id isVar_var
  simp only [Sig2.subst_id] at a b
  exact ⟨a, b⟩

end RowMachine
