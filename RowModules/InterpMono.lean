import RowModules.M4Glb
import RowModules.LevelLemmas

/-!
# Interpolation without binders is complete (step 2 of `docs/levels.md`, 2026-12-23)

For signatures without binders (`Sig2.Mono`: values, type components, records and functors with no
type or row parameters and no abstract result), there is one canonical signature between two bounds:
`mid A B` has the fields of the upper bound `B`, interpolated, and goes through functors with the
domains swapped.

* `mid_complete`: if **some** `W` of level at most `n` lies between `A` and `B`, `mid A B` lies between
  them and has level at most `n`. `W` is any signature, polymorphic functors included.

So on this fragment nothing has to be searched for: `mid A B` does not depend on `n`, and has the least
level of all signatures between the bounds. The two ends do not suffice even here
(`mid_neither_end`), because a free row variable has a level.
-/

namespace RowModules

/-! ## The fragment -/

/-- No binders, no components `[= Ξ]` or `[= r]`; labels are distinct. -/
inductive Sig2.Mono : Sig2 → Prop
  | val {t} : Mono (.val t)
  | typ {t} : Mono (.typ t)
  | str {r : Row2} : r.labels.Nodup → (∀ p ∈ r.fields, Mono p.2) → Mono (.str r)
  | fct {s t} : Mono s → Mono t → Mono (.fct [] s (.ex [] t))

mutual
  /-- The fragment, decided. -/
  def Sig2.monoB : Sig2 → Bool
    | .val _ | .typ _ => true
    | .sig _ | .rcomp _ => false
    | .str r => decide r.labels.Nodup && r.monoB
    | .fct ks s x => ks.isEmpty && s.monoB && x.monoB
  def ASig2.monoB : ASig2 → Bool
    | .ex ks s => ks.isEmpty && s.monoB
  def Row2.monoB : Row2 → Bool
    | .nil => true
    | .cons _ s r => s.monoB && r.monoB
    | .tail t => t.monoB
  def Tail2.monoB : Tail2 → Bool
    | .var _ => true
    | .nest r => r.monoB
end

mutual
  theorem Sig2.monoB_sound : ∀ {s : Sig2}, s.monoB = true → s.Mono
    | .val _, _ => .val
    | .typ _, _ => .typ
    | .sig _, h | .rcomp _, h => by simp [Sig2.monoB] at h
    | .str r, h => by
        simp only [Sig2.monoB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .str h.1 (Row2.monoB_sound h.2)
    | .fct ks s (.ex ks' t), h => by
        simp only [Sig2.monoB, ASig2.monoB, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, h₁⟩, rfl, h₂⟩ := h
        exact .fct (Sig2.monoB_sound h₁) (Sig2.monoB_sound h₂)
  theorem Row2.monoB_sound : ∀ {r : Row2}, r.monoB = true → ∀ p ∈ r.fields, p.2.Mono
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons _ s r, h, p, hp => by
        simp only [Row2.monoB, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact Sig2.monoB_sound h.1
        · exact Row2.monoB_sound h.2 p hp
    | .tail t, h, p, hp => Tail2.monoB_sound (t := t) h p hp
  theorem Tail2.monoB_sound : ∀ {t : Tail2}, t.monoB = true → ∀ p ∈ t.fields, p.2.Mono
    | .var _, _, _, hp => by simp [Tail2.fields] at hp
    | .nest r, h, p, hp => Row2.monoB_sound (r := r) h p hp
end

mutual
  theorem Row2.monoB_of : ∀ {r : Row2}, (∀ p ∈ r.fields, p.2.monoB = true) → r.monoB = true
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row2.monoB, Bool.and_eq_true]
        exact ⟨h _ (List.mem_cons_self ..), Row2.monoB_of fun p hp => h p (List.mem_cons_of_mem _ hp)⟩
    | .tail t, h => Tail2.monoB_of (t := t) h
  theorem Tail2.monoB_of : ∀ {t : Tail2}, (∀ p ∈ t.fields, p.2.monoB = true) → t.monoB = true
    | .var _, _ => rfl
    | .nest r, h => Row2.monoB_of (r := r) h
end

theorem Sig2.Mono.monoB {s : Sig2} (h : s.Mono) : s.monoB = true := by
  induction h with
  | val | typ => rfl
  | str hn _ ih => simp only [Sig2.monoB, hn, decide_true, Bool.true_and]; exact Row2.monoB_of ih
  | fct _ _ h₁ h₂ => simp [Sig2.monoB, ASig2.monoB, h₁, h₂]

/-! ## The interpolant -/

/-- Between `a` and `b`: the fields of `b`, interpolated. -/
def mid (a b : Sig2) : Sig2 :=
  match a, b with
  | .str ra, .str rb =>
    .str (Row2.ofFlat (rb.fields.attach.map fun ⟨(l, sb), hb⟩ =>
      (l, match ha : ra.lookup l with
        | some sa => mid sa sb
        | none => sb)) rb.tailVar)
  | .fct [] s (.ex [] t), .fct [] s' (.ex [] t') => .fct [] (mid s' s) (.ex [] (mid t t'))
  | a, _ => a
termination_by a.ssz + b.ssz
decreasing_by
  · have h₁ := (Row2.fields_bound ra _ (List.mem_of_lookup ha)).2
    have h₂ := (Row2.fields_bound rb _ hb).2
    simp only at h₁ h₂
    simp only [Sig2.ssz]; omega
  · simp only [Sig2.ssz, ASig2.ssz]; omega
  · simp only [Sig2.ssz, ASig2.ssz]; omega

/-! ## Inversion of subtyping at functors without binders -/

theorem SubH.fct_left {Γ : Ctx2} {n : Nat} {s : Sig2} {x : ASig2} {W : Sig2}
    (h : SubH Γ n (.fct [] s x) W) : ∃ kw sw xw, W = .fct kw sw xw ∧ ∃ ts rs,
      Sub2 (kw ++ Γ) sw (s.subst (Subst2.inst 0 kw.length ts rs)) ∧
      ASub2 (kw ++ Γ) (x.subst (Subst2.inst 0 kw.length ts rs)) xw := by
  cases h with
  | refl =>
    refine ⟨[], s, x, rfl, fun _ => .int, fun _ => .var 0, ?_, ?_⟩
    · rw [List.length_nil, Sig2.subst_inst00]; exact Sub2.refl _ _
    · rw [List.length_nil, ASig2.subst_inst00]; exact ASub2.refl _ _
  | fct ts rs _ d c => exact ⟨_, _, _, rfl, ts, rs, ⟨_, d⟩, ⟨_, c⟩⟩

theorem SubH.fct_right {Γ : Ctx2} {n : Nat} {s' : Sig2} {x' : ASig2} {kw : List Kind2} {sw : Sig2}
    {xw : ASig2} (h : SubH Γ n (.fct kw sw xw) (.fct [] s' x')) : ∃ ts rs, WitFits Γ kw rs ∧
      Sub2 Γ s' (sw.subst (Subst2.inst kw.length 0 ts rs)) ∧
      ASub2 Γ (xw.subst (Subst2.inst kw.length 0 ts rs)) x' := by
  cases h with
  | refl =>
    refine ⟨fun _ => .int, fun _ => .var 0, fun i hi => by simp at hi, ?_, ?_⟩
    · rw [List.length_nil, Sig2.subst_inst00]; exact Sub2.refl _ _
    · rw [List.length_nil, ASig2.subst_inst00]; exact ASub2.refl _ _
  | fct ts rs hw d c => exact ⟨ts, rs, hw, ⟨_, d⟩, ⟨_, c⟩⟩

/-- Weakening under binders and then instantiating them does nothing. -/
theorem Sig2.weaken_inst (s : Sig2) (m : Nat) (ts ts' : Nat → Ty) (rs rs' : Nat → Tail2) :
    (s.subst (Subst2.inst 0 m ts' rs')).subst (Subst2.inst m 0 ts rs) = s := by
  rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts' rs' ts rs), Sig2.subst_inst00]

theorem ASig2.weaken_inst (x : ASig2) (m : Nat) (ts ts' : Nat → Ty) (rs rs' : Nat → Tail2) :
    (x.subst (Subst2.inst 0 m ts' rs')).subst (Subst2.inst m 0 ts rs) = x := by
  rw [ASig2.subst_comp, ASig2.subst_ext (Subst2.inst_comp _ _ _ ts' rs' ts rs), ASig2.subst_inst00]

/-- Instantiating what lies between two functors without binders. -/
theorem fct_between {Γ : Ctx2} {n : Nat} {s s' : Sig2} {x x' : ASig2} {W : Sig2}
    (h₁ : Sub2 Γ (.fct [] s x) W) (h₂ : Sub2 Γ W (.fct [] s' x')) (hl : W.LvLe Γ n) :
    ∃ d c, Sub2 Γ s' d ∧ Sub2 Γ d s ∧ d.LvLe Γ n ∧ ASub2 Γ x c ∧ ASub2 Γ c x' ∧ c.LvLe Γ n := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  obtain ⟨kw, sw, xw, rfl, ts₀, rs₀, d₁, c₁⟩ := h₁.fct_left
  obtain ⟨ts, rs, hw, d₂, c₂⟩ := h₂.fct_right
  have hσ : (Subst2.inst kw.length 0 ts rs).LOk (kw ++ Γ) Γ := Subst2.inst_lok (ks' := []) hw
  have d₁ := Sub2.subst hσ d₁
  have c₁ := ASub2.subst hσ c₁
  rw [Sig2.weaken_inst] at d₁
  rw [ASig2.weaken_inst] at c₁
  exact ⟨_, _, d₂, d₁, Sig2.LvLe_subst hσ.lv _ hl.2.1, c₁, c₂, ASig2.LvLe_subst hσ.lv _ hl.2.2⟩

/-- The same for abstract signatures without binders. -/
theorem ex_between {Γ : Ctx2} {n : Nat} {s s' : Sig2} {x : ASig2} (h₁ : ASub2 Γ (.ex [] s) x)
    (h₂ : ASub2 Γ x (.ex [] s')) (hl : x.LvLe Γ n) :
    ∃ d, Sub2 Γ s d ∧ Sub2 Γ d s' ∧ d.LvLe Γ n := by
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  cases h₁ with
  | @ex _ _ _ kw _ sw ts rs hw d₁ =>
  cases h₂ with
  | ex ts₀ rs₀ _ d₂ =>
  have hσ : (Subst2.inst kw.length 0 ts rs).LOk (kw ++ Γ) Γ := Subst2.inst_lok (ks' := []) hw
  have d₂ := Sub2.subst hσ ⟨_, d₂⟩
  rw [List.length_nil, Sig2.weaken_inst] at d₂
  exact ⟨_, ⟨_, d₁⟩, d₂, Sig2.LvLe_subst hσ.lv _ hl.2⟩

/-! ## Completeness -/

theorem Sub2.str_inv' {Γ : Ctx2} {a b : Row2} (h : Sub2 Γ (.str a) (.str b)) :
    a.TailLe b ∧ ∀ {l s₂}, (l, s₂) ∈ b.fields → ∃ s₁, (l, s₁) ∈ a.fields ∧ Sub2 Γ s₁ s₂ := by
  obtain ⟨_, h⟩ := h
  cases h with
  | refl => exact ⟨.inr rfl, fun h => ⟨_, h, Sub2.refl _ _⟩⟩
  | str g t => exact ⟨t, fun h => by obtain ⟨s₁, hm, d⟩ := g.inv h; exact ⟨s₁, hm, _, d⟩⟩

theorem mid_complete_aux {Γ : Ctx2} {n : Nat} : ∀ (N : Nat) {a b w : Sig2}, a.ssz + b.ssz ≤ N →
    a.Mono → b.Mono → Sub2 Γ a w → Sub2 Γ w b → w.LvLe Γ n →
      Sub2 Γ a (mid a b) ∧ Sub2 Γ (mid a b) b ∧ (mid a b).LvLe Γ n
  | 0, a, b, _, hN, _, _, _, _, _ => by cases a <;> simp [Sig2.ssz] at hN
  | N + 1, a, b, w, hN, ha, hb, h₁, h₂, hl => by
    cases ha with
    | val =>
      obtain ⟨_, h₁⟩ := h₁; cases h₁
      rw [mid] <;> first | exact ⟨Sub2.refl _ _, h₂, hl⟩ | (intros; simp_all)
    | typ =>
      obtain ⟨_, h₁⟩ := h₁; cases h₁
      rw [mid] <;> first | exact ⟨Sub2.refl _ _, h₂, hl⟩ | (intros; simp_all)
    | @str ra na fa =>
      obtain ⟨rw', rfl⟩ : ∃ r, w = .str r := by
        obtain ⟨_, h₁⟩ := h₁; cases h₁ <;> exact ⟨_, rfl⟩
      obtain ⟨rb, rfl⟩ : ∃ r, b = .str r := by
        obtain ⟨_, h₂⟩ := h₂; cases h₂ <;> exact ⟨_, rfl⟩
      cases hb with
      | str nb fb =>
      obtain ⟨t₁, f₁⟩ := Sub2.str_inv' h₁
      obtain ⟨t₂, f₂⟩ := Sub2.str_inv' h₂
      obtain ⟨lf, lt⟩ := (Row2.LvLe_iff rw').mp hl
      -- the field `l` of the interpolant
      have key : ∀ l sb, (l, sb) ∈ rb.fields → ∃ sa, ra.lookup l = some sa ∧
          Sub2 Γ sa (mid sa sb) ∧ Sub2 Γ (mid sa sb) sb ∧ (mid sa sb).LvLe Γ n := by
        intro l sb hm
        obtain ⟨sw, hw, d₂⟩ := f₂ hm
        obtain ⟨sa, ha, d₁⟩ := f₁ hw
        have b₁ := (Row2.fields_bound ra _ ha).2
        have b₂ := (Row2.fields_bound rb _ hm).2
        simp only [Sig2.ssz] at hN b₁ b₂
        exact ⟨sa, lookup_of_mem_nodupL na ha,
          mid_complete_aux N (by omega) (fa _ ha) (fb _ hm) d₁ d₂ (lf _ hw)⟩
      rw [mid]
      refine ⟨Sub2.of_fields (fun p hp => ?_) ?_, Sub2.of_fields (fun p hp => ?_) ?_, ?_⟩
      · rw [Row2.ofFlat_fields] at hp
        obtain ⟨⟨⟨l, sb⟩, hm⟩, -, rfl⟩ := List.mem_map.mp hp
        obtain ⟨sa, hs, d, -, -⟩ := key l sb hm
        refine ⟨sa, List.mem_of_lookup hs, ?_⟩
        simp only
        split
        · rename_i sa' hs'; rw [hs] at hs'; cases hs'; exact d
        · rename_i hs'; rw [hs] at hs'; cases hs'
      · unfold Row2.TailLe; rw [Row2.ofFlat_tailVar]; exact t₁.trans t₂
      · obtain ⟨l, sb⟩ := p
        obtain ⟨sa, hs, -, d, -⟩ := key l sb hp
        refine ⟨mid sa sb, ?_, d⟩
        rw [Row2.ofFlat_fields]
        refine List.mem_map.mpr ⟨⟨(l, sb), hp⟩, List.mem_attach _ _, ?_⟩
        simp only [Prod.mk.injEq, true_and]
        split
        · rename_i sa' hs'; rw [hs] at hs'; cases hs'; rfl
        · rename_i hs'; rw [hs] at hs'; cases hs'
      · unfold Row2.TailLe; rw [Row2.ofFlat_tailVar]; exact .inr rfl
      · refine (Row2.LvLe_iff _).mpr ⟨fun p hp => ?_, fun j hj => ?_⟩
        · rw [Row2.ofFlat_fields] at hp
          obtain ⟨⟨⟨l, sb⟩, hm⟩, -, rfl⟩ := List.mem_map.mp hp
          obtain ⟨sa, hs, -, -, d⟩ := key l sb hm
          simp only
          split
          · rename_i sa' hs'; rw [hs] at hs'; cases hs'; exact d
          · rename_i hs'; rw [hs] at hs'; cases hs'
        · rw [Row2.ofFlat_tailVar] at hj
          rcases t₂ with t₂ | t₂
          · rw [t₂] at hj; cases hj
          · exact lt j (t₂.symm.trans hj)
    | @fct s t ms mt =>
      obtain ⟨s', t', rfl, ms', mt'⟩ : ∃ s' t', b = .fct [] s' (.ex [] t') ∧ s'.Mono ∧ t'.Mono := by
        obtain ⟨_, h₁'⟩ := h₁
        obtain ⟨_, _, _, rfl, -⟩ := h₁'.fct_left
        obtain ⟨_, h₂'⟩ := h₂
        cases hb with
        | fct ms' mt' => exact ⟨_, _, rfl, ms', mt'⟩
        | _ => cases h₂'
      obtain ⟨d, c, d₁, d₂, dl, c₁, c₂, cl⟩ := fct_between h₁ h₂ hl
      obtain ⟨c, c₁, c₂, cl⟩ := ex_between c₁ c₂ cl
      simp only [Sig2.ssz, ASig2.ssz] at hN
      obtain ⟨a₁, a₂, a₃⟩ := mid_complete_aux N (by omega) ms' ms d₁ d₂ dl
      obtain ⟨b₁, b₂, b₃⟩ := mid_complete_aux N (by omega) mt mt' c₁ c₂ cl
      rw [mid]
      exact ⟨Sub2.mono_fct a₂ b₁, Sub2.mono_fct a₁ b₂, fun _ h => by simp at h, a₃,
        fun _ h => by simp at h, b₃⟩

/-- **Interpolation is complete without binders.** Whenever some signature of level at most `n` lies
between `a` and `b`, the computed one does. -/
theorem mid_complete {Γ : Ctx2} {n : Nat} {a b w : Sig2} (ha : a.Mono) (hb : b.Mono)
    (h₁ : Sub2 Γ a w) (h₂ : Sub2 Γ w b) (hl : w.LvLe Γ n) :
    Sub2 Γ a (mid a b) ∧ Sub2 Γ (mid a b) b ∧ (mid a b).LvLe Γ n :=
  mid_complete_aux _ (Nat.le_refl _) ha hb h₁ h₂ hl

/-- It lies between them as soon as `a ≤ b`. -/
theorem mid_between {Γ : Ctx2} {a b : Sig2} (ha : a.Mono) (hb : b.Mono) (h : Sub2 Γ a b)
    {n : Nat} (hl : a.LvLe Γ n) : Sub2 Γ a (mid a b) ∧ Sub2 Γ (mid a b) b :=
  have := mid_complete ha hb (Sub2.refl _ _) h hl
  ⟨this.1, this.2.1⟩

/-! ## Neither end suffices, even here -/

namespace MidTest
/-- One row variable of level 1 in scope. -/
def Γ : Ctx2 := [.row ⟨["a"], 1⟩]
def op : Sig2 := .str (.cons "a" (.val .int) (.tail (.var 0)))
def cl : Sig2 := .str (.cons "a" (.val .int) .nil)
/-- `{f : {} → {}, x : {a, ..ρ}} ≤ {f : {a, ..ρ} → {}, x : {a}}` -/
def A : Sig2 := .str (.cons "f" (.fct [] (.str .nil) (.ex [] (.str .nil))) (.cons "x" op .nil))
def B : Sig2 := .str (.cons "f" (.fct [] op (.ex [] (.str .nil))) (.cons "x" cl .nil))
-- at level 0 neither end fits, and the interpolant does
#guard !A.lvLeB Γ 0 && !B.lvLeB Γ 0 && (mid A B).lvLeB Γ 0
end MidTest

end RowModules
