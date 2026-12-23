import RowModules.M4Glb
import RowModules.LevelLemmas

/-!
# Interpolation without binders is complete (step 2 of `docs/levels.md`, 2026-12-23)

For signatures without binders (`Sig2.Mono`: values, type components, records and functors with no
type or row parameters and no abstract result), there is one canonical signature between bounds:
`midL as bs` has the fields that some upper bound has, each interpolated, and goes through functors with
the bounds of the domain swapped.

* `midL_complete`: if each lower bound is separated from each upper one by **some** signature of level
  at most `n`, then `midL as bs` is above all `as`, below all `bs`, and has level at most `n`. The
  separating signatures are arbitrary, polymorphic functors included, and may differ from pair to pair.
* `mid_complete`: the case of one bound on each side.

So on this fragment nothing has to be searched for: `midL as bs` does not depend on `n`, and has the
least level of all signatures between the bounds. The ends do not suffice even here (`MidTest`),
because a free row variable has a level.

*Why pairs.* A polymorphic `W` below two functors may be instantiated differently for each, so a common
`W` for the functors gives different ones for their domains. Separation of pairs is preserved
(`fct_between`), and pairs are enough.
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

/-- The field `l` of a record. -/
def Sig2.fld (l : Label) : Sig2 → Option Sig2
  | .str r => r.lookup l
  | _ => none

/-- Domain and codomain of a functor without binders. -/
def Sig2.dom? : Sig2 → Option Sig2
  | .fct [] s (.ex [] _) => some s
  | _ => none
def Sig2.cod? : Sig2 → Option Sig2
  | .fct [] _ (.ex [] t) => some t
  | _ => none
def Sig2.tail? : Sig2 → Option Nat
  | .str r => r.tailVar
  | _ => none
def Sig2.labs : Sig2 → List Label
  | .str r => r.labels
  | _ => []

/-- Total size. -/
def szL (l : List Sig2) : Nat := (l.map Sig2.ssz).sum

theorem Sig2.ssz_pos (s : Sig2) : 0 < s.ssz := by cases s <;> simp [Sig2.ssz]

theorem fld_lt {l : Label} {s c : Sig2} (h : s.fld l = some c) : c.ssz < s.ssz := by
  cases s <;> simp only [Sig2.fld, reduceCtorEq] at h
  have := (Row2.fields_bound _ _ (List.mem_of_lookup h)).2
  simp only at this; simp only [Sig2.ssz]; omega

theorem dom_lt {s c : Sig2} (h : s.dom? = some c) : c.ssz < s.ssz := by
  unfold Sig2.dom? at h; split at h
  · cases h; simp only [Sig2.ssz, ASig2.ssz]; omega
  · cases h

theorem cod_lt {s c : Sig2} (h : s.cod? = some c) : c.ssz < s.ssz := by
  unfold Sig2.cod? at h; split at h
  · cases h; simp only [Sig2.ssz, ASig2.ssz]; omega
  · cases h

theorem szL_filterMap {g : Sig2 → Option Sig2} (hg : ∀ s c, g s = some c → c.ssz < s.ssz) :
    ∀ l : List Sig2, szL (l.filterMap g) ≤ szL l ∧ (l ≠ [] → szL (l.filterMap g) < szL l)
  | [] => by simp
  | a :: l => by
      have ih := (szL_filterMap hg l).1
      have := a.ssz_pos
      cases h : g a with
      | none =>
        simp only [List.filterMap_cons, h, szL, List.map_cons, List.sum_cons] at ih ⊢
        exact ⟨by omega, fun _ => by omega⟩
      | some c =>
        have := hg a c h
        simp only [List.filterMap_cons, h, szL, List.map_cons, List.sum_cons] at ih ⊢
        exact ⟨by omega, fun _ => by omega⟩

theorem szL_step {g : Sig2 → Option Sig2} (hg : ∀ s c, g s = some c → c.ssz < s.ssz)
    {as bs : List Sig2} (h : as ≠ []) :
    szL (as.filterMap g) + szL (bs.filterMap g) < szL as + szL bs := by
  have := (szL_filterMap hg as).2 h; have := (szL_filterMap hg bs).1; omega

/-- Above all `as` and below all `bs`: a record has the fields that some upper bound has, each
interpolated; a functor swaps the bounds of the domain. -/
def midL (as bs : List Sig2) : Sig2 :=
  match _ : as, bs with
  | [], _ => .str .nil
  | .str ra :: as', .str rb :: bs' =>
    .str (Row2.ofFlat
      (((Sig2.str rb :: bs').flatMap Sig2.labs).eraseDups.map fun l =>
        (l, midL ((Sig2.str ra :: as').filterMap (·.fld l)) ((Sig2.str rb :: bs').filterMap (·.fld l))))
      ((Sig2.str rb :: bs').findSome? Sig2.tail?))
  | .fct [] s (.ex [] t) :: as', .fct [] s' (.ex [] t') :: bs' =>
    .fct [] (midL ((Sig2.fct [] s' (.ex [] t') :: bs').filterMap Sig2.dom?)
        ((Sig2.fct [] s (.ex [] t) :: as').filterMap Sig2.dom?))
      (.ex [] (midL ((Sig2.fct [] s (.ex [] t) :: as').filterMap Sig2.cod?)
        ((Sig2.fct [] s' (.ex [] t') :: bs').filterMap Sig2.cod?)))
  | a :: _, _ => a
termination_by szL as + szL bs
decreasing_by
  · exact szL_step (fun _ _ => fld_lt) (by simp)
  · rw [Nat.add_comm (szL (.fct [] s (.ex [] t) :: as'))]
    exact szL_step (fun _ _ => dom_lt) (by simp)
  · exact szL_step (fun _ _ => cod_lt) (by simp)

/-- Between one lower and one upper bound. -/
abbrev mid (a b : Sig2) : Sig2 := midL [a] [b]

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

/-- Every lower bound is separated from every upper one by something of level at most `n`. The
separating signatures may differ from pair to pair. -/
def Pairs (Γ : Ctx2) (n : Nat) (as bs : List Sig2) : Prop :=
  ∀ a ∈ as, ∀ b ∈ bs, ∃ w, Sub2 Γ a w ∧ Sub2 Γ w b ∧ w.LvLe Γ n

theorem Pairs.le {Γ : Ctx2} {n : Nat} {as bs : List Sig2} (h : Pairs Γ n as bs) {a b : Sig2}
    (ha : a ∈ as) (hb : b ∈ bs) : Sub2 Γ a b := by
  obtain ⟨w, h₁, h₂, -⟩ := h a ha b hb; exact h₁.trans h₂

theorem Sub2.fct_mono_left {Γ : Ctx2} {s : Sig2} {x : ASig2} {b : Sig2} (hb : b.Mono)
    (h : Sub2 Γ (.fct [] s x) b) : ∃ s' t', b = .fct [] s' (.ex [] t') ∧ s'.Mono ∧ t'.Mono := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, _, rfl, -⟩ := h.fct_left
  cases hb with | fct h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩

theorem Sub2.fct_mono_right {Γ : Ctx2} {s : Sig2} {x : ASig2} {a : Sig2} (ha : a.Mono)
    (h : Sub2 Γ a (.fct [] s x)) : ∃ s' t', a = .fct [] s' (.ex [] t') ∧ s'.Mono ∧ t'.Mono := by
  obtain ⟨_, h⟩ := h
  cases ha with
  | fct h₁ h₂ => exact ⟨_, _, rfl, h₁, h₂⟩
  | _ => cases h

theorem Ctx2.Lacks.sub {Γ : Ctx2} {j : Nat} {L L' : List Label} (h : Γ.Lacks j L)
    (hs : ∀ l ∈ L', l ∈ L) : Γ.Lacks j L' := by
  obtain ⟨K, hK, hl⟩ := h; exact ⟨K, hK, fun l hm => hl l (hs l hm)⟩

/-- `s` does not mention the innermost `d` binders. -/
def Sig2.Free (d : Nat) (s : Sig2) : Prop := s.rename (fun i => i - d + d) = s

theorem Free_fields {d : Nat} {r : Row2} (h : (Sig2.str r).Free d) : ∀ p ∈ r.fields, p.2.Free d := by
  have e : r.rename (fun i => i - d + d) = r := by
    simpa only [Sig2.Free, Sig2.rename, Sig2.str.injEq] using h
  have e' : r.fields.map (fun p => (p.1, p.2.rename fun i => i - d + d)) = r.fields.map id := by
    rw [← Row2.rename_fields, e, List.map_id]
  intro p hp
  exact congrArg Prod.snd (List.map_inj_left.mp e' p hp)

theorem Free_tail {d : Nat} {r : Row2} (h : (Sig2.str r).Free d) {π : Nat} (hπ : r.tailVar = some π) :
    d ≤ π := by
  have e : r.rename (fun i => i - d + d) = r := by
    simpa only [Sig2.Free, Sig2.rename, Sig2.str.injEq] using h
  have := Row2.rename_tailVar (fun i => i - d + d) r
  rw [e, hπ, Option.map_some, Option.some.injEq] at this
  omega

theorem rename_ofFlat' (g : Nat → Nat) : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).rename g = Row2.ofFlat (fs.map fun p => (p.1, p.2.rename g)) (t.map g)
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by
      simp only [Row2.ofFlat, Row2.rename, List.map_cons, rename_ofFlat' g fs t]

theorem Free_ofFlat {d : Nat} {fs : List (Label × Sig2)} {t : Option Nat}
    (hf : ∀ p ∈ fs, p.2.Free d) (ht : ∀ π, t = some π → d ≤ π) :
    (Row2.ofFlat fs t).rename (fun i => i - d + d) = Row2.ofFlat fs t := by
  rw [rename_ofFlat']
  congr 1
  · have e : ∀ p ∈ fs, (p.1, p.2.rename fun i => i - d + d) = id p := fun p hp => by
      rw [show p.2.rename (fun i => i - d + d) = p.2 from hf p hp]; rfl
    rw [List.map_congr_left e, List.map_id]
  · cases t with
    | none => rfl
    | some π => simp only [Option.map_some, Option.some.injEq]; have := ht π rfl; omega

theorem Free_fct {d : Nat} {s t : Sig2} :
    (Sig2.fct [] s (.ex [] t)).Free d ↔ s.Free d ∧ t.Free d := by
  have e : ∀ g : Nat → Nat, Ren.lift g 0 = g := fun g => by funext i; simp [Ren.lift]
  simp only [Sig2.Free, Sig2.rename, ASig2.rename, List.length_nil, e, Sig2.fct.injEq, ASig2.ex.injEq,
    true_and]

/-- What the interpolant of `as` and `bs` satisfies. -/
def MidOk (Γ : Ctx2) (n : Nat) (as bs : List Sig2) (m : Sig2) : Prop :=
  (∀ d, (∀ a ∈ as, a.Free d) ∨ (∀ b ∈ bs, b.Free d) → m.Free d) ∧
  (∀ a ∈ as, Sub2 Γ a m) ∧ (∀ b ∈ bs, Sub2 Γ m b) ∧ m.LvLe Γ n ∧ m.Mono ∧
    ((∀ a ∈ as, a.WK Γ ∧ a.WF Γ) → (∀ b ∈ bs, b.WK Γ ∧ b.WF Γ) → m.WK Γ ∧ m.WF Γ)

theorem midL_complete_aux {Γ : Ctx2} {n : Nat} : ∀ (N : Nat) {as bs : List Sig2},
    szL as + szL bs ≤ N → as ≠ [] → bs ≠ [] → (∀ a ∈ as, a.Mono) → (∀ b ∈ bs, b.Mono) →
      Pairs Γ n as bs → MidOk Γ n as bs (midL as bs)
  | 0, [], _, _, h, _, _, _, _ => absurd rfl h
  | 0, a :: as, bs, hN, _, _, _, _, _ => by
      have := a.ssz_pos; simp only [szL, List.map_cons, List.sum_cons] at hN; omega
  | N + 1, [], _, _, h, _, _, _, _ => absurd rfl h
  | N + 1, _ :: _, [], _, _, h, _, _, _ => absurd rfl h
  | N + 1, a₀ :: as', b₀ :: bs', hN, _, _, ma, mb, hp => by
    have ma₀ := ma a₀ (List.mem_cons_self ..)
    have mb₀ := mb b₀ (List.mem_cons_self ..)
    have le₀ := hp.le (List.mem_cons_self ..) (List.mem_cons_self ..)
    cases ma₀ with
    | @val t =>
      have hb : ∀ b ∈ b₀ :: bs', b = .val t := fun b hb => by
        obtain ⟨_, h⟩ := hp.le (List.mem_cons_self ..) hb; cases h; rfl
      have ha : ∀ a ∈ Sig2.val t :: as', a = .val t := fun a ha => by
        obtain ⟨_, h⟩ := hb b₀ (List.mem_cons_self ..) ▸ hp.le ha (List.mem_cons_self ..)
        cases h; rfl
      rw [midL] <;> try simp
      exact ⟨fun d h => h.elim (fun h => h _ (List.mem_cons_self ..)) (fun h => hb b₀ (List.mem_cons_self ..) ▸ h _ (List.mem_cons_self ..)),
        fun a h => ha a h ▸ Sub2.refl _ _, fun b h => hb b h ▸ Sub2.refl _ _, trivial, .val,
        fun w _ => w _ (List.mem_cons_self ..)⟩
    | @typ t =>
      have hb : ∀ b ∈ b₀ :: bs', b = .typ t := fun b hb => by
        obtain ⟨_, h⟩ := hp.le (List.mem_cons_self ..) hb; cases h; rfl
      have ha : ∀ a ∈ Sig2.typ t :: as', a = .typ t := fun a ha => by
        obtain ⟨_, h⟩ := hb b₀ (List.mem_cons_self ..) ▸ hp.le ha (List.mem_cons_self ..)
        cases h; rfl
      rw [midL] <;> try simp
      exact ⟨fun d h => h.elim (fun h => h _ (List.mem_cons_self ..)) (fun h => hb b₀ (List.mem_cons_self ..) ▸ h _ (List.mem_cons_self ..)),
        fun a h => ha a h ▸ Sub2.refl _ _, fun b h => hb b h ▸ Sub2.refl _ _, trivial, .typ,
        fun w _ => w _ (List.mem_cons_self ..)⟩
    | @str ra₀ na₀ fa₀ =>
      obtain ⟨rb₀, rfl⟩ := SubH.str_left le₀.choose_spec
      have hbs : ∀ b ∈ Sig2.str rb₀ :: bs', ∃ rb, b = .str rb := fun b hb =>
        SubH.str_left (hp.le (List.mem_cons_self ..) hb).choose_spec
      have has : ∀ a ∈ Sig2.str ra₀ :: as', ∃ ra, a = .str ra := fun a ha =>
        SubH.str_right (hp.le ha (List.mem_cons_self ..)).choose_spec
      rw [midL]
      have hane : (Sig2.str ra₀ :: as') ≠ [] := by simp
      have a₀m : Sig2.str ra₀ ∈ Sig2.str ra₀ :: as' := List.mem_cons_self ..
      have b₀m : Sig2.str rb₀ ∈ Sig2.str rb₀ :: bs' := List.mem_cons_self ..
      generalize Sig2.str ra₀ :: as' = As at *
      generalize Sig2.str rb₀ :: bs' = Bs at *
      -- the labels demanded
      have hlab : ∀ l, l ∈ (Bs.flatMap Sig2.labs).eraseDups ↔ ∃ rb, .str rb ∈ Bs ∧ l ∈ rb.labels :=
        fun l => by
          simp only [List.mem_eraseDups, List.mem_flatMap]
          constructor
          · rintro ⟨b, hb, hl⟩; obtain ⟨rb, rfl⟩ := hbs b hb; exact ⟨rb, hb, hl⟩
          · rintro ⟨rb, hb, hl⟩; exact ⟨_, hb, hl⟩
      have ndl := List.eraseDups_nodup' (Bs.flatMap Sig2.labs)
      generalize (Bs.flatMap Sig2.labs).eraseDups = L at hlab ndl
      -- every lower bound has every demanded field
      have hfa : ∀ l ∈ L, ∀ ra, .str ra ∈ As → ∃ c, ra.lookup l = some c ∧ (l, c) ∈ ra.fields := by
        intro l hl ra hra
        obtain ⟨rb, hrb, hlb⟩ := (hlab l).mp hl
        obtain ⟨⟨l', b⟩, hm, e⟩ := List.mem_map.mp hlb
        simp only at e; subst e
        obtain ⟨c, hc, -⟩ := (Sub2.str_inv' (hp.le hra hrb)).2 hm
        cases ma _ hra with
        | str nd _ => exact ⟨c, lookup_of_mem_nodupL nd hc, hc⟩
      -- the bounds at a demanded label
      have key : ∀ l ∈ L, MidOk Γ n (As.filterMap (·.fld l)) (Bs.filterMap (·.fld l))
          (midL (As.filterMap (·.fld l)) (Bs.filterMap (·.fld l))) := by
        intro l hl
        have inv : ∀ {xs : List Sig2} {c}, c ∈ xs.filterMap (·.fld l) → ∃ r, .str r ∈ xs ∧
            r.lookup l = some c := fun {xs c} hc => by
          obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
          cases x <;> simp only [Sig2.fld, reduceCtorEq] at e
          exact ⟨_, hx, e⟩
        refine midL_complete_aux N ?_ ?_ ?_ ?_ ?_ ?_
        · have := szL_step (g := (·.fld l)) (fun _ _ => fld_lt) (as := As) (bs := Bs) hane; omega
        · obtain ⟨c, hc, -⟩ := hfa l hl _ a₀m
          exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨_, a₀m, hc⟩)
        · obtain ⟨rb, hrb, hlb⟩ := (hlab l).mp hl
          obtain ⟨⟨l', b⟩, hm, e⟩ := List.mem_map.mp hlb
          simp only at e; subst e
          cases mb _ hrb with
          | str nd _ =>
            exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨_, hrb, lookup_of_mem_nodupL nd hm⟩)
        · intro c hc
          obtain ⟨r, hr, e⟩ := inv hc
          cases ma _ hr with | str _ f => exact f _ (List.mem_of_lookup e)
        · intro c hc
          obtain ⟨r, hr, e⟩ := inv hc
          cases mb _ hr with | str _ f => exact f _ (List.mem_of_lookup e)
        · intro x hx y hy
          obtain ⟨ra, hra, ea⟩ := inv hx
          obtain ⟨rb, hrb, eb⟩ := inv hy
          obtain ⟨w, h₁, h₂, hl'⟩ := hp _ hra _ hrb
          obtain ⟨rw', rfl⟩ := SubH.str_left h₁.choose_spec
          obtain ⟨cw, hcw, d₂⟩ := (Sub2.str_inv' h₂).2 (List.mem_of_lookup eb)
          obtain ⟨ca, hca, d₁⟩ := (Sub2.str_inv' h₁).2 hcw
          cases ma _ hra with
          | str nd _ =>
            have e := lookup_of_mem_nodupL nd hca
            rw [ea, Option.some.injEq] at e; subst e
            exact ⟨cw, d₁, d₂, ((Row2.LvLe_iff _).mp hl').1 _ hcw⟩
      -- the tail is that of every lower bound
      have htail : ∀ π, Bs.findSome? Sig2.tail? = some π → (∃ rb, .str rb ∈ Bs ∧ rb.tailVar = some π) ∧
          ∀ ra, .str ra ∈ As → ra.tailVar = some π := by
        intro π h
        obtain ⟨b, hb, e⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨rb, rfl⟩ := hbs b hb
        have e : rb.tailVar = some π := e
        refine ⟨⟨rb, hb, e⟩, fun ra hra => ?_⟩
        rcases (Sub2.str_inv' (hp.le hra hb)).1 with t | t
        · rw [e] at t; cases t
        · rw [← t, e]
      have mem : ∀ {p : Label × Sig2}, p ∈ (Row2.ofFlat (L.map fun l =>
          (l, midL (As.filterMap (·.fld l)) (Bs.filterMap (·.fld l))))
          (Bs.findSome? Sig2.tail?)).fields → p.1 ∈ L ∧
          p.2 = midL (As.filterMap (·.fld p.1)) (Bs.filterMap (·.fld p.1)) := fun {p} h => by
        rw [Row2.ofFlat_fields] at h
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
        exact ⟨hl, rfl⟩
      have keys : (L.map fun l => (l, midL (As.filterMap (·.fld l)) (Bs.filterMap (·.fld l)))).map
          Prod.fst = L := by rw [List.map_map]; exact List.map_id _
      refine ⟨fun d hd => ?_, fun a ha => ?_, fun b hb => ?_, ?_, ?_, fun wa wb => ?_⟩
      · show Sig2.rename _ (Sig2.str _) = _
        simp only [Sig2.rename, Sig2.str.injEq]
        refine Free_ofFlat (fun p h => ?_) fun π h => ?_
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
          have down : ∀ {xs : List Sig2}, (∀ x ∈ xs, x.Free d) →
              ∀ c ∈ xs.filterMap (·.fld l), c.Free d := fun {xs} h c hc => by
            obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
            cases x <;> simp only [Sig2.fld, reduceCtorEq] at e
            exact Free_fields (h _ hx) _ (List.mem_of_lookup e)
          exact (key l hl).1 d (hd.imp down down)
        · obtain ⟨⟨rb, hrb, e⟩, h'⟩ := htail π h
          rcases hd with hd | hd
          · exact Free_tail (hd _ a₀m) (h' _ a₀m)
          · exact Free_tail (hd _ hrb) e
      · obtain ⟨ra, rfl⟩ := has a ha
        refine Sub2.of_fields (fun p h => ?_) ?_
        · obtain ⟨hl, e⟩ := mem h
          obtain ⟨c, hc, hm⟩ := hfa _ hl _ ha
          exact ⟨c, hm, e ▸ (key _ hl).2.1 c (List.mem_filterMap.mpr ⟨_, ha, hc⟩)⟩
        · unfold Row2.TailLe
          rw [Row2.ofFlat_tailVar]
          cases ht : Bs.findSome? Sig2.tail? with
          | none => exact .inl rfl
          | some π => exact .inr ((htail π ht).2 _ ha).symm
      · obtain ⟨rb, rfl⟩ := hbs b hb
        refine Sub2.of_fields (fun p h => ?_) ?_
        · have hl := (hlab p.1).mpr ⟨rb, hb, List.mem_map.mpr ⟨p, h, rfl⟩⟩
          refine ⟨_, by rw [Row2.ofFlat_fields]; exact List.mem_map.mpr ⟨p.1, hl, rfl⟩, ?_⟩
          cases mb _ hb with
          | str nd _ =>
            exact (key _ hl).2.2.1 p.2 (List.mem_filterMap.mpr ⟨_, hb, lookup_of_mem_nodupL nd h⟩)
        · unfold Row2.TailLe
          rw [Row2.ofFlat_tailVar]
          cases ht : rb.tailVar with
          | none => exact .inl rfl
          | some π =>
            right
            obtain ⟨π', e⟩ := Option.isSome_iff_exists.mp
              (List.findSome?_isSome_iff.mpr ⟨_, hb, (by simp [Sig2.tail?, ht] :
                (Sig2.tail? (.str rb)).isSome = true)⟩)
            have t₁ := (htail π' e).2 _ a₀m
            rcases (Sub2.str_inv' (hp.le a₀m hb)).1 with t | t
            · rw [ht] at t; cases t
            · rw [e, ← t₁, ← t, ht]
      · refine (Row2.LvLe_iff _).mpr ⟨fun p h => ?_, fun π h => ?_⟩
        · obtain ⟨hl, e⟩ := mem h; rw [e]; exact (key _ hl).2.2.2.1
        · rw [Row2.ofFlat_tailVar] at h
          obtain ⟨⟨rb, hb, e⟩, -⟩ := htail π h
          obtain ⟨w, h₁, h₂, hl'⟩ := hp _ a₀m _ hb
          obtain ⟨rw', rfl⟩ := SubH.str_left h₁.choose_spec
          rcases (Sub2.str_inv' h₂).1 with t | t
          · rw [e] at t; cases t
          · exact ((Row2.LvLe_iff _).mp hl').2 π (t.symm.trans e)
      · refine .str ?_ fun p h => ?_
        · rw [Row2.labels_ofFlat, keys]; exact ndl
        · obtain ⟨hl, e⟩ := mem h; rw [e]; exact (key _ hl).2.2.2.2.1
      · -- well-kinded and well-formed
        have sub : ∀ l ∈ L, l ∈ ra₀.labels := fun l hl => by
          obtain ⟨c, -, hm⟩ := hfa l hl _ a₀m
          exact List.mem_map.mpr ⟨_, hm, rfl⟩
        have fok : ∀ l ∈ L, (midL (As.filterMap (·.fld l)) (Bs.filterMap (·.fld l))).WK Γ ∧
            (midL (As.filterMap (·.fld l)) (Bs.filterMap (·.fld l))).WF Γ := fun l hl => by
          have down : ∀ {xs : List Sig2}, (∀ x ∈ xs, x.WK Γ ∧ x.WF Γ) →
              ∀ c ∈ xs.filterMap (·.fld l), c.WK Γ ∧ c.WF Γ := fun {xs} h c hc => by
            obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
            cases x <;> simp only [Sig2.fld, reduceCtorEq] at e
            have hm := List.mem_of_lookup e
            exact ⟨((Row2.WK_iff _ _).mp (h _ hx).1).1 _ hm, Row2.WF_of_fields (h _ hx).2.2.2 _ hm⟩
          exact (key l hl).2.2.2.2.2 (down wa) (down wb)
        obtain ⟨k₀, w₀⟩ := wa _ a₀m
        refine ⟨Row2.WK_ofFlat (fun p h => ?_) fun π h => ((Row2.WK_iff _ _).mp k₀).2 π
          ((htail π h).2 _ a₀m), Sig2.WF_str_ofFlat (by rw [keys]; exact ndl) (by
            rw [keys]; exact fun h => w₀.1.2 (sub _ h)) (fun π h => by
            rw [keys]; exact (w₀.2.1 π ((htail π h).2 _ a₀m)).sub sub) fun p h => ?_⟩
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h; exact (fok l hl).1
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h; exact (fok l hl).2
    | @fct s t ms mt =>
      obtain ⟨s', t', rfl, ms', mt'⟩ := Sub2.fct_mono_left mb₀ le₀
      have hbs : ∀ b ∈ Sig2.fct [] s' (.ex [] t') :: bs', ∃ s t, b = .fct [] s (.ex [] t) ∧ s.Mono ∧
          t.Mono := fun b hb => Sub2.fct_mono_left (mb b hb) (hp.le (List.mem_cons_self ..) hb)
      have has : ∀ a ∈ Sig2.fct [] s (.ex [] t) :: as', ∃ s t, a = .fct [] s (.ex [] t) ∧ s.Mono ∧
          t.Mono := fun a ha => Sub2.fct_mono_right (ma a ha) (hp.le ha (List.mem_cons_self ..))
      rw [midL]
      have a₀m : Sig2.fct [] s (.ex [] t) ∈ Sig2.fct [] s (.ex [] t) :: as' := List.mem_cons_self ..
      have b₀m : Sig2.fct [] s' (.ex [] t') ∈ Sig2.fct [] s' (.ex [] t') :: bs' :=
        List.mem_cons_self ..
      generalize Sig2.fct [] s (.ex [] t) :: as' = As at *
      generalize Sig2.fct [] s' (.ex [] t') :: bs' = Bs at *
      have invD : ∀ {xs : List Sig2} {c}, c ∈ xs.filterMap Sig2.dom? → ∃ t, .fct [] c (.ex [] t) ∈ xs :=
        fun {xs c} hc => by
          obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
          unfold Sig2.dom? at e; split at e
          · cases e; exact ⟨_, hx⟩
          · cases e
      have invC : ∀ {xs : List Sig2} {c}, c ∈ xs.filterMap Sig2.cod? → ∃ s, .fct [] s (.ex [] c) ∈ xs :=
        fun {xs c} hc => by
          obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
          unfold Sig2.cod? at e; split at e
          · cases e; exact ⟨_, hx⟩
          · cases e
      have mD : ∀ {xs : List Sig2} {s t}, .fct [] s (.ex [] t) ∈ xs → s ∈ xs.filterMap Sig2.dom? :=
        fun h => List.mem_filterMap.mpr ⟨_, h, rfl⟩
      have mC : ∀ {xs : List Sig2} {s t}, .fct [] s (.ex [] t) ∈ xs → t ∈ xs.filterMap Sig2.cod? :=
        fun h => List.mem_filterMap.mpr ⟨_, h, rfl⟩
      have sD := szL_step (g := Sig2.dom?) (fun _ _ => dom_lt) (bs := As) (List.ne_nil_of_mem b₀m)
      have sC := szL_step (g := Sig2.cod?) (fun _ _ => cod_lt) (bs := Bs) (List.ne_nil_of_mem a₀m)
      obtain ⟨d₀, d₁, d₂, d₃, d₄, d₅⟩ := midL_complete_aux (Γ := Γ) (n := n) N
        (as := Bs.filterMap Sig2.dom?) (bs := As.filterMap Sig2.dom?) (by omega)
        (List.ne_nil_of_mem (mD b₀m)) (List.ne_nil_of_mem (mD a₀m))
        (fun c hc => by obtain ⟨_, h⟩ := invD hc; cases mb _ h with | fct h _ => exact h)
        (fun c hc => by obtain ⟨_, h⟩ := invD hc; cases ma _ h with | fct h _ => exact h)
        (fun x hx y hy => by
          obtain ⟨_, hb⟩ := invD hx; obtain ⟨_, ha⟩ := invD hy
          obtain ⟨w, h₁, h₂, hl⟩ := hp _ ha _ hb
          obtain ⟨d, _, e₁, e₂, e₃, -⟩ := fct_between h₁ h₂ hl
          exact ⟨d, e₁, e₂, e₃⟩)
      obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅⟩ := midL_complete_aux (Γ := Γ) (n := n) N
        (as := As.filterMap Sig2.cod?) (bs := Bs.filterMap Sig2.cod?) (by omega)
        (List.ne_nil_of_mem (mC a₀m)) (List.ne_nil_of_mem (mC b₀m))
        (fun c hc => by obtain ⟨_, h⟩ := invC hc; cases ma _ h with | fct _ h => exact h)
        (fun c hc => by obtain ⟨_, h⟩ := invC hc; cases mb _ h with | fct _ h => exact h)
        (fun x hx y hy => by
          obtain ⟨_, ha⟩ := invC hx; obtain ⟨_, hb⟩ := invC hy
          obtain ⟨w, h₁, h₂, hl⟩ := hp _ ha _ hb
          obtain ⟨_, c, -, -, -, e₁, e₂, e₃⟩ := fct_between h₁ h₂ hl
          exact ex_between e₁ e₂ e₃)
      refine ⟨fun d hd => ?_, fun a ha => ?_, fun b hb => ?_, ⟨fun _ h => by simp at h, d₃, fun _ h => by simp at h, c₃⟩,
        .fct d₄ c₄, fun wa wb => ?_⟩
      · have fD : ∀ {xs : List Sig2}, (∀ x ∈ xs, x.Free d) → ∀ c ∈ xs.filterMap Sig2.dom?, c.Free d :=
          fun h c hc => by obtain ⟨_, hx⟩ := invD hc; exact (Free_fct.mp (h _ hx)).1
        have fC : ∀ {xs : List Sig2}, (∀ x ∈ xs, x.Free d) → ∀ c ∈ xs.filterMap Sig2.cod?, c.Free d :=
          fun h c hc => by obtain ⟨_, hx⟩ := invC hc; exact (Free_fct.mp (h _ hx)).2
        exact Free_fct.mpr ⟨d₀ d (hd.symm.imp fD fD), c₀ d (hd.imp fC fC)⟩
      · obtain ⟨_, _, rfl, -, -⟩ := has a ha
        exact Sub2.mono_fct (d₂ _ (mD ha)) (c₁ _ (mC ha))
      · obtain ⟨_, _, rfl, -, -⟩ := hbs b hb
        exact Sub2.mono_fct (d₁ _ (mD hb)) (c₂ _ (mC hb))
      · have kD : ∀ {xs : List Sig2}, (∀ x ∈ xs, x.WK Γ ∧ x.WF Γ) →
            ∀ c ∈ xs.filterMap Sig2.dom?, c.WK Γ ∧ c.WF Γ := fun h c hc => by
          obtain ⟨_, hx⟩ := invD hc; exact ⟨(h _ hx).1.1, (h _ hx).2.2.1⟩
        have kC : ∀ {xs : List Sig2}, (∀ x ∈ xs, x.WK Γ ∧ x.WF Γ) →
            ∀ c ∈ xs.filterMap Sig2.cod?, c.WK Γ ∧ c.WF Γ := fun h c hc => by
          obtain ⟨_, hx⟩ := invC hc; exact ⟨(h _ hx).1.2, (h _ hx).2.2.2.2⟩
        obtain ⟨k₁, w₁⟩ := d₅ (kD wb) (kD wa)
        obtain ⟨k₂, w₂⟩ := c₅ (kC wa) (kC wb)
        exact ⟨⟨k₁, k₂⟩, fun i hi => absurd hi (Nat.not_lt_zero i), w₁,
          fun i hi => absurd hi (Nat.not_lt_zero i), w₂⟩

/-- **Interpolation is complete without binders**, for any number of bounds. If each lower bound is
separated from each upper one by some signature of level at most `n`, not necessarily the same for all
pairs, then one signature, `midL as bs`, of level at most `n`, is above all the lower bounds and below
all the upper ones. It mentions only variables that both sides mention (`Sig2.Free`). -/
theorem midL_complete {Γ : Ctx2} {n : Nat} {as bs : List Sig2} (ha : as ≠ []) (hb : bs ≠ [])
    (ma : ∀ a ∈ as, a.Mono) (mb : ∀ b ∈ bs, b.Mono) (h : Pairs Γ n as bs) :
    MidOk Γ n as bs (midL as bs) := midL_complete_aux _ (Nat.le_refl _) ha hb ma mb h

/-- With one bound on each side. -/
theorem mid_complete {Γ : Ctx2} {n : Nat} {a b w : Sig2} (ha : a.Mono) (hb : b.Mono)
    (h₁ : Sub2 Γ a w) (h₂ : Sub2 Γ w b) (hl : w.LvLe Γ n) :
    Sub2 Γ a (mid a b) ∧ Sub2 Γ (mid a b) b ∧ (mid a b).LvLe Γ n := by
  have one : ∀ {x c : Sig2}, x ∈ [c] → x = c := fun h => by simpa using h
  obtain ⟨-, p, q, r, -⟩ := midL_complete (Γ := Γ) (n := n) (as := [a]) (bs := [b]) (by simp) (by simp)
    (fun x h => one h ▸ ha) (fun x h => one h ▸ hb) fun x h y h' => ⟨w, one h ▸ h₁, one h' ▸ h₂, hl⟩
  exact ⟨p a (by simp), q b (by simp), r⟩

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
