import RowModules.Join2bAcyclic

/-!
# Soundness of the row solver (J4 2b, definedness step 3)

A substitution τ that satisfies the solver's bindings exactly (`Sat`) and makes the component
pairs agree by normal form satisfies the row equations and requests the solver processed, with
views equal up to the normal form of their components (`NViewEq`). Records with such views have
equal normal forms. This is what the join's tail obligations and `[= r]` checks need.
-/

namespace RowModules

/-! ## One step, explicitly -/

/-- The extra fields and pairs of one step. -/
def extra₁ (f₁ f₂ : List (Label × Sig2)) : List (Label × Sig2) := f₁.filter fun p => p.1 ∉ f₂.map Prod.fst

def pairsOf (f₁ f₂ : List (Label × Sig2)) : List (Sig2 × Sig2) :=
  f₁.filterMap fun (l, c₁) => (f₂.lookup l).map (c₁, ·)

/-- **What one step does**, with the extra fields and the component pairs. -/
theorem unifyRowsB_spec {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    let f₁ := (φ.resolve a.1 a.2).1
    let t₁ := (φ.resolve a.1 a.2).2
    let f₂ := (φ.resolve b.1 b.2).1
    let t₂ := (φ.resolve b.1 b.2).2
    ps = pairsOf f₁ f₂ ∧
    ((φ' = φ ∧ t₁ = t₂ ∧ extra₁ f₁ f₂ = [] ∧ extra₁ f₂ f₁ = []) ∨
     (∃ v, t₁ = some v ∧ φ' = (v, extra₁ f₂ f₁, t₂) :: φ ∧ extra₁ f₁ f₂ = []) ∨
     (∃ w, t₂ = some w ∧ φ' = (w, extra₁ f₁ f₂, t₁) :: φ ∧ extra₁ f₂ f₁ = []) ∨
     (∃ v w, t₁ = some v ∧ t₂ = some w ∧
       φ' = (w, extra₁ f₁ f₂, some c) :: (v, extra₁ f₂ f₁, some c) :: φ)) := by
  simp only [unifyRowsB] at h
  simp only [extra₁, pairsOf]
  generalize φ.resolve a.1 a.2 = R₁ at h ⊢
  generalize φ.resolve b.1 b.2 = R₂ at h ⊢
  obtain ⟨f₁, t₁⟩ := R₁
  obtain ⟨f₂, t₂⟩ := R₂
  simp only at h ⊢
  cases t₁ <;> cases t₂ <;> simp only [beq_iff_eq, Option.getD_some, Option.some.injEq,
    reduceCtorEq, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> revert h <;>
    repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       refine ⟨rfl, ?_⟩
       simp_all [List.isEmpty_iff] <;> first | assumption | exact .inl ‹_›)

/-! ## Satisfying the bindings -/

/-- τ satisfies every binding with equal flat views. -/
def Sat (τ : Subst2) (φ : RBind) : Prop :=
  ∀ x ∈ φ, flatI τ ([], some x.1) = flatI τ x.2 ∧ tailI τ ([], some x.1) = tailI τ x.2

theorem Sat.tail {τ : Subst2} {φ : RBind} (h : Sat τ φ) {x : Nat × List (Label × Sig2) × Option Nat}
    (hx : x ∈ φ) : tailF τ (some x.1) = x.2.1.map (fun p => (p.1, p.2.subst τ)) ++ tailF τ x.2.2 := by
  have := (h x hx).1
  rw [flatI_eq, flatI_eq] at this
  simpa using this

/-- Resolving keeps the flat view exactly, under a τ satisfying the bindings. -/
theorem resolveR_sat {τ : Subst2} {φ : RBind} (h : Sat τ φ) :
    ∀ (k : Nat) (fs : List (Label × Sig2)) (t : Option Nat),
      flatI τ (resolveR φ k fs t) = flatI τ (fs, t) ∧ tailI τ (resolveR φ k fs t) = tailI τ (fs, t)
  | 0, _, _ => ⟨rfl, rfl⟩
  | _ + 1, _, none => ⟨rfl, rfl⟩
  | k + 1, fs, some v => by
      simp only [resolveR]
      split
      · rename_i fs' t' hl
        have hx := mem_of_lookup_eq_some hl
        obtain ⟨e₁, e₂⟩ := resolveR_sat h k (fs ++ fs') t'
        refine ⟨e₁.trans ?_, e₂.trans ?_⟩
        · rw [flatI_eq, flatI_eq, h.tail hx, List.map_append, List.append_assoc]
        · have := (h _ hx).2
          simp only [tailI, Option.bind_some] at this ⊢
          exact this.symm
      · exact ⟨rfl, rfl⟩

/-! ## Views up to normal forms -/

/-- The flat view with each component normalised. -/
def nviewI (τ : Subst2) (a : FRow) : List (Label × Sig2) := (flatI τ a).map fun p => (p.1, p.2.nf)

/-- Equal tails, and equal flat views up to the normal form of components. -/
def NViewEq (τ : Subst2) (a b : FRow) : Prop :=
  tailI τ a = tailI τ b ∧ ∀ p, p ∈ nviewI τ a ↔ p ∈ nviewI τ b

/-- No repeated label in the flat view. -/
def NdL (τ : Subst2) (a : FRow) : Prop := ((flatI τ a).map Prod.fst).Nodup

theorem mem_nviewI {τ : Subst2} {a : FRow} {p : Label × Sig2} :
    p ∈ nviewI τ a ↔ ∃ x, (p.1, x) ∈ flatI τ a ∧ x.nf = p.2 := by
  simp only [nviewI, List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq, rfl⟩
  · rintro ⟨x, hx, e⟩; exact ⟨(p.1, x), hx, by rw [e]⟩

/-- Pairs agree by normal form under τ. -/
def NfEq (τ : Subst2) (q : Sig2 × Sig2) : Prop := (q.1.subst τ).nf = (q.2.subst τ).nf

theorem mem_extra₁ {f₁ f₂ : List (Label × Sig2)} {p : Label × Sig2} :
    p ∈ extra₁ f₁ f₂ ↔ p ∈ f₁ ∧ p.1 ∉ f₂.map Prod.fst := by
  simp [extra₁, List.mem_filter]

theorem lookup_eq_of_mem_nodup {f : List (Label × Sig2)} (hn : (f.map Prod.fst).Nodup)
    {l : Label} {y : Sig2} (h : (l, y) ∈ f) : f.lookup l = some y := by
  induction f with
  | nil => simp at h
  | cons q f ih =>
    obtain ⟨k, z⟩ := q
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.lookup]
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; simp
    · have hl : l ≠ k := fun e => hn.1 (e ▸ List.mem_map.mpr ⟨_, h, rfl⟩)
      have : (l == k) = false := by simpa using hl
      simp only [this]; exact ih hn.2 h

theorem lookup_eq_none_iff' {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} :
    l.lookup a = none ↔ a ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, b⟩ := x
    simp only [List.lookup, List.map_cons, List.mem_cons]
    by_cases e : a = k
    · subst e; simp
    · have : (a == k) = false := by simpa using e
      simp [this, ih, e]

/-- Each field of `f₁` either is extra or has a partner in `f₂` by a pair. -/
theorem pairsOf_left {τ : Subst2} {f₁ f₂ : List (Label × Sig2)}
    (hp : ∀ q ∈ pairsOf f₁ f₂, NfEq τ q) {l : Label} {x : Sig2} (hx : (l, x) ∈ f₁)
    (hl : l ∈ f₂.map Prod.fst) : ∃ y, (l, y) ∈ f₂ ∧ (y.subst τ).nf = (x.subst τ).nf := by
  obtain ⟨⟨l', y⟩, hy, e⟩ := List.mem_map.mp hl
  simp only at e; subst e
  cases hlk : f₂.lookup l' with
  | none => exact absurd (lookup_eq_none_iff'.mp hlk) (fun h => h (List.mem_map.mpr ⟨_, hy, rfl⟩))
  | some y' =>
    refine ⟨y', mem_of_lookup_eq_some hlk, (hp (x, y') ?_).symm⟩
    exact List.mem_filterMap.mpr ⟨(l', x), hx, by simp [hlk]⟩

/-! ## One step is sound -/

/-- The core of one step: if τ puts behind each resolved tail the other side's extra fields and
a common rest `T`, and the pairs agree by normal form, the views agree up to normal forms. -/
theorem nview_core {τ : Subst2} {f₁ f₂ : List (Label × Sig2)} {t₁ t₂ : Option Nat}
    {T : List (Label × Sig2)}
    (e₁ : tailF τ t₁ = (extra₁ f₂ f₁).map (fun p => (p.1, p.2.subst τ)) ++ T)
    (e₂ : tailF τ t₂ = (extra₁ f₁ f₂).map (fun p => (p.1, p.2.subst τ)) ++ T)
    (et : tailI τ ([], t₁) = tailI τ ([], t₂))
    (hp : ∀ q ∈ pairsOf f₁ f₂, NfEq τ q) (n₂ : (f₂.map Prod.fst).Nodup) :
    NViewEq τ (f₁, t₁) (f₂, t₂) := by
  have lab : ∀ {L : List (Label × Sig2)} {q : Label × Sig2}, q ∈ L → q.1 ∈ L.map Prod.fst :=
    fun hq => List.mem_map.mpr ⟨_, hq, rfl⟩
  refine ⟨by simpa [tailI] using et, fun p => ?_⟩
  rw [mem_nviewI, mem_nviewI, flatI_eq, flatI_eq, e₁, e₂]
  simp only [List.mem_append, mem_substF]
  constructor
  · rintro ⟨x, hx, ex⟩
    rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | hx
    · by_cases hl : p.1 ∈ f₂.map Prod.fst
      · obtain ⟨y, hy, ey⟩ := pairsOf_left hp hc hl
        exact ⟨y.subst τ, .inl ⟨y, hy, rfl⟩, ey.trans ex⟩
      · exact ⟨c.subst τ, .inr (.inl ⟨c, mem_extra₁.mpr ⟨hc, hl⟩, rfl⟩), ex⟩
    · exact ⟨c.subst τ, .inl ⟨c, (mem_extra₁.mp hc).1, rfl⟩, ex⟩
    · exact ⟨x, .inr (.inr hx), ex⟩
  · rintro ⟨y, hy, ey⟩
    rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | hy
    · by_cases hl : p.1 ∈ f₁.map Prod.fst
      · obtain ⟨⟨l', c₁⟩, hc₁, el⟩ := List.mem_map.mp hl
        simp only at el; subst el
        obtain ⟨y', hy', ey'⟩ := pairsOf_left hp hc₁ (List.mem_map.mpr ⟨_, hc, rfl⟩)
        have := key_unique n₂ hy' hc
        subst this
        exact ⟨c₁.subst τ, .inl ⟨c₁, hc₁, rfl⟩, ey'.symm.trans ey⟩
      · exact ⟨c.subst τ, .inr (.inl ⟨c, mem_extra₁.mpr ⟨hc, hl⟩, rfl⟩), ey⟩
    · exact ⟨c.subst τ, .inl ⟨c, (mem_extra₁.mp hc).1, rfl⟩, ey⟩
    · exact ⟨y, .inr (.inr hy), ey⟩

theorem Sat.mono {τ : Subst2} {φ : RBind} (xs : RBind) (h : Sat τ (xs ++ φ)) : Sat τ φ :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem NViewEq.congr {τ : Subst2} {a b a' b' : FRow} (ea : flatI τ a' = flatI τ a)
    (ta : tailI τ a' = tailI τ a) (eb : flatI τ b' = flatI τ b) (tb : tailI τ b' = tailI τ b)
    (h : NViewEq τ a' b') : NViewEq τ a b := by
  refine ⟨by rw [← ta, ← tb]; exact h.1, fun p => ?_⟩
  simp only [nviewI, ← ea, ← eb]; exact h.2 p

/-- **One step is sound**: under bindings τ satisfies, with component pairs that agree by
normal form, the two rows agree up to normal forms. -/
theorem unifyRowsB_sound {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} {τ : Subst2} (h : unifyRowsB flex φ c a b = some (φ', ps, c'))
    (hs : Sat τ φ') (hp : ∀ q ∈ ps, NfEq τ q) (nb : NdL τ b) : NViewEq τ a b := by
  obtain ⟨eps, hcase⟩ := unifyRowsB_spec h
  have hsφ : Sat τ φ := by
    rcases hcase with ⟨rfl, -⟩ | ⟨v, -, rfl, -⟩ | ⟨w, -, rfl, -⟩ | ⟨v, w, -, -, rfl⟩
    · exact hs
    · exact hs.mono [_]
    · exact hs.mono [_]
    · exact hs.mono [_, _]
  obtain ⟨ra, ta⟩ := resolveR_sat hsφ (φ.length + 1) a.1 a.2
  obtain ⟨rb, tb⟩ := resolveR_sat hsφ (φ.length + 1) b.1 b.2
  refine NViewEq.congr ra ta rb tb ?_
  change NViewEq τ (φ.resolve a.1 a.2) (φ.resolve b.1 b.2)
  have n₂ : (((φ.resolve b.1 b.2).1).map Prod.fst).Nodup := by
    have := nb
    simp only [NdL] at this
    change ((flatI τ b).map Prod.fst).Nodup at this
    rw [← show flatI τ (φ.resolve b.1 b.2) = flatI τ b from rb, flatI_eq, List.map_append,
      labels_substF] at this
    exact (List.nodup_append.mp this).1
  subst eps
  generalize φ.resolve a.1 a.2 = R₁ at hcase n₂ hp ⊢
  generalize φ.resolve b.1 b.2 = R₂ at hcase n₂ hp ⊢
  obtain ⟨f₁, t₁⟩ := R₁
  obtain ⟨f₂, t₂⟩ := R₂
  simp only at hcase n₂ ⊢
  rcases hcase with ⟨rfl, rfl, d₁, d₂⟩ | ⟨v, rfl, rfl, d₁⟩ | ⟨w, rfl, rfl, d₂⟩ |
    ⟨v, w, rfl, rfl, rfl⟩
  · exact nview_core (T := tailF τ t₁) (by rw [d₂]; rfl) (by rw [d₁]; rfl) rfl hp n₂
  · have := hs.tail (List.mem_cons_self (a := (v, extra₁ f₂ f₁, t₂)))
    refine nview_core (T := tailF τ t₂) this (by rw [d₁]; rfl) ?_ hp n₂
    have := (hs _ (List.mem_cons_self (a := (v, extra₁ f₂ f₁, t₂)))).2
    simpa [tailI] using this
  · have := hs.tail (List.mem_cons_self (a := (w, extra₁ f₁ f₂, t₁)))
    refine nview_core (T := tailF τ t₁) (by rw [d₂]; rfl) this ?_ hp n₂
    have := (hs _ (List.mem_cons_self (a := (w, extra₁ f₁ f₂, t₁)))).2
    simpa [tailI] using this.symm
  · have hw := List.mem_cons_self (a := (w, extra₁ f₁ f₂, some c))
      (l := (v, extra₁ f₂ f₁, some c) :: φ)
    have hv : (v, extra₁ f₂ f₁, some c) ∈ (w, extra₁ f₁ f₂, some c) :: (v, extra₁ f₂ f₁, some c) :: φ :=
      List.mem_cons_of_mem _ List.mem_cons_self
    refine nview_core (T := tailF τ (some c)) (hs.tail hv) (hs.tail hw) ?_ hp n₂
    have a₁ := (hs _ hv).2
    have a₂ := (hs _ hw).2
    simp only [tailI] at a₁ a₂ ⊢
    rw [a₁, a₂]

/-! ## Equal views up to normal forms give equal normal forms -/

/-- The row of a flat row. -/
abbrev fr (r : Row2) : FRow := (r.fields, r.tailVar)

theorem Row2.nf_parts_of_nview {τ : Subst2} {r₁ r₂ : Row2} (h : NViewEq τ (fr r₁) (fr r₂))
    (n₁ : NdL τ (fr r₁)) (n₂ : NdL τ (fr r₂)) :
    (r₁.subst τ).nfFields = (r₂.subst τ).nfFields ∧ (r₁.subst τ).tailVar = (r₂.subst τ).tailVar := by
  obtain ⟨e₁, t₁⟩ := Row2.subst_flatI τ r₁
  obtain ⟨e₂, t₂⟩ := Row2.subst_flatI τ r₂
  refine ⟨?_, by rw [t₁, t₂]; exact h.1⟩
  rw [Row2.nfFields_eq, Row2.nfFields_eq, e₁, e₂]
  have l₁ : ((nviewI τ (fr r₁)).map Prod.fst).Nodup := by
    simpa [nviewI, NdL, List.map_map, Function.comp_def] using n₁
  have l₂ : ((nviewI τ (fr r₂)).map Prod.fst).Nodup := by
    simpa [nviewI, NdL, List.map_map, Function.comp_def] using n₂
  have hp := (List.perm_ext_iff_of_nodup (nodup_of_map_nodup l₁) (nodup_of_map_nodup l₂)).mpr h.2
  exact sortF_eq_of_perm hp l₁

theorem Sig2.nf_str_of_nview {τ : Subst2} {r₁ r₂ : Row2} (h : NViewEq τ (fr r₁) (fr r₂))
    (n₁ : NdL τ (fr r₁)) (n₂ : NdL τ (fr r₂)) :
    ((Sig2.str r₁).subst τ).nf = ((Sig2.str r₂).subst τ).nf := by
  obtain ⟨a, b⟩ := Row2.nf_parts_of_nview h n₁ n₂
  simp only [Sig2.subst, Sig2.nf, a, b]

theorem Sig2.nf_rcomp_of_nview {τ : Subst2} {r₁ r₂ : Row2} (h : NViewEq τ (fr r₁) (fr r₂))
    (n₁ : NdL τ (fr r₁)) (n₂ : NdL τ (fr r₂)) :
    ((Sig2.rcomp r₁).subst τ).nf = ((Sig2.rcomp r₂).subst τ).nf := by
  obtain ⟨a, b⟩ := Row2.nf_parts_of_nview h n₁ n₂
  simp only [Sig2.subst, Sig2.nf, a, b]

end RowModules
