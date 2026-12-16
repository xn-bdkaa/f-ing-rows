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

/-! ## The solver's trace -/

theorem pushNew_keep {D Q : List (Row2 × Row2)} :
    ∀ {es : List (Row2 × Row2)} {x}, x ∈ Q → x ∈ pushNew D es Q
  | [], _, h => h
  | e :: es, x, h => by
      simp only [pushNew]
      have := pushNew_keep (D := D) (es := es) h
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

theorem pushNew_new {D Q : List (Row2 × Row2)} :
    ∀ {es : List (Row2 × Row2)} {x}, x ∈ es → x ∈ pushNew D es Q ∨ x ∈ D
  | [], _, h => by simp at h
  | e :: es, x, h => by
      simp only [pushNew]
      rcases List.mem_cons.mp h with rfl | h
      · split
        · rename_i hc
          rcases hc with hc | hc
          · exact .inl hc
          · exact .inr hc
        · exact .inl List.mem_cons_self
      · rcases pushNew_new (D := D) (Q := Q) h with h' | h'
        · split
          · exact .inl h'
          · exact .inl (List.mem_cons_of_mem _ h')
        · exact .inr h'

/-- How `pairWork` sorts a pair. -/
theorem pairWork_cases : ∀ {ps : List (Sig2 × Sig2)} {q : Sig2 × Sig2}, q ∈ ps →
    (∃ r₁ r₂, (q = (.str r₁, .str r₂) ∨ q = (.rcomp r₁, .rcomp r₂)) ∧ (r₁, r₂) ∈ (pairWork ps).1) ∨
      q ∈ (pairWork ps).2
  | [], _, h => by simp at h
  | (a, b) :: ps, q, h => by
      have ih := fun (h' : q ∈ ps) => pairWork_cases (ps := ps) h'
      simp only [pairWork]
      rcases List.mem_cons.mp h with rfl | h
      · split
        · rename_i r₁ r₂
          exact .inl ⟨r₁, r₂, .inl rfl, List.mem_cons_self⟩
        · rename_i r₁ r₂
          exact .inl ⟨r₁, r₂, .inr rfl, List.mem_cons_self⟩
        · exact .inr List.mem_cons_self
      · rcases ih h with ⟨r₁, r₂, e, hm⟩ | hm
        · split
          · exact .inl ⟨r₁, r₂, e, List.mem_cons_of_mem _ hm⟩
          · exact .inl ⟨r₁, r₂, e, List.mem_cons_of_mem _ hm⟩
          · exact .inl ⟨r₁, r₂, e, hm⟩
        · split
          · exact .inr hm
          · exact .inr hm
          · exact .inr (List.mem_cons_of_mem _ hm)

/-- A processed equation or request, with its component pairs. -/
abbrev Item := FRow × FRow × List (Sig2 × Sig2)

/-- What the trace records about an item, for any τ satisfying the bindings. -/
def ItemOk (φ : RBind) (j : Item) : Prop :=
  ∀ τ, Sat τ φ →
    ((∀ q ∈ j.2.2, NfEq τ q) → NdL τ j.2.1 → NViewEq τ j.1 j.2.1) ∧
    ∀ q ∈ j.2.2, ∃ l, (l, q.1.subst τ) ∈ flatI τ j.1

theorem ItemOk.mono {φ : RBind} {j : Item} (xs : RBind) (h : ItemOk φ j) : ItemOk (xs ++ φ) j :=
  fun τ hs => h τ (hs.mono xs)

/-- A step extends the bindings. -/
theorem unifyRowsB_ext {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    ∃ xs, φ' = xs ++ φ := by
  rcases (unifyRowsB_spec h).2 with ⟨rfl, -⟩ | ⟨v, -, rfl, -⟩ | ⟨w, -, rfl, -⟩ | ⟨v, w, -, -, rfl⟩
  · exact ⟨[], rfl⟩
  · exact ⟨[_], rfl⟩
  · exact ⟨[_], rfl⟩
  · exact ⟨[_, _], rfl⟩

/-- The item a step records. -/
theorem unifyRowsB_item {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    ItemOk φ' (a, b, ps) := by
  intro τ hs
  refine ⟨fun hp nb => unifyRowsB_sound h hs hp nb, fun q hq => ?_⟩
  obtain ⟨xs, rfl⟩ := unifyRowsB_ext h
  have hsφ := hs.mono xs
  rw [(unifyRowsB_spec h).1] at hq
  obtain ⟨⟨l, c₁⟩, hc, e⟩ := List.mem_filterMap.mp hq
  cases hl : (φ.resolve b.1 b.2).1.lookup l with
  | none => simp [hl] at e
  | some c₂ =>
    simp only [hl, Option.map_some, Option.some.injEq] at e
    subst e
    refine ⟨l, ?_⟩
    rw [← (resolveR_sat hsφ (φ.length + 1) a.1 a.2).1]
    change (l, c₁.subst τ) ∈ flatI τ (φ.resolve a.1 a.2)
    rw [flatI_eq]
    exact List.mem_append_left _ (mem_substF.mpr ⟨c₁, hc, rfl⟩)

/-- The trace invariant: items are justified, their row pairs are queued or solved, their other
pairs collected, and every solved equation has an item. -/
structure TraceInv (A₀ : List (Nat × List (Label × Sig2) × Option Nat)) (φ : RBind)
    (Q D : List (Row2 × Row2)) (E : List (Sig2 × Sig2)) (J : List Item) : Prop where
  ok : ∀ j ∈ J, ItemOk φ j
  rows : ∀ j ∈ J, ∀ e ∈ (pairWork j.2.2).1, e ∈ Q ∨ e ∈ D
  rest : ∀ j ∈ J, ∀ q ∈ (pairWork j.2.2).2, q ∈ E
  done : ∀ e ∈ D, ∃ j ∈ J, j.1 = fr e.1 ∧ j.2.1 = fr e.2
  src : ∀ j ∈ J, (∃ e ∈ D, j.1 = fr e.1 ∧ j.2.1 = fr e.2) ∨
    ∃ x ∈ A₀, j.1 = ([], some x.1) ∧ j.2.1 = x.2

/-- The trace at the end: closed under row pairs. -/
structure Closed (φ : RBind) (E : List (Sig2 × Sig2)) (J : List Item) : Prop where
  ok : ∀ j ∈ J, ItemOk φ j
  rows : ∀ j ∈ J, ∀ e ∈ (pairWork j.2.2).1, ∃ j' ∈ J, j'.1 = fr e.1 ∧ j'.2.1 = fr e.2
  rest : ∀ j ∈ J, ∀ q ∈ (pairWork j.2.2).2, q ∈ E

/-- Where the items come from: input rows, or requests. -/
def Src (Rows : List Row2) (A₀ : List (Nat × List (Label × Sig2) × Option Nat)) (J : List Item) :
    Prop :=
  ∀ j ∈ J, (∃ r₁ r₂, r₁ ∈ Rows ∧ r₂ ∈ Rows ∧ j.1 = fr r₁ ∧ j.2.1 = fr r₂) ∨
    ∃ x ∈ A₀, j.1 = ([], some x.1) ∧ j.2.1 = x.2

theorem solveRowsB_trace {flex : Nat → Bool} {Rows : List Row2} {Q₀ : List (Row2 × Row2)}
    {A₀ : List (Nat × List (Label × Sig2) × Option Nat)} :
    ∀ (f : Nat) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2)) (J : List Item)
      (φ' : RBind) (E' : List (Sig2 × Sig2)) (c' : Nat),
      SolveInv Rows φ Q D A → TraceInv A₀ φ Q D E J → (∀ x ∈ A, x ∈ A₀) →
      (∀ e ∈ Q₀, e ∈ Q ∨ e ∈ D) →
      (∀ x ∈ A₀, x ∈ A ∨ ∃ j ∈ J, j.1 = ([], some x.1) ∧ j.2.1 = x.2) →
      solveRowsB flex f φ c Q D A E = some (φ', E', c') →
      ∃ J', Closed φ' E' J' ∧ Src Rows A₀ J' ∧ (∀ e ∈ Q₀, ∃ j ∈ J', j.1 = fr e.1 ∧ j.2.1 = fr e.2) ∧
        ∀ x ∈ A₀, ∃ j ∈ J', j.1 = ([], some x.1) ∧ j.2.1 = x.2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [solveRowsB] at h
  | f + 1, φ, c, (r₁, r₂) :: Q, D, A, E, J, φ', E', c', hi, hI, hsub, hQ, hA, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        have hi' := (hi.stepQ hu).1
        obtain ⟨xs, rfl⟩ := unifyRowsB_ext hu
        refine solveRowsB_trace f _ c₁ _ _ A _ ((fr r₁, fr r₂, ps) :: J) φ' E' c' hi'
          ⟨?_, ?_, ?_, ?_, ?_⟩ hsub ?_ ?_ h
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact unifyRowsB_item hu
          · exact (hI.ok j hj).mono xs
        · intro j hj e he
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (pushNew_new he).imp id id
          · rcases hI.rows j hj e he with he | he
            · rcases List.mem_cons.mp he with rfl | he
              · exact .inr List.mem_cons_self
              · exact .inl (pushNew_keep he)
            · exact .inr (List.mem_cons_of_mem _ he)
        · intro j hj q hq
          rcases List.mem_cons.mp hj with rfl | hj
          · exact List.mem_append_right _ hq
          · exact List.mem_append_left _ (hI.rest j hj q hq)
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
          · obtain ⟨j, hj, e₁, e₂⟩ := hI.done e he
            exact ⟨j, List.mem_cons_of_mem _ hj, e₁, e₂⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact .inl ⟨_, List.mem_cons_self, rfl, rfl⟩
          · rcases hI.src j hj with ⟨e, he, h₁, h₂⟩ | h
            · exact .inl ⟨e, List.mem_cons_of_mem _ he, h₁, h₂⟩
            · exact .inr h
        · intro e he
          rcases hQ e he with he | he
          · rcases List.mem_cons.mp he with rfl | he
            · exact .inr List.mem_cons_self
            · exact .inl (pushNew_keep he)
          · exact .inr (List.mem_cons_of_mem _ he)
        · intro x hx
          rcases hA x hx with hx | ⟨j, hj, e⟩
          · exact .inl hx
          · exact .inr ⟨j, List.mem_cons_of_mem _ hj, e⟩
  | f + 1, φ, c, [], D, (v, k, t) :: A, E, J, φ', E', c', hi, hI, hsub, hQ, hA, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        have hi' := (hi.stepA hu).1
        obtain ⟨xs, rfl⟩ := unifyRowsB_ext hu
        refine solveRowsB_trace f _ c₁ _ _ A _ ((([], some v), (k, t), ps) :: J) φ' E' c' hi'
          ⟨?_, ?_, ?_, ?_, ?_⟩ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_ ?_ h
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact unifyRowsB_item hu
          · exact (hI.ok j hj).mono xs
        · intro j hj e he
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (pushNew_new he).imp id id
          · rcases hI.rows j hj e he with he | he
            · simp at he
            · exact .inr he
        · intro j hj q hq
          rcases List.mem_cons.mp hj with rfl | hj
          · exact List.mem_append_right _ hq
          · exact List.mem_append_left _ (hI.rest j hj q hq)
        · intro e he
          obtain ⟨j, hj, e₁, e₂⟩ := hI.done e he
          exact ⟨j, List.mem_cons_of_mem _ hj, e₁, e₂⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact .inr ⟨(v, k, t), hsub _ List.mem_cons_self, rfl, rfl⟩
          · exact hI.src j hj
        · intro e he
          rcases hQ e he with he | he
          · simp at he
          · exact .inr he
        · intro x hx
          rcases hA x hx with hx | ⟨j, hj, e⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact .inr ⟨_, List.mem_cons_self, rfl, rfl⟩
            · exact .inl hx
          · exact .inr ⟨j, List.mem_cons_of_mem _ hj, e⟩
  | f + 1, φ, c, [], D, [], E, J, φ', E', c', hi, hI, _, hQ, hA, h => by
      simp only [solveRowsB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      refine ⟨J, ⟨hI.ok, fun j hj e he => ?_, hI.rest⟩, fun j hj => ?_, fun e he => ?_,
        fun x hx => ?_⟩
      · rcases hI.rows j hj e he with he | he
        · simp at he
        · exact hI.done e he
      · rcases hI.src j hj with ⟨e, he, h₁, h₂⟩ | h
        · have := hi.rows e (by simpa using he)
          exact .inl ⟨e.1, e.2, this.1.mem, this.2.mem, h₁, h₂⟩
        · exact .inr h
      · rcases hQ e he with he | he
        · simp at he
        · exact hI.done e he
      · rcases hA x hx with hx | h
        · simp at hx
        · exact h

theorem fieldsSz_viewL (fs : List (Label × Sig2)) : fieldsSz (viewL fs) = fieldsSz fs := by
  simp only [fieldsSz, viewL, List.map_map, Function.comp_def, Sig2.sz_flatSort]

theorem Row2.fieldsSz_fields (R : Row2) : fieldsSz R.fields = R.sz := by
  rw [← Row2.fsFields_sz, Row2.fsFields_eq, fieldsSz_viewL]

/-- **The trace is sound.** Under a τ that satisfies the bindings, makes the collected pairs agree
by normal form and has no repeated labels in the items' views, every item's two rows agree up
to normal forms. By induction on the size of the left view: a row pair inside a component is
smaller. -/
theorem Closed.sound {φ : RBind} {E : List (Sig2 × Sig2)} {J : List Item} {τ : Subst2}
    (hC : Closed φ E J) (hs : Sat τ φ) (hE : ∀ q ∈ E, NfEq τ q)
    (hn : ∀ j ∈ J, NdL τ j.1 ∧ NdL τ j.2.1) : ∀ j ∈ J, NViewEq τ j.1 j.2.1 := by
  suffices h : ∀ n, ∀ j ∈ J, fieldsSz (flatI τ j.1) < n → NViewEq τ j.1 j.2.1 from
    fun j hj => h _ j hj (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro j _ h; omega
  | succ n ih =>
    intro j hj hlt
    refine (hC.ok j hj τ hs).1 (fun q hq => ?_) (hn j hj).2
    rcases pairWork_cases hq with ⟨r₁, r₂, e, hm⟩ | hm
    · obtain ⟨j', hj', a', b'⟩ := hC.rows j hj _ hm
      obtain ⟨l, hl⟩ := (hC.ok j hj τ hs).2 q hq
      have hsz := le_fieldsSz hl
      have hq₁ : (q.1.subst τ).sz = (r₁.subst τ).sz + 1 := by
        rcases e with rfl | rfl <;> rfl
      have h' : fieldsSz (flatI τ j'.1) < n := by
        rw [a', ← (Row2.subst_flatI τ r₁).1, Row2.fieldsSz_fields]
        simp only at hsz; omega
      have hv := ih j' hj' h'
      rw [a', b'] at hv
      have n' := hn j' hj'
      rw [a', b'] at n'
      rcases e with rfl | rfl
      · exact Sig2.nf_str_of_nview hv n'.1 n'.2
      · exact Sig2.nf_rcomp_of_nview hv n'.1 n'.2
    · exact hE q (hC.rest j hj q hm)

/-- **The join's solver is sound up to normal forms**: its row equations and requests hold, up
to normal forms of components, under any τ that satisfies its bindings, makes the component
pairs it returns agree by normal form, and has no repeated labels in the relevant views. -/
theorem solveRows_sound {flex : Nat → Bool} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} {φ : RBind} {P : List (Sig2 × Sig2)}
    {c' : Nat} (h : solveRows flex c Q A = some (φ, P, c')) :
    ∃ J : List Item, (∀ τ, Sat τ φ → (∀ q ∈ P, NfEq τ q) → (∀ j ∈ J, NdL τ j.1 ∧ NdL τ j.2.1) →
        ∀ j ∈ J, NViewEq τ j.1 j.2.1) ∧ Src (solverRows Q A) A J ∧
      (∀ e ∈ Q, ∃ j ∈ J, j.1 = fr e.1 ∧ j.2.1 = fr e.2) ∧
      ∀ x ∈ A, ∃ j ∈ J, j.1 = ([], some x.1) ∧ j.2.1 = x.2 := by
  obtain ⟨J, hC, hS, hQ, hA⟩ := solveRowsB_trace (Q₀ := Q) (A₀ := A) _ [] c _ [] A [] [] φ P c'
    (solverRows_inv Q A)
    ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ h => by simp at h, fun _ h => by simp at h⟩ (fun _ h => h)
    (fun e he => .inl ((pushNew_new (D := []) (Q := []) he).resolve_right (by simp)))
    (fun x hx => .inl hx) h
  exact ⟨J, fun τ hs hP hn => hC.sound hs hP hn, hS, hQ, hA⟩

end RowModules
