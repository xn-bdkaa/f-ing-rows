import OneML.SubstLemmas
import OneML.Source

/-!
# OneML: well-kinded types, and the translation under substitution

`WK Γ`: every variable is in scope and used at its kind, a constructor with the right number of small arguments. For
such types, filling in variables commutes with the translation to the target (`tr_subst`).

The two sides are related by `Rel`, not by a function: the target only has to do the same to a variable *with its
arguments*. So `λᾱ. β ᾱ` may stand for `β`, which is how a package is repacked (`Rel.vars`).
-/

namespace OneML

open Fw (FTy FTys FSub)

mutual
  def STy.WK (Γ : KCtx) : STy → Prop
    | .var i as => Γ[i]? = some (.ty as.length) ∧ as.small = true ∧ as.WK Γ
    | .int | .bool => True
    | .typ x => x.WK Γ
    | .str r => r.WK Γ
    | .fn ks s x => s.WK (ks ++ Γ) ∧ x.WK (ks ++ Γ)
    | .mu n b as => (b.small = true ∧ b.WK (muK n ++ Γ)) ∧ as.length = n ∧ as.small = true ∧ as.WK Γ
    | .sum r => r.closed = true ∧ r.WK Γ
    | .pfn ks s t => s.WK (ks ++ Γ) ∧ t.WK (ks ++ Γ)
  def STys.WK (Γ : KCtx) : STys → Prop
    | .nil => True
    | .cons a as => a.WK Γ ∧ as.WK Γ
  def ATy.WK (Γ : KCtx) : ATy → Prop
    | .ex ks s => s.WK (ks ++ Γ)
  def Row.WK (Γ : KCtx) : Row → Prop
    | .nil => True
    | .cons _ s r => s.WK Γ ∧ r.WK Γ
    | .tail t => t.WK Γ
  def Tail.WK (Γ : KCtx) : Tail → Prop
    | .var j => ∃ L, Γ[j]? = some (.row L)
    | .nest r => r.WK Γ
end

def Con.WK (Γ : KCtx) (c : Con) : Prop := c.body.small = true ∧ c.body.WK (tyKinds c.arity ++ Γ)

/-! ## Closed records -/

theorem Row.rest_of_closed : ∀ {r : Row}, r.closed = true → r.rest = none
  | .nil, _ => rfl
  | .cons _ _ r, h => Row.rest_of_closed (r := r) h
  | .tail _, h => by cases h
theorem Row.closed_rename (f : Nat → Nat) : ∀ r : Row, (r.rename f).closed = r.closed
  | .nil => rfl
  | .cons _ _ r => Row.closed_rename f r
  | .tail _ => rfl
theorem Row.closed_gs (g : GSub) : ∀ r : Row, (r.gs g).closed = r.closed
  | .nil => rfl
  | .cons _ _ r => Row.closed_gs g r
  | .tail _ => rfl
theorem Row.closed_subst (σ : Subst) : ∀ r : Row, (r.subst σ).closed = r.closed
  | .nil => rfl
  | .cons _ _ r => Row.closed_subst σ r
  | .tail _ => rfl
theorem Row.closed_ofFlat : ∀ fs : List (Label × STy), (Row.ofFlat fs none).closed = true
  | [] => rfl
  | (_, _) :: fs => Row.closed_ofFlat fs
theorem Row.closed_tr : ∀ {r : Row}, r.closed = true → r.tr.closed = true
  | .nil, _ => rfl
  | .cons _ _ r, h => Row.closed_tr (r := r) h
  | .tail _, h => by cases h
theorem Row.access_closed {l : Label} : ∀ {r : Row} {p : List Label} {s : STy}, r.closed = true →
    r.access l = some (p, s) → p = [l]
  | .nil, _, _, _, h => by simp [Row.access] at h
  | .cons k s r, _, _, hc, h => by
      simp only [Row.access] at h
      split at h
      · cases h
      · split at h
        · cases h; rfl
        · exact Row.access_closed (r := r) hc h
  | .tail _, _, _, hc, _ => by cases hc

/-! ## What the checker verifies is well-kinded -/

theorem STys.small_of_fine {Γ : KCtx} : ∀ (as : STys), as.fine Γ = true → as.small = true
  | .nil, _ => rfl
  | .cons a as, h => by
      simp only [STys.fine, Bool.and_eq_true] at h
      simp only [STys.small, Bool.and_eq_true]
      exact ⟨h.1.1.2, STys.small_of_fine as h.2⟩

mutual
  theorem STy.wk_of_fine : ∀ {Γ : KCtx} (s : STy), s.fine Γ = true → s.WK Γ
    | Γ, .var i as, h => by
        simp only [STy.fine, Bool.and_eq_true] at h
        refine ⟨?_, STys.small_of_fine as h.2, STys.wk_of_fine as h.2⟩
        have h := h.1
        split at h
        · rename_i n e; rw [e, beq_iff_eq.mp h]
        · cases h
    | _, .int, _ => trivial
    | _, .bool, _ => trivial
    | _, .typ x, h => ATy.wk_of_fine x (by simpa only [STy.fine] using h)
    | _, .str r, h => by
        simp only [STy.fine, Bool.and_eq_true] at h
        exact Row.wk_of_fine r h.2
    | _, .fn ks s x, h => by
        simp only [STy.fine, Bool.and_eq_true] at h
        exact ⟨STy.wk_of_fine s h.1, ATy.wk_of_fine x h.2⟩
    | _, .mu n b as, h => by
        simp only [STy.fine, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hb, hm⟩, -⟩, hl⟩, ha⟩ := h
        exact ⟨⟨hm, STy.wk_of_fine b hb⟩, hl, STys.small_of_fine as ha, STys.wk_of_fine as ha⟩
    | _, .sum r, h => by
        simp only [STy.fine, Bool.and_eq_true] at h
        exact ⟨h.1, Row.wk_of_fine r h.2.2⟩
    | _, .pfn ks s t, h => by
        simp only [STy.fine, Bool.and_eq_true] at h
        exact ⟨STy.wk_of_fine s h.1, STy.wk_of_fine t h.2⟩
  theorem STys.wk_of_fine : ∀ {Γ : KCtx} (as : STys), as.fine Γ = true → as.WK Γ
    | _, .nil, _ => trivial
    | _, .cons a as, h => by
        simp only [STys.fine, Bool.and_eq_true] at h
        exact ⟨STy.wk_of_fine a h.1.1.1, STys.wk_of_fine as h.2⟩
  theorem ATy.wk_of_fine : ∀ {Γ : KCtx} (x : ATy), x.fine Γ = true → x.WK Γ
    | _, .ex ks s, h => STy.wk_of_fine s (by simpa only [ATy.fine] using h)
  theorem Row.wk_of_fine : ∀ {Γ : KCtx} (r : Row), r.fine Γ = true → r.WK Γ
    | _, .nil, _ => trivial
    | _, .cons _ s r, h => by
        simp only [Row.fine, Bool.and_eq_true] at h
        exact ⟨STy.wk_of_fine s h.1, Row.wk_of_fine r h.2⟩
    | _, .tail t, h => Tail.wk_of_fine t (by simpa only [Row.fine] using h)
  theorem Tail.wk_of_fine : ∀ {Γ : KCtx} (t : Tail), t.fine Γ = true → t.WK Γ
    | Γ, .var j, h => by
        simp only [Tail.fine] at h
        split at h
        · rename_i L e; exact ⟨L, e⟩
        · cases h
    | _, .nest r, h => Row.wk_of_fine r (by simpa only [Tail.fine] using h)
end

/-! ## Rows -/

mutual
  theorem Row.wk_iff (Γ : KCtx) : ∀ r : Row,
      r.WK Γ ↔ (∀ f ∈ r.fields, f.2.WK Γ) ∧ ∀ j, r.rest = some j → ∃ L, Γ[j]? = some (Kind.row L)
    | .nil => by simp [Row.WK, Row.fields, Row.rest]
    | .cons l s r => by simp [Row.WK, Row.fields, Row.rest, Row.wk_iff Γ r, and_assoc]
    | .tail t => by simpa [Row.WK, Row.fields, Row.rest] using Tail.wk_iff Γ t
  theorem Tail.wk_iff (Γ : KCtx) : ∀ t : Tail,
      t.WK Γ ↔ (∀ f ∈ t.fields, f.2.WK Γ) ∧ ∀ j, t.rest = some j → ∃ L, Γ[j]? = some (Kind.row L)
    | .var j => by simp [Tail.WK, Tail.fields, Tail.rest]
    | .nest r => by simpa [Tail.WK, Tail.fields, Tail.rest] using Row.wk_iff Γ r
end

theorem Row.ofFlat_fields : ∀ (fs : List (Label × STy)) (t : Option Nat), (Row.ofFlat fs t).fields = fs
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp [Row.ofFlat, Row.fields, Row.ofFlat_fields fs t]

theorem Row.ofFlat_rest : ∀ (fs : List (Label × STy)) (t : Option Nat), (Row.ofFlat fs t).rest = t
  | [], none => rfl
  | [], some _ => rfl
  | (_, _) :: fs, t => by simp [Row.ofFlat, Row.rest, Row.ofFlat_rest fs t]

theorem Row.ofFlat_wk {Γ : KCtx} {fs : List (Label × STy)} {t : Option Nat} (hf : ∀ f ∈ fs, f.2.WK Γ)
    (ht : ∀ j, t = some j → ∃ L, Γ[j]? = some (Kind.row L)) : (Row.ofFlat fs t).WK Γ :=
  (Row.wk_iff Γ _).mpr ⟨by rwa [Row.ofFlat_fields], by rwa [Row.ofFlat_rest]⟩

mutual
  theorem Row.access_wk {Γ : KCtx} {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.WK Γ → r.access l = some (p, s) → s.WK Γ
    | .nil, _, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, hr, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact hr.1
          · exact Row.access_wk hr.2 h
    | .tail t, _, _, hr, h => Tail.access_wk (t := t) hr (by simpa [Row.access] using h)
  theorem Tail.access_wk {Γ : KCtx} {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.WK Γ → t.access l = some (p, s) → s.WK Γ
    | .var _, _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, hr, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Row.access_wk (r := r) hr hq
end

/-! ## Arguments -/

theorem STys.length_rename (f : Nat → Nat) : ∀ as : STys, (as.rename f).length = as.length
  | .nil => rfl
  | .cons _ as => by simp only [STys.rename, STys.length, STys.length_rename f as]
theorem STys.length_gs (g : GSub) : ∀ as : STys, (as.gs g).length = as.length
  | .nil => rfl
  | .cons _ as => by simp only [STys.gs, STys.length, STys.length_gs g as]
theorem STys.length_subst (σ : Subst) : ∀ as : STys, (as.subst σ).length = as.length
  | .nil => rfl
  | .cons _ as => by simp only [STys.subst, STys.length, STys.length_subst σ as]

theorem STys.get_wk {Γ : KCtx} : ∀ {as : STys} (i : Nat), as.WK Γ → (as.get i).WK Γ
  | .nil, _, _ => trivial
  | .cons _ _, 0, h => h.1
  | .cons _ as, i + 1, h => STys.get_wk (as := as) i h.2

theorem STys.get_small : ∀ {as : STys} (i : Nat), as.small = true → (as.get i).small = true
  | .nil, _, _ => rfl
  | .cons _ _, 0, h => by simp only [STys.small, Bool.and_eq_true] at h; exact h.1
  | .cons _ as, i + 1, h => by
      simp only [STys.small, Bool.and_eq_true] at h; exact STys.get_small (as := as) i h.2

theorem varArgs_small : ∀ is : List Nat, (varArgs is).small = true
  | [] => rfl
  | _ :: is => by
      show (STys.cons _ (varArgs is)).small = true
      simp only [STys.small, STy.small, varArgs_small is, Bool.and_self]

theorem varArgs_length (is : List Nat) : (varArgs is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    show (varArgs is).length + 1 = is.length + 1
    rw [ih]

theorem varArgs_wk {Γ : KCtx} : ∀ {is : List Nat}, (∀ i ∈ is, Γ[i]? = some (.ty 0)) → (varArgs is).WK Γ
  | [], _ => trivial
  | i :: is, h => ⟨⟨h i (List.mem_cons_self ..), rfl, trivial⟩,
      varArgs_wk (is := is) fun j hj => h j (List.mem_cons_of_mem _ hj)⟩

theorem getElem?_append_add (ks : List Kind) (Γ : KCtx) (i : Nat) : (ks ++ Γ)[i + ks.length]? = Γ[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

theorem tyKinds_length (n : Nat) : (tyKinds n).length = n := List.length_replicate ..

theorem tyKinds_lt {n i : Nat} (Γ : KCtx) (h : i < n) : (tyKinds n ++ Γ)[i]? = some (.ty 0) := by
  rw [List.getElem?_append_left (by rwa [tyKinds_length])]; simp [tyKinds, h]

theorem tyKinds_ge {n i : Nat} (Γ : KCtx) (h : ¬ i < n) : (tyKinds n ++ Γ)[i]? = Γ[i - n]? := by
  rw [List.getElem?_append_right (by rw [tyKinds_length]; omega), tyKinds_length]

/-! ## Renaming -/

theorem liftR_kinds {f : Nat → Nat} {Γ Δ : KCtx} (ks : List Kind)
    (h : ∀ i k, Γ[i]? = some k → Δ[f i]? = some k) :
    ∀ i k, (ks ++ Γ)[i]? = some k → (ks ++ Δ)[liftR ks.length f i]? = some k := by
  intro i k hi
  unfold liftR
  by_cases hlt : i < ks.length
  · rw [ite_eq_left hlt, List.getElem?_append_left hlt]; rwa [List.getElem?_append_left hlt] at hi
  · rw [ite_eq_right hlt, getElem?_append_add]
    rw [List.getElem?_append_right (by omega)] at hi; exact h _ _ hi

mutual
  theorem STy.small_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).small = s.small
    | .var _ as => by simp only [STy.rename, STy.small, STys.small_rename f as]
    | .int => rfl
    | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.small, ATy.small_rename f x]
    | .str r => by simp only [STy.rename, STy.small, Row.small_rename f r]
    | .fn ks s x => by simp only [STy.rename, STy.small, STy.small_rename _ s, ATy.small_rename _ x]
    | .mu n b as => by simp only [STy.rename, STy.small, STy.small_rename _ b, STys.small_rename f as]
    | .sum r => by simp only [STy.rename, STy.small, Row.small_rename f r]
    | .pfn _ _ _ => rfl
  theorem STys.small_rename (f : Nat → Nat) : ∀ as : STys, (as.rename f).small = as.small
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STys.small, STy.small_rename f a, STys.small_rename f as]
  theorem ATy.small_rename (f : Nat → Nat) : ∀ x : ATy, (x.rename f).small = x.small
    | .ex ks s => by simp only [ATy.rename, ATy.small, STy.small_rename _ s]
  theorem Row.small_rename (f : Nat → Nat) : ∀ r : Row, (r.rename f).small = r.small
    | .nil => rfl
    | .cons _ s r => by simp only [Row.rename, Row.small, STy.small_rename f s, Row.small_rename f r]
    | .tail t => by simp only [Row.rename, Row.small, Tail.small_rename f t]
  theorem Tail.small_rename (f : Nat → Nat) : ∀ t : Tail, (t.rename f).small = t.small
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.small, Row.small_rename f r]
end

mutual
  theorem STy.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → s.WK Γ → (s.rename f).WK Δ
    | _, _, .var i as, h, hs => ⟨by rw [STys.length_rename]; exact h i _ hs.1,
        by rw [STys.small_rename]; exact hs.2.1, STys.wk_rename as h hs.2.2⟩
    | _, _, .int, _, _ => trivial
    | _, _, .bool, _, _ => trivial
    | _, _, .typ x, h, hs => ATy.wk_rename x h hs
    | _, _, .str r, h, hs => Row.wk_rename r h hs
    | _, _, .fn ks s x, h, hs =>
        ⟨STy.wk_rename s (liftR_kinds ks h) hs.1, ATy.wk_rename x (liftR_kinds ks h) hs.2⟩
    | _, _, .mu n b as, h, hs => ⟨⟨by rw [STy.small_rename]; exact hs.1.1, STy.wk_rename b (liftR_kinds (muK n) h) hs.1.2⟩,
        by rw [STys.length_rename]; exact hs.2.1, by rw [STys.small_rename]; exact hs.2.2.1, STys.wk_rename as h hs.2.2.2⟩
    | _, _, .sum r, h, hs => ⟨by rw [Row.closed_rename]; exact hs.1, Row.wk_rename r h hs.2⟩
    | _, _, .pfn ks s x, h, hs =>
        ⟨STy.wk_rename s (liftR_kinds ks h) hs.1, STy.wk_rename x (liftR_kinds ks h) hs.2⟩
  theorem STys.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (as : STys),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → as.WK Γ → (as.rename f).WK Δ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons a as, h, hs => ⟨STy.wk_rename a h hs.1, STys.wk_rename as h hs.2⟩
  theorem ATy.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (x : ATy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → x.WK Γ → (x.rename f).WK Δ
    | _, _, .ex ks s, h, hs => STy.wk_rename s (liftR_kinds ks h) hs
  theorem Row.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (r : Row),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → r.WK Γ → (r.rename f).WK Δ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ s r, h, hs => ⟨STy.wk_rename s h hs.1, Row.wk_rename r h hs.2⟩
    | _, _, .tail t, h, hs => Tail.wk_rename t h hs
  theorem Tail.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (t : Tail),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → t.WK Γ → (t.rename f).WK Δ
    | _, _, .var j, h, ⟨L, hj⟩ => ⟨L, h j _ hj⟩
    | _, _, .nest r, h, hs => Row.wk_rename r h hs
end

theorem shift_kinds (ks : List Kind) (Γ : KCtx) (i : Nat) (k : Kind) (h : Γ[i]? = some k) :
    (ks ++ Γ)[i + ks.length]? = some k := by rw [getElem?_append_add]; exact h

theorem STy.wk_shift {Γ : KCtx} (ks : List Kind) {s : STy} (h : s.WK Γ) :
    (s.rename (· + ks.length)).WK (ks ++ Γ) := STy.wk_rename s (shift_kinds ks Γ) h
theorem Row.wk_shift {Γ : KCtx} (ks : List Kind) {r : Row} (h : r.WK Γ) :
    (r.rename (· + ks.length)).WK (ks ++ Γ) := Row.wk_rename r (shift_kinds ks Γ) h
theorem Tail.wk_shift {Γ : KCtx} (ks : List Kind) {t : Tail} (h : t.WK Γ) :
    (t.rename (· + ks.length)).WK (ks ++ Γ) := Tail.wk_rename t (shift_kinds ks Γ) h
theorem Con.wk_shift {Γ : KCtx} (ks : List Kind) {c : Con} (h : c.WK Γ) :
    (c.rename (· + ks.length)).WK (ks ++ Γ) := by
  have := STy.wk_rename c.body (liftR_kinds (tyKinds c.arity) (shift_kinds ks Γ)) h.2
  rw [tyKinds_length] at this
  exact ⟨(STy.small_rename _ _).trans h.1, this⟩

/-! ## Ground substitution -/

/-- `g` fills in only variables without parameters. -/
def GSub.WK (g : GSub) (Γ Δ : KCtx) : Prop :=
  (∀ i n, Γ[i]? = some (.ty n) → match g.ty i with
    | .ren j => Δ[j]? = some (.ty n)
    | .gnd t => t.small = true ∧ t.WK Δ) ∧
  ∀ i L k, Γ[i]? = some (.row L) → g.row i = some k → Δ[k]? = some (.row L)

theorem GSub.WK.lift {g : GSub} {Γ Δ : KCtx} (h : g.WK Γ Δ) (ks : List Kind) :
    (g.lift ks.length).WK (ks ++ Γ) (ks ++ Δ) := by
  constructor
  · intro i n hi
    simp only [GSub.lift]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      simp only [hlt, ite_true]; rw [List.getElem?_append_left hlt]; exact hi
    · rw [List.getElem?_append_right (by omega)] at hi
      have := h.1 _ _ hi
      simp only [hlt, ite_false]
      cases e : g.ty (i - ks.length) with
      | ren j => rw [e] at this; simp only [GImg.rename]; rw [getElem?_append_add]; exact this
      | gnd t => rw [e] at this; exact ⟨(STy.small_rename _ _).trans this.1, STy.wk_shift ks this.2⟩
  · intro i L k hi hk
    simp only [GSub.lift] at hk
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      simp only [hlt, ite_true, Option.some.injEq] at hk; subst hk
      rw [List.getElem?_append_left hlt]; exact hi
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, Option.map_eq_some_iff] at hk
      obtain ⟨k', hk', rfl⟩ := hk
      rw [getElem?_append_add]; exact h.2 _ _ _ hi hk'

mutual
  theorem STy.small_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : STy), g.WK Γ Δ → s.WK Γ → s.small = true →
      (s.gs g).small = true
    | g, _, _, .var i as, h, hs, hm => by
        have := h.1 _ _ hs.1
        simp only [STy.gs]
        cases e : g.ty i with
        | ren j => exact STys.small_gs as h hs.2.2 hs.2.1
        | gnd t => rw [e] at this; exact this.1
    | _, _, _, .int, _, _, _ => rfl
    | _, _, _, .bool, _, _, _ => rfl
    | _, _, _, .typ x, h, hs, hm => ATy.small_gs x h hs hm
    | _, _, _, .str r, h, hs, hm => Row.small_gs r h hs hm
    | _, _, _, .fn ks s x, h, hs, hm => by
        simp only [STy.small, Bool.and_eq_true] at hm
        simp only [STy.gs, STy.small, Bool.and_eq_true]
        exact ⟨⟨hm.1.1, STy.small_gs s (h.lift ks) hs.1 hm.1.2⟩, ATy.small_gs x (h.lift ks) hs.2 hm.2⟩
    | _, _, _, .mu n b as, h, hs, _ => by
        simp only [STy.gs, STy.small, Bool.and_eq_true]
        exact ⟨STy.small_gs b (h.lift (muK n)) hs.1.2 hs.1.1, STys.small_gs as h hs.2.2.2 hs.2.2.1⟩
    | _, _, _, .sum r, h, hs, hm => Row.small_gs r h hs.2 hm
    | _, _, _, .pfn _ _ _, _, _, hm => by cases hm
  theorem STys.small_gs : ∀ {g : GSub} {Γ Δ : KCtx} (as : STys), g.WK Γ Δ → as.WK Γ → as.small = true →
      (as.gs g).small = true
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons a as, h, hs, hm => by
        simp only [STys.small, Bool.and_eq_true] at hm
        simp only [STys.gs, STys.small, Bool.and_eq_true]
        exact ⟨STy.small_gs a h hs.1 hm.1, STys.small_gs as h hs.2 hm.2⟩
  theorem ATy.small_gs : ∀ {g : GSub} {Γ Δ : KCtx} (x : ATy), g.WK Γ Δ → x.WK Γ → x.small = true →
      (x.gs g).small = true
    | _, _, _, .ex ks s, h, hs, hm => by
        simp only [ATy.small, Bool.and_eq_true] at hm
        simp only [ATy.gs, ATy.small, Bool.and_eq_true]
        exact ⟨hm.1, STy.small_gs s (h.lift ks) hs hm.2⟩
  theorem Row.small_gs : ∀ {g : GSub} {Γ Δ : KCtx} (r : Row), g.WK Γ Δ → r.WK Γ → r.small = true →
      (r.gs g).small = true
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons _ s r, h, hs, hm => by
        simp only [Row.small, Bool.and_eq_true] at hm
        simp only [Row.gs, Row.small, Bool.and_eq_true]
        exact ⟨STy.small_gs s h hs.1 hm.1, Row.small_gs r h hs.2 hm.2⟩
    | _, _, _, .tail t, h, hs, hm => Tail.small_gs t h hs hm
  theorem Tail.small_gs : ∀ {g : GSub} {Γ Δ : KCtx} (t : Tail), g.WK Γ Δ → t.WK Γ → t.small = true →
      (t.gs g).small = true
    | _, _, _, .var _, _, _, hm => by cases hm
    | _, _, _, .nest r, h, hs, hm => Row.small_gs r h hs hm
end

mutual
  theorem STy.wk_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : STy), g.WK Γ Δ → s.WK Γ → (s.gs g).WK Δ
    | g, _, _, .var i as, h, hs => by
        have := h.1 _ _ hs.1
        simp only [STy.gs]
        cases e : g.ty i with
        | ren j =>
          rw [e] at this
          exact ⟨by rw [STys.length_gs]; exact this, STys.small_gs as h hs.2.2 hs.2.1, STys.wk_gs as h hs.2.2⟩
        | gnd t => rw [e] at this; exact this.2
    | _, _, _, .int, _, _ => trivial
    | _, _, _, .bool, _, _ => trivial
    | _, _, _, .typ x, h, hs => ATy.wk_gs x h hs
    | _, _, _, .str r, h, hs => Row.wk_gs r h hs
    | _, _, _, .fn ks s x, h, hs => ⟨STy.wk_gs s (h.lift ks) hs.1, ATy.wk_gs x (h.lift ks) hs.2⟩
    | _, _, _, .mu n b as, h, hs => ⟨⟨STy.small_gs b (h.lift (muK n)) hs.1.2 hs.1.1, STy.wk_gs b (h.lift (muK n)) hs.1.2⟩,
        by rw [STys.length_gs]; exact hs.2.1, STys.small_gs as h hs.2.2.2 hs.2.2.1, STys.wk_gs as h hs.2.2.2⟩
    | _, _, _, .sum r, h, hs => ⟨by rw [Row.closed_gs]; exact hs.1, Row.wk_gs r h hs.2⟩
    | _, _, _, .pfn ks s x, h, hs => ⟨STy.wk_gs s (h.lift ks) hs.1, STy.wk_gs x (h.lift ks) hs.2⟩
  theorem STys.wk_gs : ∀ {g : GSub} {Γ Δ : KCtx} (as : STys), g.WK Γ Δ → as.WK Γ → (as.gs g).WK Δ
    | _, _, _, .nil, _, _ => trivial
    | _, _, _, .cons a as, h, hs => ⟨STy.wk_gs a h hs.1, STys.wk_gs as h hs.2⟩
  theorem ATy.wk_gs : ∀ {g : GSub} {Γ Δ : KCtx} (x : ATy), g.WK Γ Δ → x.WK Γ → (x.gs g).WK Δ
    | _, _, _, .ex ks s, h, hs => STy.wk_gs s (h.lift ks) hs
  theorem Row.wk_gs : ∀ {g : GSub} {Γ Δ : KCtx} (r : Row), g.WK Γ Δ → r.WK Γ → (r.gs g).WK Δ
    | _, _, _, .nil, _, _ => trivial
    | _, _, _, .cons _ s r, h, hs => ⟨STy.wk_gs s h hs.1, Row.wk_gs r h hs.2⟩
    | _, _, _, .tail t, h, hs => Tail.wk_gs t h hs
  theorem Tail.wk_gs : ∀ {g : GSub} {Γ Δ : KCtx} (t : Tail), g.WK Γ Δ → t.WK Γ → (t.gs g).WK Δ
    | g, _, _, .var j, h, ⟨L, hj⟩ => by
        simp only [Tail.gs]
        cases e : g.row j with
        | none => trivial
        | some k => exact ⟨L, h.2 _ _ _ hj e⟩
    | _, _, _, .nest r, h, hs => Row.wk_gs r h hs
end

theorem argG_wk {Γ : KCtx} (n : Nat) {as : STys} (hm : as.small = true) (h : as.WK Γ) : (argG n as).WK (tyKinds n ++ Γ) Γ := by
  constructor
  · intro i m hi
    simp only [argG]
    by_cases hlt : i < n
    · simp only [hlt, ite_true]; exact ⟨STys.get_small i hm, STys.get_wk i h⟩
    · rw [tyKinds_ge Γ hlt] at hi; simp only [hlt, ite_false]; exact hi
  · intro i L k hi hk
    simp only [argG] at hk
    by_cases hlt : i < n
    · simp [hlt] at hk
    · rw [tyKinds_ge Γ hlt] at hi
      simp only [hlt, ite_false, Option.some.injEq] at hk; subst hk; exact hi

/-! ## Substitution -/

def Img.WK (Δ : KCtx) (n : Nat) : Img → Prop
  | .ren j => Δ[j]? = some (.ty n)
  | .con c => c.arity = n ∧ c.WK Δ

/-- `σ` fills in each variable of Γ with something of its kind. -/
def Subst.WK (σ : Subst) (Γ Δ : KCtx) : Prop :=
  (∀ i n, Γ[i]? = some (.ty n) → (σ.ty i).WK Δ n) ∧ ∀ i L, Γ[i]? = some (.row L) → (σ.row i).WK Δ

theorem Img.wk_shift {Γ : KCtx} {n : Nat} (ks : List Kind) {t : Img} (h : t.WK Γ n) :
    (t.rename (· + ks.length)).WK (ks ++ Γ) n := by
  cases t with
  | ren j => exact shift_kinds ks Γ _ _ h
  | con c => exact ⟨h.1, Con.wk_shift ks h.2⟩

theorem Subst.WK.lift {σ : Subst} {Γ Δ : KCtx} (h : σ.WK Γ Δ) (ks : List Kind) :
    (σ.lift ks.length).WK (ks ++ Γ) (ks ++ Δ) := by
  constructor
  · intro i n hi
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi
      simp only [Img.WK]; rw [List.getElem?_append_left hlt]; exact hi
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact Img.wk_shift ks (h.1 _ _ hi)
  · intro i L hi
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi
      exact ⟨L, by rw [List.getElem?_append_left hlt]; exact hi⟩
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact Tail.wk_shift ks (h.2 _ _ hi)

mutual
  theorem STy.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.WK Γ Δ → s.WK Γ → s.small = true →
      (s.subst σ).small = true
    | σ, _, _, .var i as, h, hs, hm => by
        have := h.1 _ _ hs.1
        have ha := STys.small_subst as h hs.2.2 hs.2.1
        simp only [STy.subst]
        cases e : σ.ty i with
        | ren j => exact ha
        | con c =>
          rw [e] at this
          exact STy.small_gs c.body (argG_wk c.arity ha (STys.wk_subst as h hs.2.2)) this.2.2 this.2.1
    | _, _, _, .int, _, _, _ => rfl
    | _, _, _, .bool, _, _, _ => rfl
    | _, _, _, .typ x, h, hs, hm => ATy.small_subst x h hs hm
    | _, _, _, .str r, h, hs, hm => Row.small_subst r h hs hm
    | _, _, _, .fn ks s x, h, hs, hm => by
        simp only [STy.small, Bool.and_eq_true] at hm
        simp only [STy.subst, STy.small, Bool.and_eq_true]
        exact ⟨⟨hm.1.1, STy.small_subst s (h.lift ks) hs.1 hm.1.2⟩, ATy.small_subst x (h.lift ks) hs.2 hm.2⟩
    | _, _, _, .mu n b as, h, hs, _ => by
        simp only [STy.subst, STy.small, Bool.and_eq_true]
        exact ⟨STy.small_subst b (h.lift (muK n)) hs.1.2 hs.1.1, STys.small_subst as h hs.2.2.2 hs.2.2.1⟩
    | _, _, _, .sum r, h, hs, hm => Row.small_subst r h hs.2 hm
    | _, _, _, .pfn _ _ _, _, _, hm => by cases hm
  theorem STys.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (as : STys), σ.WK Γ Δ → as.WK Γ → as.small = true →
      (as.subst σ).small = true
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons a as, h, hs, hm => by
        simp only [STys.small, Bool.and_eq_true] at hm
        simp only [STys.subst, STys.small, Bool.and_eq_true]
        exact ⟨STy.small_subst a h hs.1 hm.1, STys.small_subst as h hs.2 hm.2⟩
  theorem ATy.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.WK Γ Δ → x.WK Γ → x.small = true →
      (x.subst σ).small = true
    | _, _, _, .ex ks s, h, hs, hm => by
        simp only [ATy.small, Bool.and_eq_true] at hm
        simp only [ATy.subst, ATy.small, Bool.and_eq_true]
        exact ⟨hm.1, STy.small_subst s (h.lift ks) hs hm.2⟩
  theorem Row.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.WK Γ Δ → r.WK Γ → r.small = true →
      (r.subst σ).small = true
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons _ s r, h, hs, hm => by
        simp only [Row.small, Bool.and_eq_true] at hm
        simp only [Row.subst, Row.small, Bool.and_eq_true]
        exact ⟨STy.small_subst s h hs.1 hm.1, Row.small_subst r h hs.2 hm.2⟩
    | _, _, _, .tail t, h, hs, hm => Tail.small_subst t h hs hm
  theorem Tail.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.WK Γ Δ → t.WK Γ → t.small = true →
      (t.subst σ).small = true
    | _, _, _, .var _, _, _, hm => by cases hm
    | _, _, _, .nest r, h, hs, hm => Row.small_subst r h hs hm
  theorem STy.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.WK Γ Δ → s.WK Γ → (s.subst σ).WK Δ
    | σ, _, _, .var i as, h, hs => by
        have := h.1 _ _ hs.1
        simp only [STy.subst]
        cases e : σ.ty i with
        | ren j =>
          rw [e] at this
          exact ⟨by rw [STys.length_subst]; exact this, STys.small_subst as h hs.2.2 hs.2.1, STys.wk_subst as h hs.2.2⟩
        | con c =>
          rw [e] at this
          exact STy.wk_gs c.body (argG_wk c.arity (STys.small_subst as h hs.2.2 hs.2.1) (STys.wk_subst as h hs.2.2)) this.2.2
    | _, _, _, .int, _, _ => trivial
    | _, _, _, .bool, _, _ => trivial
    | _, _, _, .typ x, h, hs => ATy.wk_subst x h hs
    | _, _, _, .str r, h, hs => Row.wk_subst r h hs
    | _, _, _, .fn ks s x, h, hs => ⟨STy.wk_subst s (h.lift ks) hs.1, ATy.wk_subst x (h.lift ks) hs.2⟩
    | _, _, _, .mu n b as, h, hs => ⟨⟨STy.small_subst b (h.lift (muK n)) hs.1.2 hs.1.1, STy.wk_subst b (h.lift (muK n)) hs.1.2⟩,
        by rw [STys.length_subst]; exact hs.2.1, STys.small_subst as h hs.2.2.2 hs.2.2.1, STys.wk_subst as h hs.2.2.2⟩
    | _, _, _, .sum r, h, hs => ⟨by rw [Row.closed_subst]; exact hs.1, Row.wk_subst r h hs.2⟩
    | _, _, _, .pfn ks s x, h, hs => ⟨STy.wk_subst s (h.lift ks) hs.1, STy.wk_subst x (h.lift ks) hs.2⟩
  theorem STys.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (as : STys), σ.WK Γ Δ → as.WK Γ → (as.subst σ).WK Δ
    | _, _, _, .nil, _, _ => trivial
    | _, _, _, .cons a as, h, hs => ⟨STy.wk_subst a h hs.1, STys.wk_subst as h hs.2⟩
  theorem ATy.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.WK Γ Δ → x.WK Γ → (x.subst σ).WK Δ
    | _, _, _, .ex ks s, h, hs => STy.wk_subst s (h.lift ks) hs
  theorem Row.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.WK Γ Δ → r.WK Γ → (r.subst σ).WK Δ
    | _, _, _, .nil, _, _ => trivial
    | _, _, _, .cons _ s r, h, hs => ⟨STy.wk_subst s h hs.1, Row.wk_subst r h hs.2⟩
    | _, _, _, .tail t, h, hs => Tail.wk_subst t h hs
  theorem Tail.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.WK Γ Δ → t.WK Γ → (t.subst σ).WK Δ
    | _, _, _, .var j, h, ⟨L, hj⟩ => h.2 j L hj
    | _, _, _, .nest r, h, hs => Row.wk_subst r h hs
end

/-- Choices of the kinds `ks`. -/
def Wits.WK (w : Wits) (Γ : KCtx) (ks : List Kind) : Prop :=
  ∀ (i : Nat) (k : Kind), ks[i]? = some k → match k with
    | .ty n => (w.ty i).arity = n ∧ (w.ty i).WK Γ
    | .row _ => (w.row i).plain = true ∧ (w.row i).WK Γ

theorem Con.wk_of_okAt {Γ : KCtx} {n : Nat} {c : Con} (h : c.okAt Γ n = true) : c.arity = n ∧ c.WK Γ := by
  simp only [Con.okAt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨ha, hm⟩, -⟩, hf⟩ := h
  exact ⟨ha, hm, by rw [ha]; exact STy.wk_of_fine _ hf⟩

theorem Tail.wk_of_okAt {Γ : KCtx} {L : List Label} {t : Tail} (h : t.okAt Γ L = true) :
    t.plain = true ∧ t.WK Γ := by
  simp only [Tail.okAt, Bool.and_eq_true] at h
  exact ⟨h.1.1, STy.wk_of_fine (.str (.tail t)) h.1.2⟩

theorem Wits.wk_of_ok {w : Wits} {Γ : KCtx} {ks : List Kind} (h : w.ok Γ ks = true) : w.WK Γ ks := by
  intro i k hi
  have hlt : i < ks.length := (List.getElem?_eq_some_iff.mp hi).1
  have := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  simp only [hi] at this
  cases k with
  | ty n => exact Con.wk_of_okAt this
  | row L => exact Tail.wk_of_okAt this

theorem Wits.WK.inst {w : Wits} {Γ : KCtx} {ks : List Kind} (ks' : List Kind) (h : w.WK (ks' ++ Γ) ks) :
    (w.inst ks.length ks'.length).WK (ks ++ Γ) (ks' ++ Γ) := by
  constructor
  · intro i n hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi; exact h i _ hi
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact shift_kinds ks' Γ _ _ hi
  · intro i L hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi; exact (h i _ hi).2
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact ⟨L, shift_kinds ks' Γ _ _ hi⟩

/-! ## The translation under renaming -/

theorem liftR_eq (n : Nat) (f : Nat → Nat) : Fw.liftR n f = liftR n f := rfl

mutual
  theorem STy.tr_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).tr = s.tr.rename f
    | .var i as => by simp only [STy.rename, STy.tr, FTy.rename, STys.tr_rename f as]
    | .int => rfl
    | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.tr, FTy.rename, ATy.tr_rename f x]
    | .str r => by simp only [STy.rename, STy.tr, Row.tr_rename f r]
    | .fn ks s x => by
        simp only [STy.rename, STy.tr, FTy.rename, liftR_eq, STy.tr_rename _ s, ATy.tr_rename _ x]
    | .mu n b as => by
        simp only [STy.rename, STy.tr, FTy.rename, liftR_eq, STy.tr_rename _ b, STys.tr_rename f as, muK_length]
    | .sum r => by simp only [STy.rename, STy.tr, FTy.rename, Row.tr_rename f r]
    | .pfn ks s x => by
        simp only [STy.rename, STy.tr, FTy.rename, liftR_eq, STy.tr_rename _ s, STy.tr_rename _ x]
  theorem STys.tr_rename (f : Nat → Nat) : ∀ as : STys, (as.rename f).tr = as.tr.rename f
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STys.tr, FTys.rename, STy.tr_rename f a, STys.tr_rename f as]
  theorem ATy.tr_rename (f : Nat → Nat) : ∀ x : ATy, (x.rename f).tr = x.tr.rename f
    | .ex ks s => by simp only [ATy.rename, ATy.tr, FTy.rename, liftR_eq, STy.tr_rename _ s]
  theorem Row.tr_rename (f : Nat → Nat) : ∀ r : Row, (r.rename f).tr = r.tr.rename f
    | .nil => rfl
    | .cons l s r => by simp only [Row.rename, Row.tr, FTy.rename, STy.tr_rename f s, Row.tr_rename f r]
    | .tail t => by simp only [Row.rename, Row.tr, FTy.rename, Tail.tr_rename f t]
  theorem Tail.tr_rename (f : Nat → Nat) : ∀ t : Tail, (t.rename f).tr = t.tr.rename f
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.tr, Row.tr_rename f r]
end

theorem STy.tr_shift (n : Nat) (s : STy) : (s.rename (· + n)).tr = s.tr.shift n := STy.tr_rename _ s
theorem Row.tr_shift (n : Nat) (r : Row) : (r.rename (· + n)).tr = r.tr.shift n := Row.tr_rename _ r

theorem Con.tr_rename (f : Nat → Nat) (c : Con) : (c.rename f).tr = c.tr.rename f := by
  simp only [Con.rename, Con.tr, Fw.Con.rename, STy.tr_rename, liftR_eq]

/-! ## The translation under ground substitution -/

def GImg.tr : GImg → Fw.GImg
  | .ren j => .ren j
  | .gnd t => .gnd t.tr

theorem GImg.tr_rename (f : Nat → Nat) (t : GImg) : (t.rename f).tr = t.tr.rename f := by
  cases t <;> simp only [GImg.rename, GImg.tr, Fw.GImg.rename, STy.tr_rename]

/-- What a row variable becomes in the target. -/
def restTr : Option Nat → Fw.GImg
  | some k => .ren k
  | none => .gnd .rnil

def GRel (Γ : KCtx) (g : GSub) (h : Fw.GSub) : Prop :=
  (∀ i n, Γ[i]? = some (.ty n) → h i = (g.ty i).tr) ∧ ∀ i L, Γ[i]? = some (.row L) → h i = restTr (g.row i)

theorem GRel.lift {Γ : KCtx} {g : GSub} {h : Fw.GSub} (r : GRel Γ g h) (ks : List Kind) :
    GRel (ks ++ Γ) (g.lift ks.length) (h.lift ks.length) := by
  constructor
  · intro i n hi
    simp only [GSub.lift, Fw.GSub.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true, GImg.tr]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, r.1 _ _ hi, GImg.tr_rename]
  · intro i L hi
    simp only [GSub.lift, Fw.GSub.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true, restTr]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, r.2 _ _ hi]
      cases g.row (i - ks.length) <;> rfl

mutual
  theorem STy.tr_gs : ∀ {Γ : KCtx} {g : GSub} {h : Fw.GSub} (s : STy), GRel Γ g h → s.WK Γ →
      (s.gs g).tr = s.tr.gs h
    | _, g, h, .var i as, r, hs => by
        simp only [STy.gs, STy.tr, FTy.gs, r.1 _ _ hs.1]
        cases g.ty i with
        | ren j => simp only [GImg.tr, STy.tr, STys.tr_gs as r hs.2.2]
        | gnd t => rfl
    | _, _, _, .int, _, _ => rfl
    | _, _, _, .bool, _, _ => rfl
    | _, _, _, .typ x, r, hs => by simp only [STy.gs, STy.tr, FTy.gs, ATy.tr_gs x r hs]
    | _, _, _, .str x, r, hs => by simp only [STy.gs, STy.tr, Row.tr_gs x r hs]
    | _, _, _, .fn ks s x, r, hs => by
        simp only [STy.gs, STy.tr, FTy.gs, STy.tr_gs s (r.lift ks) hs.1, ATy.tr_gs x (r.lift ks) hs.2]
    | _, _, _, .mu n b as, r, hs => by
        have e := STy.tr_gs b (r.lift (muK n)) hs.1.2
        simp only [muK_length] at e
        simp only [STy.gs, STy.tr, FTy.gs, STys.tr_gs as r hs.2.2.2, muK_length, e]
    | _, _, _, .sum x, r, hs => by simp only [STy.gs, STy.tr, FTy.gs, Row.tr_gs x r hs.2]
    | _, _, _, .pfn ks s x, r, hs => by
        simp only [STy.gs, STy.tr, FTy.gs, STy.tr_gs s (r.lift ks) hs.1, STy.tr_gs x (r.lift ks) hs.2]
  theorem STys.tr_gs : ∀ {Γ : KCtx} {g : GSub} {h : Fw.GSub} (as : STys), GRel Γ g h → as.WK Γ →
      (as.gs g).tr = as.tr.gs h
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons a as, r, hs => by
        simp only [STys.gs, STys.tr, FTys.gs, STy.tr_gs a r hs.1, STys.tr_gs as r hs.2]
  theorem ATy.tr_gs : ∀ {Γ : KCtx} {g : GSub} {h : Fw.GSub} (x : ATy), GRel Γ g h → x.WK Γ →
      (x.gs g).tr = x.tr.gs h
    | _, _, _, .ex ks s, r, hs => by simp only [ATy.gs, ATy.tr, FTy.gs, STy.tr_gs s (r.lift ks) hs]
  theorem Row.tr_gs : ∀ {Γ : KCtx} {g : GSub} {h : Fw.GSub} (x : Row), GRel Γ g h → x.WK Γ →
      (x.gs g).tr = x.tr.gs h
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ s x, r, hs => by
        simp only [Row.gs, Row.tr, FTy.gs, STy.tr_gs s r hs.1, Row.tr_gs x r hs.2]
    | _, _, _, .tail t, r, hs => by simp only [Row.gs, Row.tr, FTy.gs, Tail.tr_gs t r hs]
  theorem Tail.tr_gs : ∀ {Γ : KCtx} {g : GSub} {h : Fw.GSub} (t : Tail), GRel Γ g h → t.WK Γ →
      (t.gs g).tr = t.tr.gs h
    | _, g, _, .var j, r, ⟨L, hj⟩ => by
        simp only [Tail.gs, Tail.tr, FTy.gs, r.2 _ _ hj]
        cases g.row j <;> rfl
    | _, _, _, .nest x, r, hs => by simp only [Tail.gs, Tail.tr, Row.tr_gs x r hs]
end

theorem STys.tr_get : ∀ (as : STys) (i : Nat), as.tr.get i = (as.get i).tr
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => STys.tr_get as i

theorem argG_rel (Γ : KCtx) (n : Nat) (as : STys) : GRel (tyKinds n ++ Γ) (argG n as) (Fw.argG n as.tr) := by
  constructor
  · intro i m _
    simp only [argG, Fw.argG]
    split
    · simp only [GImg.tr, STys.tr_get]
    · rfl
  · intro i L hi
    simp only [argG, Fw.argG]
    split
    · rename_i h; rw [tyKinds_lt Γ h] at hi; cases hi
    · rfl

/-! ## The translation under substitution -/

/-- A variable's image, with its arguments. -/
def _root_.OneML.Fw.Img.app : Fw.Img → FTys → FTy
  | .ren j, as => .var j as
  | .con c, as => c.body.gs (Fw.argG c.arity as)

theorem Fw_subst_var (τ : FSub) (i : Nat) (as : FTys) : (FTy.var i as).subst τ = (τ i).app (as.subst τ) := by
  simp only [FTy.subst]; cases τ i <;> rfl

theorem Fw_app_rename (f : Nat → Nat) (t : Fw.Img) (as : FTys) :
    (t.rename f).app (as.rename f) = (t.app as).rename f := by
  cases t with
  | ren j => rfl
  | con c => exact (Fw.argG_rename c.arity as f c.body).symm

def Img.tr : Img → Fw.Img
  | .ren j => .ren j
  | .con c => .con c.tr

theorem Img.tr_rename (f : Nat → Nat) (t : Img) : (t.rename f).tr = t.tr.rename f := by
  cases t <;> simp only [Img.rename, Img.tr, Fw.Img.rename, Con.tr_rename]

/-- `τ` does in the target what `σ` does here, to every variable of `Γ` with its arguments. It must still do so when
moved under binders, hence the renaming. -/
def Rel (Γ : KCtx) (σ : Subst) (τ : FSub) : Prop :=
  (∀ i n, Γ[i]? = some (.ty n) → ∀ (f : Nat → Nat) (as : STys), as.length = n →
    ((τ i).rename f).app as.tr = ((σ.ty i).tr.rename f).app as.tr) ∧
  ∀ i L, Γ[i]? = some (.row L) → (τ i).app .nil = (σ.row i).tr

theorem Rel.lift {Γ : KCtx} {σ : Subst} {τ : FSub} (r : Rel Γ σ τ) (ks : List Kind) :
    Rel (ks ++ Γ) (σ.lift ks.length) (τ.lift ks.length) := by
  constructor
  · intro i n hi f as ha
    simp only [Subst.lift, FSub.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true, Img.tr]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, Img.tr_rename, Fw.Img.rename_rename]
      exact r.1 _ _ hi _ _ ha
  · intro i L hi
    simp only [Subst.lift, FSub.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]; rfl
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, Tail.tr_rename, ← r.2 _ _ hi]
      exact Fw_app_rename _ _ .nil

theorem Fw_Con_rename_id (c : Fw.Con) : c.rename id = c := by
  simp only [Fw.Con.rename, FTy.rename_ext (Fw.liftR_id c.arity)]
  rw [show c.body.rename (fun i => i) = c.body from FTy.rename_id _]

theorem Fw_Img_rename_id (t : Fw.Img) : t.rename id = t := by
  cases t <;> simp only [Fw.Img.rename, Fw_Con_rename_id, id]

mutual
  theorem STy.tr_subst : ∀ {Γ Δ : KCtx} {σ : Subst} {τ : FSub} (s : STy), Rel Γ σ τ → σ.WK Γ Δ → s.WK Γ →
      (s.subst σ).tr = s.tr.subst τ
    | _, _, σ, τ, .var i as, r, w, hs => by
        have e := r.1 _ _ hs.1 id (as.subst σ) (STys.length_subst σ as)
        rw [Fw_Img_rename_id, Fw_Img_rename_id] at e
        have w' := w.1 _ _ hs.1
        simp only [STy.tr]
        rw [Fw_subst_var, ← STys.tr_subst as r w hs.2.2, e]
        simp only [STy.subst]
        cases e' : σ.ty i with
        | ren j => rfl
        | con c =>
          rw [e'] at w'
          exact STy.tr_gs c.body (argG_rel _ c.arity _) w'.2.2
    | _, _, _, _, .int, _, _, _ => rfl
    | _, _, _, _, .bool, _, _, _ => rfl
    | _, _, _, _, .typ x, r, w, hs => by simp only [STy.subst, STy.tr, FTy.subst, ATy.tr_subst x r w hs]
    | _, _, _, _, .str x, r, w, hs => by simp only [STy.subst, STy.tr, Row.tr_subst x r w hs]
    | _, _, _, _, .fn ks s x, r, w, hs => by
        simp only [STy.subst, STy.tr, FTy.subst, STy.tr_subst s (r.lift ks) (w.lift ks) hs.1,
          ATy.tr_subst x (r.lift ks) (w.lift ks) hs.2]
    | _, _, _, _, .mu n b as, r, w, hs => by
        have e := STy.tr_subst b (r.lift (muK n)) (w.lift (muK n)) hs.1.2
        simp only [muK_length] at e
        simp only [STy.subst, STy.tr, FTy.subst, STys.tr_subst as r w hs.2.2.2, muK_length, e]
    | _, _, _, _, .sum x, r, w, hs => by simp only [STy.subst, STy.tr, FTy.subst, Row.tr_subst x r w hs.2]
    | _, _, _, _, .pfn ks s x, r, w, hs => by
        simp only [STy.subst, STy.tr, FTy.subst, STy.tr_subst s (r.lift ks) (w.lift ks) hs.1,
          STy.tr_subst x (r.lift ks) (w.lift ks) hs.2]
  theorem STys.tr_subst : ∀ {Γ Δ : KCtx} {σ : Subst} {τ : FSub} (as : STys), Rel Γ σ τ → σ.WK Γ Δ → as.WK Γ →
      (as.subst σ).tr = as.tr.subst τ
    | _, _, _, _, .nil, _, _, _ => rfl
    | _, _, _, _, .cons a as, r, w, hs => by
        simp only [STys.subst, STys.tr, FTys.subst, STy.tr_subst a r w hs.1, STys.tr_subst as r w hs.2]
  theorem ATy.tr_subst : ∀ {Γ Δ : KCtx} {σ : Subst} {τ : FSub} (x : ATy), Rel Γ σ τ → σ.WK Γ Δ → x.WK Γ →
      (x.subst σ).tr = x.tr.subst τ
    | _, _, _, _, .ex ks s, r, w, hs => by
        simp only [ATy.subst, ATy.tr, FTy.subst, STy.tr_subst s (r.lift ks) (w.lift ks) hs]
  theorem Row.tr_subst : ∀ {Γ Δ : KCtx} {σ : Subst} {τ : FSub} (x : Row), Rel Γ σ τ → σ.WK Γ Δ → x.WK Γ →
      (x.subst σ).tr = x.tr.subst τ
    | _, _, _, _, .nil, _, _, _ => rfl
    | _, _, _, _, .cons _ s x, r, w, hs => by
        simp only [Row.subst, Row.tr, FTy.subst, STy.tr_subst s r w hs.1, Row.tr_subst x r w hs.2]
    | _, _, _, _, .tail t, r, w, hs => by simp only [Row.subst, Row.tr, FTy.subst, Tail.tr_subst t r w hs]
  theorem Tail.tr_subst : ∀ {Γ Δ : KCtx} {σ : Subst} {τ : FSub} (t : Tail), Rel Γ σ τ → σ.WK Γ Δ → t.WK Γ →
      (t.subst σ).tr = t.tr.subst τ
    | _, _, _, _, .var j, r, _, ⟨L, hj⟩ => by
        simp only [Tail.subst, Tail.tr]; rw [Fw_subst_var]; exact (r.2 _ _ hj).symm
    | _, _, _, _, .nest x, r, w, hs => by simp only [Tail.subst, Tail.tr, Row.tr_subst x r w hs]
end

/-! ## Instantiation -/

theorem Wits.trs_length (w : Wits) (ks : List Kind) : (w.trs ks).length = ks.length := by simp [Wits.trs]

theorem Wits.trs_get (w : Wits) {ks : List Kind} {i : Nat} {k : Kind} (h : ks[i]? = some k) :
    (w.trs ks).getD i ⟨0, .int⟩ = match k with
      | .row _ => ⟨0, (w.row i).tr⟩
      | .ty _ => (w.ty i).tr := by
  have hlt : i < ks.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [Wits.trs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Option.getD_some, h]
  cases k <;> rfl

/-- Move under `m` binders, then fill in `n` variables. -/
def instF (n m : Nat) (cs : List Fw.Con) : FSub := fun i => FSub.inst n cs (Fw.liftR n (· + m) i)

theorem instF_lt {n m i : Nat} {cs : List Fw.Con} (h : i < n) : instF n m cs i = .con (cs.getD i ⟨0, .int⟩) := by
  simp [instF, Fw.liftR, FSub.inst, h]
theorem instF_ge {n m i : Nat} {cs : List Fw.Con} (h : ¬ i < n) : instF n m cs i = .ren (i - n + m) := by
  simp [instF, Fw.liftR, FSub.inst, h, show ¬ (i - n + m + n < n) by omega]

theorem Wits.rel (w : Wits) (ks : List Kind) (Γ : KCtx) (m : Nat) :
    Rel (ks ++ Γ) (w.inst ks.length m) (instF ks.length m (w.trs ks)) := by
  constructor
  · intro i n hi f as _
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [instF_lt hlt, w.trs_get hi]; simp only [hlt, ite_true, Img.tr]
    · rw [instF_ge hlt]; simp only [hlt, ite_false, Img.tr]
  · intro i L hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [instF_lt hlt, w.trs_get hi]; simp only [hlt, ite_true]
      exact FTy.gs_argG_zero _ _
    · rw [instF_ge hlt]; simp only [hlt, ite_false]; rfl

/-- Filling in choices is applying the translation to their translations: `(A↑)[w̄]`. -/
theorem STy.inst_tr {w : Wits} {ks ks' : List Kind} {Γ : KCtx} (h : w.WK (ks' ++ Γ) ks) {s : STy}
    (hs : s.WK (ks ++ Γ)) : (s.tr.rename (Fw.liftR ks.length (· + ks'.length))).subst
      (FSub.inst ks.length (w.trs ks)) = (s.subst (w.inst ks.length ks'.length)).tr := by
  rw [FTy.rename_subst]; exact (STy.tr_subst s (w.rel ks Γ ks'.length) (h.inst ks') hs).symm

theorem ATy.inst_tr {w : Wits} {ks ks' : List Kind} {Γ : KCtx} (h : w.WK (ks' ++ Γ) ks) {x : ATy}
    (hs : x.WK (ks ++ Γ)) : (x.tr.rename (Fw.liftR ks.length (· + ks'.length))).subst
      (FSub.inst ks.length (w.trs ks)) = (x.subst (w.inst ks.length ks'.length)).tr := by
  rw [FTy.rename_subst]; exact (ATy.tr_subst x (w.rel ks Γ ks'.length) (h.inst ks') hs).symm

/-! ## A variable chosen for itself -/

/-- The variables `is`, as arguments in the target. -/
def varsF (is : List Nat) : FTys := is.foldr (fun k as => .cons (.var k .nil) as) .nil

theorem varsF_rename (f : Nat → Nat) : ∀ {is : List Nat}, (∀ k ∈ is, f k = k) → (varsF is).rename f = varsF is
  | [], _ => rfl
  | i :: is, h => by
      show FTys.cons (.var (f i) .nil) ((varsF is).rename f) = _
      rw [h i (List.mem_cons_self ..), varsF_rename f fun k hk => h k (List.mem_cons_of_mem _ hk)]; rfl

/-- The parameters `k, k+1, …` replaced by the arguments from `k` on. -/
theorem varsF_gs {n : Nat} (bs : FTys) : ∀ (as : STys) (k : Nat), k + as.length ≤ n →
    (∀ i, i < as.length → bs.get (k + i) = as.tr.get i) →
    (varsF (List.range' k as.length)).gs (Fw.argG n bs) = as.tr
  | .nil, _, _, _ => rfl
  | .cons a as, k, hk, h => by
      simp only [STys.length] at hk h ⊢
      rw [List.range'_succ]
      show FTys.cons ((FTy.var k .nil).gs _) ((varsF _).gs _) = FTys.cons a.tr as.tr
      rw [varsF_gs bs as (k + 1) (by omega) fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show k + (i + 1) = k + 1 + i by omega] at this]
      have h0 : bs.get k = a.tr := h 0 (by omega)
      simp only [FTy.gs, Fw.argG, show k < n by omega, ite_true, h0]

theorem varCons_length (ks : List Kind) : (varCons ks).length = ks.length := by simp [varCons]

theorem varCons_get {ks : List Kind} {i : Nat} {k : Kind} (h : ks[i]? = some k) :
    (varCons ks).getD i ⟨0, .int⟩ = match k with
      | .ty n => ⟨n, .var (i + n) (varsF (List.range n))⟩
      | .row _ => ⟨0, .var i .nil⟩ := by
  have hlt : i < ks.length := (List.getElem?_eq_some_iff.mp h).1
  simp only [varCons, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Option.getD_some, h]
  cases k <;> rfl

/-- `λᾱ. β ᾱ` stands for `β`. -/
theorem Rel.vars (ks : List Kind) (Γ : KCtx) :
    Rel (ks ++ Γ) (.ren id) (instF ks.length ks.length (varCons ks)) := by
  constructor
  · intro i n hi f as ha
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [instF_lt hlt, varCons_get hi]
      simp only [Subst.ren, Img.tr, Fw.Img.rename, Fw.Con.rename, Fw.Img.app, FTy.rename, id, Fw.liftR_add,
        FTy.gs]
      rw [varsF_rename _ fun k hk => by simp [Fw.liftR, List.mem_range.mp hk], List.range_eq_range']
      have := varsF_gs (n := n) as.tr as 0 (by omega) fun i _ => by rw [Nat.zero_add]
      rw [ha] at this
      simp only [Fw.argG, show ¬ (f i + n < n) by omega, ite_false, Nat.add_sub_cancel]
      exact congrArg _ this
    · rw [instF_ge hlt]
      simp only [Subst.ren, Img.tr, id, show i - ks.length + ks.length = i by omega]
  · intro i L hi
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [instF_lt hlt, varCons_get hi]
      exact FTy.gs_argG_zero _ _
    · rw [instF_ge hlt]
      simp only [Subst.ren, id, show i - ks.length + ks.length = i by omega]; rfl

theorem Subst.ren_id_wk (Γ : KCtx) : (Subst.ren id).WK Γ Γ := ⟨fun _ _ h => h, fun _ L h => ⟨L, h⟩⟩

theorem STy.vars_tr {ks : List Kind} {Γ : KCtx} {s : STy} (hs : s.WK (ks ++ Γ)) :
    (s.tr.rename (Fw.liftR ks.length (· + ks.length))).subst (FSub.inst ks.length (varCons ks)) = s.tr := by
  rw [FTy.rename_subst]
  have := STy.tr_subst s (Rel.vars ks Γ) (Subst.ren_id_wk _) hs
  rw [STy.subst_id] at this
  exact this.symm

end OneML
