import RowModules.Least

/-!
# The least rows are found (2026-12-24)

For signatures without binders. `Thin a c`: `a` has some of the parts of `c`, and nothing else. If rows without
binders solve a problem, every round of `rounds` stays inside them (`lst_thin`), and when nothing is added all bounds
hold (`lst_sup`).
-/

namespace RowModules

/-- `a` has some of the parts of `c`. -/
inductive Thin : Sig2 → Sig2 → Prop
  | val {t} : Thin (.val t) (.val t)
  | typ {t} : Thin (.typ t) (.typ t)
  | str {r r' : Row2} : r.labels.Nodup → r'.labels.Nodup → (∀ l ∈ r.labels, l ∈ r'.labels) →
      (∀ l x y, (l, x) ∈ r.fields → (l, y) ∈ r'.fields → Thin x y) →
      (∀ π, r.tailVar = some π → r'.tailVar = some π) → Thin (.str r) (.str r')
  | fct {s s' t t'} : Thin s s' → Thin t t' → Thin (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t'))

/-- What `a` must supply for `a ≤ b` (`p = true`) or `b ≤ a`: the fields of `b` where `a` is below. -/
inductive Sup : Bool → Sig2 → Sig2 → Prop
  | val {p t} : Sup p (.val t) (.val t)
  | typ {p t} : Sup p (.typ t) (.typ t)
  | str {p} {r r' : Row2} : (p = true → (∀ l ∈ r'.labels, l ∈ r.labels) ∧ ∀ π, r'.tailVar = some π → r.tailVar = some π) →
      (∀ l x y, (l, x) ∈ r.fields → (l, y) ∈ r'.fields → Sup p x y) → Sup p (.str r) (.str r')
  | fct {p s s' t t'} : Sup (!p) s s' → Sup p t t' → Sup p (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t'))

/-- Subtyping without binders: each side supplies what it must. -/
def Le (a b : Sig2) : Prop := Sup true a b ∧ Sup false b a

theorem mem_labels {r : Row2} {l : Label} : l ∈ r.labels ↔ ∃ x, (l, x) ∈ r.fields := by
  simp [Row2.labels, List.mem_map]

theorem mem_uniq {r : Row2} (h : r.labels.Nodup) {l : Label} {x y : Sig2} (hx : (l, x) ∈ r.fields)
    (hy : (l, y) ∈ r.fields) : x = y := by
  have := lookup_of_mem_nodupL h hx
  rw [lookup_of_mem_nodupL h hy] at this; exact (Option.some.inj this).symm

theorem Sup.fct_inv {p s s' t t'} (h : Sup p (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t'))) :
    Sup (!p) s s' ∧ Sup p t t' := by cases h with | fct a b => exact ⟨a, b⟩

theorem Le.fct_inv {s s' t t'} (h : Le (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t'))) : Le s' s ∧ Le t t' :=
  ⟨⟨h.2.fct_inv.1, h.1.fct_inv.1⟩, h.1.fct_inv.2, h.2.fct_inv.2⟩

theorem Le.str_inv {r r' : Row2} (h : Le (.str r) (.str r')) :
    (∀ l ∈ r'.labels, l ∈ r.labels) ∧ (∀ π, r'.tailVar = some π → r.tailVar = some π) ∧
      ∀ l x y, (l, x) ∈ r.fields → (l, y) ∈ r'.fields → Le x y := by
  obtain ⟨h₁, h₂⟩ := h
  cases h₁ with | str a b => cases h₂ with | str _ d =>
  exact ⟨(a rfl).1, (a rfl).2, fun l x y hx hy => ⟨b l x y hx hy, d l y x hy hx⟩⟩

theorem Thin.mono {a c : Sig2} (h : Thin a c) : a.Mono := by
  induction h with
  | val => exact .val
  | typ => exact .typ
  | fct _ _ h₁ h₂ => exact .fct h₁ h₂
  | str n _ hl _ _ ih =>
    refine .str n fun p hp => ?_
    obtain ⟨y, hy⟩ := mem_labels.mp (hl p.1 (mem_labels.mpr ⟨p.2, hp⟩))
    exact ih _ _ _ hp hy

theorem Thin.refl {a : Sig2} (h : a.Mono) : Thin a a := by
  induction h with
  | val => exact .val
  | typ => exact .typ
  | str n _ ih => exact .str n n (fun _ h => h) (fun l x y hx hy => mem_uniq n hx hy ▸ ih _ hx) fun _ h => h
  | fct _ _ h₁ h₂ => exact .fct h₁ h₂

theorem Thin.trans {a b c : Sig2} (h : Thin a b) : Thin b c → Thin a c := by
  induction h generalizing c with
  | val => exact id
  | typ => exact id
  | fct _ _ h₁ h₂ => intro h; cases h with | fct a b => exact .fct (h₁ a) (h₂ b)
  | str n _ hl _ ht ih =>
    intro h
    cases h with
    | str _ n' hl' hf' ht' =>
      refine .str n n' (fun l h => hl' l (hl l h)) (fun l x z hx hz => ?_) fun π h => ht' π (ht π h)
      obtain ⟨y, hy⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨_, hx⟩))
      exact ih l x y hx hy (hf' l y z hy hz)

/-- Fewer demands are met too. -/
theorem Sup.thin {p : Bool} {a b b' : Sig2} (h : Sup p a b') : Thin b b' → Sup p a b := by
  induction h generalizing b with
  | val => intro h; cases h; exact .val
  | typ => intro h; cases h; exact .typ
  | fct _ _ h₁ h₂ => intro h; cases h with | fct a b => exact .fct (h₁ a) (h₂ b)
  | str hp _ ih =>
    intro h
    cases h with
    | str _ _ hl hf ht =>
      refine .str (fun e => ⟨fun l h => (hp e).1 l (hl l h), fun π h => (hp e).2 π (ht π h)⟩) fun l x y hx hy => ?_
      obtain ⟨z, hz⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨_, hy⟩))
      exact ih l x z hx hz (hf l y z hy hz)

/-! ## The bounds -/

/-- Each bound is a part of one that `c` satisfies. -/
def Kin (as bs : List Sig2) (c : Sig2) : Prop :=
  (∀ a ∈ as, ∃ a', Thin a a' ∧ Le a' c) ∧ ∀ b ∈ bs, ∃ b', Thin b b' ∧ Le c b'

theorem Kin.swap_dom {as bs : List Sig2} {s t : Sig2} (h : Kin as bs (.fct [] s (.ex [] t))) :
    Kin (bs.filterMap Sig2.dom?) (as.filterMap Sig2.dom?) s := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨b', tb, lb⟩ := h.2 b hb
    obtain ⟨l₁, -⟩ := id lb
    cases l₁ with | fct => cases tb with | fct a _ =>
    simp only [Sig2.dom?, Option.some.injEq] at e; subst e
    exact ⟨_, a, lb.fct_inv.1⟩
  · obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨b', tb, lb⟩ := h.1 b hb
    obtain ⟨l₁, -⟩ := id lb
    cases l₁ with | fct => cases tb with | fct a _ =>
    simp only [Sig2.dom?, Option.some.injEq] at e; subst e
    exact ⟨_, a, lb.fct_inv.1⟩

theorem Kin.cod {as bs : List Sig2} {s t : Sig2} (h : Kin as bs (.fct [] s (.ex [] t))) :
    Kin (as.filterMap Sig2.cod?) (bs.filterMap Sig2.cod?) t := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨b', tb, lb⟩ := h.1 b hb
    obtain ⟨l₁, -⟩ := id lb
    cases l₁ with | fct => cases tb with | fct _ a =>
    simp only [Sig2.cod?, Option.some.injEq] at e; subst e
    exact ⟨_, a, lb.fct_inv.2⟩
  · obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨b', tb, lb⟩ := h.2 b hb
    obtain ⟨l₁, -⟩ := id lb
    cases l₁ with | fct => cases tb with | fct _ a =>
    simp only [Sig2.cod?, Option.some.injEq] at e; subst e
    exact ⟨_, a, lb.fct_inv.2⟩

theorem fld_mem {l : Label} {s x : Sig2} (h : s.fld l = some x) : ∃ r, s = .str r ∧ (l, x) ∈ r.fields := by
  cases s <;> simp only [Sig2.fld, reduceCtorEq] at h
  exact ⟨_, rfl, List.mem_of_lookup h⟩

theorem Kin.fld {as bs : List Sig2} {rc : Row2} (h : Kin as bs (.str rc)) {l : Label} {y : Sig2}
    (hy : (l, y) ∈ rc.fields) : Kin (as.filterMap (·.fld l)) (bs.filterMap (·.fld l)) y := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨r, rfl, hm⟩ := fld_mem e
    obtain ⟨b', tb, lb⟩ := h.1 _ hb
    cases tb with | str _ _ hl hf _ =>
    obtain ⟨z, hz⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨_, hm⟩))
    exact ⟨z, hf l d z hm hz, lb.str_inv.2.2 l z y hz hy⟩
  · obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp hd
    obtain ⟨r, rfl, hm⟩ := fld_mem e
    obtain ⟨b', tb, lb⟩ := h.2 _ hb
    cases tb with | str _ _ hl hf _ =>
    obtain ⟨z, hz⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨_, hm⟩))
    exact ⟨z, hf l d z hm hz, lb.str_inv.2.2 l y z hy hz⟩

/-- A bound has the shape of `c`. -/
theorem Kin.shape {as bs : List Sig2} {c x : Sig2} (h : Kin as bs c) (hx : x ∈ as ++ bs) :
    (∀ t, c = .val t → x = .val t) ∧ (∀ t, c = .typ t → x = .typ t) ∧ (∀ r, c = .str r → ∃ r', x = .str r') ∧
      (∀ s t, c = .fct [] s (.ex [] t) → ∃ s' t', x = .fct [] s' (.ex [] t')) := by
  have : ∃ x', Thin x x' ∧ (Sup true x' c ∨ Sup true c x') := by
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨x', a, b⟩ := h.1 x hx; exact ⟨x', a, .inl b.1⟩
    · obtain ⟨x', a, b⟩ := h.2 x hx; exact ⟨x', a, .inr b.1⟩
  obtain ⟨x', a, b⟩ := this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> subst_vars <;> rcases b with b | b <;> cases b <;> cases a <;>
    first | rfl | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩

theorem Sup.mono_shape {p a b} (h : Sup p a b) : (∃ t, a = .val t) ∨ (∃ t, a = .typ t) ∨ (∃ r, a = .str r) ∨
    ∃ s t, a = .fct [] s (.ex [] t) := by
  cases h <;> simp

theorem Kin.shape_c {as bs : List Sig2} {c : Sig2} (h : Kin as bs c) (hne : as ++ bs ≠ []) :
    (∃ t, c = .val t) ∨ (∃ t, c = .typ t) ∨ (∃ r, c = .str r) ∨ ∃ s t, c = .fct [] s (.ex [] t) := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨_, -, b⟩ := h.1 x hx; exact b.2.mono_shape
  · obtain ⟨_, -, b⟩ := h.2 x hx; exact b.1.mono_shape

/-! ### `lst`, by shape -/

theorem lst_leaf {as bs : List Sig2} {a : Sig2} (hne : as ++ bs ≠ []) (h : ∀ x ∈ as ++ bs, x = a)
    (ha : (∃ t, a = .val t) ∨ ∃ t, a = .typ t) : lst as bs = a := by
  rw [lst]
  cases e : as ++ bs with
  | nil => exact absurd e hne
  | cons x l =>
    have := h x (by rw [e]; exact List.mem_cons_self ..)
    subst this
    rcases ha with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> rfl

theorem lst_str {as bs : List Sig2} (hne : as ++ bs ≠ []) (h : ∀ x ∈ as ++ bs, ∃ r, x = .str r) :
    lst as bs = .str (Row2.ofFlat ((bs.flatMap Sig2.labs).eraseDups.map fun l =>
        (l, lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l)))) (bs.findSome? Sig2.tail?)) := by
  rw [lst]
  cases e : as ++ bs with
  | nil => exact absurd e hne
  | cons x l =>
    obtain ⟨r, rfl⟩ := h x (by rw [e]; exact List.mem_cons_self ..)
    simp only
    rw [List.attach_map_val (l := (bs.flatMap Sig2.labs).eraseDups)
      (f := fun l => (l, lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l))))]

theorem lst_fct {as bs : List Sig2} (hne : as ++ bs ≠ [])
    (h : ∀ x ∈ as ++ bs, ∃ s t, x = .fct [] s (.ex [] t)) :
    lst as bs = .fct [] (lst (bs.filterMap Sig2.dom?) (as.filterMap Sig2.dom?))
      (.ex [] (lst (as.filterMap Sig2.cod?) (bs.filterMap Sig2.cod?))) := by
  rw [lst]
  cases e : as ++ bs with
  | nil => exact absurd e hne
  | cons x l =>
    obtain ⟨s, t, rfl⟩ := h x (by rw [e]; exact List.mem_cons_self ..)
    rfl

theorem ne_filterMap {g : Sig2 → Option Sig2} {l l' : List Sig2} {x y : Sig2} (hx : x ∈ l ++ l') (e : g x = some y) :
    l.filterMap g ++ l'.filterMap g ≠ [] := by
  rw [← List.filterMap_append]
  exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨x, hx, e⟩)

theorem lst_dec {as bs : List Sig2} (hne : as ++ bs ≠ []) {g : Sig2 → Option Sig2}
    (hg : ∀ s c, g s = some c → c.ssz < s.ssz) :
    szL (as.filterMap g) + szL (bs.filterMap g) < szL as + szL bs := by
  by_cases ha : as = []
  · have hb : bs ≠ [] := by rintro rfl; exact hne (by simp [ha])
    have := (szL_filterMap hg bs).2 hb; have := (szL_filterMap hg as).1; omega
  · exact szL_step hg ha

theorem mem_labs {bs : List Sig2} {l : Label} : l ∈ (bs.flatMap Sig2.labs).eraseDups ↔
    ∃ r x, Sig2.str r ∈ bs ∧ (l, x) ∈ r.fields := by
  rw [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨b, hb, hl⟩
    cases b <;> simp only [Sig2.labs, List.not_mem_nil] at hl
    obtain ⟨x, hx⟩ := mem_labels.mp hl
    exact ⟨_, x, hb, hx⟩
  · rintro ⟨r, x, hb, hx⟩; exact ⟨_, hb, mem_labels.mpr ⟨x, hx⟩⟩

theorem findTail {bs : List Sig2} {π : Nat} (h : bs.findSome? Sig2.tail? = some π) :
    ∃ r, Sig2.str r ∈ bs ∧ r.tailVar = some π := by
  obtain ⟨b, hb, e⟩ := List.exists_of_findSome?_eq_some h
  cases b <;> simp only [Sig2.tail?, reduceCtorEq] at e
  exact ⟨_, hb, e⟩

/-- **What the bounds demand is part of whatever satisfies them**, and it satisfies them. -/
theorem lst_ok : ∀ (N : Nat) {as bs : List Sig2} {c : Sig2}, szL as + szL bs < N → as ++ bs ≠ [] → c.Mono → Kin as bs c →
    Thin (lst as bs) c ∧ (∀ b ∈ bs, Sup true (lst as bs) b) ∧ (∀ a ∈ as, Sup false (lst as bs) a)
  | 0, _, _, _, h, _, _, _ => by omega
  | N + 1, as, bs, c, hN, hne, mc, K => by
    cases mc with
    | val =>
      have all := fun x hx => (K.shape (x := x) hx).1 _ rfl
      rw [lst_leaf hne all (.inl ⟨_, rfl⟩)]
      exact ⟨.val, fun b hb => by rw [all b (List.mem_append_right _ hb)]; exact .val,
        fun b hb => by rw [all b (List.mem_append_left _ hb)]; exact .val⟩
    | typ =>
      have all := fun x hx => (K.shape (x := x) hx).2.1 _ rfl
      rw [lst_leaf hne all (.inr ⟨_, rfl⟩)]
      exact ⟨.typ, fun b hb => by rw [all b (List.mem_append_right _ hb)]; exact .typ,
        fun b hb => by rw [all b (List.mem_append_left _ hb)]; exact .typ⟩
    | @fct s t ms mt =>
      have all := fun x hx => (K.shape (x := x) hx).2.2.2 _ _ rfl
      rw [lst_fct hne all]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨sx, tx, rfl⟩ := all x hx
      have hx' := List.mem_append.mpr (List.mem_append.mp hx).symm
      have d₁ := lst_dec hne (g := Sig2.dom?) fun _ _ => dom_lt
      have d₂ := lst_dec hne (g := Sig2.cod?) fun _ _ => cod_lt
      obtain ⟨a₁, a₂, a₃⟩ := lst_ok N (by omega) (ne_filterMap (g := Sig2.dom?) hx' rfl) ms K.swap_dom
      obtain ⟨b₁, b₂, b₃⟩ := lst_ok N (by omega) (ne_filterMap (g := Sig2.cod?) hx rfl) mt K.cod
      refine ⟨.fct a₁ b₁, fun b hb => ?_, fun b hb => ?_⟩
      · obtain ⟨s', t', rfl⟩ := all b (List.mem_append_right _ hb)
        exact .fct (a₃ _ (List.mem_filterMap.mpr ⟨_, hb, rfl⟩)) (b₂ _ (List.mem_filterMap.mpr ⟨_, hb, rfl⟩))
      · obtain ⟨s', t', rfl⟩ := all b (List.mem_append_left _ hb)
        exact .fct (a₂ _ (List.mem_filterMap.mpr ⟨_, hb, rfl⟩)) (b₃ _ (List.mem_filterMap.mpr ⟨_, hb, rfl⟩))
    | @str rc nc fc =>
      have all := fun x hx => (K.shape (x := x) hx).2.2.1 _ rfl
      rw [lst_str hne all]
      have inC : ∀ {l}, l ∈ (bs.flatMap Sig2.labs).eraseDups → l ∈ rc.labels := fun {l} h => by
        obtain ⟨r, x, hb, hx⟩ := mem_labs.mp h
        obtain ⟨b', tb, lb⟩ := K.2 _ hb
        cases tb with | str _ _ hl _ _ => exact lb.str_inv.1 l (hl l (mem_labels.mpr ⟨x, hx⟩))
      have tlC : ∀ {r π}, Sig2.str r ∈ bs → r.tailVar = some π → rc.tailVar = some π := fun {r π} hb e => by
        obtain ⟨b', tb, lb⟩ := K.2 _ hb
        cases tb with | str _ _ _ _ ht => exact lb.str_inv.2.1 π (ht π e)
      -- the fields
      have IH : ∀ {l y}, l ∈ (bs.flatMap Sig2.labs).eraseDups → (l, y) ∈ rc.fields →
          let m := lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l))
          Thin m y ∧ (∀ b ∈ bs.filterMap (·.fld l), Sup true m b) ∧ (∀ a ∈ as.filterMap (·.fld l), Sup false m a) :=
        fun {l y} hl hy => by
          obtain ⟨r, x, hb, hx⟩ := mem_labs.mp hl
          have hs : ∃ z, (Sig2.str r).fld l = some z := by
            obtain ⟨b', tb, -⟩ := K.2 _ hb
            cases tb with | str n _ _ _ _ => exact ⟨x, lookup_of_mem_nodupL n hx⟩
          obtain ⟨z, hz⟩ := hs
          have d := lst_dec hne (g := (·.fld l)) fun _ _ => fld_lt
          exact lst_ok N (by omega) (ne_filterMap (g := (·.fld l)) (List.mem_append_right _ hb) hz) (fc _ hy) (K.fld hy)
      have nodup : ∀ {x r}, x = Sig2.str r → x ∈ as ++ bs → r.labels.Nodup := fun {x r} e hx => by
        subst e
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨_, tb, -⟩ := K.1 _ hx; cases tb with | str n _ _ _ _ => exact n
        · obtain ⟨_, tb, -⟩ := K.2 _ hx; cases tb with | str n _ _ _ _ => exact n
      have lab : (Row2.ofFlat ((bs.flatMap Sig2.labs).eraseDups.map fun l =>
          (l, lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l)))) (bs.findSome? Sig2.tail?)).labels =
          (bs.flatMap Sig2.labs).eraseDups := by
        simp only [Row2.labels, Row2.ofFlat_fields, List.map_map]
        exact List.map_id _
      have mem : ∀ {l x}, (l, x) ∈ (Row2.ofFlat ((bs.flatMap Sig2.labs).eraseDups.map fun l =>
          (l, lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l)))) (bs.findSome? Sig2.tail?)).fields →
          l ∈ (bs.flatMap Sig2.labs).eraseDups ∧ x = lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l)) :=
        fun {l x} h => by
          rw [Row2.ofFlat_fields] at h
          obtain ⟨l', hl', e⟩ := List.mem_map.mp h
          cases e; exact ⟨hl', rfl⟩
      refine ⟨.str (by rw [lab]; exact List.eraseDups_nodup' _) nc (fun l h => inC (lab ▸ h)) (fun l x y hx hy => ?_)
        (fun π e => ?_), fun b hb => ?_, fun b hb => ?_⟩
      · obtain ⟨hl, rfl⟩ := mem hx; exact (IH hl hy).1
      · rw [Row2.ofFlat_tailVar] at e
        obtain ⟨r, hr, e⟩ := findTail e; exact tlC hr e
      · obtain ⟨r, rfl⟩ := all b (List.mem_append_right _ hb)
        refine .str (fun _ => ⟨fun l hl => ?_, fun π e => ?_⟩) fun l x y hx hy => ?_
        · rw [lab]; obtain ⟨x, hx⟩ := mem_labels.mp hl; exact mem_labs.mpr ⟨r, x, hb, hx⟩
        · rw [Row2.ofFlat_tailVar]
          cases e' : bs.findSome? Sig2.tail? with
          | none => rw [List.findSome?_eq_none_iff] at e'; exact absurd (e' _ hb) (by simp [Sig2.tail?, e])
          | some π' =>
            obtain ⟨r', hr', e''⟩ := findTail e'
            rw [← tlC hr' e'', tlC hb e]
        · obtain ⟨hl, rfl⟩ := mem hx
          obtain ⟨z, hz⟩ := mem_labels.mp (inC hl)
          exact (IH hl hz).2.1 y (List.mem_filterMap.mpr ⟨_, hb,
            lookup_of_mem_nodupL (nodup rfl (List.mem_append_right _ hb)) hy⟩)
      · obtain ⟨r, rfl⟩ := all b (List.mem_append_left _ hb)
        refine .str (fun e => by cases e) fun l x y hx hy => ?_
        obtain ⟨hl, rfl⟩ := mem hx
        obtain ⟨z, hz⟩ := mem_labels.mp (inC hl)
        exact (IH hl hz).2.2 y (List.mem_filterMap.mpr ⟨_, hb,
          lookup_of_mem_nodupL (nodup rfl (List.mem_append_left _ hb)) hy⟩)

theorem Kin.thin {as bs as' bs' : List Sig2} {c : Sig2} (K : Kin as' bs' c) (ha : ∀ a ∈ as, ∃ a' ∈ as', Thin a a')
    (hb : ∀ b ∈ bs, ∃ b' ∈ bs', Thin b b') : Kin as bs c :=
  ⟨fun a h => by obtain ⟨a', h', t⟩ := ha a h; obtain ⟨a₂, t₂, l⟩ := K.1 a' h'; exact ⟨a₂, t.trans t₂, l⟩,
    fun a h => by obtain ⟨a', h', t⟩ := hb a h; obtain ⟨a₂, t₂, l⟩ := K.2 a' h'; exact ⟨a₂, t.trans t₂, l⟩⟩

theorem lst_nodup {as bs : List Sig2} {t : Option Nat} : (Row2.ofFlat ((bs.flatMap Sig2.labs).eraseDups.map fun l =>
    (l, lst (as.filterMap (·.fld l)) (bs.filterMap (·.fld l)))) t).labels = (bs.flatMap Sig2.labs).eraseDups := by
  simp only [Row2.labels, Row2.ofFlat_fields, List.map_map]
  exact List.map_id _

/-- More bounds demand more. -/
theorem lst_mono : ∀ (N : Nat) {as bs as' bs' : List Sig2} {c : Sig2}, szL as + szL bs < N → as ++ bs ≠ [] → c.Mono →
    Kin as' bs' c → (∀ a ∈ as, ∃ a' ∈ as', Thin a a') → (∀ b ∈ bs, ∃ b' ∈ bs', Thin b b') →
    Thin (lst as bs) (lst as' bs')
  | 0, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | N + 1, as, bs, as', bs', c, hN, hne, mc, K', ha, hb => by
    have K := K'.thin ha hb
    have hne' : as' ++ bs' ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, -⟩ := ha x hx; exact List.ne_nil_of_mem (List.mem_append_left _ hy)
      · obtain ⟨y, hy, -⟩ := hb x hx; exact List.ne_nil_of_mem (List.mem_append_right _ hy)
    cases mc with
    | val =>
      rw [lst_leaf hne (fun x hx => (K.shape hx).1 _ rfl) (.inl ⟨_, rfl⟩),
        lst_leaf hne' (fun x hx => (K'.shape hx).1 _ rfl) (.inl ⟨_, rfl⟩)]
      exact .val
    | typ =>
      rw [lst_leaf hne (fun x hx => (K.shape hx).2.1 _ rfl) (.inr ⟨_, rfl⟩),
        lst_leaf hne' (fun x hx => (K'.shape hx).2.1 _ rfl) (.inr ⟨_, rfl⟩)]
      exact .typ
    | @fct s t ms mt =>
      have all := fun x hx => (K.shape (x := x) hx).2.2.2 _ _ rfl
      rw [lst_fct hne all, lst_fct hne' fun x hx => (K'.shape (x := x) hx).2.2.2 _ _ rfl]
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨sx, tx, rfl⟩ := all x hx
      have hx' := List.mem_append.mpr (List.mem_append.mp hx).symm
      have d₁ := lst_dec hne (g := Sig2.dom?) fun _ _ => dom_lt
      have d₂ := lst_dec hne (g := Sig2.cod?) fun _ _ => cod_lt
      have fd : ∀ {l l' : List Sig2}, (∀ a ∈ l, ∃ a' ∈ l', Thin a a') → ∀ a ∈ l.filterMap Sig2.dom?,
          ∃ a' ∈ l'.filterMap Sig2.dom?, Thin a a' := fun h a ha => by
        obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp ha
        obtain ⟨b', hb', t⟩ := h b hb
        cases t <;> simp only [Sig2.dom?, reduceCtorEq, Option.some.injEq] at e
        subst e
        exact ⟨_, List.mem_filterMap.mpr ⟨_, hb', rfl⟩, by assumption⟩
      have fc : ∀ {l l' : List Sig2}, (∀ a ∈ l, ∃ a' ∈ l', Thin a a') → ∀ a ∈ l.filterMap Sig2.cod?,
          ∃ a' ∈ l'.filterMap Sig2.cod?, Thin a a' := fun h a ha => by
        obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp ha
        obtain ⟨b', hb', t⟩ := h b hb
        cases t <;> simp only [Sig2.cod?, reduceCtorEq, Option.some.injEq] at e
        subst e
        exact ⟨_, List.mem_filterMap.mpr ⟨_, hb', rfl⟩, by assumption⟩
      exact .fct (lst_mono N (by omega) (ne_filterMap (g := Sig2.dom?) hx' rfl) ms K'.swap_dom (fd hb) (fd ha))
        (lst_mono N (by omega) (ne_filterMap (g := Sig2.cod?) hx rfl) mt K'.cod (fc ha) (fc hb))
    | @str rc nc fc =>
      have all := fun x hx => (K.shape (x := x) hx).2.2.1 _ rfl
      rw [lst_str hne all, lst_str hne' fun x hx => (K'.shape (x := x) hx).2.2.1 _ rfl]
      have sub : ∀ {l}, l ∈ (bs.flatMap Sig2.labs).eraseDups → l ∈ (bs'.flatMap Sig2.labs).eraseDups := fun {l} h => by
        obtain ⟨r, x, hr, hx⟩ := mem_labs.mp h
        obtain ⟨b', hb', t⟩ := hb _ hr
        cases t with | str _ _ hl _ _ =>
        obtain ⟨y, hy⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨x, hx⟩))
        exact mem_labs.mpr ⟨_, y, hb', hy⟩
      have ff : ∀ {l l' : List Sig2} {n : Label}, (∀ a ∈ l, ∃ a' ∈ l', Thin a a') → ∀ a ∈ l.filterMap (·.fld n),
          ∃ a' ∈ l'.filterMap (·.fld n), Thin a a' := fun {l l' n} h a ha => by
        obtain ⟨b, hb, e⟩ := List.mem_filterMap.mp ha
        obtain ⟨r, rfl, hm⟩ := fld_mem e
        obtain ⟨b', hb', t⟩ := h _ hb
        cases t with | str _ n' hl hf _ =>
        obtain ⟨y, hy⟩ := mem_labels.mp (hl n (mem_labels.mpr ⟨_, hm⟩))
        exact ⟨y, List.mem_filterMap.mpr ⟨_, hb', lookup_of_mem_nodupL n' hy⟩, hf n a y hm hy⟩
      refine .str (by rw [lst_nodup]; exact List.eraseDups_nodup' _) (by rw [lst_nodup]; exact List.eraseDups_nodup' _)
        (fun l h => by rw [lst_nodup] at h ⊢; exact sub h) (fun l x y hx hy => ?_) fun π e => ?_
      · rw [Row2.ofFlat_fields] at hx hy
        obtain ⟨l₁, hl, e⟩ := List.mem_map.mp hx
        obtain ⟨l₂, -, e'⟩ := List.mem_map.mp hy
        cases e; cases e'
        obtain ⟨r, x, hr, hx⟩ := mem_labs.mp hl
        obtain ⟨b', tb, lb⟩ := K.2 _ hr
        cases tb with | str n _ hl' _ _ =>
        obtain ⟨z, hz⟩ := mem_labels.mp (lb.str_inv.1 l (hl' l (mem_labels.mpr ⟨x, hx⟩)))
        have d := lst_dec hne (g := (·.fld l)) fun _ _ => fld_lt
        exact lst_mono N (by omega) (ne_filterMap (g := (·.fld l)) (List.mem_append_right _ hr) (lookup_of_mem_nodupL n hx))
          (fc _ hz) (K'.fld hz) (ff ha) (ff hb)
      · rw [Row2.ofFlat_tailVar] at e ⊢
        obtain ⟨r, hr, e⟩ := findTail e
        obtain ⟨b', hb', t⟩ := hb _ hr
        cases t with | str _ _ _ _ ht =>
        have tl : ∀ {r π}, Sig2.str r ∈ bs' → r.tailVar = some π → rc.tailVar = some π := fun {r π} hb e => by
          obtain ⟨b', tb, lb⟩ := K'.2 _ hb
          cases tb with | str _ _ _ _ ht => exact lb.str_inv.2.1 π (ht π e)
        cases e' : bs'.findSome? Sig2.tail? with
        | none => rw [List.findSome?_eq_none_iff] at e'; exact absurd (e' _ hb') (by simp [Sig2.tail?, ht π e])
        | some π' =>
          obtain ⟨r', hr', e''⟩ := findTail e'
          rw [← tl hr' e'', tl hb' (ht π e)]

/-! ## Sizes -/

theorem Row2.wt_eq : ∀ r : Row2, r.wt = (r.fields.map fun p => p.2.wt + 1).sum + (r.tailVar.elim 0 fun _ => 1)
  | .nil => rfl
  | .cons l s r => by simp only [Row2.wt, Row2.fields, Row2.tailVar, List.map_cons, List.sum_cons, Row2.wt_eq r]; omega
  | .tail (.var _) => rfl
  | .tail (.nest r) => Row2.wt_eq r

/-- Sums over lists with distinct keys. -/
theorem sum_keys : ∀ (fs gs : List (Label × Sig2)), (fs.map Prod.fst).Nodup → (gs.map Prod.fst).Nodup →
    (∀ l x, (l, x) ∈ fs → ∃ y, (l, y) ∈ gs ∧ x.wt ≤ y.wt) →
    (fs.map fun p => p.2.wt + 1).sum ≤ (gs.map fun p => p.2.wt + 1).sum ∧
      ((gs.map fun p => p.2.wt + 1).sum ≤ (fs.map fun p => p.2.wt + 1).sum →
        ∀ l y, (l, y) ∈ gs → ∃ x, (l, x) ∈ fs ∧ y.wt ≤ x.wt)
  | [], gs, _, _, _ => by
    refine ⟨by simp, fun h l y hy => ?_⟩
    obtain ⟨g₁, g₂, rfl⟩ := List.append_of_mem hy
    simp at h
  | (l₀, x₀) :: fs, gs, nf, ng, h => by
    obtain ⟨y₀, hy₀, w₀⟩ := h l₀ x₀ (List.mem_cons_self ..)
    obtain ⟨g₁, g₂, rfl⟩ := List.append_of_mem hy₀
    simp only [List.map_cons, List.nodup_cons] at nf
    have ng' : ((g₁ ++ g₂).map Prod.fst).Nodup ∧ l₀ ∉ (g₁ ++ g₂).map Prod.fst := by
      have p : ((g₁ ++ (l₀, y₀) :: g₂).map Prod.fst).Perm (l₀ :: (g₁ ++ g₂).map Prod.fst) :=
        (List.perm_middle (a := (l₀, y₀)) (l₁ := g₁) (l₂ := g₂)).map Prod.fst
      have := p.nodup_iff.mp ng
      exact ⟨(List.nodup_cons.mp this).2, (List.nodup_cons.mp this).1⟩
    obtain ⟨a, b⟩ := sum_keys fs (g₁ ++ g₂) nf.2 ng'.1 fun l x hx => by
      obtain ⟨y, hy, w⟩ := h l x (List.mem_cons_of_mem _ hx)
      refine ⟨y, ?_, w⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · rcases List.mem_cons.mp hy with e | hy
        · cases e; exact absurd (List.mem_map.mpr ⟨_, hx, rfl⟩) nf.1
        · exact List.mem_append_right _ hy
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at a b ⊢
    refine ⟨by omega, fun hle l y hy => ?_⟩
    have hy : (l, y) = (l₀, y₀) ∨ (l, y) ∈ g₁ ++ g₂ := by
      rcases List.mem_append.mp hy with hy | hy
      · exact .inr (List.mem_append_left _ hy)
      · rcases List.mem_cons.mp hy with e | hy
        · exact .inl e
        · exact .inr (List.mem_append_right _ hy)
    rcases hy with e | hy
    · cases e; exact ⟨x₀, List.mem_cons_self .., by omega⟩
    · obtain ⟨x, hx, w⟩ := b (by omega) l y hy; exact ⟨x, List.mem_cons_of_mem _ hx, w⟩

/-- A part is no larger, and one as large is the whole. -/
theorem Thin.wt {a c : Sig2} (h : Thin a c) : a.wt ≤ c.wt ∧ (c.wt ≤ a.wt → Thin c a) := by
  induction h with
  | val => exact ⟨Nat.le_refl _, fun _ => .val⟩
  | typ => exact ⟨Nat.le_refl _, fun _ => .typ⟩
  | fct _ _ h₁ h₂ =>
    simp only [Sig2.wt, ASig2.wt]
    exact ⟨by omega, fun _ => .fct (h₁.2 (by omega)) (h₂.2 (by omega))⟩
  | @str r r' n n' hl hf ht ih =>
    obtain ⟨a, b⟩ := sum_keys r.fields r'.fields n n' fun l x hx => by
      obtain ⟨y, hy⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨x, hx⟩))
      exact ⟨y, hy, (ih l x y hx hy).1⟩
    have t : (r.tailVar.elim 0 fun _ => 1) ≤ r'.tailVar.elim 0 (fun _ => 1) := by
      cases e : r.tailVar with
      | none => simp
      | some π => rw [ht π e]; simp
    simp only [Sig2.wt, Row2.wt_eq]
    refine ⟨by omega, fun hle => ?_⟩
    have b := b (by omega)
    refine .str n' n (fun l h => ?_) (fun l y x hy hx => ?_) fun π e => ?_
    · obtain ⟨y, hy⟩ := mem_labels.mp h
      obtain ⟨x, hx, -⟩ := b l y hy; exact mem_labels.mpr ⟨x, hx⟩
    · obtain ⟨x', hx', w⟩ := b l y hy
      exact (ih l x y hx hy).2 (mem_uniq n hx hx' ▸ w)
    · cases e' : r.tailVar with
      | none => rw [e, e'] at t hle; simp only [Option.elim] at t hle; omega
      | some π' => rw [← ht π' e', e]

/-! ## Substituted rows -/

/-- `t` has some of the fields of `t'`. -/
def RThin (t t' : Tail2) : Prop := Thin (.str (.tail t)) (.str (.tail t'))

theorem tail_fields (t : Tail2) : (Row2.tail t).fields = t.fields := by cases t <;> rfl
theorem tail_tailVar (t : Tail2) : (Row2.tail t).tailVar = t.tailVar := by cases t <;> rfl

theorem RThin_iff {t t' : Tail2} : RThin t t' ↔ t.labels.Nodup ∧ t'.labels.Nodup ∧ (∀ l ∈ t.labels, l ∈ t'.labels) ∧
    (∀ l x y, (l, x) ∈ t.fields → (l, y) ∈ t'.fields → Thin x y) ∧
    ∀ π, t.tailVar = some π → t'.tailVar = some π := by
  constructor
  · intro h; cases h with | str a b c d e => exact ⟨a, b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact .str a b c d e

/-- The rows in place of the unknown ones. -/
abbrev Subst2.rows (n : Nat) (ts : Nat → Ty) (rs : Rows) : Subst2 := Subst2.inst n 0 ts rs

section Rounds
variable {n : Nat} {ts : Nat → Ty}

theorem subst_field {rs : Rows} {r : Row2} {l : Label} {x : Sig2} :
    (l, x) ∈ (r.subst (Subst2.rows n ts rs)).fields ↔ (∃ c, (l, c) ∈ r.fields ∧ x = c.subst (Subst2.rows n ts rs)) ∨
      ∃ j, r.tailVar = some j ∧ j < n ∧ (l, x) ∈ (rs j).fields := by
  rw [Row2.subst_fields, List.mem_append]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ?_
  · obtain ⟨q, hq, e⟩ := List.mem_map.mp h; cases e; exact ⟨_, hq, rfl⟩
  · obtain ⟨c, hc, rfl⟩ := h; exact List.mem_map.mpr ⟨_, hc, rfl⟩
  · cases ht : r.tailVar with
    | none => simp
    | some j =>
      by_cases hj : j < n
      · simp [Subst2.rows, Subst2.inst, hj]
      · simp [Subst2.rows, Subst2.inst, hj, Tail2.fields]

theorem subst_tail {rs : Rows} {r : Row2} {π : Nat} : (r.subst (Subst2.rows n ts rs)).tailVar = some π ↔
    ∃ j, r.tailVar = some j ∧ ((j < n ∧ (rs j).tailVar = some π) ∨ (n ≤ j ∧ π = j - n)) := by
  rw [Row2.subst_tailVar]
  cases ht : r.tailVar with
  | none => simp
  | some j =>
    by_cases hj : j < n
    · simp [Subst2.rows, Subst2.inst, hj, show ¬ n ≤ j by omega]
    · simp [Subst2.rows, Subst2.inst, hj, Tail2.tailVar, show n ≤ j by omega, eq_comm]

/-- A record with rows put in has distinct labels: those of the row are not among its own. -/
theorem disj {rs : Rows} {r : Row2} (h : (r.subst (Subst2.rows n ts rs)).labels.Nodup) {j : Nat} (ht : r.tailVar = some j)
    (hj : j < n) : (rs j).labels.Nodup ∧ ∀ l ∈ r.labels, l ∉ (rs j).labels := by
  have e : (r.subst (Subst2.rows n ts rs)).labels = r.labels ++ (rs j).labels := by
    simp only [Row2.labels, Row2.subst_fields, ht, List.map_append, List.map_map, Tail2.labels, Subst2.rows, Subst2.inst,
      hj, ite_true]
    rfl
  rw [e, List.nodup_append] at h
  exact ⟨h.2.1, fun l h₁ h₂ => h.2.2 l h₁ l h₂ rfl⟩

theorem fct_rows {s t : Sig2} {rs : Rows} : (Sig2.fct [] s (.ex [] t)).subst (Subst2.rows n ts rs) =
    .fct [] (s.subst (Subst2.rows n ts rs)) (.ex [] (t.subst (Subst2.rows n ts rs))) := fct_subst0 _ _ _

theorem Mono.fct_inv {s t : Sig2} (h : (Sig2.fct [] s (.ex [] t)).Mono) : s.Mono ∧ t.Mono := by
  cases h with | fct a b => exact ⟨a, b⟩
theorem Mono.str_inv {r : Row2} (h : (Sig2.str r).Mono) : r.labels.Nodup ∧ ∀ l x, (l, x) ∈ r.fields → x.Mono := by
  cases h with | str a b => exact ⟨a, fun l x h => b _ h⟩

theorem subst_labels_nodup {rs : Rows} {r : Row2} (nr : r.labels.Nodup)
    (h : ∀ j, r.tailVar = some j → j < n → (rs j).labels.Nodup ∧ ∀ l ∈ r.labels, l ∉ (rs j).labels) :
    (r.subst (Subst2.rows n ts rs)).labels.Nodup := by
  cases ht : r.tailVar with
  | none =>
    have : (r.subst (Subst2.rows n ts rs)).labels = r.labels := by
      simp only [Row2.labels, Row2.subst_fields, ht, List.append_nil, List.map_map]; rfl
    rwa [this]
  | some j =>
    by_cases hj : j < n
    · have e : (r.subst (Subst2.rows n ts rs)).labels = r.labels ++ (rs j).labels := by
        simp only [Row2.labels, Row2.subst_fields, ht, List.map_append, List.map_map, Tail2.labels, Subst2.rows,
          Subst2.inst, hj, ite_true]
        rfl
      obtain ⟨a, b⟩ := h j ht hj
      rw [e, List.nodup_append]
      exact ⟨nr, a, fun l h₁ l' h₂ e => b l h₁ (e ▸ h₂)⟩
    · have : (r.subst (Subst2.rows n ts rs)).labels = r.labels := by
        simp only [Row2.labels, Row2.subst_fields, ht, Subst2.rows, Subst2.inst, hj, ite_false, Tail2.fields,
          List.append_nil, List.map_map]
        rfl
      rwa [this]

theorem subst_thin {rs rs' : Rows} (h : ∀ j < n, RThin (rs j) (rs' j)) {a : Sig2} (ma : a.Mono) :
    (a.subst (Subst2.rows n ts rs')).Mono → Thin (a.subst (Subst2.rows n ts rs)) (a.subst (Subst2.rows n ts rs')) := by
  induction ma with
  | val => exact fun _ => .val
  | typ => exact fun _ => .typ
  | fct _ _ h₁ h₂ =>
    rw [fct_rows, fct_rows]
    exact fun m => .fct (h₁ (Mono.fct_inv m).1) (h₂ (Mono.fct_inv m).2)
  | @str r nr _ ih =>
    intro m
    obtain ⟨nd, fm⟩ := Mono.str_inv (r := r.subst _) m
    refine Thin.str (r := r.subst _) (r' := r.subst _) (subst_labels_nodup nr fun j ht hj => ?_) nd (fun l hl => ?_)
      (fun l x y hx hy => ?_) fun π e => ?_
    · obtain ⟨a, b, c, -⟩ := RThin_iff.mp (h j hj)
      exact ⟨a, fun l h₁ h₂ => (disj nd ht hj).2 l h₁ (c l h₂)⟩
    · obtain ⟨x, hx⟩ := mem_labels.mp hl
      rcases subst_field.mp hx with ⟨c, hc, -⟩ | ⟨j, ht, hj, hx⟩
      · exact mem_labels.mpr ⟨_, subst_field.mpr (.inl ⟨c, hc, rfl⟩)⟩
      · obtain ⟨y, hy⟩ := List.mem_map.mp ((RThin_iff.mp (h j hj)).2.2.1 l (List.mem_map.mpr ⟨_, hx, rfl⟩))
        obtain ⟨hy, rfl⟩ := hy
        exact mem_labels.mpr ⟨_, subst_field.mpr (.inr ⟨j, ht, hj, hy⟩)⟩
    · rcases subst_field.mp hx with ⟨c, hc, rfl⟩ | ⟨j, ht, hj, hx⟩
      · have hy' := Row2.mem_subst_fields (σ := Subst2.rows n ts rs') hc
        cases mem_uniq nd hy hy'
        exact ih _ hc (fm l _ hy)
      · obtain ⟨-, -, c, d, -⟩ := RThin_iff.mp (h j hj)
        obtain ⟨⟨l', y'⟩, hy', e⟩ := List.mem_map.mp (c l (List.mem_map.mpr ⟨_, hx, rfl⟩))
        simp only at e; subst e
        cases mem_uniq nd hy (subst_field.mpr (.inr ⟨j, ht, hj, hy'⟩))
        exact d _ x y hx hy'
    · obtain ⟨j, ht, e | e⟩ := subst_tail.mp e
      · exact subst_tail.mpr ⟨j, ht, .inl ⟨e.1, (RThin_iff.mp (h j e.1)).2.2.2.2 π e.2⟩⟩
      · exact subst_tail.mpr ⟨j, ht, .inr e⟩

/-! ## Pairs of records met -/

/-- `a ≤ b`, or `b ≤ a`. -/
def RelS (p : Bool) (a b : Sig2) : Prop := Sup p a b ∧ Sup (!p) b a

theorem RelS.le {a b : Sig2} (h : RelS true a b) : Le a b := h
theorem RelS.ge {a b : Sig2} (h : RelS false a b) : Le b a := ⟨h.2, h.1⟩

theorem RelS.fct_inv {p s s' t t'} (h : RelS p (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t'))) :
    RelS (!p) s s' ∧ RelS p t t' := ⟨⟨h.1.fct_inv.1, h.2.fct_inv.1⟩, h.1.fct_inv.2, h.2.fct_inv.2⟩

theorem RelS.str_inv {p} {r r' : Row2} (h : RelS p (.str r) (.str r')) {l x y} (hx : (l, x) ∈ r.fields)
    (hy : (l, y) ∈ r'.fields) : RelS p x y := by
  obtain ⟨h₁, h₂⟩ := h
  cases h₁ with | str _ a => cases h₂ with | str _ b => exact ⟨a l x y hx hy, b l y x hy hx⟩

/-- More on the other side: the same pairs of records are met, with more in them. -/
theorem rch_thin : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → ∀ {b' : Sig2}, Thin b b' →
    ∃ r₂, Rch a b' e r r₂ ∧ Thin (.str r') (.str r₂) := by
  intro a b e r r' h
  induction h with
  | here => intro b' t; cases t with | str a b c d e => exact ⟨_, .here, .str a b c d e⟩
  | field hl hb _ ih =>
    intro b' t
    cases t with | str _ _ c d _ =>
    obtain ⟨y, hy⟩ := mem_labels.mp (c _ (mem_labels.mpr ⟨_, hb⟩))
    obtain ⟨r₂, h, t⟩ := ih (d _ _ _ hb hy)
    exact ⟨r₂, .field hl hy h, t⟩
  | dom _ ih =>
    intro b' t; cases t with | fct a _ => obtain ⟨r₂, h, t⟩ := ih a; exact ⟨r₂, .dom h, t⟩
  | cod _ ih =>
    intro b' t; cases t with | fct _ a => obtain ⟨r₂, h, t⟩ := ih a; exact ⟨r₂, .cod h, t⟩

/-- A solution holds at each pair met. -/
theorem rch_sol {rT : Rows} : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → ∀ {p : Bool},
    RelS p (a.subst (Subst2.rows n ts rT)) b → (a.subst (Subst2.rows n ts rT)).Mono →
    RelS (p != e) (.str (r.subst (Subst2.rows n ts rT))) (.str r') ∧ (Sig2.str (r.subst (Subst2.rows n ts rT))).Mono := by
  intro a b e r r' h
  induction h with
  | here => intro p h m; exact ⟨by rw [show (p != false) = p by cases p <;> rfl]; exact h, m⟩
  | @field r₀ r₀' r r' l a b e hl hb _ ih =>
    intro p h m
    have hm := Row2.mem_subst_fields (σ := Subst2.rows n ts rT) (List.mem_of_lookup hl)
    exact ih (RelS.str_inv (r := r₀.subst _) h hm hb) ((Mono.str_inv (r := r₀.subst _) m).2 _ _ hm)
  | @dom s t s' t' e r r' _ ih =>
    intro p h m
    rw [fct_rows] at h m
    rw [show (p != !e) = ((!p) != e) by cases p <;> cases e <;> rfl]
    exact ih h.fct_inv.1 (Mono.fct_inv m).1
  | @cod s t s' t' e r r' _ ih =>
    intro p h m
    rw [fct_rows] at h m
    exact ih h.fct_inv.2 (Mono.fct_inv m).2

/-- **Walking.** If the rows supply what is asked of them at each pair of records met, then `a` does. `a₀` is `a` with
rows that do. -/
theorem walk {rs rT : Rows} {a : Sig2} (ma : a.Mono) : ∀ {p : Bool} {b b' : Sig2}, Thin b b' →
    RelS p (a.subst (Subst2.rows n ts rT)) b' → (a.subst (Subst2.rows n ts rT)).Mono →
    (∀ j < n, RThin (rs j) (rT j)) →
    (∀ e r r', Rch a b e r r' → ∀ j, r.tailVar = some j → j < n →
      ((p != e) = true → (∀ l U, (l, U) ∈ r'.fields → l ∉ r.labels → ∃ V, (l, V) ∈ (rs j).fields ∧ Sup true V U) ∧
        ∀ π, r'.tailVar = some π → (rs j).tailVar = some π) ∧
      ((p != e) = false → ∀ l V A, (l, V) ∈ (rs j).fields → (l, A) ∈ r'.fields → Sup false V A)) →
    Sup p (a.subst (Subst2.rows n ts rs)) b := by
  induction ma with
  | val => intro p b b' tb h _ _ _; obtain ⟨h, -⟩ := h; cases h; cases tb; exact .val
  | typ => intro p b b' tb h _ _ _; obtain ⟨h, -⟩ := h; cases h; cases tb; exact .typ
  | @fct s t _ _ ih₁ ih₂ =>
    intro p b b' tb h m hr hc
    rw [fct_rows] at h m ⊢
    obtain ⟨h', -⟩ := id h
    cases h' with | fct => cases tb with | fct a₁ a₂ =>
    refine .fct (ih₁ a₁ h.fct_inv.1 (Mono.fct_inv m).1 hr fun e r r' hR j ht hj => ?_)
      (ih₂ a₂ h.fct_inv.2 (Mono.fct_inv m).2 hr fun e r r' hR j ht hj => hc _ _ _ (.cod hR) j ht hj)
    have := hc _ _ _ (.dom hR) j ht hj
    rwa [show (p != !e) = ((!p) != e) by cases p <;> cases e <;> rfl] at this
  | @str r nr _ ih =>
    intro p b b' tb h m hr hc
    obtain ⟨nd, fm⟩ := Mono.str_inv (r := r.subst _) m
    obtain ⟨h', -⟩ := id h
    generalize hq : (Sig2.str r).subst (Subst2.rows n ts rT) = q at h'
    cases h' with
    | val | typ | fct => cases hq
    | @str _ q r'' sup _ =>
    have hq : r.subst (Subst2.rows n ts rT) = q := Sig2.str.inj hq
    subst hq
    cases tb with
    | @str r' _ nb _ hl hf ht' =>
    refine Sup.str (r := r.subst _) (fun e => ?_) fun l x y hx hy => ?_
    · subst e
      refine ⟨fun l hlb => ?_, fun π e => ?_⟩
      · obtain ⟨U, hU⟩ := mem_labels.mp hlb
        by_cases hin : l ∈ r.labels
        · obtain ⟨c, hcm⟩ := mem_labels.mp hin
          exact mem_labels.mpr ⟨_, subst_field.mpr (.inl ⟨c, hcm, rfl⟩)⟩
        · obtain ⟨z, hz⟩ := mem_labels.mp ((sup rfl).1 l (hl l hlb))
          rcases subst_field.mp hz with ⟨c, hcm, -⟩ | ⟨j, ht, hj, -⟩
          · exact absurd (mem_labels.mpr ⟨c, hcm⟩) hin
          · obtain ⟨V, hV, -⟩ := ((hc _ _ _ .here j ht hj).1 rfl).1 l U hU hin
            exact mem_labels.mpr ⟨V, subst_field.mpr (.inr ⟨j, ht, hj, hV⟩)⟩
      · obtain ⟨j, ht, ⟨hj, -⟩ | h⟩ := subst_tail.mp ((sup rfl).2 π (ht' π e))
        · exact subst_tail.mpr ⟨j, ht, .inl ⟨hj, ((hc _ _ _ .here j ht hj).1 rfl).2 π e⟩⟩
        · exact subst_tail.mpr ⟨j, ht, .inr h⟩
    · obtain ⟨y', hy'⟩ := mem_labels.mp (hl l (mem_labels.mpr ⟨_, hy⟩))
      rcases subst_field.mp hx with ⟨c, hcm, rfl⟩ | ⟨j, ht, hj, hx⟩
      · have hT := subst_field (n := n) (ts := ts) (rs := rT) |>.mpr (.inl ⟨c, hcm, rfl⟩)
        exact ih _ hcm (hf l y y' hy hy') (RelS.str_inv (r := r.subst _) h hT hy') (fm l _ hT) hr
          fun e r₁ r₁' hR j ht hj => hc _ _ _ (.field (lookup_of_mem_nodupL nr hcm) hy hR) j ht hj
      · have hn : l ∉ r.labels := fun hin =>
          (disj nd ht hj).2 l hin ((RThin_iff.mp (hr j hj)).2.2.1 l (List.mem_map.mpr ⟨_, hx, rfl⟩))
        have H := hc _ _ _ .here j ht hj
        cases p with
        | false => exact H.2 rfl l x y hx hy
        | true =>
          obtain ⟨V, hV, d⟩ := (H.1 rfl).1 l y hy hn
          have nj := (RThin_iff.mp (hr j hj)).1
          exact Tail2.mem_unique nj hx hV ▸ d

/-! ## One round -/

/-- Rows `rT` solve the constraints, without binders anywhere. -/
structure Sol (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (rT : Rows) : Prop where
  open₁ : ∀ c ∈ cs, c.1.Mono ∧ c.2.Mono
  mono : ∀ c ∈ cs, (c.1.subst (Subst2.rows n ts rT)).Mono ∧ (c.2.subst (Subst2.rows n ts rT)).Mono
  le : ∀ c ∈ cs, Le (c.1.subst (Subst2.rows n ts rT)) (c.2.subst (Subst2.rows n ts rT))
  nodup : ∀ j < n, RThin (rT j) (rT j)

/-- `U` is a bound of the field `l` of row `j`: an upper one (`q = true`) or a lower one. -/
def Bd (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (rs : Rows) (q : Bool) (j : Nat) (l : Label) (U : Sig2) : Prop :=
  ∃ c ∈ consAt n ts cs rs, ∃ e r r', Rch c.1 c.2.1 e r r' ∧ (c.2.2 != e) = q ∧ r.tailVar = some j ∧
    (l, U) ∈ r'.fields ∧ l ∉ r.labels
def BdT (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (rs : Rows) (j π : Nat) : Prop :=
  ∃ c ∈ consAt n ts cs rs, ∃ e r r', Rch c.1 c.2.1 e r r' ∧ (c.2.2 != e) = true ∧ r.tailVar = some j ∧
    r'.tailVar = some π

variable {cs : List (Sig2 × Sig2)} {rT : Rows}

theorem mem_consAt {rs : Rows} {c : Con} (h : c ∈ consAt n ts cs rs) : ∃ d ∈ cs,
    c = (d.1, d.2.subst (Subst2.rows n ts rs), true) ∨ c = (d.2, d.1.subst (Subst2.rows n ts rs), false) := by
  obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact ⟨d, hd, h⟩

/-- A constraint seen with the current rows, next to the same one with the rows of the solution. -/
theorem con_sol (S : Sol n ts cs rT) {rs : Rows} (hr : ∀ j < n, RThin (rs j) (rT j)) {c : Con}
    (h : c ∈ consAt n ts cs rs) : c.1.Mono ∧ c.2.1.Mono ∧ (c.1.subst (Subst2.rows n ts rT)).Mono ∧
      ∃ b', Thin c.2.1 b' ∧ RelS c.2.2 (c.1.subst (Subst2.rows n ts rT)) b' := by
  obtain ⟨d, hd, rfl | rfl⟩ := mem_consAt h
  · have t := subst_thin (ts := ts) hr (S.open₁ d hd).2 (S.mono d hd).2
    exact ⟨(S.open₁ d hd).1, t.mono, (S.mono d hd).1, _, t, S.le d hd⟩
  · have t := subst_thin (ts := ts) hr (S.open₁ d hd).1 (S.mono d hd).1
    exact ⟨(S.open₁ d hd).2, t.mono, (S.mono d hd).2, _, t, (S.le d hd).2, (S.le d hd).1⟩

/-- A bound found with fewer rows is found with more. -/
theorem Bd.thin {rs rs' : Rows} (hr : ∀ j < n, RThin (rs j) (rs' j))
    (hm : ∀ c ∈ cs, (c.1.subst (Subst2.rows n ts rs')).Mono ∧ (c.2.subst (Subst2.rows n ts rs')).Mono)
    (ho : ∀ c ∈ cs, c.1.Mono ∧ c.2.Mono) {q j l U}
    (h : Bd n ts cs rs q j l U) : ∃ U', Bd n ts cs rs' q j l U' ∧ Thin U U' := by
  obtain ⟨c, hc, e, r, r', hR, hq, ht, hU, hn⟩ := h
  have : ∃ b', (c.1, b', c.2.2) ∈ consAt n ts cs rs' ∧ Thin c.2.1 b' := by
    obtain ⟨d, hd, rfl | rfl⟩ := mem_consAt hc
    · exact ⟨_, List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_self ..⟩, subst_thin hr (ho d hd).2 (hm d hd).2⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
        subst_thin hr (ho d hd).1 (hm d hd).1⟩
  obtain ⟨b', hb', tb⟩ := this
  obtain ⟨r₂, hR', t⟩ := rch_thin hR tb
  cases t with | str _ _ a b _ =>
  obtain ⟨U', hU'⟩ := mem_labels.mp (a l (mem_labels.mpr ⟨_, hU⟩))
  exact ⟨U', ⟨_, hb', e, r, r₂, hR', hq, ht, hU', hn⟩, b l U U' hU hU'⟩

theorem BdT.thin {rs rs' : Rows} (hr : ∀ j < n, RThin (rs j) (rs' j))
    (hm : ∀ c ∈ cs, (c.1.subst (Subst2.rows n ts rs')).Mono ∧ (c.2.subst (Subst2.rows n ts rs')).Mono)
    (ho : ∀ c ∈ cs, c.1.Mono ∧ c.2.Mono) {j π}
    (h : BdT n ts cs rs j π) : BdT n ts cs rs' j π := by
  obtain ⟨c, hc, e, r, r', hR, hq, ht, hU⟩ := h
  have : ∃ b', (c.1, b', c.2.2) ∈ consAt n ts cs rs' ∧ Thin c.2.1 b' := by
    obtain ⟨d, hd, rfl | rfl⟩ := mem_consAt hc
    · exact ⟨_, List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_self ..⟩, subst_thin hr (ho d hd).2 (hm d hd).2⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
        subst_thin hr (ho d hd).1 (hm d hd).1⟩
  obtain ⟨b', hb', tb⟩ := this
  obtain ⟨r₂, hR', t⟩ := rch_thin hR tb
  cases t with | str _ _ _ _ a =>
  exact ⟨_, hb', e, r, r₂, hR', hq, ht, a π hU⟩

/-- The rows of a solution satisfy the bounds. -/
theorem bd_sol (S : Sol n ts cs rT) {rs : Rows} (hr : ∀ j < n, RThin (rs j) (rT j)) {j : Nat} (hj : j < n) :
    (∀ l U, Bd n ts cs rs true j l U → ∃ c, (l, c) ∈ (rT j).fields ∧ ∃ U', Thin U U' ∧ Le c U') ∧
    (∀ l U c, Bd n ts cs rs false j l U → (l, c) ∈ (rT j).fields → ∃ U', Thin U U' ∧ Le U' c) ∧
    ∀ π, BdT n ts cs rs j π → (rT j).tailVar = some π := by
  have at_ : ∀ {c : Con}, c ∈ consAt n ts cs rs → ∀ {e r r'}, Rch c.1 c.2.1 e r r' → ∃ r₂, Thin (.str r') (.str r₂) ∧
      RelS (c.2.2 != e) (.str (r.subst (Subst2.rows n ts rT))) (.str r₂) := fun {c} hc {e r r'} hR => by
    obtain ⟨-, -, m, b', t, h⟩ := con_sol S hr hc
    obtain ⟨r₂, hR', t'⟩ := rch_thin hR t
    exact ⟨r₂, t', (rch_sol hR' h m).1⟩
  refine ⟨fun l U h => ?_, fun l U c h hc' => ?_, fun π h => ?_⟩
  · obtain ⟨c, hc, e, r, r', hR, hq, ht, hU, hn⟩ := h
    obtain ⟨r₂, t, h⟩ := at_ hc hR
    rw [hq] at h
    cases t with | str _ _ a b _ =>
    obtain ⟨U', hU'⟩ := mem_labels.mp (a l (mem_labels.mpr ⟨_, hU⟩))
    obtain ⟨x, hx⟩ := mem_labels.mp (Le.str_inv (r := r.subst _) h.le |>.1 l (mem_labels.mpr ⟨_, hU'⟩))
    rcases subst_field.mp hx with ⟨y, hy, -⟩ | ⟨j', ht', -, hx'⟩
    · exact absurd (mem_labels.mpr ⟨y, hy⟩) hn
    · rw [ht] at ht'; cases ht'
      exact ⟨x, hx', U', b l U U' hU hU', RelS.str_inv (r := r.subst _) h hx hU' |>.le⟩
  · obtain ⟨d, hd, e, r, r', hR, hq, ht, hU, hn⟩ := h
    obtain ⟨r₂, t, h⟩ := at_ hd hR
    rw [hq] at h
    cases t with | str _ _ a b _ =>
    obtain ⟨U', hU'⟩ := mem_labels.mp (a l (mem_labels.mpr ⟨_, hU⟩))
    exact ⟨U', b l U U' hU hU', RelS.str_inv (r := r.subst _) h (subst_field.mpr (.inr ⟨j, ht, hj, hc'⟩)) hU' |>.ge⟩
  · obtain ⟨d, hd, e, r, r', hR, hq, ht, hU⟩ := h
    obtain ⟨r₂, t, h⟩ := at_ hd hR
    rw [hq] at h
    cases t with | str _ _ _ _ a =>
    obtain ⟨j', ht', e | e⟩ := subst_tail.mp (Le.str_inv (r := r.subst _) h.le |>.2.1 π (a π hU))
    · rw [ht] at ht'; cases ht'; exact e.2
    · rw [ht] at ht'; cases ht'; omega

theorem le_sum_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | y :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_mem h; omega

/-- What is collected are the bounds. -/
theorem collected (S : Sol n ts cs rT) {rs : Rows} (hr : ∀ j < n, RThin (rs j) (rT j)) (flip : Bool) {j : Nat} (hj : j < n) :
    (∀ l U, (j, l, U) ∈ (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) flip
      ((consAt n ts cs rs).map Con.prob)).1 ↔ Bd n ts cs rs (!flip) j l U) ∧
    ((flip = false) → ∀ π, (j, π) ∈ (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) flip
      ((consAt n ts cs rs).map Con.prob)).2 ↔ BdT n ts cs rs j π) := by
  obtain ⟨f, hf, fuel⟩ : ∃ f, probFuel ((consAt n ts cs rs).map Con.prob) = f + 1 ∧
      ∀ c ∈ consAt n ts cs rs, c.1.ssz < f := by
    refine ⟨_, rfl, fun c hc => ?_⟩
    have := le_sum_mem (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩ :
      (Con.prob c).1.ssz ∈ ((consAt n ts cs rs).map Con.prob).map fun p => p.1.ssz)
    simp only [Con.prob, ASig2.ssz] at this ⊢
    omega
  rw [hf]
  have fl : ∀ (p e : Bool), ((!(p != flip)) = e) ↔ ((p != e) = !flip) := by
    intro p e; cases p <;> cases flip <;> cases e <;> simp
  have fl' : ∀ (p : Bool), (p != !(p != flip)) = !flip := by intro p; cases p <;> cases flip <;> rfl
  refine ⟨fun l U => ((mem_collectAll _).1 _).trans ⟨?_, ?_⟩, fun hfl π => ((mem_collectAll _).2 _).trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨ma, mb, -⟩ := con_sol S hr hc
    obtain ⟨r, r', hR, ht, -, hU, hn⟩ := (collect_sound n f _ _ _ ma mb).1 _ h
    exact ⟨c, hc, _, r, r', hR, fl' _, ht, hU, hn⟩
  · rintro ⟨c, hc, e, r, r', hR, hq, ht, hU, hn⟩
    have := (collect_complete n hR f (fuel c hc) j ht hj).1 _ hU hn
    rw [← (fl c.2.2 e).mpr hq, Bool.not_not] at this
    exact ⟨c, hc, this⟩
  · rintro ⟨c, hc, h⟩
    obtain ⟨ma, mb, -⟩ := con_sol S hr hc
    obtain ⟨r, r', hR, ht, -, hU⟩ := (collect_sound n f _ _ _ ma mb).2 _ h
    exact ⟨c, hc, _, r, r', hR, by rw [fl' _, hfl]; rfl, ht, hU⟩
  · rintro ⟨c, hc, e, r, r', hR, hq, ht, hU⟩
    have := (collect_complete n hR f (fuel c hc) j ht hj).2 _ hU
    rw [← (fl c.2.2 e).mpr (by rw [hq, hfl]; rfl), Bool.not_not] at this
    exact ⟨c, hc, this⟩

/-- What a round computes for row `j`. -/
structure Stepped (n : Nat) (ts : Nat → Ty) (cs : List (Sig2 × Sig2)) (rs : Rows) (j : Nat) (t : Tail2) : Prop where
  nodup : t.labels.Nodup
  has : ∀ l U, Bd n ts cs rs true j l U → l ∈ t.labels
  val : ∀ l x, (l, x) ∈ t.fields → ∃ as bs, x = lst as bs ∧ bs ≠ [] ∧ (∀ U, U ∈ as ↔ Bd n ts cs rs false j l U) ∧
    ∀ U, U ∈ bs ↔ Bd n ts cs rs true j l U
  tail : ∀ π, t.tailVar = some π ↔ BdT n ts cs rs j π

theorem mapM_range {g : Nat → Option Tail2} (h : ∀ j < n, ∃ t, g j = some t) :
    ∃ l, (List.range n).mapM g = some l ∧ l.length = n ∧ ∀ j < n, g j = some (ofList l j) := by
  have go : ∀ L : List Nat, (∀ j ∈ L, j < n) → L.mapM g = some (L.map fun j => (g j).getD (.nest .nil)) := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j L ih =>
      intro hL
      obtain ⟨t, ht⟩ := h j (hL j (List.mem_cons_self ..))
      rw [List.mapM_cons, ht, ih fun i hi => hL i (List.mem_cons_of_mem _ hi)]
      simp [ht]
  refine ⟨_, go _ fun j hj => List.mem_range.mp hj, by simp, fun j hj => ?_⟩
  obtain ⟨t, ht⟩ := h j hj
  simp [ofList, List.getD, hj, ht]

theorem rowStep_ok (S : Sol n ts cs rT) {rs : Rows} (hr : ∀ j < n, RThin (rs j) (rT j)) :
    ∃ l, rowStep n ts cs rs = some l ∧ l.length = n ∧ ∀ j < n, Stepped n ts cs rs j (ofList l j) := by
  have each : ∀ j < n, ∃ t, rowOf (fun l => some (lst
        (boundsOf (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) true ((consAt n ts cs rs).map Con.prob)) j l)
        (boundsOf (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) false ((consAt n ts cs rs).map Con.prob)) j l))) j
      (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) false ((consAt n ts cs rs).map Con.prob)) = some t ∧
      Stepped n ts cs rs j t := fun j hj => by
    have U := collected S hr false hj
    have L := collected S hr true hj
    obtain ⟨fs, t, e, nd, hf, hl, ht⟩ := rowOf_spec (h := fun l => some (lst
        (boundsOf (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) true ((consAt n ts cs rs).map Con.prob)) j l)
        (boundsOf (collectAll n (probFuel ((consAt n ts cs rs).map Con.prob)) false ((consAt n ts cs rs).map Con.prob)) j l)))
      (fun l U _ => ⟨_, rfl⟩)
      fun π π' h h' => by
        have a := (bd_sol S hr hj).2.2 π ((U.2 rfl π).mp h)
        rw [(bd_sol S hr hj).2.2 π' ((U.2 rfl π').mp h')] at a; exact (Option.some.inj a).symm
    refine ⟨_, e, ⟨by simp only [Tail2.labels, Tail2.ofFlat_fields]; exact nd, fun l V h => ?_, fun l x hx => ?_, fun π => ?_⟩⟩
    · obtain ⟨G, hG⟩ := hl l V ((U.1 l V).mpr h)
      simp only [Tail2.labels, Tail2.ofFlat_fields]; exact List.mem_map.mpr ⟨_, hG, rfl⟩
    · rw [Tail2.ofFlat_fields] at hx
      obtain ⟨⟨V, hV⟩, e⟩ := hf _ hx
      exact ⟨_, _, (Option.some.inj e).symm, List.ne_nil_of_mem (mem_boundsOf.mpr hV),
        fun V => mem_boundsOf.trans (L.1 l V), fun V => mem_boundsOf.trans (U.1 l V)⟩
    · rw [Tail2.ofFlat_tailVar]; exact (ht π).trans (U.2 rfl π)
  obtain ⟨l, e, hl, h⟩ := mapM_range fun j hj => (each j hj).imp fun _ h => h.1
  refine ⟨l, e, hl, fun j hj => ?_⟩
  obtain ⟨t, e, h'⟩ := each j hj
  have := h j hj
  rw [e] at this
  exact Option.some.inj this ▸ h'

/-- The bounds of a field, next to the field of the solution. -/
theorem kin (S : Sol n ts cs rT) {rs : Rows} (hr : ∀ j < n, RThin (rs j) (rT j)) {j : Nat} (hj : j < n) {l : Label} {c : Sig2}
    (hc : (l, c) ∈ (rT j).fields) {as bs : List Sig2} (ha : ∀ U ∈ as, Bd n ts cs rs false j l U)
    (hb : ∀ U ∈ bs, Bd n ts cs rs true j l U) : Kin as bs c := by
  obtain ⟨h₁, h₂, -⟩ := bd_sol S hr hj
  refine ⟨fun a h => h₂ l a c (ha a h) hc, fun b h => ?_⟩
  obtain ⟨c', hc', h⟩ := h₁ l b (hb b h)
  rwa [Tail2.mem_unique (RThin_iff.mp (S.nodup j hj)).1 hc hc']

theorem Sol.fieldMono (S : Sol n ts cs rT) {j : Nat} (hj : j < n) {l c} (hc : (l, c) ∈ (rT j).fields) : c.Mono :=
  ((RThin_iff.mp (S.nodup j hj)).2.2.2.1 l c c hc hc).mono

/-- **A round stays inside every solution.** -/
theorem Stepped.thin (S : Sol n ts cs rT) {rs : Rows} (hr : ∀ j < n, RThin (rs j) (rT j)) {j : Nat} (hj : j < n) {t : Tail2}
    (h : Stepped n ts cs rs j t) : RThin t (rT j) := by
  refine RThin_iff.mpr ⟨h.nodup, (RThin_iff.mp (S.nodup j hj)).1, fun l hl => ?_, fun l x y hx hy => ?_, fun π e =>
    (bd_sol S hr hj).2.2 π ((h.tail π).mp e)⟩
  · obtain ⟨⟨l, x⟩, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨as, bs, -, hne, -, hb⟩ := h.val l x hx
    obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨c, hc, -⟩ := (bd_sol S hr hj).1 l b ((hb b).mp hb')
    exact List.mem_map.mpr ⟨_, hc, rfl⟩
  · obtain ⟨as, bs, rfl, hne, ha, hb⟩ := h.val l x hx
    exact (lst_ok _ (Nat.lt_succ_self _) (by simp [hne]) (S.fieldMono hj hy)
      (kin S hr hj hy (fun U h => (ha U).mp h) fun U h => (hb U).mp h)).1

/-- **Rounds only add.** -/
theorem Stepped.mono (S : Sol n ts cs rT) {rs rs' : Rows} (hs : ∀ j < n, RThin (rs j) (rs' j))
    (hr' : ∀ j < n, RThin (rs' j) (rT j)) {j : Nat} (hj : j < n) {t t' : Tail2}
    (h : Stepped n ts cs rs j t) (h' : Stepped n ts cs rs' j t') : RThin t t' := by
  have hm : ∀ c ∈ cs, (c.1.subst (Subst2.rows n ts rs')).Mono ∧ (c.2.subst (Subst2.rows n ts rs')).Mono := fun c hc =>
    ⟨(subst_thin hr' (S.open₁ c hc).1 (S.mono c hc).1).mono, (subst_thin hr' (S.open₁ c hc).2 (S.mono c hc).2).mono⟩
  refine RThin_iff.mpr ⟨h.nodup, h'.nodup, fun l hl => ?_, fun l x y hx hy => ?_, fun π e =>
    (h'.tail π).mpr (((h.tail π).mp e).thin hs hm S.open₁)⟩
  · obtain ⟨⟨l, x⟩, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨as, bs, -, hne, -, hb⟩ := h.val l x hx
    obtain ⟨b, hb'⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨b', hb', -⟩ := ((hb b).mp hb').thin hs hm S.open₁
    exact h'.has l b' hb'
  · obtain ⟨as, bs, rfl, hne, ha, hb⟩ := h.val l x hx
    obtain ⟨as', bs', rfl, hne', ha', hb'⟩ := h'.val l y hy
    obtain ⟨b, hbm⟩ := List.exists_mem_of_ne_nil _ hne'
    obtain ⟨c, hc, -⟩ := (bd_sol S hr' hj).1 l b ((hb' b).mp hbm)
    refine lst_mono _ (Nat.lt_succ_self _) (by simp [hne]) (S.fieldMono hj hc)
      (kin S hr' hj hc (fun U h => (ha' U).mp h) fun U h => (hb' U).mp h) (fun a h => ?_) fun a h => ?_
    · obtain ⟨U, hU, t⟩ := ((ha a).mp h).thin hs hm S.open₁; exact ⟨U, (ha' U).mpr hU, t⟩
    · obtain ⟨U, hU, t⟩ := ((hb a).mp h).thin hs hm S.open₁; exact ⟨U, (hb' U).mpr hU, t⟩

/-- **When nothing is added, the problem is solved.** `rs'` is the round after `rs`, and no larger. -/
theorem Stepped.solves (S : Sol n ts cs rT) {rs rs' : Rows} (hr : ∀ j < n, RThin (rs j) (rT j))
    (h : ∀ j < n, Stepped n ts cs rs j (rs' j)) (back : ∀ j < n, RThin (rs' j) (rs j)) :
    ∀ c ∈ cs, Le (c.1.subst (Subst2.rows n ts rs')) (c.2.subst (Subst2.rows n ts rs')) := by
  have hr' : ∀ j < n, RThin (rs' j) (rT j) := fun j hj => (h j hj).thin S hr hj
  have hm : ∀ c ∈ cs, (c.1.subst (Subst2.rows n ts rs)).Mono ∧ (c.2.subst (Subst2.rows n ts rs)).Mono := fun c hc =>
    ⟨(subst_thin hr (S.open₁ c hc).1 (S.mono c hc).1).mono, (subst_thin hr (S.open₁ c hc).2 (S.mono c hc).2).mono⟩
  -- each side of each constraint supplies what it must
  have one : ∀ c ∈ consAt n ts cs rs', Sup c.2.2 (c.1.subst (Subst2.rows n ts rs')) c.2.1 := fun c hc => by
    obtain ⟨ma, -, m, b', tb, hs⟩ := con_sol S hr' hc
    refine walk ma tb hs m hr' fun e r r' hR j ht hj => ⟨fun hq => ⟨fun l U hU hn => ?_, fun π e' => ?_⟩, fun hq l V A hV hA => ?_⟩
    · obtain ⟨U', hU', t⟩ := Bd.thin back hm S.open₁ (q := true) (j := j) (l := l) (U := U) ⟨c, hc, e, r, r', hR, hq, ht, hU, hn⟩
      obtain ⟨⟨l, V⟩, hV, rfl⟩ := List.mem_map.mp ((h j hj).has l U' hU')
      obtain ⟨as, bs, rfl, hne, ha, hb⟩ := (h j hj).val l V hV
      obtain ⟨y, hy, -⟩ := (bd_sol S hr hj).1 l U' hU'
      exact ⟨_, hV, ((lst_ok _ (Nat.lt_succ_self _) (by simp [hne]) (S.fieldMono hj hy)
        (kin S hr hj hy (fun U h => (ha U).mp h) fun U h => (hb U).mp h)).2.1 U' ((hb U').mpr hU')).thin t⟩
    · exact ((h j hj).tail π).mpr (BdT.thin back hm S.open₁ ⟨c, hc, e, r, r', hR, hq, ht, e'⟩)
    · have hn : l ∉ r.labels := fun hin => by
        have nd := (Mono.str_inv (r := r.subst _) (rch_sol (n := n) (ts := ts) (rch_thin hR tb).choose_spec.1 hs m).2).1
        exact (disj nd ht hj).2 l hin ((RThin_iff.mp (hr' j hj)).2.2.1 l (List.mem_map.mpr ⟨_, hV, rfl⟩))
      obtain ⟨U', hU', t⟩ := Bd.thin back hm S.open₁ (q := false) (j := j) (l := l) (U := A) ⟨c, hc, e, r, r', hR, hq, ht, hA, hn⟩
      obtain ⟨as, bs, rfl, hne, ha, hb⟩ := (h j hj).val l V hV
      obtain ⟨b, hbm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨y, hy, -⟩ := (bd_sol S hr hj).1 l b ((hb b).mp hbm)
      exact ((lst_ok _ (Nat.lt_succ_self _) (by simp [hne]) (S.fieldMono hj hy)
        (kin S hr hj hy (fun U h => (ha U).mp h) fun U h => (hb U).mp h)).2.2 U' ((ha U').mpr hU')).thin t
  exact fun c hc => ⟨one _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self ..⟩),
    one _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)⟩

/-! ## All rounds -/

theorem wts_eq (l : List Tail2) : wts l = ((List.range l.length).map fun j => (ofList l j).wt).sum := by
  have : l = (List.range l.length).map fun j => ofList l j := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂; simp [ofList, List.getD, h₁]
  have h := congrArg (fun l => (l.map Tail2.wt).sum) this
  simp only [List.map_map] at h
  exact h

theorem sum_range_le {f g : Nat → Nat} : ∀ (n : Nat), (∀ j < n, f j ≤ g j) →
    ((List.range n).map f).sum ≤ ((List.range n).map g).sum ∧
      (((List.range n).map g).sum ≤ ((List.range n).map f).sum → ∀ j < n, g j ≤ f j)
  | 0, _ => ⟨by simp, fun _ j h => by omega⟩
  | n + 1, h => by
    obtain ⟨a, b⟩ := sum_range_le n fun j hj => h j (by omega)
    have := h n (by omega)
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    refine ⟨by omega, fun hle j hj => ?_⟩
    by_cases e : j = n
    · subst e; omega
    · exact b (by omega) j (by omega)

theorem RThin.wt {t t' : Tail2} (h : RThin t t') : t.wt ≤ t'.wt ∧ (t'.wt ≤ t.wt → RThin t' t) := by
  have := Thin.wt h
  simp only [Sig2.wt, Row2.wt] at this
  exact ⟨by omega, fun h => this.2 (by omega)⟩

/-- The size of the rows `rs`. -/
def total (n : Nat) (rs : Rows) : Nat := ((List.range n).map fun j => (rs j).wt).sum

/-- **The least rows are found**, if some rows of size at most `cap` solve the constraints: they solve them, and are
part of any such solution. -/
theorem solveLeast_ok (S : Sol n ts cs rT) {cap : Nat} (hcap : total n rT ≤ cap) :
    ∃ l, solveLeast n ts cs cap = some l ∧ l.length = n ∧ (∀ j < n, RThin (ofList l j) (rT j)) ∧
      ∀ c ∈ cs, Le (c.1.subst (Subst2.rows n ts (ofList l))) (c.2.subst (Subst2.rows n ts (ofList l))) := by
  have go : ∀ (f : Nat) (l : List Tail2), l.length = n → cap < f + wts l → (∀ j < n, RThin (ofList l j) (rT j)) →
      (∀ l', rowStep n ts cs (ofList l) = some l' → ∀ j < n, RThin (ofList l j) (ofList l' j)) →
      ∃ l', rounds n ts cs cap f l = some l' ∧ l'.length = n ∧ (∀ j < n, RThin (ofList l' j) (rT j)) ∧
        ∀ c ∈ cs, Le (c.1.subst (Subst2.rows n ts (ofList l'))) (c.2.subst (Subst2.rows n ts (ofList l'))) := by
    intro f
    induction f with
    | zero =>
      intro l hl hf hr _
      have := (sum_range_le n fun j hj => (hr j hj).wt.1).1
      rw [wts_eq, hl] at hf; unfold total at hcap; omega
    | succ f ih =>
      intro l hl hf hr grow
      have small := (sum_range_le n fun j hj => (hr j hj).wt.1).1
      have e : wts l = _ := wts_eq l
      rw [hl] at e
      unfold total at hcap
      obtain ⟨l', e', hl', st⟩ := rowStep_ok S hr
      have hr' : ∀ j < n, RThin (ofList l' j) (rT j) := fun j hj => (st j hj).thin S hr hj
      have up := grow l' e'
      have e₂ : wts l' = _ := wts_eq l'
      rw [hl'] at e₂
      rw [rounds, ite_eq_right (by omega), e', Option.bind_some]
      by_cases hle : wts l' ≤ wts l
      · rw [ite_eq_left hle]
        refine ⟨l', rfl, hl', hr', Stepped.solves S hr st fun j hj => (up j hj).wt.2 ?_⟩
        exact (sum_range_le n fun j hj => (up j hj).wt.1).2 (by omega) j hj
      · rw [ite_eq_right hle]
        refine ih l' hl' (by omega) hr' fun l₂ e₃ j hj => ?_
        obtain ⟨l₃, e₄, -, st'⟩ := rowStep_ok S hr'
        rw [e₃] at e₄; cases e₄
        exact Stepped.mono S up hr' hj (st j hj) (st' j hj)
  have nil : ∀ j < n, ofList (List.replicate n (Tail2.nest .nil)) j = .nest .nil := fun j hj => by
    simp [ofList, List.getD, hj]
  have least : ∀ {t : Tail2}, t.labels.Nodup → RThin (.nest .nil) t := fun {t} h => RThin_iff.mpr
    ⟨by simp [Tail2.labels, Tail2.fields, Row2.fields], h, by simp [Tail2.labels, Tail2.fields, Row2.fields],
      by simp [Tail2.fields, Row2.fields], by simp [Tail2.tailVar, Row2.tailVar]⟩
  refine go (cap + 1) _ (by simp) (by omega) (fun j hj => ?_) fun l' e j hj => ?_
  · rw [nil j hj]; exact least (RThin_iff.mp (S.nodup j hj)).1
  · rw [nil j hj]
    obtain ⟨l₃, e₄, -, st'⟩ := rowStep_ok S (rs := ofList (List.replicate n (Tail2.nest .nil))) fun j hj => by
      rw [nil j hj]; exact least (RThin_iff.mp (S.nodup j hj)).1
    rw [e] at e₄; cases e₄
    exact least (st' j hj).nodup

end Rounds

/-! ## Parts inherit what the whole satisfies -/

theorem Thin.lv {Γ : Ctx2} {n : Nat} {a c : Sig2} (h : Thin a c) : c.LvLe Γ n → a.LvLe Γ n := by
  induction h with
  | val => exact id
  | typ => exact id
  | fct _ _ h₁ h₂ => exact fun ⟨a, b, c, d⟩ => ⟨a, h₁ b, c, h₂ d⟩
  | str _ _ hl _ ht ih =>
    intro h
    obtain ⟨a, b⟩ := (Row2.LvLe_iff _).mp h
    refine (Row2.LvLe_iff _).mpr ⟨fun p hp => ?_, fun j e => b j (ht j e)⟩
    obtain ⟨y, hy⟩ := mem_labels.mp (hl p.1 (mem_labels.mpr ⟨p.2, hp⟩))
    exact ih _ _ _ hp hy (a _ hy)

theorem Thin.wk {Γ : Ctx2} {a c : Sig2} (h : Thin a c) : c.WK Γ → a.WK Γ := by
  induction h with
  | val => exact id
  | typ => exact id
  | fct _ _ h₁ h₂ => exact fun ⟨a, b⟩ => ⟨h₁ a, h₂ b⟩
  | str _ _ hl _ ht ih =>
    intro h
    obtain ⟨a, b⟩ := (Row2.WK_iff _ _).mp h
    refine (Row2.WK_iff _ _).mpr ⟨fun p hp => ?_, fun j e => b j (ht j e)⟩
    obtain ⟨y, hy⟩ := mem_labels.mp (hl p.1 (mem_labels.mpr ⟨p.2, hp⟩))
    exact ih _ _ _ hp hy (a _ hy)

theorem Thin.wf {Γ : Ctx2} {a c : Sig2} (h : Thin a c) : c.WF Γ → a.WF Γ := by
  induction h with
  | val => exact id
  | typ => exact id
  | fct _ _ h₁ h₂ =>
    rintro ⟨-, a, -, b⟩
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), h₁ a, fun i hi => absurd hi (Nat.not_lt_zero _), h₂ b⟩
  | str n _ hl _ ht ih =>
    rintro ⟨⟨-, a⟩, b, c⟩
    refine ⟨⟨n, fun h => a (hl _ h)⟩, fun j e => (b j (ht j e)).sub hl, (Row2.WF_iff _ _).mpr fun p hp => ?_⟩
    obtain ⟨y, hy⟩ := mem_labels.mp (hl p.1 (mem_labels.mpr ⟨p.2, hp⟩))
    exact ih _ _ _ hp hy ((Row2.WF_iff _ _).mp c _ hy)

theorem Free_str {d : Nat} {r : Row2} (hf : ∀ p ∈ r.fields, p.2.Free d) (ht : ∀ π, r.tailVar = some π → d ≤ π) :
    (r.rename fun i => i - d + d) = r := by
  have go : ∀ r : Row2, (∀ p ∈ r.fields, p.2.Free d) → (∀ π, r.tailVar = some π → d ≤ π) →
      (r.rename fun i => i - d + d) = r := by
    intro r
    exact Row2.rec (motive_1 := fun _ => True) (motive_2 := fun _ => True)
      (motive_3 := fun r => (∀ p ∈ r.fields, p.2.Free d) → (∀ π, r.tailVar = some π → d ≤ π) →
        (r.rename fun i => i - d + d) = r)
      (motive_4 := fun t => (∀ p ∈ t.fields, p.2.Free d) → (∀ π, t.tailVar = some π → d ≤ π) →
        (t.rename fun i => i - d + d) = t)
      (fun _ => trivial) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => rfl)
      (fun l s r _ ih hf ht => by
        rw [Row2.rename, ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) ht, show s.rename _ = s from hf (l, s) (List.mem_cons_self ..)])
      (fun t ih hf ht => by rw [Row2.rename, ih hf ht])
      (fun k _ ht => by rw [Tail2.rename]; congr 1; have := ht k rfl; omega)
      (fun r ih hf ht => by rw [Tail2.rename, ih hf ht]) r
  exact go r hf ht

theorem Thin.free {d : Nat} {a c : Sig2} (h : Thin a c) : c.Free d → a.Free d := by
  induction h with
  | val => exact id
  | typ => exact id
  | fct _ _ h₁ h₂ => intro h; have := Free_fct.mp h; exact Free_fct.mpr ⟨h₁ this.1, h₂ this.2⟩
  | str _ _ hl _ ht ih =>
    intro h
    refine congrArg Sig2.str (Free_str (fun p hp => ?_) fun π e => Free_tail h (ht π e))
    obtain ⟨y, hy⟩ := mem_labels.mp (hl p.1 (mem_labels.mpr ⟨p.2, hp⟩))
    exact ih _ _ _ hp hy (Free_fields h _ hy)

section Tails
variable {t t' : Tail2} (h : RThin t t')
include h

theorem RThin.field {l : Label} {x : Sig2} (hx : (l, x) ∈ t.fields) : ∃ y, (l, y) ∈ t'.fields ∧ Thin x y := by
  obtain ⟨-, -, a, b, -⟩ := RThin_iff.mp h
  obtain ⟨⟨l', y⟩, hy, e⟩ := List.mem_map.mp (a l (List.mem_map.mpr ⟨_, hx, rfl⟩))
  simp only at e; subst e
  exact ⟨y, hy, b _ x y hx hy⟩

theorem RThin.fitsK {Γ : Ctx2} {K : RowK} (hf : t'.FitsK Γ K) : t.FitsK Γ K := by
  obtain ⟨n, -, hl, -, ht⟩ := RThin_iff.mp h
  obtain ⟨⟨-, a, b, c⟩, lv⟩ := hf
  exact ⟨⟨n, fun h => a (hl _ h), fun l h => b l (hl l h), fun k e => ⟨(c k (ht k e)).1, (c k (ht k e)).2.sub hl⟩⟩,
    (Tail2.LvLe_iff _).mpr ⟨fun p hp => by
      obtain ⟨y, hy, t⟩ := h.field hp; exact t.lv (((Tail2.LvLe_iff _).mp lv).1 _ hy),
      fun j e => ((Tail2.LvLe_iff _).mp lv).2 j (ht j e)⟩⟩

theorem RThin.wk {Γ : Ctx2} (hk : t'.WK Γ) : t.WK Γ :=
  (Tail2.WK_iff _ _).mpr ⟨fun p hp => by obtain ⟨y, hy, t⟩ := h.field hp; exact t.wk (((Tail2.WK_iff _ _).mp hk).1 _ hy),
    fun j e => ((Tail2.WK_iff _ _).mp hk).2 j ((RThin_iff.mp h).2.2.2.2 j e)⟩

theorem RThin.wf {Γ : Ctx2} (hk : t'.WF Γ) : t.WF Γ :=
  (Tail2.WF_iff _ _).mpr fun p hp => by obtain ⟨y, hy, t⟩ := h.field hp; exact t.wf ((Tail2.WF_iff _ _).mp hk _ hy)

theorem RThin.monoF : ∀ p ∈ t.fields, p.2.Mono := fun p hp => by obtain ⟨_, _, t⟩ := h.field hp; exact t.mono

theorem RThin.free {d : Nat} (hf : t'.rename (fun i => i - d + d) = t') : t.rename (fun i => i - d + d) = t := by
  have := Thin.free (d := d) h (by simp only [Sig2.Free, Sig2.rename, Row2.rename, hf])
  simpa only [Sig2.Free, Sig2.rename, Row2.rename, Sig2.str.injEq, Row2.tail.injEq] using this
end Tails

/-! ## The same relation as subtyping -/

theorem Sub2.sup {Γ : Ctx2} {a : Sig2} (ma : a.Mono) : ∀ {b : Sig2}, b.Mono →
    (Sub2 Γ a b → Le a b) ∧ (Sub2 Γ b a → Le b a) := by
  induction ma with
  | val =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨_, h⟩ := h <;> cases h <;> exact ⟨.val, .val⟩
  | typ =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨_, h⟩ := h <;> cases h <;> exact ⟨.typ, .typ⟩
  | fct ms mt ih₁ ih₂ =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨s', t', rfl, ms', mt'⟩ := Sub2.fct_mono_left mb h
      have d := (ih₁ ms').2 (fct_inv0 h).1
      have c := (ih₂ mt').1 (fct_inv0 h).2
      exact ⟨.fct d.2 c.1, .fct d.1 c.2⟩
    · obtain ⟨s', t', rfl, ms', mt'⟩ := Sub2.fct_mono_right mb h
      have d := (ih₁ ms').1 (fct_inv0 h).1
      have c := (ih₂ mt').2 (fct_inv0 h).2
      exact ⟨.fct d.2 c.1, .fct d.1 c.2⟩
  | @str r n _ ih =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨r', rfl⟩ := SubH.str_left h.choose_spec
      obtain ⟨n', f'⟩ := Mono.str_inv mb
      obtain ⟨t, f⟩ := Sub2.str_inv' h
      have le : ∀ l x y, (l, x) ∈ r.fields → (l, y) ∈ r'.fields → Le x y := fun l x y hx hy => by
        obtain ⟨x', hx', d⟩ := f hy
        cases mem_uniq n hx hx'
        exact (ih _ hx (f' _ _ hy)).1 d
      refine ⟨.str (fun _ => ⟨fun l hl => ?_, fun π e => ?_⟩) fun l x y hx hy => (le l x y hx hy).1,
        .str (fun e => by cases e) fun l x y hx hy => (le l y x hy hx).2⟩
      · obtain ⟨y, hy⟩ := mem_labels.mp hl
        obtain ⟨x, hx, -⟩ := f hy; exact mem_labels.mpr ⟨x, hx⟩
      · rcases t with t | t
        · rw [e] at t; cases t
        · rw [← t, e]
    · obtain ⟨r', rfl⟩ := SubH.str_right h.choose_spec
      obtain ⟨n', f'⟩ := Mono.str_inv mb
      obtain ⟨t, f⟩ := Sub2.str_inv' h
      have le : ∀ l x y, (l, x) ∈ r'.fields → (l, y) ∈ r.fields → Le x y := fun l x y hx hy => by
        obtain ⟨x', hx', d⟩ := f hy
        cases mem_uniq n' hx hx'
        exact (ih _ hy (f' _ _ hx)).2 d
      refine ⟨.str (fun _ => ⟨fun l hl => ?_, fun π e => ?_⟩) fun l x y hx hy => (le l x y hx hy).1,
        .str (fun e => by cases e) fun l x y hx hy => (le l y x hy hx).2⟩
      · obtain ⟨y, hy⟩ := mem_labels.mp hl
        obtain ⟨x, hx, -⟩ := f hy; exact mem_labels.mpr ⟨x, hx⟩
      · rcases t with t | t
        · rw [e] at t; cases t
        · rw [← t, e]

theorem Sub2.le {Γ : Ctx2} {a b : Sig2} (h : Sub2 Γ a b) (ma : a.Mono) (mb : b.Mono) : Le a b := (Sub2.sup ma mb).1 h

theorem Le.sub2_str {Γ : Ctx2} {r r' : Row2} (h : Le (.str r) (.str r'))
    (f : ∀ l x y, (l, x) ∈ r.fields → (l, y) ∈ r'.fields → Sub2 Γ x y) : Sub2 Γ (.str r) (.str r') := by
  obtain ⟨a, t, -⟩ := h.str_inv
  refine Sub2.of_fields (fun p hp => ?_) ?_
  · obtain ⟨x, hx⟩ := mem_labels.mp (a p.1 (mem_labels.mpr ⟨p.2, hp⟩))
    exact ⟨x, hx, f _ _ _ hx hp⟩
  · unfold Row2.TailLe
    cases e : r'.tailVar with
    | none => exact .inl rfl
    | some π => exact .inr (by rw [t π e])

theorem Le.sub2_both {Γ : Ctx2} {a : Sig2} (ma : a.Mono) : ∀ {b : Sig2}, b.Mono →
    (Le a b → Sub2 Γ a b) ∧ (Le b a → Sub2 Γ b a) := by
  induction ma with
  | val =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨h, -⟩ := h <;> cases h <;> exact Sub2.refl _ _
  | typ =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨h, -⟩ := h <;> cases h <;> exact Sub2.refl _ _
  | fct ms mt ih₁ ih₂ =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h', -⟩ := id h
      cases h' with | fct => exact Sub2.mono_fct ((ih₁ (Mono.fct_inv mb).1).2 h.fct_inv.1) ((ih₂ (Mono.fct_inv mb).2).1 h.fct_inv.2)
    · obtain ⟨h', -⟩ := id h
      cases h' with | fct => exact Sub2.mono_fct ((ih₁ (Mono.fct_inv mb).1).1 h.fct_inv.1) ((ih₂ (Mono.fct_inv mb).2).2 h.fct_inv.2)
  | @str r n _ ih =>
    intro b mb
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h', -⟩ := id h
      cases h' with | str =>
      exact h.sub2_str fun l x y hx hy => (ih _ hx ((Mono.str_inv mb).2 _ _ hy)).1 (h.str_inv.2.2 l x y hx hy)
    · obtain ⟨h', -⟩ := id h
      cases h' with | str =>
      exact h.sub2_str fun l x y hx hy => (ih _ hy ((Mono.str_inv mb).2 _ _ hx)).2 (h.str_inv.2.2 l x y hx hy)

theorem Le.sub2 {Γ : Ctx2} {a b : Sig2} (h : Le a b) (ma : a.Mono) (mb : b.Mono) : Sub2 Γ a b :=
  (Le.sub2_both ma mb).1 h

end RowModules
