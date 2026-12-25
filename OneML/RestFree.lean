import OneML.Exact
import OneML.Stable

/-!
# OneML: without rests, the checker misses nothing

`sub_complete_restFree`: for types without rests, whatever the rules allow, the checker accepts. Every
derivation is then exact, because a type variable has only one possible choice, up to the order of fields.

One condition remains, as for ML signatures: a type on the right of `≤` must be *explicit* (`Expl`): each
bound type variable is a `type` component of the signature that binds it. Types written with `type t`
are. The type of an expression need not be: with `f : ∀. {} → ∃α. int`, nothing in `int` says what `α` is,
and the checker does not guess. `Given` is the weaker condition on the left side.
-/

namespace OneML

open RowModules (Label Tm)

/-! ## Places -/

/-- The part of a type at the end of a path of labels. -/
def STy.at : List Label → STy → Option STy
  | [], s => some s
  | l :: p, .str r => (r.look l).bind (STy.at p)
  | _ :: _, _ => none

theorem Opp.at {s s' u u' : STy} (h : Opp s s' u u') : ∃ p, s.at p = some u ∧ s'.at p = some u' := by
  induction h with
  | here => exact ⟨[], rfl, rfl⟩
  | @field l _ _ _ _ _ _ hl hl' _ ih =>
    obtain ⟨p, hp, hp'⟩ := ih
    exact ⟨l :: p, by simp [STy.at, hl, hp], by simp [STy.at, hl', hp']⟩

theorem STy.at_opp : ∀ {p : List Label} {s s' u u' : STy}, s.at p = some u → s'.at p = some u' → Opp s s' u u'
  | [], _, _, _, _, h, h' => by cases h; cases h'; exact .here
  | l :: p, s, s', _, _, h, h' => by
      cases s <;> cases s' <;> simp only [STy.at, Option.bind_eq_some_iff, reduceCtorEq] at h h'
      obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', h'⟩ := h'
      exact .field hc hc' (STy.at_opp h h')

theorem Row.look_subst_hit (σ : Subst) {l : Label} {r : Row} {c : STy} (h : r.look l = some c) :
    (r.subst σ).look l = some (c.subst σ) := by
  obtain ⟨p, hp⟩ := Row.look_some h
  simp [Row.look, Row.access_subst σ hp]

theorem STy.at_subst (σ : Subst) : ∀ {p : List Label} {s u : STy}, s.at p = some u →
    (s.subst σ).at p = some (u.subst σ)
  | [], _, _, h => by cases h; rfl
  | l :: p, s, _, h => by
      cases s <;> simp only [STy.at, Option.bind_eq_some_iff, reduceCtorEq] at h
      obtain ⟨c, hc, h⟩ := h
      simp [STy.subst, STy.at, Row.look_subst_hit σ hc, STy.at_subst σ h]

theorem STy.at_rename (f : Nat → Nat) {p : List Label} {s u : STy} (h : s.at p = some u) :
    (s.rename f).at p = some (u.rename f) := by
  rw [STy.rename_eq, STy.rename_eq]; exact STy.at_subst _ h

theorem STy.at_fine {Γ : KCtx} : ∀ {p : List Label} {s u : STy}, s.at p = some u → s.Fine Γ → u.Fine Γ
  | [], _, _, h, hs => by cases h; exact hs
  | l :: p, s, _, h, hs => by
      cases s <;> simp only [STy.at, Option.bind_eq_some_iff, reduceCtorEq] at h
      obtain ⟨c, hc, h⟩ := h; exact STy.at_fine h (Row.look_fine hs hc)

theorem STy.at_small : ∀ {p : List Label} {s u : STy}, s.at p = some u → s.small = true → u.small = true
  | [], _, _, h, hs => by cases h; exact hs
  | l :: p, s, _, h, hs => by
      cases s <;> simp only [STy.at, Option.bind_eq_some_iff, reduceCtorEq] at h
      rename_i r
      obtain ⟨c, hc, h⟩ := h
      exact STy.at_small h (((Row.small_iff r).mp hs).1 _ (Row.look_mem hc))

/-- A subtype has every field of the supertype. -/
theorem SubR.look {Γ : KCtx} {r : Row} {l : Label} {c' : STy} : ∀ {r' : Row}, SubR Γ r r' →
    r'.look l = some c' → ∃ c, r.look l = some c ∧ Sub Γ c c'
  | _, .nil, h => by simp [Row.look, Row.access] at h
  | .cons k _ _, .cons hac hs h', h => by
      simp only [Row.look, Row.access] at h
      split at h
      · cases h
      · split at h
        · rename_i e; cases h; subst e; exact ⟨_, by simp [Row.look, hac], hs⟩
        · exact SubR.look h' h
  | _, .rest _, h => by simp [Row.look, Row.access, Tail.access] at h
  | .tail (.nest r'), .nest h', h => by
      refine SubR.look h' ?_
      simpa [Row.look, Row.access, Tail.access, Function.comp_def] using h

/-- At every place of the supertype, the subtype has a subtype. -/
theorem Sub.at {Γ : KCtx} : ∀ {p : List Label} {s t u' : STy}, Sub Γ s t → t.at p = some u' →
    ∃ u, s.at p = some u ∧ Sub Γ u u'
  | [], s, _, _, h, h' => by cases h'; exact ⟨s, rfl, h⟩
  | l :: p, _, t, _, h, h' => by
      cases h <;> simp only [STy.at, Option.bind_eq_some_iff, reduceCtorEq] at h'
      rename_i hr
      obtain ⟨c', hc', h'⟩ := h'
      obtain ⟨c, hc, hs⟩ := hr.look hc'
      obtain ⟨u, hu, hs'⟩ := hs.at h'
      exact ⟨u, by simp [STy.at, hc, hu], hs'⟩

/-! ## Explicit types without rests -/

/-- `α_i` is a `type` component of `s`. -/
def STy.Root (i : Nat) (s : STy) : Prop := ∃ p, s.at p = some (tyIs (.var i))

/-- The binders `ks` are type variables, each a component of `s`. -/
def Roots (ks : List Kind) (s : STy) : Prop := (∀ k ∈ ks, k = .ty) ∧ ∀ i, i < ks.length → s.Root i

mutual
  /-- No rests, and every binder is explicit. -/
  def STy.Expl : STy → Prop
    | .var _ | .int | .bool => True
    | .typ x => x.Expl
    | .str r => r.Expl
    | .fn ks s x => Roots ks s ∧ s.Expl ∧ x.Expl
  def ATy.Expl : ATy → Prop
    | .ex ks s => Roots ks s ∧ s.Expl
  def Row.Expl : Row → Prop
    | .nil => True
    | .cons _ s r => s.Expl ∧ r.Expl
    | .tail t => t.Expl
  def Tail.Expl : Tail → Prop
    | .var _ => False
    | .nest r => r.Expl
end

mutual
  /-- No rests, and every binder is explicit except the abstract types of results. -/
  def STy.Given : STy → Prop
    | .var _ | .int | .bool => True
    | .typ x => x.Expl
    | .str r => r.Given
    | .fn ks s x => Roots ks s ∧ s.Expl ∧ x.Given
  def ATy.Given : ATy → Prop
    | .ex ks s => (∀ k ∈ ks, k = .ty) ∧ s.Given
  def Row.Given : Row → Prop
    | .nil => True
    | .cons _ s r => s.Given ∧ r.Given
    | .tail t => t.Given
  def Tail.Given : Tail → Prop
    | .var _ => False
    | .nest r => r.Given
end

mutual
  theorem STy.Expl.given : ∀ {s : STy}, s.Expl → s.Given
    | .var _, _ | .int, _ | .bool, _ => trivial
    | .typ _, h => h
    | .str r, h => Row.Expl.given (r := r) h
    | .fn _ _ x, h => ⟨h.1, h.2.1, ATy.Expl.given (x := x) h.2.2⟩
  theorem ATy.Expl.given : ∀ {x : ATy}, x.Expl → x.Given
    | .ex _ s, h => ⟨h.1.1, STy.Expl.given (s := s) h.2⟩
  theorem Row.Expl.given : ∀ {r : Row}, r.Expl → r.Given
    | .nil, _ => trivial
    | .cons _ s r, h => ⟨STy.Expl.given (s := s) h.1, Row.Expl.given (r := r) h.2⟩
    | .tail t, h => Tail.Expl.given (t := t) h
  theorem Tail.Expl.given : ∀ {t : Tail}, t.Expl → t.Given
    | .var _, h => h.elim
    | .nest r, h => Row.Expl.given (r := r) h
end

mutual
  theorem Row.expl_iff : ∀ r : Row, r.Expl ↔ (∀ f ∈ r.fields, f.2.Expl) ∧ r.rest = none
    | .nil => by simp [Row.Expl, Row.fields, Row.rest]
    | .cons l s r => by simp [Row.Expl, Row.fields, Row.rest, Row.expl_iff r, and_assoc]
    | .tail t => by simpa [Row.Expl, Row.fields, Row.rest] using Tail.expl_iff t
  theorem Tail.expl_iff : ∀ t : Tail, t.Expl ↔ (∀ f ∈ t.fields, f.2.Expl) ∧ t.rest = none
    | .var _ => by simp [Tail.Expl, Tail.fields, Tail.rest]
    | .nest r => by simpa [Tail.Expl, Tail.fields, Tail.rest] using Row.expl_iff r
end

mutual
  theorem Row.given_iff : ∀ r : Row, r.Given ↔ (∀ f ∈ r.fields, f.2.Given) ∧ r.rest = none
    | .nil => by simp [Row.Given, Row.fields, Row.rest]
    | .cons l s r => by simp [Row.Given, Row.fields, Row.rest, Row.given_iff r, and_assoc]
    | .tail t => by simpa [Row.Given, Row.fields, Row.rest] using Tail.given_iff t
  theorem Tail.given_iff : ∀ t : Tail, t.Given ↔ (∀ f ∈ t.fields, f.2.Given) ∧ t.rest = none
    | .var _ => by simp [Tail.Given, Tail.fields, Tail.rest]
    | .nest r => by simpa [Tail.Given, Tail.fields, Tail.rest] using Row.given_iff r
end

theorem Row.Expl.look {r : Row} (h : r.Expl) {l : Label} {c : STy} (hc : r.look l = some c) : c.Expl :=
  ((Row.expl_iff r).mp h).1 _ (Row.look_mem hc)
theorem Row.Given.look {r : Row} (h : r.Given) {l : Label} {c : STy} (hc : r.look l = some c) : c.Given :=
  ((Row.given_iff r).mp h).1 _ (Row.look_mem hc)

theorem STy.at_given : ∀ {p : List Label} {s u : STy}, s.at p = some u → s.Given → u.Given
  | [], _, _, h, hs => by cases h; exact hs
  | l :: p, s, _, h, hs => by
      cases s <;> simp only [STy.at, Option.bind_eq_some_iff, reduceCtorEq] at h
      obtain ⟨c, hc, h⟩ := h; exact STy.at_given h (Row.Given.look hs hc)

mutual
  theorem STy.expl_of_small : ∀ s : STy, s.small = true → s.Expl
    | .var _, _ | .int, _ | .bool, _ => trivial
    | .typ x, h => ATy.expl_of_small x h
    | .str r, h => Row.expl_of_small r h
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        exact ⟨⟨by simp, by simp⟩, STy.expl_of_small s hs, ATy.expl_of_small x hx⟩
  theorem ATy.expl_of_small : ∀ x : ATy, x.small = true → x.Expl
    | .ex ks s, h => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨rfl, hs⟩ := h
        exact ⟨⟨by simp, by simp⟩, STy.expl_of_small s hs⟩
  theorem Row.expl_of_small : ∀ r : Row, r.small = true → r.Expl
    | .nil, _ => trivial
    | .cons _ s r, h => by
        simp only [Row.small, Bool.and_eq_true] at h
        exact ⟨STy.expl_of_small s h.1, Row.expl_of_small r h.2⟩
    | .tail t, h => Tail.expl_of_small t h
  theorem Tail.expl_of_small : ∀ t : Tail, t.small = true → t.Expl
    | .var _, h => by cases h
    | .nest r, h => Row.expl_of_small r h
end

/-! ## Filling in small types keeps types explicit -/

theorem Roots.lift {ks : List Kind} {s : STy} (h : Roots ks s) (σ : Subst) :
    Roots ks (s.subst (σ.lift ks.length)) := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := h.2 i hi
  refine ⟨p, ?_⟩
  rw [STy.at_subst _ hp]
  simp [STy.subst, ATy.subst, Subst.lift, hi, STy.rename]

mutual
  theorem STy.Expl.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {s : STy}, s.Expl → σ.Valid Γ Δ → s.WK Γ →
      (s.subst σ).Expl
    | _, _, _, .var i, _, h, hk => STy.expl_of_small _ (h.ty i hk).1
    | _, _, _, .int, _, _, _ | _, _, _, .bool, _, _, _ => trivial
    | _, _, _, .typ x, hs, h, hk => ATy.Expl.subst (x := x) hs h hk
    | _, _, _, .str r, hs, h, hk => Row.Expl.subst (r := r) hs h hk
    | σ, _, _, .fn ks s x, hs, h, hk => ⟨hs.1.lift σ, STy.Expl.subst (s := s) hs.2.1 (h.lift ks) hk.1,
        ATy.Expl.subst (x := x) hs.2.2 (h.lift ks) hk.2⟩
  theorem ATy.Expl.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {x : ATy}, x.Expl → σ.Valid Γ Δ → x.WK Γ →
      (x.subst σ).Expl
    | σ, _, _, .ex ks s, hs, h, hk => ⟨hs.1.lift σ, STy.Expl.subst (s := s) hs.2 (h.lift ks) hk⟩
  theorem Row.Expl.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {r : Row}, r.Expl → σ.Valid Γ Δ → r.WK Γ →
      (r.subst σ).Expl
    | _, _, _, .nil, _, _, _ => trivial
    | _, _, _, .cons _ s r, hs, h, hk =>
        ⟨STy.Expl.subst (s := s) hs.1 h hk.1, Row.Expl.subst (r := r) hs.2 h hk.2⟩
    | _, _, _, .tail t, hs, h, hk => Tail.Expl.subst (t := t) hs h hk
  theorem Tail.Expl.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {t : Tail}, t.Expl → σ.Valid Γ Δ → t.WK Γ →
      (t.subst σ).Expl
    | _, _, _, .var _, hs, _, _ => hs.elim
    | _, _, _, .nest r, hs, h, hk => Row.Expl.subst (r := r) hs h hk
end

mutual
  theorem STy.Given.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {s : STy}, s.Given → σ.Valid Γ Δ → s.WK Γ →
      (s.subst σ).Given
    | _, _, _, .var i, _, h, hk => (STy.expl_of_small _ (h.ty i hk).1).given
    | _, _, _, .int, _, _, _ | _, _, _, .bool, _, _, _ => trivial
    | _, _, _, .typ x, hs, h, hk => ATy.Expl.subst (x := x) hs h hk
    | _, _, _, .str r, hs, h, hk => Row.Given.subst (r := r) hs h hk
    | σ, _, _, .fn ks s x, hs, h, hk => ⟨hs.1.lift σ, STy.Expl.subst (s := s) hs.2.1 (h.lift ks) hk.1,
        ATy.Given.subst (x := x) hs.2.2 (h.lift ks) hk.2⟩
  theorem ATy.Given.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {x : ATy}, x.Given → σ.Valid Γ Δ → x.WK Γ →
      (x.subst σ).Given
    | _, _, _, .ex ks s, hs, h, hk => ⟨hs.1, STy.Given.subst (s := s) hs.2 (h.lift ks) hk⟩
  theorem Row.Given.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {r : Row}, r.Given → σ.Valid Γ Δ → r.WK Γ →
      (r.subst σ).Given
    | _, _, _, .nil, _, _, _ => trivial
    | _, _, _, .cons _ s r, hs, h, hk =>
        ⟨STy.Given.subst (s := s) hs.1 h hk.1, Row.Given.subst (r := r) hs.2 h hk.2⟩
    | _, _, _, .tail t, hs, h, hk => Tail.Given.subst (t := t) hs h hk
  theorem Tail.Given.subst : ∀ {σ : Subst} {Γ Δ : KCtx} {t : Tail}, t.Given → σ.Valid Γ Δ → t.WK Γ →
      (t.subst σ).Given
    | _, _, _, .var _, hs, _, _ => hs.elim
    | _, _, _, .nest r, hs, h, hk => Row.Given.subst (r := r) hs h hk
end

/-! ## A small type has one equal, up to the order of fields -/

theorem inst_nil_zero (w : Wits) : (w.inst 0 0).Eqv .id :=
  ⟨fun i => by simp [Wits.inst, Subst.id], fun i => by simp [Wits.inst, Subst.id]⟩
theorem STy.inst_nil (w : Wits) (s : STy) : s.subst (w.inst 0 0) = s := by
  rw [STy.subst_ext s (inst_nil_zero w), STy.subst_id]
theorem ATy.inst_nil (w : Wits) (x : ATy) : x.subst (w.inst 0 0) = x := by
  rw [ATy.subst_ext x (inst_nil_zero w), ATy.subst_id]
theorem STy.inst_nil_shift (w : Wits) (m : Nat) (s : STy) : s.subst (w.inst 0 m) = s.rename (· + m) := by
  rw [STy.rename_eq]
  exact STy.subst_ext s ⟨fun i => by simp [Wits.inst, Subst.ren], fun i => by simp [Wits.inst, Subst.ren]⟩

/-- An explicit binder cannot be hidden from both sides: if a small `a` fits `b` with `ks` filled in, and `b`
fits `a` with `ks` unknown, there is nothing to fill in. -/
theorem no_binders {Γ : KCtx} {ks : List Kind} {a b : STy} {w : Wits} (hb : Roots ks b)
    (h₁ : Sub Γ a (b.subst (w.inst ks.length 0))) (h₂ : Sub (ks ++ Γ) b (a.rename (· + ks.length)))
    (ha : a.small = true) : ks = [] := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    exfalso
    obtain ⟨p, hp⟩ := hb.2 0 (by simp)
    obtain ⟨u, hu, hs⟩ := h₁.at (STy.at_subst _ hp)
    obtain ⟨v, hv, hs'⟩ := h₂.at (STy.at_rename _ hu)
    rw [hp] at hv; cases hv
    have hsm := STy.at_small hu ha
    cases hs with
    | @typ _ y _ _ _ =>
      obtain ⟨ks', c⟩ := y
      simp only [STy.small, ATy.small, Bool.and_eq_true, List.isEmpty_iff] at hsm
      obtain ⟨rfl, -⟩ := hsm
      cases hs' with
      | typ hA _ => cases hA with
        | ex w' _ hS =>
          simp only [List.length_nil, STy.inst_nil] at hS
          cases c with
          | var j =>
            simp only [STy.rename, liftRen, List.length_cons] at hS
            cases hS
          | _ => simp only [STy.rename] at hS; cases hS

mutual
  /-- Two types that fit each other, one small and the other explicit, are equal up to order. -/
  theorem small_mutual : ∀ {Γ : KCtx} (a b : STy), Sub Γ a b → Sub Γ b a → a.small = true → b.Expl →
      Eqv a b
    | _, .var _, _, h, _, _, _ => by cases h; exact .var
    | _, .int, _, h, _, _, _ => by cases h; exact .int
    | _, .bool, _, h, _, _, _ => by cases h; exact .bool
    | _, .typ x, _, h, _, ha, hb => by
        cases h with
        | typ h₁ h₂ => exact .typ (small_mutualA x _ h₁ h₂ ha hb)
    | _, .str r, _, h, h', ha, hb => by
        cases h with
        | @str _ _ r' h₁ => cases h' with
          | str h₂ =>
            refine .str ?_ (fun l => ?_) (fun l c c' hc hc' => ?_)
            · rw [((Row.small_iff r).mp ha).2, ((Row.expl_iff r').mp hb).2]
            · rw [Bool.eq_iff_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
              exact ⟨fun ⟨c, hc⟩ => (h₂.look hc).imp fun _ h => h.1,
                fun ⟨c, hc⟩ => (h₁.look hc).imp fun _ h => h.1⟩
            · obtain ⟨d, hd, hs⟩ := h₁.look hc'
              obtain ⟨d', hd', hs'⟩ := h₂.look hc
              rw [hc] at hd; cases hd
              rw [hc'] at hd'; cases hd'
              have := Row.look_wt (fun _ => 0) 1 hc
              exact small_mutual c c' hs hs' (((Row.small_iff r).mp ha).1 _ (Row.look_mem hc))
                (Row.Expl.look hb hc')
    | Γ, .fn ks s x, _, h, h', ha, hb => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at ha
        obtain ⟨⟨rfl, hs⟩, hx⟩ := ha
        cases h with
        | @fn _ _ _ _ ks' s' x' w hw h₁ h₂ => cases h' with
          | fn w' hw' k₁ k₂ =>
            obtain rfl : ks' = [] := no_binders hb.1 k₁ (by rw [← STy.inst_nil_shift w]; exact h₁) hs
            simp only [List.length_nil, STy.inst_nil, ATy.inst_nil, List.nil_append] at h₁ h₂ k₁ k₂
            exact .fn (small_mutual s s' k₁ h₁ hs hb.2.1) (small_mutualA x x' h₂ k₂ hx hb.2.2)
  termination_by _ a => a.wt (fun _ => 0) 1
  decreasing_by all_goals simp only [STy.wt]; omega
  theorem small_mutualA : ∀ {Γ : KCtx} (a b : ATy), SubA Γ a b → SubA Γ b a → a.small = true → b.Expl →
      EqvA a b
    | Γ, .ex ks s, _, h, h', ha, hb => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at ha
        obtain ⟨rfl, hs⟩ := ha
        cases h with
        | @ex _ _ _ ks' s' w hw h₁ => cases h' with
          | ex w' hw' k₁ =>
            obtain rfl : ks' = [] := no_binders hb.1 h₁ (by rw [← STy.inst_nil_shift w']; exact k₁) hs
            simp only [List.length_nil, STy.inst_nil, List.nil_append] at h₁ k₁
            exact .ex (small_mutual s s' h₁ k₁ hs hb.2)
  termination_by _ a => a.wt (fun _ => 0) 1
  decreasing_by simp only [ATy.wt]; omega
end

/-! ## Without rests, every derivation is exact -/

theorem exact_restFree {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} {m : Nat} (hw : w.Valid Γ ks)
    (hr : Roots ks s') (hs : s.Given) (h : Sub Γ s (s'.subst (w.inst ks.length m))) : Exact ks s s' w where
  ty i hi := by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have key : ∀ p u, s'.at p = some (tyIs (.var i)) → s.at p = some u →
        ∃ a, u = tyIs a ∧ Eqv (w.ty i) a := by
      intro p u hp hu
      obtain ⟨v, hv, hsub⟩ := h.at (STy.at_subst _ hp)
      rw [hu] at hv; cases hv
      have hg := STy.at_given hu hs
      have e : (tyIs (.var i)).subst (w.inst ks.length m) = tyIs (w.ty i) := by
        simp only [STy.subst, ATy.subst, Subst.lift, List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero,
          Wits.inst, hlt, ite_true]
        congr 2
        rw [STy.rename_eq]
        exact (STy.subst_ext _ ⟨fun _ => rfl, fun _ => rfl⟩).trans (STy.subst_id _)
      rw [e] at hsub
      cases hsub with
      | @typ _ y _ h₁ h₂ =>
        have := small_mutualA (.ex [] (w.ty i)) y h₂ h₁
          (by simp only [ATy.small, List.isEmpty_nil, Bool.true_and]; exact (hw.ty i hi).1) hg
        cases this with | ex e => exact ⟨_, rfl, e⟩
    refine ⟨?_, fun a ha => ?_⟩
    · obtain ⟨p, hp⟩ := hr.2 i hlt
      obtain ⟨u, hu, -⟩ := h.at (STy.at_subst _ hp)
      obtain ⟨a, rfl, -⟩ := key p u hp hu
      exact ⟨a, STy.at_opp hu hp⟩
    · obtain ⟨p, hp, hp'⟩ := ha.at
      obtain ⟨b, hb, e⟩ := key p _ hp' hp
      cases hb; exact e
  row i L hi := by cases hr.1 _ (List.mem_of_getElem? hi)

mutual
  theorem Sub.exact : ∀ {Γ : KCtx} {s t : STy}, Sub Γ s t → s.Given → t.Expl → s.Fine Γ → t.Fine Γ →
      SubX Γ s t
    | _, _, _, .var, _, _, _, _ => .var
    | _, _, _, .int, _, _, _, _ => .int
    | _, _, _, .bool, _, _, _, _ => .bool
    | _, _, _, .typ h₁ h₂, hs, ht, fs, ft =>
        .typ (SubA.exact h₁ (ATy.Expl.given hs) ht fs ft) (SubA.exact h₂ (ATy.Expl.given ht) hs ft fs)
    | _, _, _, .str h, hs, ht, fs, ft => by
        obtain ⟨h₁, h₂⟩ := SubR.exact h hs ht fs ft.1 ft.2.2
        refine .str h₁ (fun l c c' hc hc' => ?_) (fun j hj => ?_)
        · obtain ⟨d, hd, hx⟩ := h₂ l c' hc'
          rw [hc] at hd; cases hd; exact hx
        · rw [((Row.expl_iff _).mp ht).2] at hj; cases hj
    | _, _, _, .fn w hw h₁ h₂, hs, ht, fs, ft =>
        .fn w hw (exact_restFree hw hs.1 ht.2.1.given h₁)
          (Sub.exact h₁ ht.2.1.given (STy.Expl.subst hs.2.1 hw.inst fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst hw.inst ⟨fs.1.1, fs.2.1⟩))
          (SubA.exact h₂ (ATy.Given.subst hs.2.2 hw.inst fs.1.2) ht.2.2
            (ATy.Fine.subst hw.inst ⟨fs.1.2, fs.2.2⟩) ⟨ft.1.2, ft.2.2⟩)
  theorem SubA.exact : ∀ {Γ : KCtx} {x y : ATy}, SubA Γ x y → x.Given → y.Expl → x.Fine Γ → y.Fine Γ →
      SubXA Γ x y
    | _, _, _, .ex w hw h, hx, hy, fx, fy =>
        .ex w hw (exact_restFree hw hy.1 hx.2 h)
          (Sub.exact h hx.2 (STy.Expl.subst hy.2 hw.inst fy.1) fx (STy.Fine.subst hw.inst fy))
  theorem SubR.exact : ∀ {Γ : KCtx} {r r' : Row}, SubR Γ r r' → r.Given → r'.Expl → (STy.str r).Fine Γ →
      r'.WK Γ → r'.WF Γ → (∀ l c', r'.look l = some c' → (r.look l).isSome) ∧
        ∀ l c', r'.look l = some c' → ∃ c, r.look l = some c ∧ SubX Γ c c'
    | _, _, _, .nil, _, _, _, _, _ => ⟨fun l c' h => by simp [Row.look, Row.access] at h,
        fun l c' h => by simp [Row.look, Row.access] at h⟩
    | Γ, r, .cons k t r₂, .cons hac h h', hr, hr', fr, k', w' => by
        obtain ⟨ih₁, ih₂⟩ := SubR.exact h' hr hr'.2 fr k'.2 w'.2
        have hl := show r.look k = _ by simp [Row.look, hac]; rfl
        have hx := Sub.exact h (Row.Given.look hr hl) hr'.1 (Row.look_fine fr hl) ⟨k'.1, w'.1⟩
        have key : ∀ l c', (Row.cons k t r₂).look l = some c' → ∃ c, r.look l = some c ∧ SubX Γ c c' := by
          intro l c' hc
          simp only [Row.look, Row.access] at hc
          split at hc
          · cases hc
          · split at hc
            · rename_i e; cases hc; subst e; exact ⟨_, hl, hx⟩
            · exact ih₂ l c' hc
        exact ⟨fun l c' hc => (key l c' hc).elim fun c h => by rw [h.1]; rfl, key⟩
    | _, _, _, .rest _, _, hr', _, _, _ => hr'.elim
    | _, r, .tail (.nest r₂), .nest h, hr, hr', fr, k', w' => by
        have e : ∀ l, (Row.tail (.nest r₂)).look l = r₂.look l := fun l => by
          simp [Row.look, Row.access, Tail.access, Function.comp_def]
        obtain ⟨ih₁, ih₂⟩ := SubR.exact h hr hr' fr k' w'
        exact ⟨fun l c' hc => ih₁ l c' (e l ▸ hc), fun l c' hc => ih₂ l c' (e l ▸ hc)⟩
end

/-- **Without rests, the checker accepts whatever the rules allow.** -/
theorem sub_complete_restFree {Γ : KCtx} {s t : STy} (hs : s.Fine Γ) (ht : t.Fine Γ) (gs : s.Given)
    (gt : t.Expl) : (∃ e, sub Γ s t = some e) ↔ Sub Γ s t :=
  ⟨fun ⟨_, h⟩ => sub_sound hs ht h, fun h => sub_complete hs ht (h.exact gs gt hs ht)⟩

end OneML
