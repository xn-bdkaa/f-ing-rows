import OneML.Declared

/-!
# OneML: without rests, the checker misses nothing

`sub_iff_restFree`: for types without rests, the checker accepts exactly what the rules allow, if the type on the
right is *explicit* (`Expl`): every hidden type is declared before use, results of functions included. Every type
written in a program is. `Given` is the weaker condition on the left, which the type of every expression meets.
-/

namespace OneML

open Fw (Tm)

/-- No rests are bound. -/
def AllTy (ks : List Kind) : Prop := ∀ k ∈ ks, k.isRow = false

theorem AllTy.nil : AllTy [] := fun _ h => by cases h

theorem AllTy.append {k ks : List Kind} (h : AllTy k) (h' : AllTy ks) : AllTy (k ++ ks) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)

theorem AllTy.not_row {ks : List Kind} (h : AllTy ks) {i : Nat} {L : List Label} (hi : ks[i]? = some (.row L)) :
    False := by have := h _ (List.mem_of_getElem? hi); cases this

mutual
  /-- No rests, and every hidden type is declared before use. -/
  def STy.Expl : STy → Prop
    | .var _ _ | .int | .bool | .mu _ _ _ => True
    | .typ x => x.Expl
    | .str r => r.Expl
    | .fn ks s x => AllTy ks ∧ Declared ks s ∧ s.Expl ∧ x.Expl
    | .sum r => r.Expl
    | .pfn ks s t => AllTy ks ∧ Declared ks s ∧ s.Expl ∧ t.Expl
  def ATy.Expl : ATy → Prop
    | .ex ks s => AllTy ks ∧ Declared ks s ∧ s.Expl
  def Row.Expl : Row → Prop
    | .nil => True
    | .cons _ s r => s.Expl ∧ r.Expl
    | .tail t => t.Expl
  def Tail.Expl : Tail → Prop
    | .var _ => False
    | .nest r => r.Expl
end

mutual
  /-- The same, but hidden types of results may have lost their names. -/
  def STy.Given : STy → Prop
    | .var _ _ | .int | .bool | .mu _ _ _ => True
    | .typ x => x.Expl
    | .str r => r.Given
    | .fn ks s x => AllTy ks ∧ Declared ks s ∧ s.Expl ∧ x.Given
    | .sum r => r.Given
    | .pfn ks s t => AllTy ks ∧ Declared ks s ∧ s.Expl ∧ t.Given
  def ATy.Given : ATy → Prop
    | .ex ks s => AllTy ks ∧ s.Given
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
    | .var _ _, _ => trivial
    | .int, _ => trivial
    | .bool, _ => trivial
    | .typ _, h => h
    | .str r, h => Row.Expl.given (r := r) h
    | .fn _ _ x, h => ⟨h.1, h.2.1, h.2.2.1, ATy.Expl.given (x := x) h.2.2.2⟩
    | .mu _ _ _, _ => trivial
    | .sum r, h => Row.Expl.given (r := r) h
    | .pfn _ _ t, h => ⟨h.1, h.2.1, h.2.2.1, STy.Expl.given (s := t) h.2.2.2⟩
  theorem ATy.Expl.given : ∀ {x : ATy}, x.Expl → x.Given
    | .ex _ s, h => ⟨h.1, STy.Expl.given (s := s) h.2.2⟩
  theorem Row.Expl.given : ∀ {r : Row}, r.Expl → r.Given
    | .nil, _ => trivial
    | .cons _ s r, h => ⟨STy.Expl.given (s := s) h.1, Row.Expl.given (r := r) h.2⟩
    | .tail t, h => Tail.Expl.given (t := t) h
  theorem Tail.Expl.given : ∀ {t : Tail}, t.Expl → t.Given
    | .var _, h => h
    | .nest r, h => Row.Expl.given (r := r) h
end

mutual
  theorem STy.Expl.decl : ∀ {s : STy}, s.Expl → s.Decl
    | .var _ _, _ => trivial
    | .int, _ => trivial
    | .bool, _ => trivial
    | .typ x, h => ATy.Expl.sig (x := x) h
    | .str r, h => Row.Expl.decl (r := r) h
    | .fn _ s x, h => ⟨h.2.1, STy.Expl.decl (s := s) h.2.2.1, (ATy.Expl.sig (x := x) h.2.2.2).decl⟩
    | .mu _ _ _, _ => trivial
    | .sum r, h => Row.Expl.decl (r := r) h
    | .pfn _ s t, h => ⟨h.2.1, STy.Expl.decl (s := s) h.2.2.1, STy.Expl.decl (s := t) h.2.2.2⟩
  theorem ATy.Expl.sig : ∀ {x : ATy}, x.Expl → x.Sig
    | .ex _ s, h => ⟨h.2.1, STy.Expl.decl (s := s) h.2.2⟩
  theorem Row.Expl.decl : ∀ {r : Row}, r.Expl → r.Decl
    | .nil, _ => trivial
    | .cons _ s r, h => ⟨STy.Expl.decl (s := s) h.1, Row.Expl.decl (r := r) h.2⟩
    | .tail t, h => Tail.Expl.decl (t := t) h
  theorem Tail.Expl.decl : ∀ {t : Tail}, t.Expl → t.Decl
    | .var _, h => h.elim
    | .nest r, h => Row.Expl.decl (r := r) h
end

mutual
  theorem STy.Given.decl : ∀ {s : STy}, s.Given → s.Decl
    | .var _ _, _ => trivial
    | .int, _ => trivial
    | .bool, _ => trivial
    | .typ x, h => ATy.Expl.sig (x := x) h
    | .str r, h => Row.Given.decl (r := r) h
    | .fn _ s x, h => ⟨h.2.1, STy.Expl.decl (s := s) h.2.2.1, ATy.Given.decl (x := x) h.2.2.2⟩
    | .mu _ _ _, _ => trivial
    | .sum r, h => Row.Given.decl (r := r) h
    | .pfn _ s t, h => ⟨h.2.1, STy.Expl.decl (s := s) h.2.2.1, STy.Given.decl (s := t) h.2.2.2⟩
  theorem ATy.Given.decl : ∀ {x : ATy}, x.Given → x.Decl
    | .ex _ s, h => STy.Given.decl (s := s) h.2
  theorem Row.Given.decl : ∀ {r : Row}, r.Given → r.Decl
    | .nil, _ => trivial
    | .cons _ s r, h => ⟨STy.Given.decl (s := s) h.1, Row.Given.decl (r := r) h.2⟩
    | .tail t, h => Tail.Given.decl (t := t) h
  theorem Tail.Given.decl : ∀ {t : Tail}, t.Given → t.Decl
    | .var _, h => h.elim
    | .nest r, h => Row.Given.decl (r := r) h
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

mutual
  theorem STy.expl_of_small : ∀ s : STy, s.small = true → s.Expl
    | .var _ _, _ => trivial
    | .int, _ => trivial
    | .bool, _ => trivial
    | .typ x, h => ATy.expl_of_small x h
    | .str r, h => Row.expl_of_small r h
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        exact ⟨.nil, .nil _, STy.expl_of_small s hs, ATy.expl_of_small x hx⟩
    | .mu _ _ _, _ => trivial
    | .sum r, h => Row.expl_of_small r h
    | .pfn _ _ _, h => by cases h
  theorem ATy.expl_of_small : ∀ x : ATy, x.small = true → x.Expl
    | .ex ks s, h => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨rfl, hs⟩ := h
        exact ⟨.nil, .nil _, STy.expl_of_small s hs⟩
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

/-! ## Renaming and filling in -/

mutual
  theorem STy.Expl.rename : ∀ {s : STy} (f : Nat → Nat), s.Expl → (s.rename f).Expl
    | .var _ _, _, _ => trivial
    | .int, _, _ => trivial
    | .bool, _, _ => trivial
    | .typ x, f, h => ATy.Expl.rename (x := x) f h
    | .str r, f, h => Row.Expl.rename (r := r) f h
    | .fn _ s x, f, h => ⟨h.1, h.2.1.rename f, STy.Expl.rename (s := s) _ h.2.2.1, ATy.Expl.rename (x := x) _ h.2.2.2⟩
    | .mu _ _ _, _, _ => trivial
    | .sum r, f, h => Row.Expl.rename (r := r) f h
    | .pfn _ s x, f, h => ⟨h.1, h.2.1.rename f, STy.Expl.rename (s := s) _ h.2.2.1, STy.Expl.rename (s := x) _ h.2.2.2⟩
  theorem ATy.Expl.rename : ∀ {x : ATy} (f : Nat → Nat), x.Expl → (x.rename f).Expl
    | .ex _ s, f, h => ⟨h.1, h.2.1.rename f, STy.Expl.rename (s := s) _ h.2.2⟩
  theorem Row.Expl.rename : ∀ {r : Row} (f : Nat → Nat), r.Expl → (r.rename f).Expl
    | .nil, _, _ => trivial
    | .cons _ s r, f, h => ⟨STy.Expl.rename (s := s) f h.1, Row.Expl.rename (r := r) f h.2⟩
    | .tail t, f, h => Tail.Expl.rename (t := t) f h
  theorem Tail.Expl.rename : ∀ {t : Tail} (f : Nat → Nat), t.Expl → (t.rename f).Expl
    | .var _, _, h => h
    | .nest r, f, h => Row.Expl.rename (r := r) f h
end

mutual
  theorem STy.Given.rename : ∀ {s : STy} (f : Nat → Nat), s.Given → (s.rename f).Given
    | .var _ _, _, _ => trivial
    | .int, _, _ => trivial
    | .bool, _, _ => trivial
    | .typ x, f, h => ATy.Expl.rename (x := x) f h
    | .str r, f, h => Row.Given.rename (r := r) f h
    | .fn _ s x, f, h => ⟨h.1, h.2.1.rename f, STy.Expl.rename (s := s) _ h.2.2.1, ATy.Given.rename (x := x) _ h.2.2.2⟩
    | .mu _ _ _, _, _ => trivial
    | .sum r, f, h => Row.Given.rename (r := r) f h
    | .pfn _ s x, f, h => ⟨h.1, h.2.1.rename f, STy.Expl.rename (s := s) _ h.2.2.1, STy.Given.rename (s := x) _ h.2.2.2⟩
  theorem ATy.Given.rename : ∀ {x : ATy} (f : Nat → Nat), x.Given → (x.rename f).Given
    | .ex _ s, f, h => ⟨h.1, STy.Given.rename (s := s) _ h.2⟩
  theorem Row.Given.rename : ∀ {r : Row} (f : Nat → Nat), r.Given → (r.rename f).Given
    | .nil, _, _ => trivial
    | .cons _ s r, f, h => ⟨STy.Given.rename (s := s) f h.1, Row.Given.rename (r := r) f h.2⟩
    | .tail t, f, h => Tail.Given.rename (t := t) f h
  theorem Tail.Given.rename : ∀ {t : Tail} (f : Nat → Nat), t.Given → (t.rename f).Given
    | .var _, _, h => h
    | .nest r, f, h => Row.Given.rename (r := r) f h
end

mutual
  theorem STy.Expl.subst : ∀ {s : STy} {σ : Subst} {Γ Δ : KCtx}, s.Expl → σ.WK Γ Δ → s.WK Γ → (s.subst σ).Expl
    | .var i as, σ, _, _, _, w, k => STy.expl_of_small _ (STy.small_subst _ w k k.2.1)
    | .int, _, _, _, _, _, _ => trivial
    | .bool, _, _, _, _, _, _ => trivial
    | .typ x, _, _, _, h, w, k => ATy.Expl.subst (x := x) h w k
    | .str r, _, _, _, h, w, k => Row.Expl.subst (r := r) h w k
    | .fn ks s x, σ, _, _, h, w, k => ⟨h.1, h.2.1.subst σ, STy.Expl.subst (s := s) h.2.2.1 (w.lift ks) k.1,
        ATy.Expl.subst (x := x) h.2.2.2 (w.lift ks) k.2⟩
    | .mu _ _ _, _, _, _, _, _, _ => trivial
    | .sum r, _, _, _, h, w, k => Row.Expl.subst (r := r) h w k.2
    | .pfn ks s x, σ, _, _, h, w, k => ⟨h.1, h.2.1.subst σ, STy.Expl.subst (s := s) h.2.2.1 (w.lift ks) k.1,
        STy.Expl.subst (s := x) h.2.2.2 (w.lift ks) k.2⟩
  theorem ATy.Expl.subst : ∀ {x : ATy} {σ : Subst} {Γ Δ : KCtx}, x.Expl → σ.WK Γ Δ → x.WK Γ → (x.subst σ).Expl
    | .ex ks s, σ, _, _, h, w, k => ⟨h.1, h.2.1.subst σ, STy.Expl.subst (s := s) h.2.2 (w.lift ks) k⟩
  theorem Row.Expl.subst : ∀ {r : Row} {σ : Subst} {Γ Δ : KCtx}, r.Expl → σ.WK Γ Δ → r.WK Γ → (r.subst σ).Expl
    | .nil, _, _, _, _, _, _ => trivial
    | .cons _ s r, _, _, _, h, w, k => ⟨STy.Expl.subst (s := s) h.1 w k.1, Row.Expl.subst (r := r) h.2 w k.2⟩
    | .tail t, _, _, _, h, w, k => Tail.Expl.subst (t := t) h w k
  theorem Tail.Expl.subst : ∀ {t : Tail} {σ : Subst} {Γ Δ : KCtx}, t.Expl → σ.WK Γ Δ → t.WK Γ → (t.subst σ).Expl
    | .var _, _, _, _, h, _, _ => h.elim
    | .nest r, _, _, _, h, w, k => Row.Expl.subst (r := r) h w k
end

mutual
  theorem STy.Given.subst : ∀ {s : STy} {σ : Subst} {Γ Δ : KCtx}, s.Given → σ.WK Γ Δ → s.WK Γ → (s.subst σ).Given
    | .var i as, σ, _, _, _, w, k => (STy.expl_of_small _ (STy.small_subst _ w k k.2.1)).given
    | .int, _, _, _, _, _, _ => trivial
    | .bool, _, _, _, _, _, _ => trivial
    | .typ x, _, _, _, h, w, k => ATy.Expl.subst (x := x) h w k
    | .str r, _, _, _, h, w, k => Row.Given.subst (r := r) h w k
    | .fn ks s x, σ, _, _, h, w, k => ⟨h.1, h.2.1.subst σ, STy.Expl.subst (s := s) h.2.2.1 (w.lift ks) k.1,
        ATy.Given.subst (x := x) h.2.2.2 (w.lift ks) k.2⟩
    | .mu _ _ _, _, _, _, _, _, _ => trivial
    | .sum r, _, _, _, h, w, k => Row.Given.subst (r := r) h w k.2
    | .pfn ks s x, σ, _, _, h, w, k => ⟨h.1, h.2.1.subst σ, STy.Expl.subst (s := s) h.2.2.1 (w.lift ks) k.1,
        STy.Given.subst (s := x) h.2.2.2 (w.lift ks) k.2⟩
  theorem ATy.Given.subst : ∀ {x : ATy} {σ : Subst} {Γ Δ : KCtx}, x.Given → σ.WK Γ Δ → x.WK Γ → (x.subst σ).Given
    | .ex ks s, σ, _, _, h, w, k => ⟨h.1, STy.Given.subst (s := s) h.2 (w.lift ks) k⟩
  theorem Row.Given.subst : ∀ {r : Row} {σ : Subst} {Γ Δ : KCtx}, r.Given → σ.WK Γ Δ → r.WK Γ → (r.subst σ).Given
    | .nil, _, _, _, _, _, _ => trivial
    | .cons _ s r, _, _, _, h, w, k => ⟨STy.Given.subst (s := s) h.1 w k.1, Row.Given.subst (r := r) h.2 w k.2⟩
    | .tail t, _, _, _, h, w, k => Tail.Given.subst (t := t) h w k
  theorem Tail.Given.subst : ∀ {t : Tail} {σ : Subst} {Γ Δ : KCtx}, t.Given → σ.WK Γ Δ → t.WK Γ → (t.subst σ).Given
    | .var _, _, _, _, h, _, _ => h.elim
    | .nest r, _, _, _, h, w, k => Row.Given.subst (r := r) h w k
end

/-! ## A small type is only equivalent to small types -/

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

/-- The larger sum has every alternative of the smaller. -/
theorem SubV.look {Γ : KCtx} {r' : Row} {l : Label} {c : STy} : ∀ {r : Row}, SubV Γ r r' →
    r.look l = some c → ∃ c', r'.look l = some c' ∧ Sub Γ c c'
  | _, .nil, h => by simp [Row.look, Row.access] at h
  | .cons k _ _, .cons hac hs h', h => by
      simp only [Row.look, Row.access] at h
      split at h
      · cases h
      · split at h
        · rename_i e; cases h; subst e; exact ⟨_, by simp [Row.look, hac], hs⟩
        · exact SubV.look h' h

/-- A hidden type cannot be equivalent to anything from outside its binder. -/
theorem Root.not_mutual {i u d : Nat} {ps : List Nat} {b : STy} (h : Root i u d ps b) : ps = [] →
    ∀ {Γ Δ : KCtx} {σ : Subst} {f : Nat → Nat} {a : STy}, (∀ j, f j ≠ i) → a.small = true →
      Sub Γ a (b.subst σ) → Sub Δ b (a.rename f) → False := by
  induction h with
  | @here i u d ps =>
    intro e Γ Δ σ f a hf ha h₁ h₂
    subst e
    simp only [STy.subst] at h₁
    cases a with
    | typ x =>
      obtain ⟨kx, c⟩ := x
      simp only [STy.small, ATy.small, Bool.and_eq_true, List.isEmpty_iff] at ha
      obtain ⟨rfl, -⟩ := ha
      simp only [STy.rename, ATy.rename] at h₂
      cases h₂ with
      | typ hA _ => cases hA with
        | ex w _ hS =>
          simp only [List.length_nil] at hS
          rw [STy.inst_nil] at hS
          cases c with
          | var j as =>
            simp only [STy.rename, liftR_zero] at hS
            cases as with
            | nil => cases hS; exact hf j rfl
            | cons => cases hS
          | _ => simp only [STy.rename] at hS; cases hS
    | _ => cases h₁
  | field hl _ ih =>
    intro e Γ Δ σ f a hf ha h₁ h₂
    simp only [STy.subst] at h₁
    cases a with
    | str r =>
      cases h₁ with
      | str h₁ =>
        obtain ⟨c, hc, hs⟩ := h₁.look (Row.look_subst_hit σ hl)
        cases h₂ with
        | str h₂ =>
          obtain ⟨c', hc', hs'⟩ := h₂.look (c' := c.rename f) (by rw [Row.look_rename, hc]; rfl)
          rw [hl] at hc'; cases hc'
          exact ih e hf (Row.look_small ha hc) hs hs'
    | _ => cases h₁
  | pfn _ _ =>
    intro e Γ Δ σ f a hf ha h₁ h₂
    simp only [STy.subst] at h₁
    cases h₁; cases ha

/-- If a small `a` fits `b` with `ks` filled in, and `b` fits `a` with `ks` unknown, there is nothing to fill in. -/
theorem no_binders {Γ : KCtx} {ks : List Kind} {a b : STy} {σ : Subst} (hk : AllTy ks) (hb : Declared ks b)
    (h₁ : Sub Γ a (b.subst σ)) (h₂ : Sub (ks ++ Γ) b (a.rename (· + ks.length))) (ha : a.small = true) :
    ks = [] := by
  cases ks with
  | nil => rfl
  | cons k ks =>
    exfalso
    cases k with
    | row L => have := hk _ (List.mem_cons_self ..); cases this
    | ty n => exact (hb 0 n rfl).not_mutual rfl (fun j => by simp) ha h₁ h₂

mutual
  theorem Row.small_iff : ∀ r : Row, r.small = true ↔ (∀ f ∈ r.fields, f.2.small = true) ∧ r.rest = none
    | .nil => by simp [Row.small, Row.fields, Row.rest]
    | .cons l s r => by simp [Row.small, Row.fields, Row.rest, Row.small_iff r, and_assoc]
    | .tail t => by simpa [Row.small, Row.fields, Row.rest] using Tail.small_iff t
  theorem Tail.small_iff : ∀ t : Tail, t.small = true ↔ (∀ f ∈ t.fields, f.2.small = true) ∧ t.rest = none
    | .var _ => by simp [Tail.small, Tail.fields, Tail.rest]
    | .nest r => by simpa [Tail.small, Tail.fields, Tail.rest] using Row.small_iff r
end

theorem STy.inst_shift (w : Wits) (m : Nat) (s : STy) : s.subst (w.inst 0 m) = s.rename (· + m) := by
  rw [STy.subst_ext (OneML.inst_nil w m), STy.subst_ren]

mutual
  theorem small_mutual : ∀ {Γ : KCtx} (a b : STy), Sub Γ a b → Sub Γ b a → a.small = true → b.Expl → b.Fine Γ →
      b.small = true
    | _, .var _ _, _, h, _, ha, _, _ => by cases h; exact ha
    | _, .int, _, h, _, _, _, _ => by cases h; rfl
    | _, .bool, _, h, _, _, _, _ => by cases h; rfl
    | _, .typ x, _, h, _, ha, hb, fb => by
        cases h with
        | typ h₁ h₂ => exact small_mutualA x _ h₁ h₂ ha hb fb
    | _, .str r, _, h, h', ha, hb, fb => by
        cases h with
        | @str _ _ r' h₁ => cases h' with
          | str h₂ =>
            refine (Row.small_iff r').mpr ⟨fun g hg => ?_, ((Row.expl_iff r').mp hb).2⟩
            have hc' := fb.2.1.look hg
            obtain ⟨c, hc, hs⟩ := h₁.look hc'
            obtain ⟨d, hd, hs'⟩ := h₂.look hc
            rw [hc'] at hd; cases hd
            have := Row.look_size (fun _ => 0) 1 hc
            exact small_mutual c g.2 hs hs' (Row.look_small ha hc) (Row.Expl.look hb hc') (Row.look_fine fb hc')
    | Γ, .fn ks s x, _, h, h', ha, hb, fb => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at ha
        obtain ⟨⟨rfl, hs⟩, hx⟩ := ha
        cases h with
        | @fn _ _ _ _ ks' s' x' w hw h₁ h₂ => cases h' with
          | fn w' hw' k₁ k₂ =>
            obtain rfl : ks' = [] := no_binders hb.1 hb.2.1 k₁ (by rw [← STy.inst_shift w]; exact h₁) hs
            simp only [List.length_nil, STy.inst_nil, ATy.inst_nil, List.nil_append] at h₁ h₂ k₁ k₂
            simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff]
            exact ⟨⟨trivial, small_mutual s s' k₁ h₁ hs hb.2.2.1 ⟨fb.1.1, fb.2.1⟩⟩,
              small_mutualA x x' h₂ k₂ hx hb.2.2.2 ⟨fb.1.2, fb.2.2⟩⟩
    | _, .mu _ _ _, _, h, _, ha, _, _ => by cases h; exact ha
    | _, .sum r, _, h, h', ha, hb, fb => by
        cases h with
        | @sum _ _ r' h₁ => cases h' with
          | sum h₂ =>
            refine (Row.small_iff r').mpr ⟨fun g hg => ?_, ((Row.expl_iff r').mp hb).2⟩
            have hc' := fb.2.1.look hg
            obtain ⟨c, hc, hs'⟩ := h₂.look hc'
            obtain ⟨d, hd, hs⟩ := h₁.look hc
            rw [hc'] at hd; cases hd
            have := Row.look_size (fun _ => 0) 1 hc
            exact small_mutual c g.2 hs hs' (Row.look_small ha hc) (Row.Expl.look hb hc') (Row.look_fineV fb hc')
    | _, .pfn _ _ _, _, _, _, ha, _, _ => by cases ha
  termination_by _ a => a.wt (fun _ => 0) 1
  decreasing_by all_goals simp only [STy.wt]; omega
  theorem small_mutualA : ∀ {Γ : KCtx} (a b : ATy), SubA Γ a b → SubA Γ b a → a.small = true → b.Expl → b.Fine Γ →
      b.small = true
    | Γ, .ex ks s, _, h, h', ha, hb, fb => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at ha
        obtain ⟨rfl, hs⟩ := ha
        cases h with
        | @ex _ _ _ ks' s' w hw h₁ => cases h' with
          | ex w' hw' k₁ =>
            obtain rfl : ks' = [] := no_binders hb.1 hb.2.1 h₁ (by rw [← STy.inst_shift w']; exact k₁) hs
            simp only [List.length_nil, STy.inst_nil, List.nil_append] at h₁ k₁
            simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff]
            exact ⟨trivial, small_mutual s s' h₁ k₁ hs hb.2.2 fb⟩
  termination_by _ a => a.wt (fun _ => 0) 1
  decreasing_by simp only [ATy.wt]; omega
end

/-! ## Without rests, every derivation is exact -/

theorem exact_restFree {ks ks' : List Kind} {s s' : STy} {w : Wits} (hk : AllTy ks) (h : Declared ks s') :
    Exact ks s (s'.under ks ks') w where
  types := h.rename _
  rows _ _ hi := (hk.not_row hi).elim

mutual
  theorem Sub.exact : ∀ {Γ : KCtx} {s t : STy}, Sub Γ s t → s.Given → t.Expl → s.Fine Γ → t.Fine Γ → SubX Γ s t
    | _, _, _, .var, _, _, _, _ => .var
    | _, _, _, .int, _, _, _, _ => .int
    | _, _, _, .bool, _, _, _, _ => .bool
    | _, _, _, .typ (x := x) (y := y) h₁ h₂, hs, ht, fs, ft => by
        refine .typ ?_ (SubA.exact h₁ (ATy.Expl.given hs) ht fs ft) (SubA.exact h₂ (ATy.Expl.given ht) hs ft fs)
        cases hx : x.small with
        | true => exact (small_mutualA x y h₁ h₂ hx ht ft).symm
        | false =>
          cases hy : y.small with
          | false => rfl
          | true => exact hx.symm.trans (small_mutualA y x h₂ h₁ hy hs fs)
    | _, _, _, .str h, hs, ht, fs, ft => by
        have key := SubR.exact h hs ht fs ft.1 ft.2.2
        refine .str (fun l c' hc => (key l c' hc).elim fun c h => by rw [h.1]; rfl) (fun l c c' hc hc' => ?_)
          (fun j hj => ?_)
        · obtain ⟨d, hd, hx⟩ := key l c' hc'
          rw [hc] at hd; cases hd; exact hx
        · rw [((Row.expl_iff _).mp ht).2] at hj; cases hj
    | _, _, _, .fn w hw h₁ h₂, hs, ht, fs, ft => by
        have hv := Wits.ok_iff.mp hw
        exact .fn w hv (exact_restFree hs.1 hs.2.1)
          (Sub.exact h₁ (STy.Expl.given ht.2.2.1) (STy.Expl.subst hs.2.2.1 (hv.inst _).wk fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst (hv.inst _) ⟨fs.1.1, fs.2.1⟩))
          (SubA.exact h₂ (ATy.Given.subst hs.2.2.2 (hv.inst _).wk fs.1.2) ht.2.2.2
            (ATy.Fine.subst (hv.inst _) ⟨fs.1.2, fs.2.2⟩) ⟨ft.1.2, ft.2.2⟩)
    | _, _, _, .mu, _, _, _, _ => .mu
    | _, _, _, .sum h, hs, ht, fs, ft => by
        have key := SubV.exact h hs ht fs.1.2 fs.2.2 ft
        refine .sum (fun l c hc => (key l c hc).elim fun c h => by rw [h.1]; rfl) (fun l c c' hc hc' => ?_)
        obtain ⟨d, hd, hx⟩ := key l c hc
        rw [hc'] at hd; cases hd; exact hx
    | _, _, _, .pfn w hw h₁ h₂, hs, ht, fs, ft => by
        have hv := Wits.ok_iff.mp hw
        exact .pfn w hv (exact_restFree hs.1 hs.2.1)
          (Sub.exact h₁ (STy.Expl.given ht.2.2.1) (STy.Expl.subst hs.2.2.1 (hv.inst _).wk fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst (hv.inst _) ⟨fs.1.1, fs.2.1⟩))
          (Sub.exact h₂ (STy.Given.subst hs.2.2.2 (hv.inst _).wk fs.1.2) ht.2.2.2
            (STy.Fine.subst (hv.inst _) ⟨fs.1.2, fs.2.2⟩) ⟨ft.1.2, ft.2.2⟩)
    | _, _, _, .pfnFn w hw h₁ h₂, hs, ht, fs, ft => by
        have hv := Wits.ok_iff.mp hw
        have f₂ := STy.Fine.subst (hv.inst _) ⟨fs.1.2, fs.2.2⟩
        exact .pfnFn w hv (exact_restFree hs.1 hs.2.1)
          (Sub.exact h₁ (STy.Expl.given ht.2.2.1) (STy.Expl.subst hs.2.2.1 (hv.inst _).wk fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst (hv.inst _) ⟨fs.1.1, fs.2.1⟩))
          (SubA.exact h₂ ⟨.nil, STy.Given.subst hs.2.2.2 (hv.inst _).wk fs.1.2⟩ ht.2.2.2 f₂ ⟨ft.1.2, ft.2.2⟩)
  theorem SubA.exact : ∀ {Γ : KCtx} {x y : ATy}, SubA Γ x y → x.Given → y.Expl → x.Fine Γ → y.Fine Γ →
      SubXA Γ x y
    | _, _, _, .ex w hw h, hx, hy, fx, fy => by
        have hv := Wits.ok_iff.mp hw
        exact .ex w hv (exact_restFree hy.1 hy.2.1)
          (Sub.exact h hx.2 (STy.Expl.subst hy.2.2 (hv.inst _).wk fy.1) fx (STy.Fine.subst (hv.inst _) fy))
  theorem SubR.exact : ∀ {Γ : KCtx} {r r' : Row}, SubR Γ r r' → r.Given → r'.Expl → (STy.str r).Fine Γ →
      r'.WK Γ → r'.WF Γ → ∀ l c', r'.look l = some c' → ∃ c, r.look l = some c ∧ SubX Γ c c'
    | _, _, _, .nil, _, _, _, _, _ => fun l c' h => by simp [Row.look, Row.access] at h
    | Γ, r, .cons k t r₂, .cons hac h h', hr, hr', fr, k', w' => by
        have ih := SubR.exact h' hr hr'.2 fr k'.2 w'.2
        have hl := show r.look k = _ by simp [Row.look, hac]; rfl
        have hx := Sub.exact h (Row.Given.look hr hl) hr'.1 (Row.look_fine fr hl) ⟨k'.1, w'.1⟩
        intro l c' hc
        simp only [Row.look, Row.access] at hc
        split at hc
        · cases hc
        · split at hc
          · rename_i e; cases hc; subst e; exact ⟨_, hl, hx⟩
          · exact ih l c' hc
    | _, _, _, .rest _, _, hr', _, _, _ => hr'.elim
    | _, r, .tail (.nest r₂), .nest h, hr, hr', fr, k', w' => by
        have e : ∀ l, (Row.tail (.nest r₂)).look l = r₂.look l := fun l => by
          simp [Row.look, Row.access, Tail.access, Function.comp_def]
        have ih := SubR.exact h hr hr' fr k' w'
        exact fun l c' hc => ih l c' (e l ▸ hc)
  theorem SubV.exact : ∀ {Γ : KCtx} {r r' : Row}, SubV Γ r r' → r.Given → r'.Expl → r.WK Γ → r.WF Γ →
      (STy.sum r').Fine Γ → ∀ l c, r.look l = some c → ∃ c', r'.look l = some c' ∧ SubX Γ c c'
    | _, _, _, .nil, _, _, _, _, _ => fun l c' h => by simp [Row.look, Row.access] at h
    | Γ, .cons k s r₂, r', .cons hac h h', hr, hr', kr, wr, fr' => by
        have ih := SubV.exact h' hr.2 hr' kr.2 wr.2 fr'
        have hl := show r'.look k = _ by simp [Row.look, hac]; rfl
        have hx := Sub.exact h hr.1 (Row.Expl.look hr' hl) ⟨kr.1, wr.1⟩ (Row.look_fineV fr' hl)
        intro l c hc
        simp only [Row.look, Row.access] at hc
        split at hc
        · cases hc
        · split at hc
          · rename_i e; cases hc; subst e; exact ⟨_, hl, hx⟩
          · exact ih l c hc
end

/-- **Without rests, the checker accepts exactly what the rules allow.** -/
theorem sub_iff_restFree {Γ : KCtx} {s t : STy} (hs : s.Fine Γ) (ht : t.Fine Γ) (gs : s.Given)
    (gt : t.Expl) : (∃ e, sub Γ s t = some e) ↔ Sub Γ s t :=
  ⟨fun ⟨_, h⟩ => sub_sound _ _ _ _ h, fun h => sub_complete hs ht (h.exact gs gt hs ht)⟩

theorem subA_iff_restFree {Γ : KCtx} {x y : ATy} (hx : x.Fine Γ) (hy : y.Fine Γ) (gx : x.Given)
    (gy : y.Expl) : (∃ e, subA Γ x y = some e) ↔ SubA Γ x y :=
  ⟨fun ⟨_, h⟩ => subA_sound _ _ _ _ h, fun h => (h.exact gx gy hx hy).complete hx hy⟩

end OneML
