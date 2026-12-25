import OneML.Syntax

/-!
# OneML: why the checker stops

Types are compared by three counters, in this order (`docs/1ml.md`):

    ⟨row binders, all binders, size⟩

* Filling in a row removes a row binder. What is filled in is plain, so no row binder comes back, though
  other binders and size may grow.
* Filling in a type removes a binder. What is filled in is small, so only size may grow.
* Every other step looks inside a type, so size shrinks.

The three counters are one function, `wt b u`: `b k` for each binder of kind `k`, `u` for each node.
Filling in variables keeps a counter when what is filled in weighs as much as a variable
(`STy.wt_subst`).
-/

namespace OneML

open RowModules (Label)

def ksum (b : Kind → Nat) (ks : List Kind) : Nat := (ks.map b).sum

mutual
  def STy.wt (b : Kind → Nat) (u : Nat) : STy → Nat
    | .var _ | .int | .bool => u
    | .typ x => u + x.wt b u
    | .str r => u + r.wt b u
    | .fn ks s x => u + ksum b ks + s.wt b u + x.wt b u
  def ATy.wt (b : Kind → Nat) (u : Nat) : ATy → Nat
    | .ex ks s => u + ksum b ks + s.wt b u
  def Row.wt (b : Kind → Nat) (u : Nat) : Row → Nat
    | .nil => u
    | .cons _ s r => u + s.wt b u + r.wt b u
    | .tail t => u + t.wt b u
  def Tail.wt (b : Kind → Nat) (u : Nat) : Tail → Nat
    | .var _ => u
    | .nest r => u + r.wt b u
end

/-! ## Renaming and filling in -/

mutual
  theorem STy.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ s : STy,
      (s.rename f).wt b u = s.wt b u
    | .var _ | .int | .bool => rfl
    | .typ x => by simp [STy.rename, STy.wt, ATy.wt_rename b u f x]
    | .str r => by simp [STy.rename, STy.wt, Row.wt_rename b u f r]
    | .fn ks s x => by simp [STy.rename, STy.wt, STy.wt_rename b u _ s, ATy.wt_rename b u _ x]
  theorem ATy.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ x : ATy,
      (x.rename f).wt b u = x.wt b u
    | .ex ks s => by simp [ATy.rename, ATy.wt, STy.wt_rename b u _ s]
  theorem Row.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ r : Row,
      (r.rename f).wt b u = r.wt b u
    | .nil => rfl
    | .cons _ s r => by simp [Row.rename, Row.wt, STy.wt_rename b u f s, Row.wt_rename b u f r]
    | .tail t => by simp [Row.rename, Row.wt, Tail.wt_rename b u f t]
  theorem Tail.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ t : Tail,
      (t.rename f).wt b u = t.wt b u
    | .var _ => rfl
    | .nest r => by simp [Tail.rename, Tail.wt, Row.wt_rename b u f r]
end

/-- What `σ` fills in weighs as much as a variable. -/
def Subst.Light (σ : Subst) (b : Kind → Nat) (u : Nat) : Prop :=
  (∀ i, (σ.ty i).wt b u = u) ∧ ∀ i, (σ.row i).wt b u = u

theorem Subst.Light.lift {σ : Subst} {b : Kind → Nat} {u : Nat} (h : σ.Light b u) (n : Nat) :
    (σ.lift n).Light b u := by
  constructor <;> intro i <;> simp only [Subst.lift] <;> split
  · rfl
  · rw [STy.wt_rename]; exact h.1 _
  · rfl
  · rw [Tail.wt_rename]; exact h.2 _

mutual
  theorem STy.wt_subst {b : Kind → Nat} {u : Nat} : ∀ {σ : Subst} (s : STy), σ.Light b u →
      (s.subst σ).wt b u = s.wt b u
    | _, .var i, h => h.1 i
    | _, .int, _ | _, .bool, _ => rfl
    | _, .typ x, h => by simp [STy.subst, STy.wt, ATy.wt_subst x h]
    | _, .str r, h => by simp [STy.subst, STy.wt, Row.wt_subst r h]
    | _, .fn ks s x, h => by
        simp [STy.subst, STy.wt, STy.wt_subst s (h.lift ks.length), ATy.wt_subst x (h.lift ks.length)]
  theorem ATy.wt_subst {b : Kind → Nat} {u : Nat} : ∀ {σ : Subst} (x : ATy), σ.Light b u →
      (x.subst σ).wt b u = x.wt b u
    | _, .ex ks s, h => by simp [ATy.subst, ATy.wt, STy.wt_subst s (h.lift ks.length)]
  theorem Row.wt_subst {b : Kind → Nat} {u : Nat} : ∀ {σ : Subst} (r : Row), σ.Light b u →
      (r.subst σ).wt b u = r.wt b u
    | _, .nil, _ => rfl
    | _, .cons _ s r, h => by simp [Row.subst, Row.wt, STy.wt_subst s h, Row.wt_subst r h]
    | _, .tail t, h => by simp [Row.subst, Row.wt, Tail.wt_subst t h]
  theorem Tail.wt_subst {b : Kind → Nat} {u : Nat} : ∀ {σ : Subst} (t : Tail), σ.Light b u →
      (t.subst σ).wt b u = t.wt b u
    | _, .var i, h => h.2 i
    | _, .nest r, h => by simp [Tail.subst, Tail.wt, Row.wt_subst r h]
end

/-! ## Fields are smaller than their record -/

mutual
  theorem Row.access_wt (b : Kind → Nat) (u : Nat) {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → s.wt b u + u ≤ r.wt b u
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · split at h
          · cases h; simp only [Row.wt]; omega
          · have := Row.access_wt b u h; simp only [Row.wt]; omega
    | .tail t, _, _, h => by
        have := Tail.access_wt b u (t := t) (by simpa [Row.access] using h)
        simp only [Row.wt]; omega
  theorem Tail.access_wt (b : Kind → Nat) (u : Nat) {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → s.wt b u + u ≤ t.wt b u
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        have := Row.access_wt b u hq
        simp only [Tail.wt]; omega
end

/-! ## Small types bind nothing, plain types bind no row -/

mutual
  theorem STy.small_wt (b : Kind → Nat) : ∀ s : STy, s.small = true → s.wt b 0 = 0
    | .var _, _ | .int, _ | .bool, _ => rfl
    | .typ x, h => by simp [STy.wt, ATy.small_wt b x h]
    | .str r, h => by simp [STy.wt, Row.small_wt b r h]
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        simp [STy.wt, ksum, STy.small_wt b s hs, ATy.small_wt b x hx]
  theorem ATy.small_wt (b : Kind → Nat) : ∀ x : ATy, x.small = true → x.wt b 0 = 0
    | .ex ks s, h => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨rfl, hs⟩ := h
        simp [ATy.wt, ksum, STy.small_wt b s hs]
  theorem Row.small_wt (b : Kind → Nat) : ∀ r : Row, r.small = true → r.wt b 0 = 0
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row.small, Bool.and_eq_true] at h
        simp [Row.wt, STy.small_wt b s h.1, Row.small_wt b r h.2]
    | .tail t, h => by simp [Row.wt, Tail.small_wt b t h]
  theorem Tail.small_wt (b : Kind → Nat) : ∀ t : Tail, t.small = true → t.wt b 0 = 0
    | .var _, _ => rfl
    | .nest r, h => by simp [Tail.wt, Row.small_wt b r h]
end

/-- Counts the row binders. -/
def rowOne : Kind → Nat
  | .ty => 0
  | .row _ => 1

theorem ksum_rowOne : ∀ {ks : List Kind}, ks.all (!·.isRow) = true → ksum rowOne ks = 0
  | [], _ => rfl
  | .ty :: ks, h => by
      have := ksum_rowOne (ks := ks) (by simpa [Kind.isRow] using h)
      simpa [ksum, rowOne] using this
  | .row _ :: _, h => by simp [Kind.isRow] at h

mutual
  theorem STy.plain_wt : ∀ s : STy, s.plain = true → s.wt rowOne 0 = 0
    | .var _, _ | .int, _ | .bool, _ => rfl
    | .typ x, h => by simp [STy.wt, ATy.plain_wt x h]
    | .str r, h => by simp [STy.wt, Row.plain_wt r h]
    | .fn ks s x, h => by
        simp only [STy.plain, Bool.and_eq_true] at h
        simp [STy.wt, ksum_rowOne h.1.1, STy.plain_wt s h.1.2, ATy.plain_wt x h.2]
  theorem ATy.plain_wt : ∀ x : ATy, x.plain = true → x.wt rowOne 0 = 0
    | .ex ks s, h => by
        simp only [ATy.plain, Bool.and_eq_true] at h
        simp [ATy.wt, ksum_rowOne h.1, STy.plain_wt s h.2]
  theorem Row.plain_wt : ∀ r : Row, r.plain = true → r.wt rowOne 0 = 0
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row.plain, Bool.and_eq_true] at h
        simp [Row.wt, STy.plain_wt s h.1, Row.plain_wt r h.2]
    | .tail t, h => by simp [Row.wt, Tail.plain_wt t h]
  theorem Tail.plain_wt : ∀ t : Tail, t.plain = true → t.wt rowOne 0 = 0
    | .var _, _ => rfl
    | .nest r, h => by simp [Tail.wt, Row.plain_wt r h]
end

/-! ## The three counters, and what choices do to them -/

/-- Row binders, all binders, size. -/
def STy.w3 (s : STy) : Nat × Nat × Nat := (s.wt rowOne 0, s.wt (fun _ => 1) 0, s.wt (fun _ => 0) 1)
def ATy.w3 (x : ATy) : Nat × Nat × Nat := (x.wt rowOne 0, x.wt (fun _ => 1) 0, x.wt (fun _ => 0) 1)
def Row.w3 (r : Row) : Nat × Nat × Nat := (r.wt rowOne 0, r.wt (fun _ => 1) 0, r.wt (fun _ => 0) 1)

def add3 (a b : Nat × Nat × Nat) : Nat × Nat × Nat := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Lexicographic order, in a form `omega` can prove. -/
theorem lex3 {a b : Nat × Nat × Nat}
    (h : a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a b := by
  obtain ⟨a₁, a₂, a₃⟩ := a; obtain ⟨b₁, b₂, b₃⟩ := b
  dsimp only at h
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact .left _ _ h
  · exact .right _ (.left _ _ h)
  · exact .right _ (.right _ h)

/-- Choices with valid content for every variable: small types, plain rows, and nothing to choose for a
variable that is not a row. -/
structure Wits.Tame (w : Wits) (ks : List Kind) : Prop where
  small : ∀ i, (w.ty i).small = true
  plain : ∀ i, (w.row i).plain = true
  onlyRows : ks.all (!·.isRow) = true → ∀ i, w.row i = .nest .nil

/-- What filling in the variables `ks` does: row binders are kept; if `ks` has no row, all binders are
kept; if `ks` is empty, size is kept. -/
structure Fills (σ : Subst) (ks : List Kind) : Prop where
  rows : σ.Light rowOne 0
  binders : ksum rowOne ks = 0 → σ.Light (fun _ => 1) 0
  size : ks = [] → σ.Light (fun _ => 0) 1

theorem allTy_of_ksum : ∀ {ks : List Kind}, ksum rowOne ks = 0 → ks.all (!·.isRow) = true
  | [], _ => rfl
  | .ty :: ks, h => by
      have := allTy_of_ksum (ks := ks) (by simpa [ksum, rowOne] using h)
      simpa [Kind.isRow] using this
  | .row _ :: _, h => by simp [ksum, rowOne] at h

theorem Wits.Tame.fills {w : Wits} {ks : List Kind} (h : w.Tame ks) (m : Nat) :
    Fills (w.inst ks.length m) ks where
  rows := by
    constructor <;> intro i <;> simp only [Wits.inst] <;> split
    · exact STy.small_wt _ _ (h.small i)
    · rfl
    · exact Tail.plain_wt _ (h.plain i)
    · rfl
  binders h0 := by
    constructor <;> intro i <;> simp only [Wits.inst] <;> split
    · exact STy.small_wt _ _ (h.small i)
    · rfl
    · rw [h.onlyRows (allTy_of_ksum h0) i]; rfl
    · rfl
  size h0 := by subst h0; constructor <;> intro i <;> simp [Wits.inst, STy.wt, Tail.wt]

theorem ksum_one (ks : List Kind) : ksum (fun _ => 1) ks = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [ksum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- The arithmetic shared by all steps that fill in `ks`. `a` is what stays, `c` what is filled in,
`t` the whole. -/
theorem fill_dec {ks : List Kind} {a c c' t : Nat × Nat × Nat}
    (hr : c'.1 = c.1) (hb : ksum rowOne ks = 0 → c'.2.1 = c.2.1) (hs : ks = [] → c'.2.2 = c.2.2)
    (tr : a.1 + ksum rowOne ks + c.1 ≤ t.1) (tb : a.2.1 + ksum (fun _ => 1) ks + c.2.1 ≤ t.2.1)
    (ts : a.2.2 + c.2.2 < t.2.2) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (add3 a c') t := by
  apply lex3
  simp only [add3]
  by_cases h0 : ksum rowOne ks = 0
  · have := hb h0
    by_cases h1 : ks = []
    · have := hs h1; subst h1; simp only [ksum, List.map_nil, List.sum_nil] at *; omega
    · have : 0 < ks.length := List.length_pos_iff.mpr h1
      rw [ksum_one] at tb; omega
  · omega

theorem Fills.sty {σ : Subst} {ks : List Kind} (h : Fills σ ks) (s : STy) :
    (s.subst σ).w3.1 = s.w3.1 ∧ (ksum rowOne ks = 0 → (s.subst σ).w3.2.1 = s.w3.2.1) ∧
      (ks = [] → (s.subst σ).w3.2.2 = s.w3.2.2) :=
  ⟨STy.wt_subst s h.rows, fun h0 => STy.wt_subst s (h.binders h0), fun h0 => STy.wt_subst s (h.size h0)⟩

theorem Fills.aty {σ : Subst} {ks : List Kind} (h : Fills σ ks) (x : ATy) :
    (x.subst σ).w3.1 = x.w3.1 ∧ (ksum rowOne ks = 0 → (x.subst σ).w3.2.1 = x.w3.2.1) ∧
      (ks = [] → (x.subst σ).w3.2.2 = x.w3.2.2) :=
  ⟨ATy.wt_subst x h.rows, fun h0 => ATy.wt_subst x (h.binders h0), fun h0 => ATy.wt_subst x (h.size h0)⟩

theorem add3_comm (a b : Nat × Nat × Nat) : add3 a b = add3 b a := by
  simp [add3, Nat.add_comm]

/-! ## One lemma for each recursive call of the checker -/

abbrev Lt3 := Prod.Lex (α := Nat) (β := Nat × Nat) (· < ·) (Prod.Lex (· < ·) (· < ·))

theorem dec_typ (x y : ATy) : Lt3 (add3 x.w3 y.w3) (add3 (STy.typ x).w3 (STy.typ y).w3) :=
  lex3 (by simp only [add3, STy.w3, ATy.w3, STy.wt]; omega)

theorem dec_typ' (x y : ATy) : Lt3 (add3 y.w3 x.w3) (add3 (STy.typ x).w3 (STy.typ y).w3) := by
  rw [add3_comm]; exact dec_typ x y

theorem dec_str (r r' : Row) : Lt3 (add3 r.w3 r'.w3) (add3 (STy.str r).w3 (STy.str r').w3) :=
  lex3 (by simp only [add3, STy.w3, Row.w3, STy.wt]; omega)

theorem dec_dom {σ : Subst} {ks : List Kind} (h : Fills σ ks) (s : STy) (x : ATy) (ks' : List Kind)
    (s' : STy) (x' : ATy) :
    Lt3 (add3 s'.w3 (s.subst σ).w3) (add3 (STy.fn ks s x).w3 (STy.fn ks' s' x').w3) := by
  obtain ⟨h1, h2, h3⟩ := h.sty s
  exact fill_dec h1 h2 h3 (by simp only [add3, STy.w3, STy.wt]; omega)
    (by simp only [add3, STy.w3, STy.wt]; omega) (by simp only [add3, STy.w3, STy.wt]; omega)

theorem dec_cod {σ : Subst} {ks : List Kind} (h : Fills σ ks) (s : STy) (x : ATy) (ks' : List Kind)
    (s' : STy) (x' : ATy) :
    Lt3 (add3 (x.subst σ).w3 x'.w3) (add3 (STy.fn ks s x).w3 (STy.fn ks' s' x').w3) := by
  obtain ⟨h1, h2, h3⟩ := h.aty x
  rw [add3_comm]
  exact fill_dec h1 h2 h3 (by simp only [add3, STy.w3, ATy.w3, STy.wt]; omega)
    (by simp only [add3, STy.w3, ATy.w3, STy.wt]; omega)
    (by simp only [add3, STy.w3, ATy.w3, STy.wt]; omega)

theorem dec_ex {σ : Subst} {ks' : List Kind} (h : Fills σ ks') (ks : List Kind) (s s' : STy) :
    Lt3 (add3 s.w3 (s'.subst σ).w3) (add3 (ATy.ex ks s).w3 (ATy.ex ks' s').w3) := by
  obtain ⟨h1, h2, h3⟩ := h.sty s'
  exact fill_dec h1 h2 h3 (by simp only [add3, STy.w3, ATy.w3, ATy.wt]; omega)
    (by simp only [add3, STy.w3, ATy.w3, ATy.wt]; omega)
    (by simp only [add3, STy.w3, ATy.w3, ATy.wt]; omega)

theorem dec_field {r : Row} {l : Label} {p : List Label} {s : STy} (h : r.access l = some (p, s))
    (t : STy) (rest : Row) : Lt3 (add3 s.w3 t.w3) (add3 r.w3 (Row.cons l t rest).w3) := by
  have h1 := Row.access_wt rowOne 0 h
  have h2 := Row.access_wt (fun _ => 1) 0 h
  have h3 := Row.access_wt (fun _ => 0) 1 h
  exact lex3 (by simp only [add3, STy.w3, Row.w3, Row.wt]; omega)

theorem dec_rest (r : Row) (l : Label) (t : STy) (rest : Row) :
    Lt3 (add3 r.w3 rest.w3) (add3 r.w3 (Row.cons l t rest).w3) :=
  lex3 (by simp only [add3, Row.w3, Row.wt]; omega)

theorem dec_nest (r r' : Row) : Lt3 (add3 r.w3 r'.w3) (add3 r.w3 (Row.tail (.nest r')).w3) :=
  lex3 (by simp only [add3, Row.w3, Row.wt, Tail.wt]; omega)

end OneML
