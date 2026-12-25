import OneML.CoerceTyped

/-!
# OneML: the checker never cuts off a well-formed problem (theorem 2 of `docs/1ml.md`)

The checker goes on with a problem only if its weight got smaller (`Lt3`), which is why it always stops. Here:
on well-kinded types every such test succeeds. So the checker satisfies the same equations with the tests left
out (`find_pfn`, `choices_ty`, `choices_row`, `sub_fn`, `sub_pfn`, `sub_pfn_fn`, `subA_ex`): what it rejects, it
rejects for a reason other than its budget.

The weight counts row binders, then all binders, then size; variables still to be found count as binders.

* Filling in a constructor adds no binder: its body and its arguments are small. Size may grow, even more than
  once, as arguments are copied.
* Filling in a rest adds no row binder: rests are plain.
-/

namespace OneML

/-! ## Renaming keeps the weight -/

mutual
  theorem STy.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ s : STy, (s.rename f).wt b u = s.wt b u
    | .var _ as => by simp only [STy.rename, STy.wt, STys.wt_rename b u f as]
    | .int => rfl
    | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.wt, ATy.wt_rename b u f x]
    | .str r => by simp only [STy.rename, STy.wt, Row.wt_rename b u f r]
    | .fn ks s x => by simp only [STy.rename, STy.wt, STy.wt_rename b u _ s, ATy.wt_rename b u _ x]
    | .mu n c as => by simp only [STy.rename, STy.wt, STy.wt_rename b u _ c, STys.wt_rename b u f as]
    | .sum r => by simp only [STy.rename, STy.wt, Row.wt_rename b u f r]
    | .pfn ks s x => by simp only [STy.rename, STy.wt, STy.wt_rename b u _ s, STy.wt_rename b u _ x]
  theorem STys.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ s : STys, (s.rename f).wt b u = s.wt b u
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STys.wt, STy.wt_rename b u f a, STys.wt_rename b u f as]
  theorem ATy.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ x : ATy, (x.rename f).wt b u = x.wt b u
    | .ex ks s => by simp only [ATy.rename, ATy.wt, STy.wt_rename b u _ s]
  theorem Row.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ r : Row, (r.rename f).wt b u = r.wt b u
    | .nil => rfl
    | .cons _ s r => by simp only [Row.rename, Row.wt, STy.wt_rename b u f s, Row.wt_rename b u f r]
    | .tail t => by simp only [Row.rename, Row.wt, Tail.wt_rename b u f t]
  theorem Tail.wt_rename (b : Kind → Nat) (u : Nat) (f : Nat → Nat) : ∀ t : Tail, (t.rename f).wt b u = t.wt b u
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.wt, Row.wt_rename b u f r]
end

theorem STy.w3_rename (f : Nat → Nat) (s : STy) : (s.rename f).w3 = s.w3 := by simp only [STy.w3, STy.wt_rename]

/-! ## Small types bind nothing, plain types bind no row -/

mutual
  theorem STy.small_wt (b : Kind → Nat) : ∀ s : STy, s.small = true → s.wt b 0 = 0
    | .var _ as, h => by simp only [STy.wt, STys.small_wt b as h]
    | .int, _ => rfl
    | .bool, _ => rfl
    | .typ x, h => by simp only [STy.wt, ATy.small_wt b x h]
    | .str r, h => by simp only [STy.wt, Row.small_wt b r h]
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        simp [STy.wt, ksum, STy.small_wt b s hs, ATy.small_wt b x hx]
    | .mu _ c as, h => by
        simp only [STy.small, Bool.and_eq_true] at h
        simp only [STy.wt, STy.small_wt b c h.1, STys.small_wt b as h.2]
    | .sum r, h => by simp only [STy.wt, Row.small_wt b r h]
    | .pfn _ _ _, h => by cases h
  theorem STys.small_wt (b : Kind → Nat) : ∀ s : STys, s.small = true → s.wt b 0 = 0
    | .nil, _ => rfl
    | .cons a as, h => by
        simp only [STys.small, Bool.and_eq_true] at h
        simp only [STys.wt, STy.small_wt b a h.1, STys.small_wt b as h.2]
  theorem ATy.small_wt (b : Kind → Nat) : ∀ x : ATy, x.small = true → x.wt b 0 = 0
    | .ex ks s, h => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨rfl, hs⟩ := h
        simp [ATy.wt, ksum, STy.small_wt b s hs]
  theorem Row.small_wt (b : Kind → Nat) : ∀ r : Row, r.small = true → r.wt b 0 = 0
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row.small, Bool.and_eq_true] at h
        simp only [Row.wt, STy.small_wt b s h.1, Row.small_wt b r h.2]
    | .tail t, h => by simp only [Row.wt, Tail.small_wt b t h]
  theorem Tail.small_wt (b : Kind → Nat) : ∀ t : Tail, t.small = true → t.wt b 0 = 0
    | .var _, h => by cases h
    | .nest r, h => by simp only [Tail.wt, Row.small_wt b r h]
end

theorem ksum_rowOne : ∀ {ks : List Kind}, ks.all (!·.isRow) = true → ksum rowOne ks = 0
  | [], _ => rfl
  | .ty _ :: ks, h => by
      have := ksum_rowOne (ks := ks) (by simpa [Kind.isRow] using h)
      simpa [ksum, rowOne] using this
  | .row _ :: _, h => by simp [Kind.isRow] at h

/-- Arguments are not looked at by `plain`; they are small. -/
theorem args_wt {Γ : KCtx} {i : Nat} {as : STys} (b : Kind → Nat) (h : (STy.var i as).WK Γ) : as.wt b 0 = 0 :=
  STys.small_wt b as h.2.1

mutual
  theorem STy.plain_wt : ∀ {Γ : KCtx} (s : STy), s.WK Γ → s.plain = true → s.wt rowOne 0 = 0
    | _, .var _ _, w, _ => by simp only [STy.wt, args_wt _ w]
    | _, .int, _, _ => rfl
    | _, .bool, _, _ => rfl
    | _, .typ x, w, h => by simp only [STy.wt, ATy.plain_wt x w h]
    | _, .str r, w, h => by simp only [STy.wt, Row.plain_wt r w h]
    | _, .fn ks s x, w, h => by
        simp only [STy.plain, Bool.and_eq_true] at h
        simp only [STy.wt, ksum_rowOne h.1.1, STy.plain_wt s w.1 h.1.2, ATy.plain_wt x w.2 h.2]
    | _, .mu _ c as, w, _ => by simp only [STy.wt, STy.small_wt _ c w.1.1, STys.small_wt _ as w.2.2.1]
    | _, .sum r, w, h => by simp only [STy.wt, Row.plain_wt r w.2 h]
    | _, .pfn ks s x, w, h => by
        simp only [STy.plain, Bool.and_eq_true] at h
        simp only [STy.wt, ksum_rowOne h.1.1, STy.plain_wt s w.1 h.1.2, STy.plain_wt x w.2 h.2]
  theorem ATy.plain_wt : ∀ {Γ : KCtx} (x : ATy), x.WK Γ → x.plain = true → x.wt rowOne 0 = 0
    | _, .ex ks s, w, h => by
        simp only [ATy.plain, Bool.and_eq_true] at h
        simp only [ATy.wt, ksum_rowOne h.1, STy.plain_wt s w h.2]
  theorem Row.plain_wt : ∀ {Γ : KCtx} (r : Row), r.WK Γ → r.plain = true → r.wt rowOne 0 = 0
    | _, .nil, _, _ => rfl
    | _, .cons _ s r, w, h => by
        simp only [Row.plain, Bool.and_eq_true] at h
        simp only [Row.wt, STy.plain_wt s w.1 h.1, Row.plain_wt r w.2 h.2]
    | _, .tail t, w, h => by simp only [Row.wt, Tail.plain_wt t w h]
  theorem Tail.plain_wt : ∀ {Γ : KCtx} (t : Tail), t.WK Γ → t.plain = true → t.wt rowOne 0 = 0
    | _, .var _, _, _ => rfl
    | _, .nest r, w, h => by simp only [Tail.wt, Row.plain_wt r w h]
end

/-! ## Filling in keeps the binders -/

/-- The rests that `σ` fills in for the row variables of `Γ` count nothing. -/
def Subst.Light (σ : Subst) (Γ : KCtx) (b : Kind → Nat) : Prop :=
  ∀ i L, Γ[i]? = some (.row L) → (σ.row i).wt b 0 = 0

theorem Subst.Light.lift {σ : Subst} {Γ : KCtx} {b : Kind → Nat} (h : σ.Light Γ b) (ks : List Kind) :
    (σ.lift ks.length).Light (ks ++ Γ) b := by
  intro i L hi
  simp only [Subst.lift]
  by_cases hlt : i < ks.length
  · rw [ite_eq_left hlt]; rfl
  · rw [ite_eq_right hlt, Tail.wt_rename]
    rw [List.getElem?_append_right (by omega)] at hi
    exact h _ _ hi

mutual
  theorem STy.wt_subst {b : Kind → Nat} : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.WK Γ Δ → σ.Light Γ b →
      s.WK Γ → (s.subst σ).wt b 0 = s.wt b 0
    | σ, Γ, Δ, .var i as, w, _, h => by
        have e : ((STy.var i as).subst σ).small = true := STy.small_subst _ w h h.2.1
        rw [STy.small_wt b _ e]
        simp only [STy.wt, args_wt b h]
    | _, _, _, .int, _, _, _ => rfl
    | _, _, _, .bool, _, _, _ => rfl
    | _, _, _, .typ x, w, l, h => by simp only [STy.subst, STy.wt, ATy.wt_subst x w l h]
    | _, _, _, .str r, w, l, h => by simp only [STy.subst, STy.wt, Row.wt_subst r w l h]
    | _, _, _, .fn ks s x, w, l, h => by
        simp only [STy.subst, STy.wt, STy.wt_subst s (w.lift ks) (l.lift ks) h.1,
          ATy.wt_subst x (w.lift ks) (l.lift ks) h.2]
    | σ, Γ, Δ, .mu n c as, w, _, h => by
        have m : (STy.mu n c as).small = true := by simp only [STy.small, Bool.and_eq_true]; exact ⟨h.1.1, h.2.2.1⟩
        rw [STy.small_wt b _ (STy.small_subst _ w h m), STy.small_wt b _ m]
    | _, _, _, .sum r, w, l, h => by simp only [STy.subst, STy.wt, Row.wt_subst r w l h.2]
    | _, _, _, .pfn ks s x, w, l, h => by
        simp only [STy.subst, STy.wt, STy.wt_subst s (w.lift ks) (l.lift ks) h.1,
          STy.wt_subst x (w.lift ks) (l.lift ks) h.2]
  theorem ATy.wt_subst {b : Kind → Nat} : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.WK Γ Δ → σ.Light Γ b →
      x.WK Γ → (x.subst σ).wt b 0 = x.wt b 0
    | _, _, _, .ex ks s, w, l, h => by
        simp only [ATy.subst, ATy.wt, STy.wt_subst s (w.lift ks) (l.lift ks) h]
  theorem Row.wt_subst {b : Kind → Nat} : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.WK Γ Δ → σ.Light Γ b →
      r.WK Γ → (r.subst σ).wt b 0 = r.wt b 0
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons _ s r, w, l, h => by
        simp only [Row.subst, Row.wt, STy.wt_subst s w l h.1, Row.wt_subst r w l h.2]
    | _, _, _, .tail t, w, l, h => by simp only [Row.subst, Row.wt, Tail.wt_subst t w l h]
  theorem Tail.wt_subst {b : Kind → Nat} : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.WK Γ Δ → σ.Light Γ b →
      t.WK Γ → (t.subst σ).wt b 0 = t.wt b 0
    | _, _, _, .var j, _, l, ⟨L, hj⟩ => l j L hj
    | _, _, _, .nest r, w, l, h => by simp only [Tail.subst, Tail.wt, Row.wt_subst r w l h]
end

/-! ## What choices do to the weight -/

/-- `c'` is `c` with choices for `ks` filled in: row binders stay; without rows in `ks`, all binders stay; without
anything in `ks`, size stays. -/
def Filled (ks : List Kind) (c' c : W3) : Prop :=
  c'.1 = c.1 ∧ (ksum rowOne ks = 0 → c'.2.1 = c.2.1) ∧ (ks = [] → c'.2.2 = c.2.2)

theorem rowOne_of_mem {ks : List Kind} {i : Nat} {L : List Label} (h : ks[i]? = some (.row L)) :
    0 < ksum rowOne ks := by
  induction ks generalizing i with
  | nil => simp at h
  | cons k ks ih =>
    simp only [ksum, List.map_cons, List.sum_cons]
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp only [rowOne]; omega
    | succ i => have := ih (i := i) (by simpa using h); simp only [ksum] at this; omega

theorem Wits.WK.light {w : Wits} {Γ : KCtx} {ks : List Kind} (ks' : List Kind) (h : w.WK (ks' ++ Γ) ks) :
    (w.inst ks.length ks'.length).Light (ks ++ Γ) rowOne ∧
      (ksum rowOne ks = 0 → (w.inst ks.length ks'.length).Light (ks ++ Γ) fun _ => 1) := by
  constructor
  · intro i L hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi
      have := h i _ hi
      exact Tail.plain_wt _ this.2 this.1
    · rw [ite_eq_right hlt]; rfl
  · intro h0 i L hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      have := rowOne_of_mem hi; omega
    · rw [ite_eq_right hlt]; rfl

theorem inst_nil (w : Wits) (m : Nat) : (w.inst 0 m).Eqv (.ren (· + m)) :=
  ⟨fun i => by simp [Wits.inst, Subst.ren], fun i => by simp [Wits.inst, Subst.ren]⟩

theorem Wits.WK.filled {w : Wits} {Γ : KCtx} {ks : List Kind} (ks' : List Kind) (h : w.WK (ks' ++ Γ) ks) {s : STy}
    (hs : s.WK (ks ++ Γ)) : Filled ks (s.subst (w.inst ks.length ks'.length)).w3 s.w3 :=
  ⟨STy.wt_subst s (h.inst ks') (h.light ks').1 hs,
   fun h0 => STy.wt_subst s (h.inst ks') ((h.light ks').2 h0) hs,
   fun h0 => by
    subst h0
    simp only [List.length_nil, STy.subst_ext (inst_nil w _), STy.subst_ren, STy.w3, STy.wt_rename]⟩

theorem Wits.WK.filledA {w : Wits} {Γ : KCtx} {ks : List Kind} (ks' : List Kind) (h : w.WK (ks' ++ Γ) ks) {s : ATy}
    (hs : s.WK (ks ++ Γ)) : Filled ks (s.subst (w.inst ks.length ks'.length)).w3 s.w3 :=
  ⟨ATy.wt_subst s (h.inst ks') (h.light ks').1 hs,
   fun h0 => ATy.wt_subst s (h.inst ks') ((h.light ks').2 h0) hs,
   fun h0 => by
    subst h0
    simp only [List.length_nil, ATy.subst_ext (inst_nil w _), ATy.subst_ren, ATy.w3, ATy.wt_rename]⟩

theorem ksum_one (ks : List Kind) : ksum (fun _ => 1) ks = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [ksum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- The arithmetic shared by all steps that fill in `ks`: `a` stays, `c` is filled in, `t` is the whole. -/
theorem fill_dec {ks : List Kind} {a c c' n t : W3} (h : Filled ks c' c)
    (hn : n = add3 a c') (tr : a.1 + ksum rowOne ks + c.1 ≤ t.1)
    (tb : a.2.1 + ksum (fun _ => 1) ks + c.2.1 ≤ t.2.1) (ts : a.2.2 + c.2.2 < t.2.2) : Lt3 n t := by
  obtain ⟨hr, hb, hs⟩ := h
  subst hn
  simp only [Lt3, add3]
  by_cases h0 : ksum rowOne ks = 0
  · have := hb h0
    by_cases h1 : ks = []
    · have := hs h1; subst h1; simp only [ksum, List.map_nil, List.sum_nil] at *; omega
    · have : 0 < ks.length := List.length_pos_iff.mpr h1
      rw [ksum_one] at tb; omega
  · omega

theorem add3_comm (a b : W3) : add3 a b = add3 b a := by simp [add3, Nat.add_comm]

/-! ## The search -/

/-- Componentwise. -/
def Le3 (a b : W3) : Prop := a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2

theorem Le3.refl (a : W3) : Le3 a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem STy.eq_of_drop {d u : Nat} {s s' : STy} (h : s.drop d u = some s') : s = s'.rename (liftR d (· + u)) := by
  simp only [STy.drop] at h
  split at h
  · rename_i e; cases h; exact e.symm
  · cases h

/-- **The search under a pure function, without its budget**: move the parameter past the variables not yet found,
choose the parameters, fill them in, go on. -/
theorem find_pfn {b : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} {ks ks' : List Kind} {s₁ t₁ s₂' t₂ : STy}
    (h : (STy.pfn ks s₁ t₁).WK Γ) (hb : Le3 (add3 (STy.pfn ks s₁ t₁).w3 (STy.pfn ks' s₂' t₂).w3) b) :
    find b Γ i u d ps (.pfn ks s₁ t₁) (.pfn ks' s₂' t₂) =
      match s₂'.drop (ks'.length + d) u with
      | none => none
      | some s₂ =>
        match choose (ks' ++ Γ) ks s₂ (s₁.under ks ks') with
        | some w =>
            let t := t₁.subst (w.inst ks.length ks'.length)
            find (add3 t.w3 t₂.w3) (ks' ++ Γ) (i + ks'.length) u (ks'.length + d)
              (ps.map (· + ks'.length) ++ params ks') t t₂
        | none => none := by
  obtain ⟨hb1, hb2, hb3⟩ := hb
  simp only [add3, STy.w3, STy.wt] at hb1 hb2 hb3
  rw [find]
  dsimp only
  cases hd : s₂'.drop (ks'.length + d) u with
  | none => rfl
  | some s₂ =>
    have e := STy.w3_rename (liftR (ks'.length + d) (· + u)) s₂
    rw [← STy.eq_of_drop hd] at e
    simp only [STy.w3, Prod.mk.injEq] at e
    dsimp only
    rw [dite_eq_left (by simp only [Lt3, pw, STy.under, STy.wt_rename]; omega)]
    unfold choose
    cases hc : witsAt (pw ks s₂ (s₁.under ks ks')) (ks' ++ Γ) ks s₂ ks.length (s₁.under ks ks') with
    | none => rfl
    | some cs =>
      simp only [Option.map_some]
      have hw : (Wits.ofList cs).WK (ks' ++ Γ) ks := Wits.wk_of_ok (ofList_ok hc)
      rw [dite_eq_left (fill_dec (a := t₂.w3) (hw.filled ks' h.2) (add3_comm _ _)
        (by simp only [STy.w3]; omega) (by simp only [STy.w3]; omega) (by simp only [STy.w3]; omega))]

mutual
  /-- The budget only has to be large enough. -/
  theorem find_budget {b b' : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} : ∀ (s' s : STy), s.WK Γ →
      Le3 (add3 s.w3 s'.w3) b → Le3 (add3 s.w3 s'.w3) b' → find b Γ i u d ps s s' = find b' Γ i u d ps s s'
    | .pfn ks' s₂ t₂, s, hs, h, h' => by
        cases s with
        | pfn ks s₁ t₁ => rw [find_pfn hs h, find_pfn hs h']
        | _ => simp only [find]
    | .str r', s, hs, h, h' => by
        cases s with
        | str r =>
          simp only [find]
          refine findR_budget r' r hs ?_ ?_
          · simp only [Le3, add3, STy.w3, Row.w3, STy.wt] at h ⊢; omega
          · simp only [Le3, add3, STy.w3, Row.w3, STy.wt] at h' ⊢; omega
        | _ => simp only [find]
    | .typ (.ex ks t), s, _, _, _ => by
        cases ks with
        | nil => cases t <;> first | simp only [find] | (unfold find; rfl)
        | cons k ks => simp only [find]
    | .var _ _, s, _, _, _ => by simp only [find]
    | .int, s, _, _, _ => by simp only [find]
    | .bool, s, _, _, _ => by simp only [find]
    | .fn _ _ _, s, _, _, _ => by simp only [find]
    | .mu _ _ _, s, _, _, _ => by simp only [find]
    | .sum _, s, _, _, _ => by simp only [find]
  theorem findR_budget {b b' : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} : ∀ (r' r : Row), r.WK Γ →
      Le3 (add3 r.w3 r'.w3) b → Le3 (add3 r.w3 r'.w3) b' → findR b Γ i u d ps r r' = findR b' Γ i u d ps r r'
    | .nil, r, _, _, _ => by simp only [findR]
    | .cons l s' rest, r, hr, h, h' => by
        simp only [findR]
        rw [findR_budget (b := b) (b' := b') rest r hr
          (by simp only [Le3, add3, Row.w3, Row.wt] at h ⊢; omega)
          (by simp only [Le3, add3, Row.w3, Row.wt] at h' ⊢; omega)]
        cases hac : r.access l with
        | none => rfl
        | some q =>
          obtain ⟨p, s⟩ := q
          have h1 := Row.access_size (b := rowOne) (u := 0) hac
          have h2 := Row.access_size (b := fun _ => 1) (u := 0) hac
          have h3 := Row.access_size (b := fun _ => 0) (u := 1) hac
          dsimp only
          rw [find_budget (b := b) (b' := b') s' s (Row.access_wk hr hac)
            (by simp only [Le3, add3, STy.w3, Row.w3, Row.wt] at h ⊢; omega)
            (by simp only [Le3, add3, STy.w3, Row.w3, Row.wt] at h' ⊢; omega)]
    | .tail (.var _), r, _, _, _ => by simp only [findR]
    | .tail (.nest r''), r, hr, h, h' => by
        simp only [findR]
        exact findR_budget r'' r hr
          (by simp only [Le3, add3, Row.w3, Row.wt, Tail.wt] at h ⊢; omega)
          (by simp only [Le3, add3, Row.w3, Row.wt, Tail.wt] at h' ⊢; omega)
end

/-! ## The choices -/

/-- The search with exactly the budget of its problem. -/
def search (Γ : KCtx) (m : Nat) (s s' : STy) : Option Con := find (add3 s.w3 s'.w3) Γ m (m + 1) 0 [] s s'

/-- The choices for the first `m` variables of `ks`, with exactly the budget of the problem. -/
def choices (Γ : KCtx) (ks : List Kind) (s : STy) (m : Nat) (s' : STy) : Option (List Choice) :=
  witsAt (pw (ks.take m) s s') Γ ks s m s'

theorem choose_eq (Γ : KCtx) (ks : List Kind) (s s' : STy) :
    choose Γ ks s s' = (choices Γ ks s ks.length s').map Wits.ofList := by
  simp only [choose, choices, List.take_length]

theorem take_succ_kinds {ks : List Kind} {m : Nat} {k : Kind} (h : ks[m]? = some k) (Γ : KCtx) :
    ks.take (m + 1) ++ Γ = ks.take m ++ (k :: Γ) ∧ (ks.take m).length = m := by
  have hm : m < ks.length := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨?_, by simp; omega⟩
  rw [List.take_add_one, h]; simp

theorem ksum_take {ks : List Kind} {m : Nat} {k : Kind} (h : ks[m]? = some k) (b : Kind → Nat) :
    ksum b (ks.take (m + 1)) = ksum b (ks.take m) + b k := by
  rw [List.take_add_one, h]; simp [ksum]

/-- Filling in one variable gives a well-kinded type with one variable less. -/
theorem fillOne_wk {Γ : KCtx} {ks : List Kind} {m : Nat} {k : Kind} (hk : ks[m]? = some k) {c : Con} {t : Tail}
    (h : match k with | .ty n => c.arity = n ∧ c.WK Γ | .row _ => t.WK Γ) :
    (fillOne m (c.rename (· + m)) (t.rename (· + m))).WK (ks.take (m + 1) ++ Γ) (ks.take m ++ Γ) := by
  obtain ⟨e, hl⟩ := take_succ_kinds hk Γ
  rw [e]
  have low : ∀ (i : Nat) (k' : Kind), i < m → (ks.take m ++ (k :: Γ))[i]? = some k' →
      (ks.take m ++ Γ)[i]? = some k' := by
    intro i k' hi h
    rw [List.getElem?_append_left (by omega)] at h ⊢; exact h
  have mid : (ks.take m ++ (k :: Γ))[m]? = some k := by
    rw [List.getElem?_append_right (by omega), hl]; simp
  have high : ∀ (i : Nat) (k' : Kind), ¬ i < m → i ≠ m → (ks.take m ++ (k :: Γ))[i]? = some k' →
      (ks.take m ++ Γ)[i - 1]? = some k' := by
    intro i k' h1 h2 h
    rw [List.getElem?_append_right (by omega), hl, show i - m = (i - 1 - m) + 1 by omega,
      List.getElem?_cons_succ] at h
    rwa [List.getElem?_append_right (by omega), hl]
  constructor
  · intro i n hi
    simp only [fillOne]
    by_cases h1 : i < m
    · rw [ite_eq_left h1]; exact low i _ h1 hi
    · rw [ite_eq_right h1]
      by_cases h2 : i = m
      · subst h2
        rw [mid] at hi; cases hi
        rw [ite_eq_left rfl]
        have := Con.wk_shift (ks.take i) h.2
        rw [hl] at this
        exact ⟨h.1, this⟩
      · rw [ite_eq_right h2]; exact high i _ h1 h2 hi
  · intro i L hi
    simp only [fillOne]
    by_cases h1 : i < m
    · rw [ite_eq_left h1]; exact ⟨L, low i _ h1 hi⟩
    · rw [ite_eq_right h1]
      by_cases h2 : i = m
      · subst h2
        rw [mid] at hi; cases hi
        rw [ite_eq_left rfl]
        have := Tail.wk_shift (ks.take i) h
        rwa [hl] at this
      · rw [ite_eq_right h2]; exact ⟨L, high i _ h1 h2 hi⟩

theorem search_budget {Γ : KCtx} {ks : List Kind} {m : Nat} {s s' : STy} (hs : s.WK Γ) :
    find (pw ks s s') Γ m (m + 1) 0 [] s s' = search Γ m s s' :=
  find_budget s' s hs (by simp only [Le3, add3, pw, STy.w3]; omega) (Le3.refl _)

/-- **Choosing a constructor, without the budget**: find it, check it, fill it in, go on with the others. -/
theorem choices_ty {Γ : KCtx} {ks : List Kind} {s s' : STy} {m n : Nat} (hk : ks[m]? = some (.ty n))
    (hs : s.WK Γ) (hs' : s'.WK (ks.take (m + 1) ++ Γ)) :
    choices Γ ks s (m + 1) s' =
      match search Γ m s s' with
      | some c =>
          if c.okAt Γ n then
            (choices Γ ks s m (s'.subst (fillOne m (c.rename (· + m)) (.nest .nil)))).map (· ++ [⟨c, .nest .nil⟩])
          else none
      | none => none := by
  rw [choices, witsAt]
  dsimp only
  rw [hk]
  dsimp only
  rw [search_budget hs]
  cases search Γ m s s' with
  | none => rfl
  | some c =>
    dsimp only
    by_cases ho : c.okAt Γ n = true
    · rw [ite_eq_left ho, ite_eq_left ho]
      have hσ := fillOne_wk (Γ := Γ) (t := .nest .nil) hk (Con.wk_of_okAt ho)
      have hl : ∀ b, (fillOne m (c.rename (· + m)) ((Tail.nest .nil).rename (· + m))).Light
          (ks.take (m + 1) ++ Γ) b := by
        intro b i L _
        simp only [fillOne]; split
        · rfl
        · split <;> rfl
      have e1 := STy.wt_subst s' hσ (hl rowOne) hs'
      have e2 := STy.wt_subst s' hσ (hl fun _ => 1) hs'
      rw [dite_eq_left]
      · rfl
      · simp only [Tail.rename, Row.rename] at e1 e2
        simp only [Lt3, pw, ksum_take hk, e1, e2, rowOne]; omega
    · rw [ite_eq_right ho, ite_eq_right ho]

/-- **Choosing a rest, without the budget.** -/
theorem choices_row {Γ : KCtx} {ks : List Kind} {s s' : STy} {m : Nat} {L : List Label}
    (hk : ks[m]? = some (.row L)) (hs' : s'.WK (ks.take (m + 1) ++ Γ)) :
    choices Γ ks s (m + 1) s' =
      match STy.findRow m L s s' with
      | some r =>
          if r.okAt Γ L then
            (choices Γ ks s m (s'.subst (fillOne m ⟨0, .int⟩ (r.rename (· + m))))).map (· ++ [⟨⟨0, .int⟩, r⟩])
          else none
      | none => none := by
  rw [choices, witsAt]
  dsimp only
  rw [hk]
  dsimp only
  cases STy.findRow m L s s' with
  | none => rfl
  | some r =>
    dsimp only
    by_cases ho : r.okAt Γ L = true
    · rw [ite_eq_left ho, ite_eq_left ho]
      have hr := Tail.wk_of_okAt ho
      have hσ := fillOne_wk (Γ := Γ) (c := ⟨0, .int⟩) (t := r) hk hr.2
      have hl : (fillOne m (Con.rename (· + m) ⟨0, .int⟩) (r.rename (· + m))).Light (ks.take (m + 1) ++ Γ) rowOne := by
        intro i L _
        simp only [fillOne]; split
        · rfl
        · split
          · rw [Tail.wt_rename]; exact Tail.plain_wt _ hr.2 hr.1
          · rfl
      have e1 := STy.wt_subst s' hσ hl hs'
      rw [dite_eq_left]
      · rfl
      · simp only [Con.rename, STy.rename] at e1
        simp only [Lt3, pw, ksum_take hk, e1, rowOne]; omega
    · rw [ite_eq_right ho, ite_eq_right ho]

/-! ## Subtyping -/

/-- **Functions, without the budget.** -/
theorem sub_fn {Γ : KCtx} {ks ks' : List Kind} {s₀ s' : STy} {x x' : ATy} (h : (STy.fn ks s₀ x).WK Γ) :
    sub Γ (.fn ks s₀ x) (.fn ks' s' x') =
      match choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
      | none => none
      | some w =>
        match sub (ks' ++ Γ) s' (s₀.subst (w.inst ks.length ks'.length)),
            subA (ks' ++ Γ) (x.subst (w.inst ks.length ks'.length)) x' with
        | some cd, some cc => some (.lam (STy.fn ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
            (.app cc (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0)))))))
        | _, _ => none := by
  rw [sub]
  cases hc : choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
  | none => rfl
  | some w =>
    have hw := choose_wk hc
    dsimp only
    rw [dite_eq_left]
    · rfl
    refine ⟨fill_dec (a := s'.w3) (hw.filled ks' h.1) rfl ?_ ?_ ?_,
      fill_dec (a := x'.w3) (hw.filledA ks' h.2) (add3_comm _ _) ?_ ?_ ?_⟩ <;>
      simp only [add3, STy.w3, ATy.w3, STy.wt] <;> omega

/-- **Pure functions, without the budget.** -/
theorem sub_pfn {Γ : KCtx} {ks ks' : List Kind} {s₀ s' t₀ t' : STy} (h : (STy.pfn ks s₀ t₀).WK Γ) :
    sub Γ (.pfn ks s₀ t₀) (.pfn ks' s' t') =
      match choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
      | none => none
      | some w =>
        match sub (ks' ++ Γ) s' (s₀.subst (w.inst ks.length ks'.length)),
            sub (ks' ++ Γ) (t₀.subst (w.inst ks.length ks'.length)) t' with
        | some cd, some cc => some (.lam (STy.pfn ks s₀ t₀).tr (.tlam ks'.length (.lam s'.tr
            (.app cc (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0)))))))
        | _, _ => none := by
  rw [sub]
  cases hc : choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
  | none => rfl
  | some w =>
    have hw := choose_wk hc
    dsimp only
    rw [dite_eq_left]
    · rfl
    refine ⟨fill_dec (a := s'.w3) (hw.filled ks' h.1) rfl ?_ ?_ ?_,
      fill_dec (a := t'.w3) (hw.filled ks' h.2) (add3_comm _ _) ?_ ?_ ?_⟩ <;>
      simp only [add3, STy.w3, STy.wt] <;> omega

theorem STy.size_pos (s : STy) : 0 < s.wt (fun _ => 0) 1 := by cases s <;> simp only [STy.wt] <;> omega

/-- `∃. s` counts as `s`, but for its own node. -/
theorem ex_filled {ks : List Kind} {s s₀ : STy} (h : Filled ks s.w3 s₀.w3) :
    Filled ks (ATy.ex [] s).w3 (ATy.ex [] s₀).w3 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [STy.w3] at h1 h2 h3
  refine ⟨?_, fun h0 => ?_, fun h0 => ?_⟩ <;> simp only [ATy.w3, ATy.wt]
  · rw [h1]
  · rw [h2 h0]
  · rw [h3 h0]

/-- **A pure function where an impure one is expected, without the budget.** -/
theorem sub_pfn_fn {Γ : KCtx} {ks ks' : List Kind} {s₀ s' t₀ : STy} {x' : ATy} (h : (STy.pfn ks s₀ t₀).WK Γ) :
    sub Γ (.pfn ks s₀ t₀) (.fn ks' s' x') =
      match choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
      | none => none
      | some w =>
        let y := t₀.subst (w.inst ks.length ks'.length)
        match sub (ks' ++ Γ) s' (s₀.subst (w.inst ks.length ks'.length)), subA (ks' ++ Γ) (.ex [] y) x' with
        | some cd, some cc => some (.lam (STy.pfn ks s₀ t₀).tr (.tlam ks'.length (.lam s'.tr
            (.app cc (.pack [] (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0))) y.tr)))))
        | _, _ => none := by
  rw [sub]
  cases hc : choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
  | none => rfl
  | some w =>
    have hw := choose_wk hc
    have hx : 0 < s'.wt (fun _ => 0) 1 := STy.size_pos s'
    dsimp only
    rw [dite_eq_left]
    · rfl
    refine ⟨fill_dec (a := s'.w3) (hw.filled ks' h.1) rfl ?_ ?_ ?_,
      fill_dec (a := x'.w3) (ex_filled (hw.filled ks' h.2)) (add3_comm _ _) ?_ ?_ ?_⟩ <;>
      simp only [add3, STy.w3, ATy.w3, STy.wt, ATy.wt, ksum, List.map_nil, List.sum_nil] <;> omega

/-- **Abstract types, without the budget.** -/
theorem subA_ex {Γ : KCtx} {ks ks' : List Kind} {s s' : STy} (h : (ATy.ex ks' s').WK Γ) :
    subA Γ (.ex ks s) (.ex ks' s') =
      ((match choose (ks ++ Γ) ks' s (s'.under ks' ks) with
        | none => none
        | some w => (sub (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length))).map (packA ks s ks' s' w)) <|>
      (if ks = ks' ∧ s.canon = s'.canon ∧ (Wits.self ks').ok (ks ++ Γ) ks' then
        (sub (ks ++ Γ) s (s'.subst ((Wits.self ks').inst ks'.length ks.length))).map (packA ks s ks' s' (.self ks'))
      else none)) := by
  have key : ∀ {w : Wits}, w.WK (ks ++ Γ) ks' →
      Lt3 (add3 s.w3 (s'.subst (w.inst ks'.length ks.length)).w3) (add3 (ATy.ex ks s).w3 (ATy.ex ks' s').w3) := by
    intro w hw
    refine fill_dec (a := s.w3) (hw.filled ks h) rfl ?_ ?_ ?_ <;>
      simp only [add3, STy.w3, ATy.w3, ATy.wt] <;> omega
  rw [subA]
  congr 1
  · cases hc : choose (ks ++ Γ) ks' s (s'.under ks' ks) with
    | none => rfl
    | some w => dsimp only; rw [dite_eq_left (key (choose_wk hc))]
  · by_cases he : ks = ks' ∧ s.canon = s'.canon ∧ (Wits.self ks').ok (ks ++ Γ) ks'
    · rw [ite_eq_left he, ite_eq_left he]
      dsimp only; rw [dite_eq_left (key (Wits.wk_of_ok he.2.2))]
    · rw [ite_eq_right he, ite_eq_right he]

end OneML
