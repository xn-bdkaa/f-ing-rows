import RowModules.JoinWK
import RowModules.Join2bFits

/-!
# The join with row sharing keeps signatures well-kinded (M1.2)

The solver works in `Δ' = ks ++ Γ` followed by its fresh rows. The meet is well-kinded there
(`Sig2.meetB_wk`); its type equations and the solver's component pairs have type-kinded free
variables (`Sig2.meetB_eqK`, `pairEqs_eqK`), so the type solution is well-kinded
(`unifyD_wk`); every tail and key of the solver's bindings is a row variable
(`solveRowsB_tails`), so the resolved rows are well-kinded (`RBind.rows_wk`); the output
renaming keeps kinds (`joinOut_renOk`), and the result's kinds differ from the solver's only in
labels (`joinKinds_le`).
-/

namespace RowModules

/-! ## Kind-compatible contexts -/

/-- Γ₂ has a type where Γ₁ has one, and a row where Γ₁ has one (labels may differ). -/
def KindLe (Γ₁ Γ₂ : Ctx2) : Prop :=
  (∀ i : Nat, Γ₁[i]? = some Kind2.ty → Γ₂[i]? = some Kind2.ty) ∧
    ∀ (i : Nat) (L : RowK), Γ₁[i]? = some (Kind2.row L) → ∃ L', Γ₂[i]? = some (Kind2.row L')

theorem KindLe.cons {Γ₁ Γ₂ : Ctx2} (h : KindLe Γ₁ Γ₂) (ks : List Kind2) :
    KindLe (ks ++ Γ₁) (ks ++ Γ₂) := by
  refine ⟨fun i hi => ?_, fun i L hi => ?_⟩
  · by_cases hk : i < ks.length
    · rw [List.getElem?_append_left hk] at hi ⊢; exact hi
    · rw [List.getElem?_append_right (by omega)] at hi ⊢; exact h.1 _ hi
  · by_cases hk : i < ks.length
    · rw [List.getElem?_append_left hk] at hi ⊢; exact ⟨L, hi⟩
    · rw [List.getElem?_append_right (by omega)] at hi ⊢; exact h.2 _ _ hi

theorem Ty.WK_le {Γ₁ Γ₂ : Ctx2} (h : KindLe Γ₁ Γ₂) : ∀ t : Ty, t.WK Γ₁ → t.WK Γ₂
  | .var i, ht => h.1 i ht
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, ht => ⟨Ty.WK_le h a ht.1, Ty.WK_le h b ht.2⟩

mutual
  theorem Sig2.WK_le {Γ₁ Γ₂ : Ctx2} (h : KindLe Γ₁ Γ₂) : ∀ s : Sig2, s.WK Γ₁ → s.WK Γ₂
    | .val t, hs => Ty.WK_le h t hs
    | .typ t, hs => Ty.WK_le h t hs
    | .sig x, hs => ASig2.WK_le h x hs
    | .str r, hs => Row2.WK_le h r hs
    | .rcomp r, hs => Row2.WK_le h r hs
    | .fct ks s x, hs => ⟨Sig2.WK_le (h.cons ks) s hs.1, ASig2.WK_le (h.cons ks) x hs.2⟩
  theorem ASig2.WK_le {Γ₁ Γ₂ : Ctx2} (h : KindLe Γ₁ Γ₂) : ∀ x : ASig2, x.WK Γ₁ → x.WK Γ₂
    | .ex ks s, hs => Sig2.WK_le (h.cons ks) s hs
  theorem Row2.WK_le {Γ₁ Γ₂ : Ctx2} (h : KindLe Γ₁ Γ₂) : ∀ r : Row2, r.WK Γ₁ → r.WK Γ₂
    | .nil, _ => trivial
    | .cons _ s r, hs => ⟨Sig2.WK_le h s hs.1, Row2.WK_le h r hs.2⟩
    | .tail t, hs => Tail2.WK_le h t hs
  theorem Tail2.WK_le {Γ₁ Γ₂ : Ctx2} (h : KindLe Γ₁ Γ₂) : ∀ t : Tail2, t.WK Γ₁ → t.WK Γ₂
    | .var j, ⟨L, hL⟩ => h.2 j L hL
    | .nest r, hs => Row2.WK_le h r hs
end

theorem KindLe.append (Γ X : Ctx2) : KindLe Γ (Γ ++ X) :=
  ⟨fun i hi => by rw [List.getElem?_append_left (lt_of_getElem?_eq_some hi)]; exact hi,
   fun i L hi => ⟨L, by rw [List.getElem?_append_left (lt_of_getElem?_eq_some hi)]; exact hi⟩⟩

/-! ## The meet's equations have type-kinded free variables -/

theorem EqK.structEqs_getD {Δ : Ctx2} {s t : Sig2} (hs : s.WK Δ) (ht : t.WK Δ) :
    EqK Δ ((Sig2.structEqs 0 s.nf t.nf).getD []) := by
  cases h : Sig2.structEqs 0 s.nf t.nf with
  | none => exact fun _ he => by simp at he
  | some E => exact EqK.structEqs hs ht h

theorem EqK.nil (Δ : Ctx2) : EqK Δ [] := fun _ he => by simp at he

mutual
  theorem Sig2.meetB_eqK {Γ Δ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → s₁.WK Δ → s₂.WK Δ → EqK Δ o.eqs
    | c, .str r₁, .str r₂, m, o, c', h, w₁, w₂ => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          have := Row2.meetLB_eqK c r₁ r₂ fs o₀ c₁ hm (Row2.WK_fields w₁) (Row2.WK_fields w₂)
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            simpa [MeetOut.app] using this
          · cases h
        · cases h
    | c, .val a, .val b, m, o, c', h, w₁, w₂ | c, .typ a, .typ b, m, o, c', h, w₁, w₂ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact EqK.single w₁ w₂
    | c, .sig x, .sig y, m, o, c', h, w₁, w₂ | c, .rcomp x, .rcomp y, m, o, c', h, w₁, w₂ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact EqK.structEqs_getD w₁ w₂
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact EqK.nil Δ
    | c, .val _, .typ _, _, _, _, h, _, _ | c, .val _, .str _, _, _, _, h, _, _
    | c, .val _, .sig _, _, _, _, h, _, _ | c, .val _, .rcomp _, _, _, _, h, _, _
    | c, .val _, .fct _ _ _, _, _, _, h, _, _ | c, .typ _, .val _, _, _, _, h, _, _
    | c, .typ _, .str _, _, _, _, h, _, _ | c, .typ _, .sig _, _, _, _, h, _, _
    | c, .typ _, .rcomp _, _, _, _, h, _, _ | c, .typ _, .fct _ _ _, _, _, _, h, _, _
    | c, .str _, .val _, _, _, _, h, _, _ | c, .str _, .typ _, _, _, _, h, _, _
    | c, .str _, .sig _, _, _, _, h, _, _ | c, .str _, .rcomp _, _, _, _, h, _, _
    | c, .str _, .fct _ _ _, _, _, _, h, _, _ | c, .sig _, .val _, _, _, _, h, _, _
    | c, .sig _, .typ _, _, _, _, h, _, _ | c, .sig _, .str _, _, _, _, h, _, _
    | c, .sig _, .rcomp _, _, _, _, h, _, _ | c, .sig _, .fct _ _ _, _, _, _, h, _, _
    | c, .rcomp _, .val _, _, _, _, h, _, _ | c, .rcomp _, .typ _, _, _, _, h, _, _
    | c, .rcomp _, .str _, _, _, _, h, _, _ | c, .rcomp _, .sig _, _, _, _, h, _, _
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _ | c, .fct _ _ _, .val _, _, _, _, h, _, _
    | c, .fct _ _ _, .typ _, _, _, _, h, _, _ | c, .fct _ _ _, .str _, _, _, _, h, _, _
    | c, .fct _ _ _, .sig _, _, _, _, h, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_eqK {Γ Δ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
        (∀ p ∈ r₁.fields, p.2.WK Δ) → (∀ p ∈ r₂.fields, p.2.WK Δ) → EqK Δ o.eqs
    | c, .nil, _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact EqK.nil Δ
    | c, .cons l s r, r₂, fs, o, c', h, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          have ih := Row2.meetLB_eqK c r r₂ m o₀ c₁ hr
            (fun p hp => w₁ p (by simp [Row2.fields, hp])) w₂
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            exact ih
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              exact (Sig2.meetB_eqK c₁ s s' ms o' c₂ hms (w₁ (l, s) (by simp [Row2.fields]))
                (w₂ (l, s') (List.mem_of_lookup hl))).append ih
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact EqK.nil Δ
    | c, .tail (.nest r), r₂, fs, o, c', h, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_eqK c r r₂ fs o c' h w₁ w₂
end

/-- The solver's component pairs give equations with type-kinded free variables. -/
theorem pairEqs_eqK {Δ : Ctx2} {P : List (Sig2 × Sig2)} (h : ∀ q ∈ P, q.1.WK Δ ∧ q.2.WK Δ) :
    EqK Δ (pairEqs P) := by
  intro e he i hi
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
  cases hs : Sig2.structEqs 0 q.1.flatSort q.2.flatSort with
  | none => rw [hs] at he; simp at he
  | some E =>
    rw [hs] at he
    obtain ⟨k, hk, hu⟩ := Sig2.structEqs_mem (fun v => Δ[v]? = some .ty) 0 _ _ E hs
      (fun v hv => (Sig2.WK_fv _ (h q hq).1).1 v (Sig2.tyFv_flatSort _ v hv))
      (fun v hv => (Sig2.WK_fv _ (h q hq).2).1 v (Sig2.tyFv_flatSort _ v hv)) e he
    rw [hk, Nat.zero_add]; exact hu i hi

/-! ## Where resolved tails come from -/

theorem resolveR_tail {φ : RBind} :
    ∀ (k : Nat) (fs : List (Label × Sig2)) (t : Option Nat),
      (resolveR φ k fs t).2 = t ∨ ∃ x ∈ φ, (resolveR φ k fs t).2 = x.2.2
  | 0, _, _ => .inl rfl
  | _ + 1, _, none => .inl rfl
  | k + 1, fs, some v => by
      simp only [resolveR]
      split
      · rename_i fs' t' hl
        rcases resolveR_tail k (fs ++ fs') t' with h | h
        · exact .inr ⟨(v, fs', t'), mem_of_lookup_eq_some hl, h⟩
        · exact .inr h
      · exact .inl rfl

/-- **One solver step**: the counter grows; a new binding's key is a resolved tail of the
inputs, and its tail a resolved tail or the fresh row `c` (then counted). -/
theorem unifyRowsB_fresh {flex : Nat → Bool} {φ φ' : RBind} {c c' : Nat} {a b : FRow}
    {ps : List (Sig2 × Sig2)} (h : unifyRowsB flex φ c a b = some (φ', ps, c')) :
    c ≤ c' ∧ ∀ x ∈ φ', x ∈ φ ∨
      ((some x.1 = (φ.resolve a.1 a.2).2 ∨ some x.1 = (φ.resolve b.1 b.2).2) ∧
       (x.2.2 = (φ.resolve a.1 a.2).2 ∨ x.2.2 = (φ.resolve b.1 b.2).2 ∨
         (x.2.2 = some c ∧ c < c'))) := by
  simp only [unifyRowsB] at h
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
       refine ⟨by omega, fun x hx => ?_⟩
       first
         | exact .inl hx
         | (simp only [List.mem_cons] at hx
            rcases hx with rfl | hx <;> (try rcases hx with rfl | hx) <;>
              first | exact .inl hx | (right; simp) | (right; simp; omega)))


/-! ## The solver's keys and tails are rows -/

/-- `j` is a row variable of Δ. -/
def RowKd (Δ : Ctx2) (j : Nat) : Prop := ∃ L, Δ[j]? = some (.row L)

/-- Every binding's key and tail is a row variable of Δ. -/
def TailsK (Δ : Ctx2) (φ : RBind) : Prop :=
  ∀ x ∈ φ, RowKd Δ x.1 ∧ ∀ j, x.2.2 = some j → RowKd Δ j

theorem resolve_tailK {Δ : Ctx2} {φ : RBind} (hφ : TailsK Δ φ) {fs : List (Label × Sig2)}
    {t : Option Nat} (ht : ∀ j, t = some j → RowKd Δ j) :
    ∀ j, (φ.resolve fs t).2 = some j → RowKd Δ j := by
  intro j hj
  rcases resolveR_tail (φ := φ) (φ.length + 1) fs t with h | ⟨x, hx, h⟩
  · exact ht j (h ▸ hj)
  · exact (hφ x hx).2 j (h ▸ hj)

theorem unifyRowsB_tails {Δ : Ctx2} {flex : Nat → Bool} {φ φ' : RBind} {c c' cF : Nat}
    {a b : FRow} {ps : List (Sig2 × Sig2)} (hφ : TailsK Δ φ)
    (ha : ∀ j, a.2 = some j → RowKd Δ j) (hb : ∀ j, b.2 = some j → RowKd Δ j)
    (hfr : ∀ j, c ≤ j → j < cF → RowKd Δ j) (hc : c' ≤ cF)
    (h : unifyRowsB flex φ c a b = some (φ', ps, c')) : TailsK Δ φ' := by
  obtain ⟨-, hx⟩ := unifyRowsB_fresh h
  have ra := resolve_tailK (fs := a.1) hφ ha
  have rb := resolve_tailK (fs := b.1) hφ hb
  intro x hxm
  rcases hx x hxm with hx | ⟨hk, ht⟩
  · exact hφ x hx
  · refine ⟨?_, fun j hj => ?_⟩
    · rcases hk with hk | hk
      · exact ra _ hk.symm
      · exact rb _ hk.symm
    · rcases ht with ht | ht | ⟨ht, hlt⟩
      · exact ra j (ht ▸ hj)
      · exact rb j (ht ▸ hj)
      · rw [ht] at hj; cases hj; exact hfr _ (Nat.le_refl _) (by omega)

theorem pairWork_rowwk {Δ : Ctx2} : ∀ {ps : List (Sig2 × Sig2)}, (∀ q ∈ ps, q.1.WK Δ ∧ q.2.WK Δ) →
    ∀ e ∈ (pairWork ps).1, e.1.WK Δ ∧ e.2.WK Δ := by
  intro ps h e he
  induction ps with
  | nil => simp [pairWork] at he
  | cons q ps ih =>
    obtain ⟨a, b⟩ := q
    simp only [pairWork] at he
    split at he
    · rcases List.mem_cons.mp he with rfl | he
      · exact h _ List.mem_cons_self
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) he
    · rcases List.mem_cons.mp he with rfl | he
      · exact h _ List.mem_cons_self
      · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) he
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) he

theorem solveRowsB_mono {flex : Nat → Bool} :
    ∀ (f : Nat) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2))
      (φ' : RBind) (E' : List (Sig2 × Sig2)) (c' : Nat),
      solveRowsB flex f φ c Q D A E = some (φ', E', c') → c ≤ c'
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [solveRowsB] at h
  | f + 1, φ, c, (r₁, r₂) :: Q, D, A, E, φ', E', c', h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        have := (unifyRowsB_fresh hu).1
        have := solveRowsB_mono f _ _ _ _ _ _ _ _ _ h
        omega
  | f + 1, φ, c, [], D, (v, k, t) :: A, E, φ', E', c', h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        have := (unifyRowsB_fresh hu).1
        have := solveRowsB_mono f _ _ _ _ _ _ _ _ _ h
        omega
  | f + 1, φ, c, [], D, [], E, φ', E', c', h => by
      simp only [solveRowsB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact Nat.le_refl _

/-- **The solver's bindings have row keys and row tails.** -/
theorem solveRowsB_tails {Δ : Ctx2} {flex : Nat → Bool} :
    ∀ (f : Nat) (φ : RBind) (c : Nat) (Q D : List (Row2 × Row2))
      (A : List (Nat × List (Label × Sig2) × Option Nat)) (E : List (Sig2 × Sig2))
      (φ' : RBind) (E' : List (Sig2 × Sig2)) (c' : Nat),
      (∀ e ∈ Q, e.1.WK Δ ∧ e.2.WK Δ) →
      (∀ x ∈ A, RowKd Δ x.1 ∧ (∀ p ∈ x.2.1, p.2.WK Δ) ∧ ∀ j, x.2.2 = some j → RowKd Δ j) →
      (∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ) → TailsK Δ φ →
      (∀ j, c ≤ j → j < c' → RowKd Δ j) →
      solveRowsB flex f φ c Q D A E = some (φ', E', c') → TailsK Δ φ'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [solveRowsB] at h
  | f + 1, φ, c, (r₁, r₂) :: Q, D, A, E, φ', E', c', hQ, hA, hφ, hT, hfr, h => by
      have hmono := solveRowsB_mono _ _ _ _ _ _ _ _ _ _ h
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        obtain ⟨q₁, q₂⟩ := hQ _ List.mem_cons_self
        have hc₁ := (unifyRowsB_fresh hu).1
        have hc₁' := solveRowsB_mono _ _ _ _ _ _ _ _ _ _ h
        obtain ⟨hφ₁, hps⟩ := unifyRowsB_wk hφ (Row2.WK_fields q₁) (Row2.WK_fields q₂) hu
        have hT₁ := unifyRowsB_tails (cF := c') hT (Row2.WK_tail q₁) (Row2.WK_tail q₂) hfr hc₁' hu
        exact solveRowsB_tails f _ c₁ _ _ A _ φ' E' c'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact pairWork_rowwk hps e he
            · exact hQ e (List.mem_cons_of_mem _ he))
          hA hφ₁ hT₁ (fun j h₁ h₂ => hfr j (by omega) h₂) h
  | f + 1, φ, c, [], D, (v, k, t) :: A, E, φ', E', c', hQ, hA, hφ, hT, hfr, h => by
      simp only [solveRowsB] at h
      split at h
      · cases h
      · rename_i φ₁ ps c₁ hu
        obtain ⟨hv, hk, ht⟩ := hA _ List.mem_cons_self
        have hc₁ := (unifyRowsB_fresh hu).1
        have hc₁' := solveRowsB_mono _ _ _ _ _ _ _ _ _ _ h
        obtain ⟨hφ₁, hps⟩ := unifyRowsB_wk hφ (fun _ h => by simp at h) hk hu
        have hT₁ := unifyRowsB_tails (cF := c') (a := ([], some v)) (b := (k, t)) hT
          (fun j hj => by cases hj; exact hv) ht hfr hc₁' hu
        exact solveRowsB_tails f _ c₁ _ _ A _ φ' E' c'
          (fun e he => by
            rcases pushNew_mem he with he | he
            · exact pairWork_rowwk hps e he
            · simp at he)
          (fun x hx => hA x (List.mem_cons_of_mem _ hx)) hφ₁ hT₁
          (fun j h₁ h₂ => hfr j (by omega) h₂) h
  | f + 1, φ, c, [], D, [], E, φ', E', c', _, _, _, hT, _, h => by
      simp only [solveRowsB, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact hT


theorem solveRows_tails {Δ : Ctx2} {flex : Nat → Bool} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} {φ : RBind} {P : List (Sig2 × Sig2)}
    {c' : Nat} (hQ : ∀ e ∈ Q, e.1.WK Δ ∧ e.2.WK Δ)
    (hA : ∀ x ∈ A, RowKd Δ x.1 ∧ (∀ p ∈ x.2.1, p.2.WK Δ) ∧ ∀ j, x.2.2 = some j → RowKd Δ j)
    (hfr : ∀ j, c ≤ j → j < c' → RowKd Δ j) (h : solveRows flex c Q A = some (φ, P, c')) :
    TailsK Δ φ ∧ c ≤ c' := by
  unfold solveRows at h
  refine ⟨solveRowsB_tails _ [] c _ [] A [] φ P c' (fun e he => by
      rcases pushNew_mem he with he | he
      · exact hQ e he
      · simp at he) hA (fun _ h => by simp at h) (fun _ h => by simp at h) hfr h,
    solveRowsB_mono _ _ _ _ _ _ _ _ _ _ h⟩

/-! ## The resolved rows are well-kinded -/

theorem RBind.rows₀_wk {Δ : Ctx2} {φ : RBind} (hf : ∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ)
    (ht : TailsK Δ φ) : ∀ e ∈ φ.rows₀, e.2.WK Δ := by
  intro e he
  simp only [RBind.rows₀, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  refine Row2.WK_ofFlat (fun p hp => ?_) (fun j hj => ?_)
  · rcases resolveR_fields _ _ _ p hp with hp | ⟨y, hy, hp⟩
    · simp at hp
    · exact hf y hy p hp
  · exact resolve_tailK ht (fun j hj => by cases hj; exact (ht x hx).1) j hj

theorem rowsSubst_kok {Δ : Ctx2} {flex : Nat → Bool} {θ : Subst} {rs : List (Nat × Row2)}
    (hθ : ∀ i, Δ[i]? = some .ty → (θ i).WK Δ) (hrs : ∀ e ∈ rs, e.2.WK Δ) :
    (rowsSubst flex θ rs).KOk Δ Δ := by
  refine ⟨hθ, fun v L hv => ?_⟩
  simp only [rowsSubst]
  split
  · split
    · rename_i r hl; exact hrs _ (mem_of_lookup_eq_some hl)
    · exact ⟨L, hv⟩
  · exact ⟨L, hv⟩

theorem RBind.rows_wk {Δ : Ctx2} {flex : Nat → Bool} {φ : RBind}
    (hf : ∀ x ∈ φ, ∀ p ∈ x.2.1, p.2.WK Δ) (ht : TailsK Δ φ) : ∀ e ∈ φ.rows flex, e.2.WK Δ := by
  have h₀ := RBind.rows₀_wk hf ht
  unfold RBind.rows
  refine foldl_inv (fun rs : List (Nat × Row2) => ∀ e ∈ rs, e.2.WK Δ) _ ?_ _ _ h₀
  intro rs _ hrs e he
  simp only [List.mem_map] at he
  obtain ⟨⟨v, r⟩, hr, rfl⟩ := he
  exact Row2.WK_substK (rowsSubst_kok (θ := Ty.var) (fun i hi => hi) hrs) r (h₀ _ hr)

/-! ## The output renaming and the result's kinds -/

theorem Subst2.KOk.postRen {σ : Subst2} {Δ Δ₁ Δ₂ : Ctx2} {f : Nat → Nat} (h : σ.KOk Δ Δ₁)
    (hf : Ctx2.RenOk f Δ₁ Δ₂) : (σ.postRen f).KOk Δ Δ₂ :=
  ⟨fun i hi => Ty.WK_rename hf _ (h.1 i hi), fun i L hi => Tail2.WK_rename hf _ (h.2 i L hi)⟩

theorem joinOut_renOk (ks Γ : Ctx2) (B : Nat) (K₀ : RowK) :
    Ctx2.RenOk (joinOut ks.length Γ.length B) (ks ++ Γ ++ List.replicate B (.row K₀))
      (List.replicate B (.row K₀) ++ ks ++ Γ) := by
  intro i k hi
  simp only [joinOut]
  by_cases h : i < ks.length + Γ.length
  · rw [if_pos h]
    rw [List.getElem?_append_left (by simp; omega)] at hi
    rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_replicate,
      Nat.add_sub_cancel]
    exact hi
  · rw [if_neg h]
    rw [List.getElem?_append_right (by simp; omega)] at hi
    simp only [List.length_append] at hi
    have hl := lt_of_getElem?_eq_some hi
    simp only [List.length_replicate] at hl
    rw [List.getElem?_replicate] at hi
    rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp only [show i - (ks.length + Γ.length) < B by omega, if_true] at hi ⊢
    exact hi

theorem joinKinds_le (ks : List Kind2) (solved : List Nat) (sol : List (List Label × Tail2))
    (lvOf : Nat → Nat → Nat) (body : Sig2) (Γ : Ctx2) :
    KindLe (ks ++ Γ) (joinKinds ks solved sol lvOf body ++ Γ) := by
  have hlen : (joinKinds ks solved sol lvOf body).length = ks.length := by simp [joinKinds]
  refine ⟨fun i hi => ?_, fun i L hi => ?_⟩
  · by_cases hk : i < ks.length
    · rw [List.getElem?_append_left hk] at hi
      rw [List.getElem?_append_left (by omega)]
      simp only [joinKinds, List.getElem?_mapIdx, hi, Option.map_some]
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega), hlen]; exact hi
  · by_cases hk : i < ks.length
    · rw [List.getElem?_append_left hk] at hi
      rw [List.getElem?_append_left (by omega)]
      simp only [joinKinds, List.getElem?_mapIdx, hi, Option.map_some]
      split <;> exact ⟨_, rfl⟩
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega), hlen]; exact ⟨L, hi⟩


/-! ## The join with row sharing -/

theorem ASig2.joinFlex_wk {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {z : ASig2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (h : ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ = some z) : z.WK Γ := by
  simp only [ASig2.joinFlex] at h
  have wa := Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) (.str r₁) hkx
  have wb := Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) (.str r₂) hky
  split at h
  · cases h
  · rename_i m o c hm
    split at h
    · cases h
    · rename_i φ E' c' hsol
      split at h
      · cases h
      · rename_i θ hθ
        generalize hks : ks₂ ++ ks₁ = ks at *
        generalize hB : c' - (ks.length + Γ.length) = B at h
        have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
        have hcc : c ≤ c' := by unfold solveRows at hsol; exact solveRowsB_mono _ _ _ _ _ _ _ _ _ _ hsol
        -- the solver's context: ks ++ Γ, then the fresh rows
        let Δ' := ks ++ Γ ++ List.replicate B (.row ⟨[], maxLv ks⟩)
        have hfr : ∀ j, ks.length + Γ.length ≤ j → j < c' → RowKd Δ' j := fun j h₁ h₂ => by
          refine ⟨⟨[], maxLv ks⟩, ?_⟩
          show (ks ++ Γ ++ List.replicate B (.row ⟨[], maxLv ks⟩))[j]? = _
          rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
          simp only [List.length_append]
          rw [if_pos (by omega)]
        have hle : KindLe (ks ++ Γ) Δ' := by
          have := KindLe.append (ks ++ Γ) (List.replicate B (.row ⟨[], maxLv ks⟩))
          simpa [Δ', List.append_assoc] using this
        have wa' := Sig2.WK_le hle _ wa
        have wb' := Sig2.WK_le hle _ wb
        -- the meet and its parts
        have hmw := Sig2.meetB_wk _ _ _ m o c hm Δ' (fun j h₁ h₂ => hfr j h₁ (by omega)) wa' wb'
        have hQ : CompClosed (fun s : Sig2 => s.WK Δ') :=
          ⟨fun r p h hp => Row2.WK_fields h p hp, fun r h => h⟩
        obtain ⟨pe, pa⟩ := Sig2.meetB_parts hQ _ _ _ _ _ _ hm wa' wb'
        have hQf : ∀ e ∈ o.roweqs, (∀ p ∈ e.1.fields, p.2.WK Δ') ∧ ∀ p ∈ e.2.fields, p.2.WK Δ' :=
          fun e he => ⟨Row2.WK_fields (pe e he).1, Row2.WK_fields (pe e he).2⟩
        have hAf : ∀ x ∈ o.absorb, ∀ p ∈ x.2.1, p.2.WK Δ' := fun x hx p hp => by
          obtain ⟨r, hr, hpr⟩ := (pa x hx).2.2.1 p hp
          exact Row2.WK_fields hr p hpr
        obtain ⟨hPwk, hφwk⟩ := solveRows_wk hQf hAf hsol
        have hA : ∀ x ∈ o.absorb, RowKd Δ' x.1 ∧ (∀ p ∈ x.2.1, p.2.WK Δ') ∧
            ∀ j, x.2.2 = some j → RowKd Δ' j := fun x hx => by
          obtain ⟨-, ⟨r, hr, ht⟩, -, htl⟩ := pa x hx
          refine ⟨Row2.WK_tail hr _ ht, hAf x hx, fun j hj => ?_⟩
          rcases htl j hj with ⟨r', hr', ht'⟩ | ⟨h₁, h₂⟩
          · exact Row2.WK_tail hr' _ ht'
          · exact hfr j (by omega) (by omega)
        obtain ⟨hT, -⟩ := solveRows_tails (fun e he => pe e he) hA
          (fun j h₁ h₂ => hfr j (by omega) h₂) hsol
        -- the type solution and the row solution respect kinds
        have hE : EqK Δ' (o.eqs ++ pairEqs E') :=
          (Sig2.meetB_eqK _ _ _ _ _ _ hm wa' wb').append (pairEqs_eqK hPwk)
        have hθk := unifyD_wk hE hθ
        have hrows : ∀ e ∈ (φ.rows (fun k => (decide (k < ks.length) && Kind2.isRowO ks[k]?) ||
            decide (ks.length + Γ.length ≤ k))).map (fun x => (x.1, x.2.subst (Subst2.ofTy θ))),
            e.2.WK Δ' := by
          intro e he
          simp only [List.mem_map] at he
          obtain ⟨x, hx, rfl⟩ := he
          exact Row2.WK_substK (ofTy_kok hθk) _ (RBind.rows_wk hφwk hT x hx)
        have hσ := (rowsSubst_kok (flex := fun k => (decide (k < ks.length) &&
            Kind2.isRowO ks[k]?) || decide (ks.length + Γ.length ≤ k)) hθk hrows).postRen
          (joinOut_renOk ks Γ B _)
        have hbody := Sig2.WK_substK hσ m hmw
        split at h
        · split at h
          · split at h
            · simp only [Option.some.injEq] at h
              subst h
              refine ASig2.nf_wk _ Γ ?_
              exact Sig2.WK_le (joinKinds_le _ _ _ _ _ Γ) _ hbody
            · cases h
          · cases h
        · cases h

/-- **The join keeps signatures well-kinded** (both stages). -/
theorem ASig2.joinB_wk {Γ : Ctx2} {x y z : ASig2} (hx : x.WK Γ) (hy : y.WK Γ)
    (h : ASig2.joinB Γ x y = some z) : z.WK Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.joinB, reduceCtorEq] at h
  split at h
  · exact ASig2.join_wk hx hy h
  · exact ASig2.joinFlex_wk hx hy h


end RowModules
