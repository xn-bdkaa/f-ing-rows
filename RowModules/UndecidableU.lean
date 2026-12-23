import RowModules.Undecidable

/-!
# Without levels, the specification's subtyping is undecidable (step 3 of `docs/levels.md`, 2026-12-23)

`Undecidable.lean`, for the specification's own rule: `⟨r⟩ ≤ ⟨r'⟩` when each record is a subtype of the other.
A witness is then fixed only up to equivalence, and exchanging it makes derivations higher. So derivations
are measured by their **cost** instead (`CH`): how deeply uses of (fct) are nested that put a row with
content for a parameter. Uses that match binders with binders, or with the empty row, are free (`Free`).
* Substitution keeps the cost, and transitivity adds costs (`CH.subst`, `CH.trans`).
-/

open RowModules

namespace RowMachine

/-! ## The relation -/

/-- Witnesses are well-kinded and well-formed, and respect lacks constraints. Levels play no part. -/
abbrev WOk (Γ : Ctx2) (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : Prop :=
  Subst2.WitOk Γ ks ts rs

/-- A row without content: empty, or one of the `m` parameters bound beside it. -/
def Thin (m : Nat) (w : Tail2) : Prop :=
  w.fields = [] ∧ ∀ j, w.tailVar = some j → j < m

/-- Nothing with content is put for a row parameter. -/
def Free (m : Nat) (ks : List Kind2) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length) L, ks[i] = .row L → Thin m (rs i)

mutual
  /-- `Γ ⊢ s ≤ t` without levels: height at most `n`, cost at most `c`. -/
  inductive CH : Ctx2 → Nat → Nat → Sig2 → Sig2 → Prop
    | refl {Γ n c s} : CH Γ n c s s
    | sig {Γ n c x y} : CA Γ n c x y → CA Γ n c y x → CH Γ (n + 1) c (.sig x) (.sig y)
    | str {Γ n c r₁ r₂} : CF Γ n c r₁ r₂.fields → r₁.TailLe r₂ → CH Γ (n + 1) c (.str r₁) (.str r₂)
    | rcomp {Γ n c r₁ r₂} : CH Γ n c (.str r₁) (.str r₂) → CH Γ n c (.str r₂) (.str r₁) →
        CH Γ (n + 1) c (.rcomp r₁) (.rcomp r₂)
    | fct {Γ n c c' ks ks' s x s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) : WOk (ks' ++ Γ) ks ts rs →
        (c' = c + 1 ∨ (Free ks'.length ks rs ∧ c' = c)) →
        CH (ks' ++ Γ) n c s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        CA (ks' ++ Γ) n c (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        CH Γ (n + 1) c' (.fct ks s x) (.fct ks' s' x')
  /-- For abstract signatures the choice of rows is not counted. -/
  inductive CA : Ctx2 → Nat → Nat → ASig2 → ASig2 → Prop
    | ex {Γ n c ks ks' s s'} (ts : Nat → Ty) (rs : Nat → Tail2) : WOk (ks ++ Γ) ks' ts rs →
        CH (ks ++ Γ) n c s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        CA Γ (n + 1) c (.ex ks s) (.ex ks' s')
  inductive CF : Ctx2 → Nat → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Γ n c r} : CF Γ n c r []
    | cons {Γ n c r l s₁ s₂ fs} : (l, s₁) ∈ r.fields → CH Γ n c s₁ s₂ → CF Γ n c r fs →
        CF Γ n c r ((l, s₂) :: fs)
end

mutual
  theorem CH.mono {Γ : Ctx2} {a b : Sig2} : ∀ {n m c d : Nat}, CH Γ n c a b → n ≤ m → c ≤ d → CH Γ m d a b
    | _, _, _, _, .refl, _, _ => .refl
    | _, m + 1, _, _, .sig h₁ h₂, h, k => .sig (CA.mono h₁ (by omega) k) (CA.mono h₂ (by omega) k)
    | _, m + 1, _, _, .str g t, h, k => .str (CF.mono g (by omega) k) t
    | _, m + 1, _, _, .rcomp h₁ h₂, h, k => .rcomp (CH.mono h₁ (by omega) k) (CH.mono h₂ (by omega) k)
    | _, m + 1, _, d, @CH.fct _ _ c _ _ _ _ _ _ _ ts rs w hc e f, h, k => by
        rcases hc with hc | ⟨hf, hc⟩
        · exact .fct (c := d - 1) ts rs w (.inl (by omega)) (CH.mono e (by omega) (by omega))
            (CA.mono f (by omega) (by omega))
        · exact .fct (c := d) ts rs w (.inr ⟨hf, rfl⟩) (CH.mono e (by omega) (by omega))
            (CA.mono f (by omega) (by omega))
    | _, 0, _, _, .sig _ _, h, _ | _, 0, _, _, .str _ _, h, _ | _, 0, _, _, .rcomp _ _, h, _
    | _, 0, _, _, .fct _ _ _ _ _ _, h, _ => by omega
  theorem CA.mono {Γ : Ctx2} {x y : ASig2} : ∀ {n m c d : Nat}, CA Γ n c x y → n ≤ m → c ≤ d → CA Γ m d x y
    | _, m + 1, _, _, .ex ts rs w e, h, k => .ex ts rs w (CH.mono e (by omega) k)
    | _, 0, _, _, .ex _ _ _ _, h, _ => by omega
  theorem CF.mono {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)} : ∀ {n m c d : Nat}, CF Γ n c r fs →
      n ≤ m → c ≤ d → CF Γ m d r fs
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .cons hm e g, h, k => .cons hm (CH.mono e h k) (CF.mono g h k)
end

theorem CF.inv {Γ : Ctx2} {n c : Nat} {r : Row2} : ∀ {fs : List (Label × Sig2)}, CF Γ n c r fs →
    ∀ {l s₂}, (l, s₂) ∈ fs → ∃ s₁, (l, s₁) ∈ r.fields ∧ CH Γ n c s₁ s₂
  | _, .nil, _, _, h => by simp at h
  | _, .cons hm d g, _, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨_, hm, d⟩
      · exact CF.inv g h

theorem CF.append {Γ : Ctx2} {n c : Nat} {r : Row2} : ∀ {fs gs : List (Label × Sig2)}, CF Γ n c r fs →
    CF Γ n c r gs → CF Γ n c r (fs ++ gs)
  | _, _, .nil, g => g
  | _, _, .cons hm h g₁, g₂ => .cons hm h (CF.append g₁ g₂)

theorem CF.of_subset {Γ : Ctx2} {n c : Nat} {r : Row2} : ∀ {gs : List (Label × Sig2)},
    (∀ p ∈ gs, p ∈ r.fields) → CF Γ n c r gs
  | [], _ => .nil
  | (_, _) :: _, h => .cons (h _ (by simp)) .refl (CF.of_subset fun p hp => h p (by simp [hp]))

/-! ## Substitution -/

theorem Fits_sub {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) {t : Tail2} {L : List Label}
    (ht : t.Fits Δ L) : (t.subst σ).Fits Γ L := by
  obtain ⟨hnd, hb, hdis, htl⟩ := ht
  have hl := Tail2.subst_labels σ t
  have hv := Tail2.subst_tailVar σ t
  cases htv : t.tailVar with
  | none =>
      simp only [htv, List.append_nil] at hl
      simp only [htv, Option.bind_none] at hv
      refine ⟨hl ▸ hnd, hl ▸ hb, hl ▸ hdis, fun k hk => by simp [hv] at hk⟩
  | some j =>
      simp only [htv] at hl
      simp only [htv, Option.bind_some] at hv
      obtain ⟨L', hj, hsub⟩ := (htl j htv).1.append (htl j htv).2
      obtain ⟨hnd', hb', hdis', htl'⟩ := (h.2 j L' hj).2.2
      have hL : ∀ l ∈ L, l ∈ L'.lacks := fun l hl => hsub l (List.mem_append_left _ hl)
      have hT : ∀ l ∈ t.labels, l ∈ L'.lacks := fun l hl => hsub l (List.mem_append_right _ hl)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hl, List.nodup_append]
        exact ⟨hnd, hnd', fun a ha b hb'' hab => by subst hab; exact hdis' a hb'' (hT a ha)⟩
      · rw [hl, List.mem_append]
        rintro (h' | h')
        · exact hb h'
        · exact hb' h'
      · intro l hl'
        rw [hl, List.mem_append] at hl'
        rcases hl' with hl' | hl'
        · exact hdis l hl'
        · exact fun hL' => hdis' l hl' (hL l hL')
      · intro k hk
        rw [hv] at hk
        rw [hl]
        exact ⟨(htl' k hk).1.mono hL, ((htl' k hk).1.mono hT).append (htl' k hk).2⟩

theorem WOk.subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.Ok Δ Γ) {ks : List Kind2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (hw : WOk Δ ks ts rs) : WOk Γ ks (σ.instSubst ts rs).1 (σ.instSubst ts rs).2 := by
  intro i hi
  have := hw i hi
  split
  · rename_i hk; rw [hk] at this; exact Ty.WK_subst h _ this
  · rename_i L hk; rw [hk] at this
    exact ⟨Tail2.WK_subst h _ this.1, Tail2.WF_subst h _ this.1 this.2.1, Fits_sub h this.2.2⟩

theorem Thin.lift {m : Nat} {w : Tail2} (h : Thin m w) (σ : Subst2) : Thin m (w.subst (σ.lift m)) := by
  obtain ⟨hf, ht⟩ := h
  cases hv : w.tailVar with
  | none =>
    exact ⟨by rw [Tail2.subst_fields, hf, hv]; rfl, fun j hj => by
      rw [Tail2.subst_tailVar, hv] at hj; cases hj⟩
  | some i =>
    have hi := ht i hv
    exact ⟨by rw [Tail2.subst_fields, hf, hv]; simp [Subst2.lift, hi, Tail2.fields], fun j hj => by
      rw [Tail2.subst_tailVar, hv] at hj
      simp only [Option.bind_some, Subst2.lift, hi, ite_true, Tail2.tailVar, Option.some.injEq] at hj
      omega⟩

mutual
  /-- **Substitution keeps height and cost.** -/
  theorem CH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.Ok Δ Γ) : ∀ {n c : Nat} {a b : Sig2},
      CH Δ n c a b → CH Γ n c (a.subst σ) (b.subst σ)
    | _, _, _, _, .refl => .refl
    | _, _, _, _, .sig h₁ h₂ => .sig (CA.subst hσ h₁) (CA.subst hσ h₂)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (CH.subst hσ h₁) (CH.subst hσ h₂)
    | _, _, _, _, @CH.str _ _ _ r₁ r₂ g ht => by
        refine .str ?_ ?_
        · rw [Row2.subst_fields σ r₂]
          refine CF.append (CF.subst hσ g) (CF.of_subset ?_)
          intro p hp
          rcases ht with ht | ht
          · simp [ht] at hp
          · rw [ht] at hp
            rw [Row2.subst_fields]
            cases h₁ : r₁.tailVar with
            | none => simp [h₁] at hp
            | some j => simp only [h₁] at hp ⊢; exact List.mem_append_right _ hp
        · rcases ht with ht | ht
          · left; simp [Row2.subst_tailVar, ht]
          · right; simp [Row2.subst_tailVar, ht]
    | _, _, _, _, @CH.fct _ _ _ _ ks ks' s x s' x' ts rs hw hc d e => by
        simp only [Sig2.subst]
        refine .fct ((σ.lift ks'.length).instSubst ts rs).1 ((σ.lift ks'.length).instSubst ts rs).2
          (WOk.subst (hσ.lift ks') hw) (hc.imp id fun ⟨hf, h⟩ =>
            ⟨fun i hi L hk => (hf i hi L hk).lift σ, h⟩) ?_ ?_
        · rw [Sig2.subst_lift_inst]; exact CH.subst (hσ.lift ks') d
        · rw [ASig2.subst_lift_inst]; exact CA.subst (hσ.lift ks') e
  theorem CA.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.Ok Δ Γ) : ∀ {n c : Nat} {x y : ASig2},
      CA Δ n c x y → CA Γ n c (x.subst σ) (y.subst σ)
    | _, _, _, _, @CA.ex _ _ _ ks ks' s s' ts rs hw h => by
        simp only [ASig2.subst]
        refine .ex ((σ.lift ks.length).instSubst ts rs).1 ((σ.lift ks.length).instSubst ts rs).2
          (WOk.subst (hσ.lift ks) hw) ?_
        rw [Sig2.subst_lift_inst]; exact CH.subst (hσ.lift ks) h
  theorem CF.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.Ok Δ Γ) : ∀ {n c : Nat} {r : Row2}
      {fs : List (Label × Sig2)}, CF Δ n c r fs → CF Γ n c (r.subst σ) (fs.map fun p => (p.1, p.2.subst σ))
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hm h g => .cons (Row2.mem_subst_fields hm) (CH.subst hσ h) (CF.subst hσ g)
end

theorem WOk.ok {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : WOk (ks' ++ Γ) ks ts rs) : (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ) := by
  have g : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK (ks' ++ Γ) ∧ (rs i).WF (ks' ++ Γ) ∧
      (rs i).Fits (ks' ++ Γ) L.lacks := fun i hi L hk => by have := h i hi; rw [hk] at this; exact this
  exact Subst2.inst_okL (witWKB_of (fun i hi hk => by have := h i hi; rw [hk] at this; exact this)
    fun i hi L hk => (g i hi L hk).1) (fun i hi L hk => (g i hi L hk).2.2) fun i hi L hk => (g i hi L hk).2.1

/-! ## Transitivity -/

theorem CF.trans_with {Γ : Ctx2} {n₁ n₂ c₁ c₂ : Nat} {ra rb : Row2}
    (ih : ∀ {sa sb sc}, CH Γ n₁ c₁ sa sb → CH Γ n₂ c₂ sb sc → CH Γ (n₁ + n₂) (c₁ + c₂) sa sc)
    (g₁ : CF Γ n₁ c₁ ra rb.fields) : ∀ {fs : List (Label × Sig2)}, CF Γ n₂ c₂ rb fs →
      CF Γ (n₁ + n₂) (c₁ + c₂) ra fs
  | _, .nil => .nil
  | _, .cons hm h g =>
      let ⟨_, hma, ha⟩ := CF.inv g₁ hm
      .cons hma (ih ha h) (CF.trans_with ih g₁ g)

/-- Composing choices without content gives one. -/
theorem Free.comp {m : Nat} {kb ka : List Kind2} {rs₁ rs₂ : Nat → Tail2} {ts₂ : Nat → Ty}
    (h₁ : Free kb.length ka rs₁) (h₂ : Free m kb rs₂) (w : WOk (kb ++ Γ) ka ts₁ rs₁) :
    Free m ka ((Subst2.inst kb.length m ts₂ rs₂).instSubst ts₁ rs₁).2 := by
  intro i hi L hk
  obtain ⟨hf, ht⟩ := h₁ i hi L hk
  simp only [Subst2.instSubst]
  cases hv : (rs₁ i).tailVar with
  | none =>
    exact ⟨by rw [Tail2.subst_fields, hf, hv]; rfl, fun j hj => by
      rw [Tail2.subst_tailVar, hv] at hj; cases hj⟩
  | some j =>
    have hj := ht j hv
    -- a tail is a row parameter
    have wk := w i hi
    rw [hk] at wk
    obtain ⟨L', hL'⟩ := ((Tail2.WK_iff _ _).mp wk.1).2 j hv
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL'
    obtain ⟨hf', ht'⟩ := h₂ j hj L' hL'
    exact ⟨by rw [Tail2.subst_fields, hf, hv]; simp [Subst2.inst, hj, hf'], fun k hk' => by
      rw [Tail2.subst_tailVar, hv] at hk'
      simp only [Option.bind_some, Subst2.inst, hj, ite_true] at hk'
      exact ht' k hk'⟩

mutual
  /-- **Transitivity adds heights and costs.** -/
  theorem CH.trans {Γ : Ctx2} : ∀ (n₁ n₂ : Nat) {c₁ c₂ : Nat} {a b c : Sig2},
      CH Γ n₁ c₁ a b → CH Γ n₂ c₂ b c → CH Γ (n₁ + n₂) (c₁ + c₂) a c
    | n₁, n₂, _, _, _, _, _, h₁, .refl => CH.mono h₁ (by omega) (by omega)
    | n₁, n₂, _, _, _, _, _, .refl, h₂ => CH.mono h₂ (by omega) (by omega)
    | _, _, c₁, c₂, _, _, _, .sig j₁ j₂, .sig k₁ k₂ => by
        refine CH.mono (.sig (CA.trans _ _ j₁ k₁) ?_) (by omega) (Nat.le_refl _)
        exact CA.mono (CA.trans _ _ k₂ j₂) (by omega) (by omega)
    | _, _, _, _, _, _, _, .str g₁ t₁, .str g₂ t₂ =>
        CH.mono (.str (CF.trans_with (fun h h' => CH.trans _ _ h h') g₁ g₂) (t₁.trans t₂)) (by omega)
          (Nat.le_refl _)
    | _, _, _, _, _, _, _, .rcomp h₁ h₂, .rcomp k₁ k₂ => by
        refine CH.mono (.rcomp (CH.trans _ _ h₁ k₁) ?_) (by omega) (Nat.le_refl _)
        exact CH.mono (CH.trans _ _ k₂ h₂) (by omega) (by omega)
    | _, _, _, _, _, _, _, @CH.fct _ n₁ d₁ _ ka kb s x s' x' ts₁ rs₁ hw₁ hc₁ e₁ f₁,
        @CH.fct _ n₂ d₂ _ _ kc _ _ s'' x'' ts₂ rs₂ hw₂ hc₂ e₂ f₂ => by
        have hl := hw₂.ok
        have e := CH.subst hl e₁
        have f := CA.subst hl f₁
        rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts₁ rs₁ ts₂ rs₂)] at e
        rw [ASig2.subst_comp, ASig2.subst_ext (Subst2.inst_comp _ _ _ ts₁ rs₁ ts₂ rs₂)] at f
        have E := CH.trans _ _ e₂ e
        have F := CA.trans _ _ f f₂
        rcases hc₁ with h₁ | ⟨g₁, h₁⟩
        · exact CH.mono (.fct (c := d₁ + d₂) _ _ (WOk.subst hl hw₁) (.inl rfl)
            (CH.mono E (m := n₁ + n₂) (by omega) (by omega)) (CA.mono F (by omega) (by omega))) (by omega)
            (by rcases hc₂ with h₂ | ⟨-, h₂⟩ <;> omega)
        · rcases hc₂ with h₂ | ⟨g₂, h₂⟩
          · exact CH.mono (.fct (c := d₁ + d₂) _ _ (WOk.subst hl hw₁) (.inl rfl)
              (CH.mono E (m := n₁ + n₂) (by omega) (by omega)) (CA.mono F (by omega) (by omega))) (by omega)
              (by omega)
          · exact CH.mono (.fct (c := d₁ + d₂) _ _ (WOk.subst hl hw₁) (.inr ⟨g₁.comp g₂ hw₁, rfl⟩)
              (CH.mono E (m := n₁ + n₂) (by omega) (by omega)) (CA.mono F (by omega) (by omega))) (by omega)
              (by omega)
  termination_by n₁ n₂ => n₁ + n₂
  theorem CA.trans {Γ : Ctx2} : ∀ (n₁ n₂ : Nat) {c₁ c₂ : Nat} {x y z : ASig2},
      CA Γ n₁ c₁ x y → CA Γ n₂ c₂ y z → CA Γ (n₁ + n₂) (c₁ + c₂) x z
    | _, _, _, _, _, _, _, @CA.ex _ n₁ _ ka kb s s' ts₁ rs₁ hw₁ h₁, @CA.ex _ n₂ _ _ kc _ s'' ts₂ rs₂ hw₂ h₂ => by
        have hl := hw₁.ok
        have e := CH.subst hl h₂
        rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts₂ rs₂ ts₁ rs₁)] at e
        exact CA.mono (.ex _ _ (WOk.subst hl hw₂) (CH.trans _ _ h₁ e)) (by omega) (Nat.le_refl _)
  termination_by n₁ n₂ => n₁ + n₂
end

end RowMachine
