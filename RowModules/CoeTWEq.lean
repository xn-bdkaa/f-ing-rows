import RowModules.CoeTW

/-!
# Fuel-free coercions are the limits of the fuelled ones (2026-12-19)

With the solver used at every fuel, `coe2T`, `coeRT` and `coeA2T` equal `coe2TW`, `coeRTW` and
`coeA2TW` from some fuel on (`eqC`). Hence the fuel-free generator inherits typing
(`coeD_typed`, `coeAD_typed`), and a coercion implies subtyping (`coeAD_asub`).
-/

namespace RowModules

theorem asubTW_lim (lvl : List Kind2 → Nat) (sv : SolverW) {K : Nat} {Γ : Ctx2} {x y : ASig2}
    (hx : x.tl lvl ≤ K) (hy : y.tl lvl ≤ K) :
    Lim (fun f => asubT lvl (fun _ => sv) f Γ x y) (asubTW lvl sv K Γ x y) :=
  (eqT K _).1 Γ x y hx hy rfl

theorem Lim.ite {α : Type} {b : Nat → Bool} {c : Bool} {A : α} {R : Nat → α} {d : α}
    (hb : Lim b c) (hR : Lim R d) : Lim (fun f => if b f then A else R f) (if c then A else d) := by
  obtain ⟨f₁, h₁⟩ := hb
  obtain ⟨f₂, h₂⟩ := hR
  exact ⟨max f₁ f₂, fun f hf => by simp only; rw [h₁ f (by omega), h₂ f (by omega)]⟩

section
variable {lvl : List Kind2 → Nat} {K : Nat}

theorem fct_child_tl {ks ks' : List Kind2} {s₀ : Sig2} {x : ASig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (hm : lvlWitsB lvl ks rs = true) (hs : (Sig2.fct ks s₀ x).tl lvl ≤ K) :
    (s₀.subst (Subst2.inst ks.length ks'.length ts rs)).tl lvl ≤ K ∧
      (x.subst (Subst2.inst ks.length ks'.length ts rs)).tl lvl ≤ K := by
  simp only [Sig2.tl] at hs
  cases hk : hasRow ks
  · have hσ := (lvlWitsB_small hm hk ks'.length ts).tlLe (lvl := lvl)
    have := Sig2.tl_subst hσ s₀; have := ASig2.tl_subst hσ x; omega
  · have htl := lvlWitsB_tl hm ks'.length ts
    have := Sig2.tl_subst htl s₀; have := ASig2.tl_subst htl x
    simp only [nodeLv, hk, ite_true] at hs; omega

theorem ex_child_tl {ks ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hm : lvlWitsB lvl ks' rs = true) (hy : (ASig2.ex ks' s').tl lvl ≤ K) :
    (s'.subst (Subst2.inst ks'.length ks.length ts rs)).tl lvl ≤ K := by
  simp only [ASig2.tl] at hy
  cases hk : hasRow ks'
  · have hσ := (lvlWitsB_small hm hk ks.length ts).tlLe (lvl := lvl)
    have := Sig2.tl_subst hσ s'; omega
  · have htl := lvlWitsB_tl hm ks.length ts
    have := Sig2.tl_subst htl s'
    simp only [nodeLv, hk, ite_true] at hy; omega

end

section
variable (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat)

theorem fctOkT_lim {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (hs : (Sig2.fct ks s x).tl lvl ≤ K) (ht : (Sig2.fct ks' s' x').tl lvl ≤ K) (ts : Nat → Ty)
    (rs : Nat → Tail2) :
    Lim (fun f => fctOkT lvl (fun _ => sv) f Γ ks s x ks' s' x' ts rs)
      (fctOkTW lvl sv K Γ ks s x ks' s' x' ts rs) := by
  by_cases hm : lvlWitsB lvl ks rs = true
  · obtain ⟨h₁, h₂⟩ := fct_child_tl (ks' := ks') (ts := ts) hm hs
    simp only [Sig2.tl] at ht
    have a := subTW_lim lvl sv (Γ := ks' ++ Γ) (s := s') (by omega) h₁
    have b := asubTW_lim lvl sv (Γ := ks' ++ Γ) (y := x') h₂ (by omega)
    exact Lim.of_eq (fun f => by simp only [fctOkT, hm, Bool.true_and, Bool.and_assoc])
      (by simp only [fctOkTW, hm, Bool.true_and, Bool.and_assoc])
      ((Lim.const (witFitsB (ks' ++ Γ) ks rs)).and ((Lim.const (witWKB (ks' ++ Γ) ks ts rs)).and
        (a.and b)))
  · exact Lim.of_eq (fun f => by simp [fctOkT, hm]) (by simp [fctOkTW, hm]) (Lim.const false)

theorem exOkT_lim {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    (hx : (ASig2.ex ks s).tl lvl ≤ K) (hy : (ASig2.ex ks' s').tl lvl ≤ K) (ts : Nat → Ty)
    (rs : Nat → Tail2) :
    Lim (fun f => exOkT lvl (fun _ => sv) f Γ ks s ks' s' ts rs)
      (exOkTW lvl sv K Γ ks s ks' s' ts rs) := by
  by_cases hm : lvlWitsB lvl ks' rs = true
  · have h₁ := ex_child_tl (ks := ks) (ts := ts) hm hy
    simp only [ASig2.tl] at hx
    have a := subTW_lim lvl sv (Γ := ks ++ Γ) (s := s) (by omega) h₁
    exact Lim.of_eq (fun f => by simp only [exOkT, hm, Bool.true_and, Bool.and_assoc])
      (by simp only [exOkTW, hm, Bool.true_and, Bool.and_assoc])
      ((Lim.const (witFitsB (ks ++ Γ) ks' rs)).and ((Lim.const (witWKB (ks ++ Γ) ks' ts rs)).and a))
  · exact Lim.of_eq (fun f => by simp [exOkT, hm]) (by simp [exOkTW, hm]) (Lim.const false)

theorem pickFctT_lim {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (hs : (Sig2.fct ks s x).tl lvl ≤ K) (ht : (Sig2.fct ks' s' x').tl lvl ≤ K) :
    Lim (fun f => pickFctT lvl (fun _ => sv) f Γ ks s x ks' s' x')
      (pickFctTW lvl sv K Γ ks s x ks' s' x') := by
  have hok := fctOkT_lim lvl sv K (Γ := Γ) hs ht
  unfold pickFctT pickFctTW
  cases hw : wits ks s' s with
  | none =>
    simp only
    cases ho : sv (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
    | none => exact Lim.const none
    | some p => obtain ⟨a, b⟩ := p; exact Lim.ite (hok a b) (Lim.const none)
  | some w =>
    obtain ⟨ts, rs⟩ := w
    simp only
    cases ho : sv (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
    | none => exact Lim.ite (hok ts rs) (Lim.const none)
    | some p => obtain ⟨a, b⟩ := p; exact Lim.ite (hok ts rs) (Lim.ite (hok a b) (Lim.const none))

theorem pickExT_lim {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    (hx : (ASig2.ex ks s).tl lvl ≤ K) (hy : (ASig2.ex ks' s').tl lvl ≤ K) :
    Lim (fun f => pickExT lvl (fun _ => sv) f Γ ks s ks' s') (pickExTW lvl sv K Γ ks s ks' s') := by
  have hok := exOkT_lim lvl sv K (Γ := Γ) hx hy
  unfold pickExT pickExTW
  cases hw : wits ks' s s' with
  | none =>
    simp only
    cases ho : sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
    | none => exact Lim.const none
    | some p => obtain ⟨a, b⟩ := p; exact Lim.ite (hok a b) (Lim.const none)
  | some w =>
    obtain ⟨ts, rs⟩ := w
    simp only
    cases ho : sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
    | none => exact Lim.ite (hok ts rs) (Lim.const none)
    | some p => obtain ⟨a, b⟩ := p; exact Lim.ite (hok ts rs) (Lim.ite (hok a b) (Lim.const none))

/-- What is proved for every measure value `u`. -/
def EqC (u : Nat → Nat) : Prop :=
  (∀ Γ x y, x.tl lvl ≤ K → y.tl lvl ≤ K → muA lvl K x y = u →
      Lim (fun f => coeA2T lvl (fun _ => sv) f Γ x y) (coeA2TW lvl sv K Γ x y)) ∧
  (∀ Γ r r', r.tl lvl ≤ K → r'.tl lvl ≤ K → muR lvl K r r' = u →
      Lim (fun f => coeRT lvl (fun _ => sv) f Γ r r') (coeRTW lvl sv K Γ r r')) ∧
  (∀ Γ s t, s.tl lvl ≤ K → t.tl lvl ≤ K → muS lvl K s t 1 = u →
      Lim (fun f => coe2T lvl (fun _ => sv) f Γ s t) (coe2TW lvl sv K Γ s t))

end

theorem eqC {lvl : List Kind2 → Nat} {sv : SolverW} (K : Nat) : ∀ u, EqC lvl sv K u := by
  intro u
  induction u using (lexF_wf (K + 2)).induction with
  | _ u ih =>
  have subI : ∀ Γ s t, s.tl lvl ≤ K → t.tl lvl ≤ K → LexF (K + 2) (muS lvl K s t 1) u →
      Lim (fun f => coe2T lvl (fun _ => sv) f Γ s t) (coe2TW lvl sv K Γ s t) :=
    fun Γ s t hs ht h => (ih _ h).2.2 Γ s t hs ht rfl
  have asubI : ∀ Γ x y, x.tl lvl ≤ K → y.tl lvl ≤ K → LexF (K + 2) (muA lvl K x y) u →
      Lim (fun f => coeA2T lvl (fun _ => sv) f Γ x y) (coeA2TW lvl sv K Γ x y) :=
    fun Γ x y hs ht h => (ih _ h).1 Γ x y hs ht rfl
  have recI : ∀ Γ r r', r.tl lvl ≤ K → r'.tl lvl ≤ K → LexF (K + 2) (muR lvl K r r') u →
      Lim (fun f => coeRT lvl (fun _ => sv) f Γ r r') (coeRTW lvl sv K Γ r r') :=
    fun Γ r r' hs ht h => (ih _ h).2.1 Γ r r' hs ht rfl
  refine ⟨?_, ?_, ?_⟩
  -- existentials
  · intro Γ x y hx hy hu
    subst hu
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    refine Lim.succ ?_
    obtain ⟨f₁, h₁⟩ := pickExT_lim lvl sv K (Γ := Γ) hx hy
    simp only at h₁
    cases hP : pickExTW lvl sv K Γ ks s ks' s' with
    | none =>
      refine ⟨f₁, fun f hf => ?_⟩
      simp only [coeA2T]
      rw [h₁ f hf, hP, coeA2TW]
      simp [hy, hP]
    | some w =>
      obtain ⟨ts, rs⟩ := w
      have hm := pickExTW_lvl hP
      have hc := ex_child_tl (ks := ks) (ts := ts) hm hy
      simp only [ASig2.tl] at hx
      obtain ⟨f₂, h₂⟩ := subI (ks ++ Γ) s _ (by omega) hc (dec_ex hm hy)
      simp only at h₂
      refine ⟨max f₁ f₂, fun f hf => ?_⟩
      simp only [coeA2T]
      rw [h₁ f (by omega), hP]
      simp only
      rw [h₂ f (by omega)]
      conv => rhs; rw [coeA2TW]
      simp only [hy, dite_true, hP, hm]
      all_goals (first | rfl | (split <;> split <;> simp_all) | (split <;> simp_all))
  -- records
  · intro Γ r r' hr hr' hu
    subst hu
    cases r' with
    | nil => exact ⟨0, fun f _ => by simp [coeRT, coeRTW]⟩
    | cons l c' rest =>
      cases ha : r.access l with
      | none =>
        exact Lim.of_eq (fun f => by simp [coeRT, ha]) (by simp [coeRTW, ha]) (Lim.const none)
      | some pc =>
        obtain ⟨p, c⟩ := pc
        have hc := Row2.access_mem ha
        have t₁ := Row2.fields_tl (lvl := lvl) r _ hc
        simp only [Row2.tl] at hr' t₁
        obtain ⟨f₁, h₁⟩ := subI Γ c c' (by omega) (by omega) (dec_coeR_field hc)
        simp only at h₁
        obtain ⟨f₂, h₂⟩ := recI Γ r rest hr (by omega) (dec_coeR_rest r l c' rest)
        simp only at h₂
        refine ⟨max f₁ f₂, fun f hf => ?_⟩
        simp only [coeRT, ha]
        rw [h₁ f (by omega), h₂ f (by omega)]
        conv => rhs; rw [coeRTW]
        simp only [ha, hc, dite_true]
        all_goals (first | rfl | (split <;> split <;> simp_all) | (split <;> simp_all))
    | tail t =>
      cases t with
      | var j =>
        refine ⟨0, fun f _ => ?_⟩
        simp only [coeRT]; rw [coeRTW]
        all_goals (first | rfl | (split <;> simp_all))
      | nest r'' =>
        simp only [Row2.tl, Tail2.tl] at hr'
        obtain ⟨f₁, h₁⟩ := recI Γ r r'' hr hr' (dec_coeR_nest r r'')
        simp only at h₁
        refine ⟨f₁, fun f hf => ?_⟩
        simp only [coeRT]
        rw [h₁ f hf]
        conv => rhs; rw [coeRTW]
        all_goals (first | rfl | (split <;> simp_all))
  -- signatures
  · intro Γ s t hs ht hu
    subst hu
    refine Lim.succ ?_
    by_cases heq : s = t
    · subst heq
      exact ⟨0, fun f _ => by simp only; rw [coe2T.eq_def, coe2TW.eq_def]; simp [hs]⟩
    cases s <;> cases t
    case str.str r r' =>
      obtain ⟨f₁, h₁⟩ := recI Γ r r' (by simpa [Sig2.tl] using hs) (by simpa [Sig2.tl] using ht)
        (dec_str r r')
      simp only at h₁
      refine ⟨f₁, fun f hf => ?_⟩
      simp only [coe2T, heq, ite_false]
      rw [h₁ f hf]
      conv => rhs; rw [coe2TW]
      simp [hs, ht, heq]
      all_goals (first | rfl | (split <;> simp_all))
    case fct.fct ks s₀ x ks' s' x' =>
      obtain ⟨f₁, h₁⟩ := pickFctT_lim lvl sv K (Γ := Γ) hs ht
      simp only at h₁
      cases hP : pickFctTW lvl sv K Γ ks s₀ x ks' s' x' with
      | none =>
        refine ⟨f₁, fun f hf => ?_⟩
        simp only [coe2T, heq, ite_false]
        rw [h₁ f hf, hP]
        conv => rhs; rw [coe2TW]
        simp [hs, ht, heq, hP]
      | some w =>
        obtain ⟨ts, rs⟩ := w
        have hm := pickFctTW_lvl hP
        obtain ⟨hc₁, hc₂⟩ := fct_child_tl (ks' := ks') (ts := ts) hm hs
        have ht' := ht
        simp only [Sig2.tl] at ht'
        obtain ⟨f₂, h₂⟩ := subI (ks' ++ Γ) s' _ (by omega) hc₁ (dec_fct_dom hm hs)
        simp only at h₂
        obtain ⟨f₃, h₃⟩ := asubI (ks' ++ Γ) _ x' hc₂ (by omega) (dec_fct_cod hm hs)
        simp only at h₃
        refine ⟨max f₁ (max f₂ f₃), fun f hf => ?_⟩
        simp only [coe2T, heq, ite_false]
        rw [h₁ f (by omega), hP]
        simp only
        rw [h₂ f (by omega), h₃ f (by omega)]
        conv => rhs; rw [coe2TW]
        simp only [hs, ht, heq, hP, hm, and_self, dite_true, ite_false]
        all_goals (first | rfl | (split <;> split <;> simp_all) | (split <;> simp_all))
    all_goals exact ⟨0, fun f _ => by simp only; rw [coe2T.eq_def, coe2TW.eq_def]; simp [hs, ht, heq]⟩

/-! ## Consequences -/

theorem coe2TW_lim (lvl : List Kind2 → Nat) (sv : SolverW) {K : Nat} {Γ : Ctx2} {s t : Sig2}
    (hs : s.tl lvl ≤ K) (ht : t.tl lvl ≤ K) :
    Lim (fun f => coe2T lvl (fun _ => sv) f Γ s t) (coe2TW lvl sv K Γ s t) :=
  (eqC K _).2.2 Γ s t hs ht rfl

theorem coeA2TW_lim (lvl : List Kind2 → Nat) (sv : SolverW) {K : Nat} {Γ : Ctx2} {x y : ASig2}
    (hx : x.tl lvl ≤ K) (hy : y.tl lvl ≤ K) :
    Lim (fun f => coeA2T lvl (fun _ => sv) f Γ x y) (coeA2TW lvl sv K Γ x y) :=
  (eqC K _).1 Γ x y hx hy rfl

theorem coeD_typed (lvl : List Kind2 → Nat) (sv : SolverW) {Γ : Ctx2} {s t : Sig2} {e : Tm}
    (Γt : List FTy) (hs : s.WK Γ) (ht : t.WK Γ) (h : coeD lvl sv Γ s t = some e) :
    Tm.infer Γt e = some (.arr s.tr t.tr) := by
  obtain ⟨f₀, hf⟩ := coe2TW_lim lvl sv (Γ := Γ) (Nat.le_max_left (s.tl lvl) (t.tl lvl))
    (Nat.le_max_right _ _)
  exact coe2T_typed lvl _ f₀ Γ s t e Γt hs ht ((hf f₀ (Nat.le_refl _)).trans h)

theorem coeAD_typed (lvl : List Kind2 → Nat) (sv : SolverW) {Γ : Ctx2} {x y : ASig2} {e : Tm}
    (Γt : List FTy) (hx : x.WK Γ) (hy : y.WK Γ) (h : coeAD lvl sv Γ x y = some e) :
    Tm.infer Γt e = some (.arr x.tr y.tr) := by
  obtain ⟨f₀, hf⟩ := coeA2TW_lim lvl sv (Γ := Γ) (Nat.le_max_left (x.tl lvl) (y.tl lvl))
    (Nat.le_max_right _ _)
  exact coeA2T_typed lvl _ f₀ Γ x y e Γt hx hy ((hf f₀ (Nat.le_refl _)).trans h)

theorem coeAD_asub {lvl : List Kind2 → Nat} {sv : SolverW} {Γ : Ctx2} {x y : ASig2} {c : Tm}
    (h : coeAD lvl sv Γ x y = some c) : ASub2 Γ x y := by
  obtain ⟨f₀, hf⟩ := coeA2TW_lim lvl sv (Γ := Γ) (Nat.le_max_left (x.tl lvl) (y.tl lvl))
    (Nat.le_max_right _ _)
  exact coeA2T_asub ((hf f₀ (Nat.le_refl _)).trans h)

end RowModules
