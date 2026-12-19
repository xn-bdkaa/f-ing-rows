import RowModules.StratRowsW
import RowModules.StratRowsComplete

/-!
# The fuel-free checker is the limit of the fuelled one (2026-12-19)

For a fuel-free solver `sv` (used at every fuel), `subT lvl (fun _ => sv) f` equals `subTW lvl sv
K` from some fuel on (`subTW_lim`). Hence the decision procedure `subTD` inherits soundness
(`subTD_sound`) and, on the rooted fragment, completeness (`subTD_complete`).
-/

namespace RowModules

/-- `g` equals `c` from some fuel on. -/
def Lim {α : Type} (g : Nat → α) (c : α) : Prop := ∃ f₀, ∀ f ≥ f₀, g f = c

theorem Lim.const {α : Type} (c : α) : Lim (fun _ => c) c := ⟨0, fun _ _ => rfl⟩

theorem Lim.of_eq {α : Type} {g g' : Nat → α} {c c' : α} (h : ∀ f, g f = g' f) (hc : c = c')
    (hl : Lim g' c') : Lim g c := by
  obtain ⟨f₀, h₀⟩ := hl
  exact ⟨f₀, fun f hf => by rw [h, h₀ f hf, hc]⟩

theorem Lim.and {g h : Nat → Bool} {a b : Bool} (hg : Lim g a) (hh : Lim h b) :
    Lim (fun f => g f && h f) (a && b) := by
  obtain ⟨fa, ha⟩ := hg
  obtain ⟨fb, hb⟩ := hh
  exact ⟨max fa fb, fun f hf => by simp only; rw [ha f (by omega), hb f (by omega)]⟩

theorem Lim.or {g h : Nat → Bool} {a b : Bool} (hg : Lim g a) (hh : Lim h b) :
    Lim (fun f => g f || h f) (a || b) := by
  obtain ⟨fa, ha⟩ := hg
  obtain ⟨fb, hb⟩ := hh
  exact ⟨max fa fb, fun f hf => by simp only; rw [ha f (by omega), hb f (by omega)]⟩

theorem Lim.succ {α : Type} {g : Nat → α} {c : α} (h : Lim (fun f => g (f + 1)) c) : Lim g c := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a + 1, fun f hf => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  exact ha f' (by omega)

theorem Lim.all {α : Type} (l : List α) (P : Nat → α → Bool) (Q : α → Bool)
    (h : ∀ a ∈ l, Lim (fun f => P f a) (Q a)) : Lim (fun f => l.all (P f)) (l.all Q) := by
  induction l with
  | nil => exact Lim.of_eq (fun f => by simp) (by simp) (Lim.const true)
  | cons a l ih =>
    exact Lim.of_eq (fun f => by simp [List.all_cons]) (by simp [List.all_cons])
      ((h a (by simp)).and (ih fun b hb => h b (by simp [hb])))

theorem Lim.unique {α : Type} {g : Nat → α} {a b : Nat → α} {c d : α} (ha : Lim g c) (hb : Lim g d) :
    c = d := by
  obtain ⟨fa, ha⟩ := ha
  obtain ⟨fb, hb⟩ := hb
  rw [← ha (max fa fb) (by omega), hb (max fa fb) (by omega)]

section
variable (lvl : List Kind2 → Nat) (sv : SolverW) (K : Nat)

/-- What is proved for every measure value `u`. -/
def EqT (u : Nat → Nat) : Prop :=
  (∀ Γ x y, x.tl lvl ≤ K → y.tl lvl ≤ K → muA lvl K x y = u →
      Lim (fun f => asubT lvl (fun _ => sv) f Γ x y) (asubTW lvl sv K Γ x y)) ∧
  (∀ Γ r r', r.tl lvl ≤ K → r'.tl lvl ≤ K → muR lvl K r r' = u →
      Lim (fun f => recT lvl (fun _ => sv) f Γ r r') (recTW lvl sv K Γ r r')) ∧
  (∀ Γ s t, s.tl lvl ≤ K → t.tl lvl ≤ K → muS lvl K s t 1 = u →
      Lim (fun f => subT lvl (fun _ => sv) f Γ s t) (subTW lvl sv K Γ s t))

end

theorem eqT {lvl : List Kind2 → Nat} {sv : SolverW} (K : Nat) : ∀ u, EqT lvl sv K u := by
  intro u
  induction u using (lexF_wf (K + 2)).induction with
  | _ u ih =>
  have subI : ∀ Γ s t, s.tl lvl ≤ K → t.tl lvl ≤ K → LexF (K + 2) (muS lvl K s t 1) u →
      Lim (fun f => subT lvl (fun _ => sv) f Γ s t) (subTW lvl sv K Γ s t) :=
    fun Γ s t hs ht h => (ih _ h).2.2 Γ s t hs ht rfl
  have asubI : ∀ Γ x y, x.tl lvl ≤ K → y.tl lvl ≤ K → LexF (K + 2) (muA lvl K x y) u →
      Lim (fun f => asubT lvl (fun _ => sv) f Γ x y) (asubTW lvl sv K Γ x y) :=
    fun Γ x y hs ht h => (ih _ h).1 Γ x y hs ht rfl
  have recI : ∀ Γ r r', r.tl lvl ≤ K → r'.tl lvl ≤ K → LexF (K + 2) (muR lvl K r r') u →
      Lim (fun f => recT lvl (fun _ => sv) f Γ r r') (recTW lvl sv K Γ r r') :=
    fun Γ r r' hs ht h => (ih _ h).2.1 Γ r r' hs ht rfl
  refine ⟨?_, ?_, ?_⟩
  -- existentials
  · intro Γ x y hx hy hu
    subst hu
    obtain ⟨ks, s⟩ := x
    obtain ⟨ks', s'⟩ := y
    have hT : ∀ ts rs, Lim (fun f => lvlWitsB lvl ks' rs && witFitsB (ks ++ Γ) ks' rs &&
        subT lvl (fun _ => sv) f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)))
        (if hm : lvlWitsB lvl ks' rs = true then witFitsB (ks ++ Γ) ks' rs &&
          subTW lvl sv K (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
         else false) := by
      intro ts rs
      by_cases hm : lvlWitsB lvl ks' rs = true
      · have htl := lvlWitsB_tl hm ks.length ts
        have hsub := Sig2.tl_subst htl s'
        simp only [ASig2.tl] at hx hy
        have hc : (s'.subst (Subst2.inst ks'.length ks.length ts rs)).tl lvl ≤ K := by
          cases hk : hasRow ks'
          · have hσ := lvlWitsB_small hm hk ks.length ts
            have := Sig2.tl_subst (hσ.tlLe (lvl := lvl)) s'; omega
          · simp only [nodeLv, hk, ite_true] at hy; omega
        have := subI (ks ++ Γ) s _ (by omega) hc (dec_ex hm (by simp only [ASig2.tl]; omega))
        exact Lim.of_eq (fun f => by simp [hm]) (by simp [hm])
          ((Lim.const (witFitsB (ks ++ Γ) ks' rs)).and this)
      · exact Lim.of_eq (fun f => by simp [hm]) (by simp [hm]) (Lim.const false)
    refine Lim.succ ?_
    rw [show asubTW lvl sv K Γ (.ex ks s) (.ex ks' s') = _ from asubTW.eq_def ..]
    simp only [show (ASig2.ex ks' s').tl lvl ≤ K from hy, dite_true]
    cases hw : wits ks' s s' with
    | none =>
      simp only
      cases ho : sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
      | none => exact Lim.of_eq (fun f => by simp [asubT, hw, ho]) (by simp [hw, ho]) (Lim.const false)
      | some p =>
        obtain ⟨a, b⟩ := p
        exact Lim.of_eq (fun f => by simp only [asubT, hw, ho]) (by simp only [hw, ho]) (hT a b)
    | some w =>
      obtain ⟨ts, rs⟩ := w
      simp only
      cases ho : sv (ks ++ Γ) ks' (exProbs ks ks' s s') with
      | none =>
        exact Lim.of_eq (fun f => by simp only [asubT, hw, ho]) (by simp only [hw, ho])
          ((hT ts rs).or (Lim.const false))
      | some p =>
        obtain ⟨a, b⟩ := p
        exact Lim.of_eq (fun f => by simp only [asubT, hw, ho]) (by simp only [hw, ho])
          ((hT ts rs).or (hT a b))
  -- records
  · intro Γ r r' hr hr' hu
    subst hu
    refine Lim.of_eq (fun f => by rw [recT]) (by rw [recTW]) ((Lim.const (r.tailLeB r')).and ?_)
    refine Lim.all _ _ _ (fun a _ => ?_)
    obtain ⟨⟨l, s₂⟩, hm⟩ := a
    simp only
    split
    · rename_i s₁ hl
      have t₁ := Row2.fields_tl (lvl := lvl) r _ (List.mem_of_lookup hl)
      have t₂ := Row2.fields_tl (lvl := lvl) r' _ hm
      simp only at t₁ t₂
      refine Lim.of_eq (fun f => by first | rfl | simp [hl] | (split <;> simp_all)) ?_
        (subI Γ s₁ s₂ (by omega) (by omega) (dec_field hl hm))
      revert hl; generalize r.lookup l = o; intro hl; subst hl; rfl
    · rename_i hl
      refine Lim.of_eq (fun f => by first | rfl | simp [hl] | (split <;> simp_all)) ?_ (Lim.const false)
      revert hl; generalize r.lookup l = o; intro hl; subst hl; rfl
  -- signatures
  · intro Γ s t hs ht hu
    subst hu
    refine Lim.succ ?_
    rw [show subTW lvl sv K Γ s t = _ from subTW.eq_def ..]
    simp only [show t.tl lvl ≤ K ∧ s.tl lvl ≤ K from ⟨ht, hs⟩, and_self, dite_true]
    by_cases heq : s = t
    · subst heq
      exact Lim.of_eq (fun f => by rw [subT.eq_def]; simp) (by simp) (Lim.const true)
    simp only [heq, ite_false]
    cases s <;> cases t
    case str.str r r' =>
      exact Lim.of_eq (fun f => by simp [subT, heq]) rfl
        (recI Γ r r' (by simpa [Sig2.tl] using hs) (by simpa [Sig2.tl] using ht) (dec_str r r'))
    case rcomp.rcomp r r' =>
      simp only [Sig2.tl] at hs ht
      exact Lim.of_eq (fun f => by simp [subT, heq]) rfl
        ((recI Γ r r' hs ht (dec_rcomp₁ r r')).and (recI Γ r' r ht hs (dec_rcomp₂ r r')))
    case sig.sig x y =>
      simp only [Sig2.tl] at hs ht
      exact Lim.of_eq (fun f => by simp [subT, heq]) rfl
        ((asubI Γ x y hs ht (dec_sig₁ x y)).and (asubI Γ y x ht hs (dec_sig₂ x y)))
    case fct.fct ks s₀ x ks' s' x' =>
      have hT : ∀ ts rs, Lim (fun f =>
          lvlWitsB lvl ks rs && witFitsB (ks' ++ Γ) ks rs &&
            subT lvl (fun _ => sv) f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)) &&
            asubT lvl (fun _ => sv) f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x')
          (if hm : lvlWitsB lvl ks rs = true then
            witFitsB (ks' ++ Γ) ks rs &&
              subTW lvl sv K (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)) &&
              asubTW lvl sv K (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x'
           else false) := by
        intro ts rs
        by_cases hm : lvlWitsB lvl ks rs = true
        · have hsK := hs
          simp only [Sig2.tl] at hs ht
          have hc : (s₀.subst (Subst2.inst ks.length ks'.length ts rs)).tl lvl ≤ K ∧
              (x.subst (Subst2.inst ks.length ks'.length ts rs)).tl lvl ≤ K := by
            cases hk : hasRow ks
            · have hσ := (lvlWitsB_small hm hk ks'.length ts).tlLe (lvl := lvl)
              have := Sig2.tl_subst hσ s₀; have := ASig2.tl_subst hσ x; omega
            · have htl := lvlWitsB_tl hm ks'.length ts
              have := Sig2.tl_subst htl s₀; have := ASig2.tl_subst htl x
              simp only [nodeLv, hk, ite_true] at hs; omega
          have h₁ := subI (ks' ++ Γ) s' _ (by omega) hc.1 (dec_fct_dom hm hsK)
          have h₂ := asubI (ks' ++ Γ) _ x' hc.2 (by omega) (dec_fct_cod hm hsK)
          exact Lim.of_eq (fun f => by simp [hm, Bool.and_assoc]) (by simp [hm, Bool.and_assoc])
            ((Lim.const (witFitsB (ks' ++ Γ) ks rs)).and (h₁.and h₂))
        · exact Lim.of_eq (fun f => by simp [hm]) (by simp [hm]) (Lim.const false)
      cases hw : wits ks s' s₀ with
      | none =>
        simp only
        cases ho : sv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') with
        | none =>
          exact Lim.of_eq (fun f => by simp [subT, heq, hw, ho]) (by simp [hw, ho]) (Lim.const false)
        | some p =>
          obtain ⟨a, b⟩ := p
          exact Lim.of_eq (fun f => by simp only [subT, heq, hw, ho, ite_false]) (by simp only [hw, ho])
            (hT a b)
      | some w =>
        obtain ⟨ts, rs⟩ := w
        simp only
        cases ho : sv (ks' ++ Γ) ks (fctProbs ks ks' s₀ x s' x') with
        | none =>
          exact Lim.of_eq (fun f => by simp only [subT, heq, hw, ho, ite_false]) (by simp only [hw, ho])
            ((hT ts rs).or (Lim.const false))
        | some p =>
          obtain ⟨a, b⟩ := p
          exact Lim.of_eq (fun f => by simp only [subT, heq, hw, ho, ite_false]) (by simp only [hw, ho])
            ((hT ts rs).or (hT a b))
    all_goals exact Lim.of_eq (fun f => by simp_all [subT]) (by simp_all) (Lim.const false)

/-- **The fuel-free checker is the limit of the fuelled one.** -/
theorem subTW_lim (lvl : List Kind2 → Nat) (sv : SolverW) {K : Nat} {Γ : Ctx2} {s t : Sig2}
    (hs : s.tl lvl ≤ K) (ht : t.tl lvl ≤ K) :
    Lim (fun f => subT lvl (fun _ => sv) f Γ s t) (subTW lvl sv K Γ s t) :=
  (eqT K _).2.2 Γ s t hs ht rfl

/-- **The decision procedure is sound.** -/
theorem subTD_sound (lvl : List Kind2 → Nat) (sv : SolverW) {Γ : Ctx2} {s t : Sig2}
    (h : subTD lvl sv Γ s t = true) : Sub2 Γ s t := by
  obtain ⟨f₀, hf⟩ := subTW_lim lvl sv (K := max (s.tl lvl) (t.tl lvl)) (Γ := Γ)
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  exact subT_sound lvl _ f₀ Γ s t ((hf f₀ (Nat.le_refl _)).trans h)

/-- **The decision procedure is complete** on rooted, kinded, well-formed signatures, for exact
subtyping with witnesses respecting the levels, whatever the solver. -/
theorem subTD_complete (lvl : List Kind2 → Nat) (sv : SolverW) {Γ : Ctx2} {n : Nat} {s t : Sig2}
    (d : SubXHT lvl Γ n s t) (sk : s.WK Γ) (sw : s.WF Γ) (sr : s.Rt) (tk : t.WK Γ) (tw : t.WF Γ)
    (tr : t.Rt) : subTD lvl sv Γ s t = true := by
  obtain ⟨f₀, hf⟩ := subTW_lim lvl sv (K := max (s.tl lvl) (t.tl lvl)) (Γ := Γ)
    (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  rw [subTD, ← hf (max f₀ n) (by omega)]
  exact subT_complete _ d sk sw sr tk tw tr _ (by omega)

end RowModules
