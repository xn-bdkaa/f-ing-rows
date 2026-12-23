import RowModules.CoeTWEq
import RowModules.Match2GenSolverOk

/-!
# Coercions exist where the checker accepts, with levels (2026-12-23)

The fuelled statement (`coe2T_complete`) is `coe2_complete` with the level checks. Through the
limit theorems it gives the fuel-free one (`coeAD_isSome`, `coeD_isSome`).
-/

namespace RowModules

theorem coeRT_complete {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2}
    (H : ∀ s t : Sig2, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → subT lvl sv f Γ s t = true →
      (coe2T lvl sv f Γ s t).isSome)
    {r : Row2} (hk : ∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ) (hb : tailLabel ∉ r.labels) :
    ∀ r' : Row2, (∀ p ∈ r'.fields, p.2.WK Γ ∧ p.2.WF Γ) →
      (r'.tailVar = none ∨ r'.tailVar = r.tailVar) →
      (∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subT lvl sv f Γ s₁ p.2 = true) →
      (coeRT lvl sv f Γ r r').isSome
  | .nil, _, _, _ => by simp [coeRT]
  | .cons l c' rest, hk', ht, hs => by
      obtain ⟨s₁, hl, hsub⟩ := hs (l, c') (by simp [Row2.fields])
      obtain ⟨p, hp⟩ := Row2.access_of_lookup r hb hl
      have hm := List.mem_of_lookup hl
      have e₁ := H s₁ c' (hk _ hm).1 (hk _ hm).2 (hk' (l, c') (by simp [Row2.fields])).1
        (hk' (l, c') (by simp [Row2.fields])).2 hsub
      have e₂ := coeRT_complete H hk hb rest (fun q hq => hk' q (by simp [Row2.fields, hq]))
        (by simpa [Row2.tailVar] using ht) (fun q hq => hs q (by simp [Row2.fields, hq]))
      obtain ⟨k, hk₁⟩ := Option.isSome_iff_exists.mp e₁
      obtain ⟨t, ht₁⟩ := Option.isSome_iff_exists.mp e₂
      simp [coeRT, hp, hk₁, ht₁]
  | .tail (.var j), _, ht, _ => by
      simp only [Row2.tailVar, Tail2.tailVar, reduceCtorEq, false_or] at ht
      obtain ⟨p, hp⟩ := Row2.tailAccess_of_tailVar r hb ht.symm
      simp [coeRT, hp]
  | .tail (.nest r''), hk', ht, hs => by
      have := coeRT_complete H hk hb r'' (by simpa [Row2.fields, Tail2.fields] using hk')
        (by simpa [Row2.tailVar, Tail2.tailVar] using ht)
        (by simpa [Row2.fields, Tail2.fields] using hs)
      simp only [coeRT, Option.isSome_map]; exact this

theorem recT_spec {lvl : List Kind2 → Nat} {sv : Solver} {f : Nat} {Γ : Ctx2} {r r' : Row2}
    (h : recT lvl sv f Γ r r' = true) :
    (r'.tailVar = none ∨ r'.tailVar = r.tailVar) ∧
      ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subT lvl sv f Γ s₁ p.2 = true := by
  simp only [recT, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨Row2.tailLeB_sound h.1, fun p hp => ?_⟩
  have := h.2 ⟨p, hp⟩ (List.mem_attach _ _)
  obtain ⟨l, s₂⟩ := p
  simp only at this
  split at this
  · rename_i s₁ hl; exact ⟨s₁, hl, this⟩
  · cases this


theorem pickFctT_complete {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverOk sv) {f : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {x : ASig2} {ks' : List Kind2} {s' : Sig2} {x' : ASig2}
    (wk : s'.WK (ks' ++ Γ)) (wf : s'.WF (ks' ++ Γ))
    (h : (match wits ks s' s with
      | some (ts, rs) =>
        lvlWitsB lvl ks rs && witFitsB (ks' ++ Γ) ks rs &&
            subT lvl sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) &&
          asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' ||
        match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
        | some (ts', rs') =>
          lvlWitsB lvl ks rs' && witFitsB (ks' ++ Γ) ks rs' &&
              subT lvl sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
            asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x'
        | none => false
      | none =>
        match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
        | some (ts', rs') =>
          lvlWitsB lvl ks rs' && witFitsB (ks' ++ Γ) ks rs' &&
              subT lvl sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
            asubT lvl sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x'
        | none => false) = true) :
    ∃ ts rs, pickFctT lvl sv f Γ ks s x ks' s' x' = some (ts, rs) ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WF (ks' ++ Γ) := by
  split at h
  · rename_i ts rs hw
    obtain ⟨wt, wr⟩ := wits_ok hw wk wf
    unfold pickFctT
    rw [hw]
    simp only
    by_cases c₁ : fctOkT lvl sv f Γ ks s x ks' s' x' ts rs = true
    · exact ⟨ts, rs, by rw [if_pos c₁], fun i hi L hk => (wr i hi L hk).2⟩
    · rw [if_neg c₁]
      have wkb := witWKB_of wt fun i hi L hk => (wr i hi L hk).1
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨a, b⟩, c⟩ | h
      · exact absurd (by simp only [fctOkT, wkb, a, b, c, Bool.and_self]) c₁
      · split at h
        · rename_i ts₁ rs' hs
          obtain ⟨hot, hok⟩ := hsv _ _ _ _ _ _ hs
          have wkb' := witWKB_of hot fun i hi L hk => (hok i hi L hk).1
          have c₂ : fctOkT lvl sv f Γ ks s x ks' s' x' ts₁ rs' = true := by
            simp only [fctOkT, wkb', Bool.and_true]; exact h
          rw [hs]; simp only
          exact ⟨ts₁, rs', by rw [if_pos c₂], fun i hi L hk => (hok i hi L hk).2⟩
        · cases h
  · rename_i hw
    split at h
    · rename_i ts' rs' hs
      obtain ⟨ht, hr⟩ := hsv _ _ _ _ _ _ hs
      have wkb' := witWKB_of ht fun i hi L hk => (hr i hi L hk).1
      have c₂ : fctOkT lvl sv f Γ ks s x ks' s' x' ts' rs' = true := by
        simp only [fctOkT, wkb', Bool.and_true]; exact h
      unfold pickFctT
      rw [hw]; simp only; rw [hs]; simp only
      exact ⟨ts', rs', by rw [if_pos c₂], fun i hi L hk => (hr i hi L hk).2⟩
    · cases h

theorem pickExT_complete {lvl : List Kind2 → Nat} {sv : Solver} (hsv : SolverOk sv) {f : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {ks' : List Kind2} {s' : Sig2}
    (wk : s.WK (ks ++ Γ)) (wf : s.WF (ks ++ Γ))
    (h : (match wits ks' s s' with
      | some (ts, rs) =>
        lvlWitsB lvl ks' rs && witFitsB (ks ++ Γ) ks' rs &&
            subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) ||
        match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
        | some (ts', rs') =>
          lvlWitsB lvl ks' rs' && witFitsB (ks ++ Γ) ks' rs' &&
            subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs'))
        | none => false
      | none =>
        match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
        | some (ts', rs') =>
          lvlWitsB lvl ks' rs' && witFitsB (ks ++ Γ) ks' rs' &&
            subT lvl sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs'))
        | none => false) = true) :
    ∃ ts rs, pickExT lvl sv f Γ ks s ks' s' = some (ts, rs) ∧
      ∀ i (hi : i < ks'.length) L, ks'[i] = .row L → (rs i).WF (ks ++ Γ) := by
  split at h
  · rename_i ts rs hw
    obtain ⟨wt, wr⟩ := wits_ok hw wk wf
    unfold pickExT
    rw [hw]
    simp only
    by_cases c₁ : exOkT lvl sv f Γ ks s ks' s' ts rs = true
    · exact ⟨ts, rs, by rw [if_pos c₁], fun i hi L hk => (wr i hi L hk).2⟩
    · rw [if_neg c₁]
      have wkb := witWKB_of wt fun i hi L hk => (wr i hi L hk).1
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨a, b⟩ | h
      · exact absurd (by simp only [exOkT, wkb, a, b, Bool.and_self]) c₁
      · split at h
        · rename_i ts₁ rs' hs
          obtain ⟨hot, hok⟩ := hsv _ _ _ _ _ _ hs
          have wkb' := witWKB_of hot fun i hi L hk => (hok i hi L hk).1
          have c₂ : exOkT lvl sv f Γ ks s ks' s' ts₁ rs' = true := by
            simp only [exOkT, wkb', Bool.and_true]; exact h
          rw [hs]; simp only
          exact ⟨ts₁, rs', by rw [if_pos c₂], fun i hi L hk => (hok i hi L hk).2⟩
        · cases h
  · rename_i hw
    split at h
    · rename_i ts' rs' hs
      obtain ⟨ht, hr⟩ := hsv _ _ _ _ _ _ hs
      have wkb' := witWKB_of ht fun i hi L hk => (hr i hi L hk).1
      have c₂ : exOkT lvl sv f Γ ks s ks' s' ts' rs' = true := by
        simp only [exOkT, wkb', Bool.and_true]; exact h
      unfold pickExT
      rw [hw]; simp only; rw [hs]; simp only
      exact ⟨ts', rs', by rw [if_pos c₂], fun i hi L hk => (hr i hi L hk).2⟩
    · cases h

/-! ## C2, completeness -/

/-- **Coercions exist where the level-checked checker accepts.** On well-kinded, well-formed signatures, whenever the checker accepts
(`subT`, `asubT`), the coercion generator succeeds with the same fuel and solver, provided the
solver proposes well-kinded, well-formed rows. -/
theorem coe2T_complete (lvl : List Kind2 → Nat) (sv : Solver) (hsv : SolverOk sv) : ∀ f : Nat,
    (∀ Γ s t, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → subT lvl sv f Γ s t = true →
      (coe2T lvl sv f Γ s t).isSome) ∧
    (∀ Γ x y, x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → asubT lvl sv f Γ x y = true →
      (coeA2T lvl sv f Γ x y).isSome)
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [subT] at h,
      fun _ x y _ _ _ _ h => by cases x; cases y; simp [asubT] at h⟩
  | f + 1 => by
    have ih := coe2T_complete lvl sv hsv f
    refine ⟨fun Γ s t ws fs wt ft h => ?_, fun Γ x y wx fx wy fy h => ?_⟩
    · by_cases e : s = t
      · subst e; cases s <;> simp only [coe2T, ite_true, Option.isSome_some]
      cases s <;> cases t <;> simp only [subT, coe2T, e, ite_false, reduceCtorEq,
        Bool.false_eq_true] at h ⊢
      · rfl
      · rename_i r r'
        obtain ⟨hk, hb⟩ := Sig2.str_parts ws fs
        obtain ⟨hk', -⟩ := Sig2.str_parts wt ft
        obtain ⟨ht, hs⟩ := recT_spec h
        simp only [Option.isSome_map]
        exact coeRT_complete (ih.1 _) hk hb r' hk' ht hs
      · rfl
      · rename_i ks s₀ x ks' s' x'
        obtain ⟨ts, rs, hp, hwf⟩ := pickFctT_complete hsv wt.1 ft.2.1 h
        have ok := pickFctT_ok hp
        simp only [fctOkT, Bool.and_eq_true] at ok
        obtain ⟨⟨⟨⟨-, fit⟩, wkb⟩, d⟩, c⟩ := ok
        have hO := Subst2.inst_ok' wkb fit hwf
        have e₁ := ih.1 _ s' _ wt.1 ft.2.1 (Sig2.WK_subst hO _ ws.1) (Sig2.WF_subst hO _ ws.1 fs.2.1) d
        have e₂ := ih.2 _ _ x' (ASig2.WK_subst hO _ ws.2) (ASig2.WF_subst hO _ ws.2 fs.2.2)
          wt.2 ft.2.2 c
        obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp e₁
        obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp e₂
        simp [hp, hcd, hcc]
    · obtain ⟨ks, s⟩ := x
      obtain ⟨ks', s'⟩ := y
      simp only [asubT] at h
      obtain ⟨ts, rs, hp, hwf⟩ := pickExT_complete hsv wx fx.2 h
      have ok := pickExT_ok hp
      simp only [exOkT, Bool.and_eq_true] at ok
      obtain ⟨⟨⟨-, fit⟩, wkb⟩, d⟩ := ok
      have hO := Subst2.inst_ok' wkb fit hwf
      have e₁ := ih.1 _ s _ wx fx.2 (Sig2.WK_subst hO _ wy) (Sig2.WF_subst hO _ wy fy.2) d
      obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp e₁
      simp [coeA2T, hp, hcd]


/-- A fuel-free solver whose proposals are well-kinded and well-formed. -/
def SolverWOk (sv : SolverW) : Prop := SolverOk (fun _ => sv)

theorem coeD_isSome {lvl : List Kind2 → Nat} {sv : SolverW} (hsv : SolverWOk sv) {Γ : Ctx2}
    {s t : Sig2} (ws : s.WK Γ) (fs : s.WF Γ) (wt : t.WK Γ) (ft : t.WF Γ)
    (h : subTD lvl sv Γ s t = true) : (coeD lvl sv Γ s t).isSome := by
  obtain ⟨f₁, h₁⟩ := subTW_lim lvl sv (Γ := Γ) (Nat.le_max_left (s.tl lvl) (t.tl lvl))
    (Nat.le_max_right _ _)
  obtain ⟨f₂, h₂⟩ := coe2TW_lim lvl sv (Γ := Γ) (Nat.le_max_left (s.tl lvl) (t.tl lvl))
    (Nat.le_max_right _ _)
  have a := (coe2T_complete lvl _ hsv (max f₁ f₂)).1 Γ s t ws fs wt ft
    ((h₁ _ (Nat.le_max_left _ _)).trans h)
  rw [coeD, ← h₂ _ (Nat.le_max_right _ _)]; exact a

theorem coeAD_isSome {lvl : List Kind2 → Nat} {sv : SolverW} (hsv : SolverWOk sv) {Γ : Ctx2}
    {x y : ASig2} (wx : x.WK Γ) (fx : x.WF Γ) (wy : y.WK Γ) (fy : y.WF Γ)
    (h : asubTW lvl sv (max (x.tl lvl) (y.tl lvl)) Γ x y = true) : (coeAD lvl sv Γ x y).isSome := by
  obtain ⟨f₁, h₁⟩ := asubTW_lim lvl sv (Γ := Γ) (Nat.le_max_left (x.tl lvl) (y.tl lvl))
    (Nat.le_max_right _ _)
  obtain ⟨f₂, h₂⟩ := coeA2TW_lim lvl sv (Γ := Γ) (Nat.le_max_left (x.tl lvl) (y.tl lvl))
    (Nat.le_max_right _ _)
  have a := (coe2T_complete lvl _ hsv (max f₁ f₂)).2 Γ x y wx fx wy fy
    ((h₁ _ (Nat.le_max_left _ _)).trans h)
  rw [coeAD, ← h₂ _ (Nat.le_max_right _ _)]; exact a

end RowModules
