import RowModules.StratRows
import RowModules.CheckerRooted

/-!
# The stratified checker is complete (2026-12-19)

`SubXHT lvl` is exact subtyping whose row witnesses respect the levels (`LvW`). On rooted,
kinded, well-formed signatures, `subT lvl` accepts every `SubXHT lvl` problem at enough fuel, for
any solver (`subT_complete`).
-/

namespace RowModules

section
variable {lvl : List Kind2 → Nat}

/-- The row witnesses of `ks` contain row-binding nodes of levels below `lvl ks` only. -/
def LvW (lvl : List Kind2 → Nat) (ks : List Kind2) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).tl lvl ≤ lvl ks

/-- The level of a binder list: its highest row level. With it, `LvW` follows from the levels. -/
theorem maxLv_le {ks : List Kind2} {n : Nat} (h : ∀ K, Kind2.row K ∈ ks → K.lv ≤ n) :
    maxLv ks ≤ n := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    have := ih fun K hK => h K (List.mem_cons_of_mem _ hK)
    cases k with
    | ty => exact this
    | row K =>
      have a := h K List.mem_cons_self
      simp only [maxLv, List.foldr_cons] at this ⊢; omega

theorem nodeLv_le {ks : List Kind2} {n : Nat} (h : KindsLt ks n) : nodeLv maxLv ks ≤ n := by
  simp only [nodeLv]
  split
  · rename_i hr
    simp only [hasRow, List.any_eq_true] at hr
    obtain ⟨k, hk, hkr⟩ := hr
    cases k with
    | ty => cases hkr
    | row K =>
      have h₀ := h K hk
      have : maxLv ks ≤ n - 1 := maxLv_le fun K' hK' => by have := h K' hK'; omega
      omega
  · exact Nat.zero_le _

mutual
  /-- A signature of level at most `n` contains row-binding nodes below `n` only. -/
  theorem Sig2.tl_of_LvLe {n : Nat} : ∀ {Γ : Ctx2} (s : Sig2), s.LvLe Γ n → s.tl maxLv ≤ n
    | _, .val _, _ => Nat.zero_le _
    | _, .typ _, _ => Nat.zero_le _
    | _, .sig x, h => ASig2.tl_of_LvLe x h
    | _, .str r, h => Row2.tl_of_LvLe r h
    | _, .rcomp r, h => Row2.tl_of_LvLe r h
    | _, .fct ks s x, h => by
        have a := Sig2.tl_of_LvLe s h.2.1
        have b := ASig2.tl_of_LvLe x h.2.2
        have c := nodeLv_le h.1
        simp only [Sig2.tl]; omega
  theorem ASig2.tl_of_LvLe {n : Nat} : ∀ {Γ : Ctx2} (x : ASig2), x.LvLe Γ n → x.tl maxLv ≤ n
    | _, .ex ks s, h => by
        have a := Sig2.tl_of_LvLe s h.2
        have c := nodeLv_le h.1
        simp only [ASig2.tl]; omega
  theorem Row2.tl_of_LvLe {n : Nat} : ∀ {Γ : Ctx2} (r : Row2), r.LvLe Γ n → r.tl maxLv ≤ n
    | _, .nil, _ => Nat.zero_le _
    | _, .cons _ s r, h => by
        have a := Sig2.tl_of_LvLe s h.1
        have b := Row2.tl_of_LvLe r h.2
        simp only [Row2.tl]; omega
    | _, .tail t, h => Tail2.tl_of_LvLe t h
  theorem Tail2.tl_of_LvLe {n : Nat} : ∀ {Γ : Ctx2} (t : Tail2), t.LvLe Γ n → t.tl maxLv ≤ n
    | _, .var _, _ => Nat.zero_le _
    | _, .nest r, h => Row2.tl_of_LvLe r h
end

/-- **The level premise implies the stratification** used for termination. -/
theorem WitLv.lvW {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2} (h : WitLv Γ ks rs) :
    LvW maxLv ks rs := fun i hi K hk =>
  Nat.le_trans (Tail2.tl_of_LvLe _ (h i hi K hk)) (le_maxLv (hk ▸ List.getElem_mem hi))

mutual
  /-- Exact subtyping with witnesses respecting the levels. -/
  inductive SubXHT (lvl : List Kind2 → Nat) : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | val {Δ n a} : SubXHT lvl Δ (n + 1) (.val a) (.val a)
    | typ {Δ n a} : SubXHT lvl Δ (n + 1) (.typ a) (.typ a)
    | str {Δ n r r'} : r.tailLeB r' = true → FSubXHT lvl Δ n r r'.fields →
        SubXHT lvl Δ (n + 1) (.str r) (.str r')
    | rcomp {Δ n r r'} : SubXHT lvl Δ n (.str r) (.str r') → SubXHT lvl Δ n (.str r') (.str r) →
        SubXHT lvl Δ (n + 1) (.rcomp r) (.rcomp r')
    | sig {Δ n x y} : ASubXHT lvl Δ n x y → ASubXHT lvl Δ n y x → SubXHT lvl Δ (n + 1) (.sig x) (.sig y)
    | fct {Δ n ks s x ks' s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsK (ks' ++ Δ) ks s' s ts rs → LvW lvl ks rs →
        SubXHT lvl (ks' ++ Δ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubXHT lvl (ks' ++ Δ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubXHT lvl Δ (n + 1) (.fct ks s x) (.fct ks' s' x')
  inductive ASubXHT (lvl : List Kind2 → Nat) : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Δ n ks s ks' s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsK (ks ++ Δ) ks' s s' ts rs → LvW lvl ks' rs →
        SubXHT lvl (ks ++ Δ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubXHT lvl Δ (n + 1) (.ex ks s) (.ex ks' s')
  inductive FSubXHT (lvl : List Kind2 → Nat) : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Δ n r} : FSubXHT lvl Δ n r []
    | cons {Δ n r l s₁ s₂ fs} : r.lookup l = some s₁ → SubXHT lvl Δ n s₁ s₂ → FSubXHT lvl Δ n r fs →
        FSubXHT lvl Δ n r ((l, s₂) :: fs)
end

mutual
  theorem SubXHT.toH : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXHT lvl Δ n a b → SubXH Δ n a b
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | _, _, _, _, .str ht g => .str ht (FSubXHT.toH g)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXHT.toH h₁) (SubXHT.toH h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXHT.toH h₁) (ASubXHT.toH h₂)
    | _, _, _, _, .fct ts rs hw _ d c => .fct ts rs hw (SubXHT.toH d) (ASubXHT.toH c)
  theorem ASubXHT.toH : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXHT lvl Δ n x y → ASubXH Δ n x y
    | _, _, _, _, .ex ts rs hw _ d => .ex ts rs hw (SubXHT.toH d)
  theorem FSubXHT.toH : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXHT lvl Δ n r fs → FSubXH Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons hl (SubXHT.toH h) (FSubXHT.toH g)
end

mutual
  /-- With `maxLv`, every exact derivation respects the stratification. -/
  theorem SubXH.strat : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXH Δ n a b → SubXHT maxLv Δ n a b
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | _, _, _, _, .str ht g => .str ht (FSubXH.strat g)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXH.strat h₁) (SubXH.strat h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXH.strat h₁) (ASubXH.strat h₂)
    | _, _, _, _, .fct ts rs hw d c => .fct ts rs hw hw.lv.lvW (SubXH.strat d) (ASubXH.strat c)
  theorem ASubXH.strat : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXH Δ n x y → ASubXHT maxLv Δ n x y
    | _, _, _, _, .ex ts rs hw d => .ex ts rs hw hw.lv.lvW (SubXH.strat d)
  theorem FSubXH.strat : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Δ n r fs → FSubXHT maxLv Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons hl (SubXH.strat h) (FSubXH.strat g)
end

/-- The witnesses `wits` returns respect the levels when the derivation's do. -/
theorem lvlWitsB_of {ks : List Kind2} {src tgt : Sig2} {ts₀ : Nat → Ty} {rs₀ rs : Nat → Tail2}
    (hw : wits ks src tgt = some (ts₀, rs₀))
    (hrs : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₀ i = rs i) (hs : LvW lvl ks rs) :
    lvlWitsB lvl ks rs₀ = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => simp [wits_rows_ty hw i hi' hk, Tail2.bn]
  | row L => simp [hrs i hi' L hk, hs i hi' L hk]

theorem recT_of {sv : Solver} {Γ : Ctx2} {r r' : Row2} {f : Nat} (ht : r.tailLeB r' = true)
    (key : ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subT lvl sv f Γ s₁ p.2 = true) :
    recT lvl sv f Γ r r' = true := by
  simp only [recT, ht, Bool.true_and, List.all_eq_true]
  rintro ⟨⟨l, s₂⟩, hm⟩ -
  obtain ⟨s₁, hl, hs⟩ := key (l, s₂) hm
  simp only [hl, hs]

mutual
  theorem subT_complete (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {s t : Sig2}, SubXHT lvl Γ n s t →
      s.WK Γ → s.WF Γ → s.Rt → t.WK Γ → t.WF Γ → t.Rt →
      ∀ f, n ≤ f → subT lvl sv f Γ s t = true
    | _, _, _, _, .val, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subT]
    | _, _, _, _, .typ, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subT]
    | Γ, _, .str r, .str r', .str (n := n) ht g, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hrec := recT_of ht (fsubT_complete sv g (fields_ok sk sw sr) (fields_ok tk tw tr) f'
          (by omega))
        simp only [subT]
        split <;> first | rfl | exact hrec
    | Γ, _, .rcomp r, .rcomp r', .rcomp (n := n) h₁ h₂, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        cases h₁ with
        | str ht₁ g₁ =>
          cases h₂ with
          | str ht₂ g₂ =>
            have a := recT_of ht₁ (fsubT_complete sv g₁ (fields_ok sk sw sr) (fields_ok tk tw tr)
              f' (by omega))
            have b := recT_of ht₂ (fsubT_complete sv g₂ (fields_ok tk tw tr) (fields_ok sk sw sr)
              f' (by omega))
            simp only [subT]
            split
            · rfl
            · simp [a, b]
    | Γ, _, .sig x, .sig y, .sig (n := n) h₁ h₂, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have a := asubT_complete sv h₁ sk sw sr tk tw tr f' (by omega)
        have b := asubT_complete sv h₂ tk tw tr sk sw sr f' (by omega)
        simp only [subT]
        split
        · rfl
        · simp [a, b]
    | Γ, _, .fct ks s₀ x, .fct ks' s' x', .fct (n := n) ts rs he hsm d c, sk, sw, sr, tk, tw, tr,
        f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨hok, hrt⟩ := ExactWits.inst he.wits tk.1 tw.2.1 tr.2.1
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks ++ Γ) sw.2.1 sr.1
          (fun i hi L hkd => by have := he.wits i hi; rw [hkd] at this; exact this.1) d.toH
        obtain ⟨e₁, e₂⟩ := inst_agree (Γ := Γ) (m := ks'.length) hts hrs
        have hs₀k := Sig2.WK_subst hok s₀ sk.1
        have hs₀w := Sig2.WF_subst hok s₀ sk.1 sw.2.1
        have hs₀r := Sig2.Rt_subst hrt s₀ sr.2.1
        have hxk := ASig2.WK_subst hok x sk.2
        have hxw := ASig2.WF_subst hok x sk.2 sw.2.2
        have hxr := ASig2.Rt_subst hrt x sr.2.2
        have a := subT_complete sv d tk.1 tw.2.1 tr.2.1 hs₀k hs₀w hs₀r f' (by omega)
        have b := asubT_complete sv c hxk hxw hxr tk.2 tw.2.2 tr.2.2 f' (by omega)
        have hfit : witFitsB (ks' ++ Γ) ks rs₀ = true := by
          refine witFitsB_complete (fun i hi L hkd => ?_)
          rw [hrs i hi L hkd]; exact he.fits i hi L hkd
        have hsmall := lvlWitsB_of hwits hrs hsm
        rw [← e₁ s₀ sk.1] at a
        rw [← e₂ x sk.2] at b
        simp only [subT]
        split
        · rfl
        · simp [hwits, hfit, hsmall, a, b]
  theorem asubT_complete (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubXHT lvl Γ n x y →
      x.WK Γ → x.WF Γ → x.Rt → y.WK Γ → y.WF Γ → y.Rt →
      ∀ f, n ≤ f → asubT lvl sv f Γ x y = true
    | Γ, _, .ex ks s, .ex ks' s', .ex (n := n) ts rs he hsm d, xk, xw, xr, yk, yw, yr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨hok, hrt⟩ := ExactWits.inst he.wits xk xw.2 xr.2
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks' ++ Γ) yw.2 yr.1
          (fun i hi L hkd => by have := he.wits i hi; rw [hkd] at this; exact this.1) d.toH
        obtain ⟨e₁, -⟩ := inst_agree (Γ := Γ) (m := ks.length) hts hrs
        have hs'k := Sig2.WK_subst hok s' yk
        have hs'w := Sig2.WF_subst hok s' yk yw.2
        have hs'r := Sig2.Rt_subst hrt s' yr.2
        have a := subT_complete sv d xk xw.2 xr.2 hs'k hs'w hs'r f' (by omega)
        have hfit : witFitsB (ks ++ Γ) ks' rs₀ = true := by
          refine witFitsB_complete (fun i hi L hkd => ?_)
          rw [hrs i hi L hkd]; exact he.fits i hi L hkd
        have hsmall := lvlWitsB_of hwits hrs hsm
        rw [← e₁ s' yk] at a
        simp [asubT, hwits, hfit, hsmall, a]
  theorem fsubT_complete (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {r : Row2}
      {fs : List (Label × Sig2)},
      FSubXHT lvl Γ n r fs → (∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt) →
      (∀ p ∈ fs, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt) →
      ∀ f, n ≤ f → ∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ subT lvl sv f Γ s₁ p.2 = true
    | _, _, _, _, .nil, _, _, _, _, _, hp => by simp at hp
    | _, _, _, _, .cons (l := l) (s₁ := s₁) (s₂ := s₂) hl h g, hr, hfs, f, hf, p, hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · have o₁ := hr _ (List.mem_of_lookup hl)
          have o₂ := hfs _ List.mem_cons_self
          exact ⟨s₁, hl, subT_complete sv h o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 f hf⟩
        · exact fsubT_complete sv g hr (fun q hq => hfs q (List.mem_cons_of_mem _ hq)) f hf p hp
end

end

end RowModules
