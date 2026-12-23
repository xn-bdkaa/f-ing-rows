import RowModules.Archive.MediumRows
import RowModules.CheckerRooted

/-!
# The medium-row checker is complete (2026-12-19)

`SubXHM` is exact subtyping (`SubXH`) whose row witnesses bind no row (`MedW`). On rooted,
kinded, well-formed signatures, `subM` accepts every `SubXHM` problem at enough fuel, for any
solver (`subM_complete`). With `subM_sound` and `subM_stable_gen`, `subM genSolver` is a sound and
terminating checker, complete for exact subtyping with medium witnesses on the rooted fragment.

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules

/-- The row witnesses of `ks` bind no row. -/
def MedW (ks : List Kind2) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).rbn = 0

mutual
  /-- Exact subtyping with medium row witnesses. -/
  inductive SubXHM : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | val {Δ n a} : SubXHM Δ (n + 1) (.val a) (.val a)
    | typ {Δ n a} : SubXHM Δ (n + 1) (.typ a) (.typ a)
    | str {Δ n r r'} : r.tailLeB r' = true → FSubXHM Δ n r r'.fields →
        SubXHM Δ (n + 1) (.str r) (.str r')
    | rcomp {Δ n r r'} : SubXHM Δ n (.str r) (.str r') → SubXHM Δ n (.str r') (.str r) →
        SubXHM Δ (n + 1) (.rcomp r) (.rcomp r')
    | sig {Δ n x y} : ASubXHM Δ n x y → ASubXHM Δ n y x → SubXHM Δ (n + 1) (.sig x) (.sig y)
    | fct {Δ n ks s x ks' s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsK (ks' ++ Δ) ks s' s ts rs → MedW ks rs →
        SubXHM (ks' ++ Δ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubXHM (ks' ++ Δ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubXHM Δ (n + 1) (.fct ks s x) (.fct ks' s' x')
  inductive ASubXHM : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Δ n ks s ks' s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsK (ks ++ Δ) ks' s s' ts rs → MedW ks' rs →
        SubXHM (ks ++ Δ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubXHM Δ (n + 1) (.ex ks s) (.ex ks' s')
  inductive FSubXHM : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Δ n r} : FSubXHM Δ n r []
    | cons {Δ n r l s₁ s₂ fs} : r.lookup l = some s₁ → SubXHM Δ n s₁ s₂ → FSubXHM Δ n r fs →
        FSubXHM Δ n r ((l, s₂) :: fs)
end

mutual
  theorem SubXHM.toH : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXHM Δ n a b → SubXH Δ n a b
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | _, _, _, _, .str ht g => .str ht (FSubXHM.toH g)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXHM.toH h₁) (SubXHM.toH h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXHM.toH h₁) (ASubXHM.toH h₂)
    | _, _, _, _, .fct ts rs hw _ d c => .fct ts rs hw (SubXHM.toH d) (ASubXHM.toH c)
  theorem ASubXHM.toH : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXHM Δ n x y → ASubXH Δ n x y
    | _, _, _, _, .ex ts rs hw _ d => .ex ts rs hw (SubXHM.toH d)
  theorem FSubXHM.toH : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXHM Δ n r fs → FSubXH Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons hl (SubXHM.toH h) (FSubXHM.toH g)
end

/-- The witnesses `wits` returns are medium when the derivation's are. -/
theorem mediumWitsB_of {ks : List Kind2} {src tgt : Sig2} {ts₀ : Nat → Ty} {rs₀ rs : Nat → Tail2}
    (hw : wits ks src tgt = some (ts₀, rs₀))
    (hrs : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₀ i = rs i) (hs : MedW ks rs) :
    mediumWitsB ks rs₀ = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => simp [wits_rows_ty hw i hi' hk, Tail2.bn]
  | row L => simp [hrs i hi' L hk, hs i hi' L hk]

theorem recM_of {sv : Solver} {Γ : Ctx2} {r r' : Row2} {f : Nat} (ht : r.tailLeB r' = true)
    (key : ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subM sv f Γ s₁ p.2 = true) :
    recM sv f Γ r r' = true := by
  simp only [recM, ht, Bool.true_and, List.all_eq_true]
  rintro ⟨⟨l, s₂⟩, hm⟩ -
  obtain ⟨s₁, hl, hs⟩ := key (l, s₂) hm
  simp only [hl, hs]

mutual
  theorem subM_complete (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {s t : Sig2}, SubXHM Γ n s t →
      s.WK Γ → s.WF Γ → s.Rt → t.WK Γ → t.WF Γ → t.Rt →
      ∀ f, n ≤ f → subM sv f Γ s t = true
    | _, _, _, _, .val, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subM]
    | _, _, _, _, .typ, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subM]
    | Γ, _, .str r, .str r', .str (n := n) ht g, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hrec := recM_of ht (fsubM_complete sv g (fields_ok sk sw sr) (fields_ok tk tw tr) f'
          (by omega))
        simp only [subM]
        split <;> first | rfl | exact hrec
    | Γ, _, .rcomp r, .rcomp r', .rcomp (n := n) h₁ h₂, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        cases h₁ with
        | str ht₁ g₁ =>
          cases h₂ with
          | str ht₂ g₂ =>
            have a := recM_of ht₁ (fsubM_complete sv g₁ (fields_ok sk sw sr) (fields_ok tk tw tr)
              f' (by omega))
            have b := recM_of ht₂ (fsubM_complete sv g₂ (fields_ok tk tw tr) (fields_ok sk sw sr)
              f' (by omega))
            simp only [subM]
            split
            · rfl
            · simp [a, b]
    | Γ, _, .sig x, .sig y, .sig (n := n) h₁ h₂, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have a := asubM_complete sv h₁ sk sw sr tk tw tr f' (by omega)
        have b := asubM_complete sv h₂ tk tw tr sk sw sr f' (by omega)
        simp only [subM]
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
        have a := subM_complete sv d tk.1 tw.2.1 tr.2.1 hs₀k hs₀w hs₀r f' (by omega)
        have b := asubM_complete sv c hxk hxw hxr tk.2 tw.2.2 tr.2.2 f' (by omega)
        have hfit : witFitsB (ks' ++ Γ) ks rs₀ = true := by
          refine witFitsB_complete (fun i hi L hkd => ?_)
          rw [hrs i hi L hkd]; exact he.fits i hi L hkd
        have hsmall := mediumWitsB_of hwits hrs hsm
        rw [← e₁ s₀ sk.1] at a
        rw [← e₂ x sk.2] at b
        simp only [subM]
        split
        · rfl
        · simp [hwits, hfit, hsmall, a, b]
  theorem asubM_complete (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubXHM Γ n x y →
      x.WK Γ → x.WF Γ → x.Rt → y.WK Γ → y.WF Γ → y.Rt →
      ∀ f, n ≤ f → asubM sv f Γ x y = true
    | Γ, _, .ex ks s, .ex ks' s', .ex (n := n) ts rs he hsm d, xk, xw, xr, yk, yw, yr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨hok, hrt⟩ := ExactWits.inst he.wits xk xw.2 xr.2
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks' ++ Γ) yw.2 yr.1
          (fun i hi L hkd => by have := he.wits i hi; rw [hkd] at this; exact this.1) d.toH
        obtain ⟨e₁, -⟩ := inst_agree (Γ := Γ) (m := ks.length) hts hrs
        have hs'k := Sig2.WK_subst hok s' yk
        have hs'w := Sig2.WF_subst hok s' yk yw.2
        have hs'r := Sig2.Rt_subst hrt s' yr.2
        have a := subM_complete sv d xk xw.2 xr.2 hs'k hs'w hs'r f' (by omega)
        have hfit : witFitsB (ks ++ Γ) ks' rs₀ = true := by
          refine witFitsB_complete (fun i hi L hkd => ?_)
          rw [hrs i hi L hkd]; exact he.fits i hi L hkd
        have hsmall := mediumWitsB_of hwits hrs hsm
        rw [← e₁ s' yk] at a
        simp [asubM, hwits, hfit, hsmall, a]
  theorem fsubM_complete (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {r : Row2}
      {fs : List (Label × Sig2)},
      FSubXHM Γ n r fs → (∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt) →
      (∀ p ∈ fs, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt) →
      ∀ f, n ≤ f → ∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ subM sv f Γ s₁ p.2 = true
    | _, _, _, _, .nil, _, _, _, _, _, hp => by simp at hp
    | _, _, _, _, .cons (l := l) (s₁ := s₁) (s₂ := s₂) hl h g, hr, hfs, f, hf, p, hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · have o₁ := hr _ (List.mem_of_lookup hl)
          have o₂ := hfs _ List.mem_cons_self
          exact ⟨s₁, hl, subM_complete sv h o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 f hf⟩
        · exact fsubM_complete sv g hr (fun q hq => hfs q (List.mem_cons_of_mem _ hq)) f hf p hp
end

end RowModules
