import RowModules.CheckerRooted

/-!
# The checker on row-free signatures, with polarity-aware rootedness (M1.4)

F-ing's structure signatures may have unrooted `∃` type binders (`∃α. {y : [α], A : {}}` after
shadowing). Only binders on the target side of subtyping are instantiated, so rootedness is
asked by polarity (user decision 2026-12-17, row-free only): a target's `∃` binders and a
functor's binders must be rooted (`RtN`, `RtP`); a source's `∃` binders are free. On row-free
signatures (`RF`) the checker is then complete for exact subtyping, and so is matching for
application (`rfRel`), giving completeness of elaboration for the row-free rules without
hypotheses (`elab_complete_rf`).
-/

namespace RowModules

mutual
  /-- Row-free: no tails, no row binders, no row components. -/
  def Sig2.RF : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.RF
    | .str r => r.RF
    | .rcomp _ => False
    | .fct ks s x => Kind2.allTy ks = true ∧ s.RF ∧ x.RF
  def ASig2.RF : ASig2 → Prop
    | .ex ks s => Kind2.allTy ks = true ∧ s.RF
  def Row2.RF : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.RF ∧ r.RF
    | .tail _ => False
end

mutual
  /-- Rooted as a source (positive): functors' binders rooted in their domain. -/
  def Sig2.RtP : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.RtP ∧ x.RtN
    | .str r => r.RtP
    | .rcomp _ => True
    | .fct ks s x => TyRooted ks s ∧ s.RtN ∧ x.RtP
  /-- Rooted as a target (negative): `∃` binders rooted in their body. -/
  def Sig2.RtN : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.RtP ∧ x.RtN
    | .str r => r.RtN
    | .rcomp _ => True
    | .fct _ s x => s.RtP ∧ x.RtN
  def ASig2.RtP : ASig2 → Prop
    | .ex _ s => s.RtP
  def ASig2.RtN : ASig2 → Prop
    | .ex ks s => TyRooted ks s ∧ s.RtN
  def Row2.RtP : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.RtP ∧ r.RtP
    | .tail _ => True
  def Row2.RtN : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.RtN ∧ r.RtN
    | .tail _ => True
end

/-! ## Under substitution -/

mutual
  theorem Sig2.RF_subst (σ : Subst2) : ∀ s : Sig2, s.RF → (s.subst σ).RF
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .sig x, h => ASig2.RF_subst σ x h
    | .str r, h => Row2.RF_subst σ r h
    | .rcomp _, h => h.elim
    | .fct _ s x, ⟨h₁, h₂, h₃⟩ => ⟨h₁, Sig2.RF_subst _ s h₂, ASig2.RF_subst _ x h₃⟩
  theorem ASig2.RF_subst (σ : Subst2) : ∀ x : ASig2, x.RF → (x.subst σ).RF
    | .ex _ s, ⟨h₁, h₂⟩ => ⟨h₁, Sig2.RF_subst _ s h₂⟩
  theorem Row2.RF_subst (σ : Subst2) : ∀ r : Row2, r.RF → (r.subst σ).RF
    | .nil, _ => trivial
    | .cons _ s r, ⟨h₁, h₂⟩ => ⟨Sig2.RF_subst σ s h₁, Row2.RF_subst σ r h₂⟩
    | .tail _, h => h.elim
end

mutual
  theorem Sig2.RtP_subst (σ : Subst2) : ∀ s : Sig2, s.RF → s.RtP → (s.subst σ).RtP
    | .val _, _, _ => trivial
    | .typ _, _, _ => trivial
    | .sig x, hf, ⟨h₁, h₂⟩ => ⟨ASig2.RtP_subst σ x hf h₁, ASig2.RtN_subst σ x hf h₂⟩
    | .str r, hf, h => Row2.RtP_subst σ r hf h
    | .rcomp _, hf, _ => hf.elim
    | .fct ks s x, ⟨_, f₂, f₃⟩, ⟨h₁, h₂, h₃⟩ =>
        ⟨h₁.subst _ (fun i hi => by simp [Subst2.lift, Subst.lift, hi]),
          Sig2.RtN_subst _ s f₂ h₂, ASig2.RtP_subst _ x f₃ h₃⟩
  theorem Sig2.RtN_subst (σ : Subst2) : ∀ s : Sig2, s.RF → s.RtN → (s.subst σ).RtN
    | .val _, _, _ => trivial
    | .typ _, _, _ => trivial
    | .sig x, hf, ⟨h₁, h₂⟩ => ⟨ASig2.RtP_subst σ x hf h₁, ASig2.RtN_subst σ x hf h₂⟩
    | .str r, hf, h => Row2.RtN_subst σ r hf h
    | .rcomp _, hf, _ => hf.elim
    | .fct _ s x, ⟨_, f₂, f₃⟩, ⟨h₂, h₃⟩ => ⟨Sig2.RtP_subst _ s f₂ h₂, ASig2.RtN_subst _ x f₃ h₃⟩
  theorem ASig2.RtP_subst (σ : Subst2) : ∀ x : ASig2, x.RF → x.RtP → (x.subst σ).RtP
    | .ex _ s, ⟨_, f⟩, h => Sig2.RtP_subst _ s f h
  theorem ASig2.RtN_subst (σ : Subst2) : ∀ x : ASig2, x.RF → x.RtN → (x.subst σ).RtN
    | .ex _ s, ⟨_, f⟩, ⟨h₁, h₂⟩ =>
        ⟨h₁.subst _ (fun i hi => by simp [Subst2.lift, Subst.lift, hi]), Sig2.RtN_subst _ s f h₂⟩
  theorem Row2.RtP_subst (σ : Subst2) : ∀ r : Row2, r.RF → r.RtP → (r.subst σ).RtP
    | .nil, _, _ => trivial
    | .cons _ s r, ⟨f₁, f₂⟩, ⟨h₁, h₂⟩ => ⟨Sig2.RtP_subst σ s f₁ h₁, Row2.RtP_subst σ r f₂ h₂⟩
    | .tail _, hf, _ => hf.elim
  theorem Row2.RtN_subst (σ : Subst2) : ∀ r : Row2, r.RF → r.RtN → (r.subst σ).RtN
    | .nil, _, _ => trivial
    | .cons _ s r, ⟨f₁, f₂⟩, ⟨h₁, h₂⟩ => ⟨Sig2.RtN_subst σ s f₁ h₁, Row2.RtN_subst σ r f₂ h₂⟩
    | .tail _, hf, _ => hf.elim
end

/-! ## Fields -/

theorem Row2.RF_of_mem : ∀ {r : Row2} {l : Label} {c : Sig2}, r.RF → (l, c) ∈ r.fields → c.RF
  | .nil, _, _, _, hm => by simp [Row2.fields] at hm
  | .cons _ s r, _, _, ⟨h₁, h₂⟩, hm => by
      simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | hm
      · exact h₁
      · exact Row2.RF_of_mem h₂ hm
  | .tail _, _, _, h, _ => h.elim

theorem Row2.RtP_of_mem : ∀ {r : Row2} {l : Label} {c : Sig2}, r.RF → r.RtP →
    (l, c) ∈ r.fields → c.RtP
  | .nil, _, _, _, _, hm => by simp [Row2.fields] at hm
  | .cons _ s r, _, _, ⟨_, f₂⟩, ⟨h₁, h₂⟩, hm => by
      simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | hm
      · exact h₁
      · exact Row2.RtP_of_mem f₂ h₂ hm
  | .tail _, _, _, hf, _, _ => hf.elim

theorem Row2.RtN_of_mem : ∀ {r : Row2} {l : Label} {c : Sig2}, r.RF → r.RtN →
    (l, c) ∈ r.fields → c.RtN
  | .nil, _, _, _, _, hm => by simp [Row2.fields] at hm
  | .cons _ s r, _, _, ⟨_, f₂⟩, ⟨h₁, h₂⟩, hm => by
      simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | hm
      · exact h₁
      · exact Row2.RtN_of_mem f₂ h₂ hm
  | .tail _, _, _, hf, _, _ => hf.elim

theorem Row2.tailVar_RF : ∀ {r : Row2}, r.RF → r.tailVar = none
  | .nil, _ => rfl
  | .cons _ _ r, ⟨_, h⟩ => Row2.tailVar_RF (r := r) h
  | .tail _, h => h.elim

/-! ## The checker, row-free with polarity -/

theorem ExactWits.ok {Γ : Ctx2} {ks ks' : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (he : ExactWits (ks' ++ Γ) ks src tgt ts rs) (hk : src.WK (ks' ++ Γ))
    (hw : src.WF (ks' ++ Γ)) : (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ) := by
  have hrow : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
      rowWit src tgt i = some (rs i) := fun i hi L hk => by
    have := he i hi; rw [hk] at this; exact this.1
  exact Subst2.inst_ok'
    (witWKB_of (fun i hi hk => by have := he i hi; rw [hk] at this; exact this.1)
      (fun i hi L hkd => (rowWit_ok (hrow i hi L hkd) hk hw).1))
    (witFitsB_complete he.fits)
    (fun i hi L hkd => (rowWit_ok (hrow i hi L hkd) hk hw).2)

theorem noRow {ks : List Kind2} (h : Kind2.allTy ks = true) :
    ∀ i (hi : i < ks.length) L, ks[i] = .row L → False := fun i hi L hk => by
  rw [Kind2.allTy_spec h i hi] at hk; cases hk

/-- Fields of a row-free record, with their properties. -/
def FieldsOk (Γ : Ctx2) (r : Row2) (pos : Bool) : Prop :=
  ∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.RF ∧ (if pos then p.2.RtP else p.2.RtN)

theorem fieldsOk_of {Γ : Ctx2} {r : Row2} (pos : Bool) (hk : (Sig2.str r).WK Γ)
    (hw : (Sig2.str r).WF Γ) (hf : (Sig2.str r).RF)
    (hr : if pos then (Sig2.str r).RtP else (Sig2.str r).RtN) : FieldsOk Γ r pos := by
  intro p hp
  refine ⟨((Row2.WK_iff r Γ).mp hk).1 p hp, Row2.WF_of_fields hw.2.2 p hp,
    Row2.RF_of_mem hf hp, ?_⟩
  cases pos
  · exact Row2.RtN_of_mem hf hr hp
  · exact Row2.RtP_of_mem hf hr hp

mutual
  theorem subA_rf : ∀ {Γ : Ctx2} {n : Nat} {s t : Sig2}, SubXH Γ n s t →
      s.WK Γ → s.WF Γ → s.RF → s.RtP → t.WK Γ → t.WF Γ → t.RF → t.RtN →
      ∀ f, n ≤ f → subA genSolver f Γ s t = true
    | _, _, _, _, .val, _, _, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subA]
    | _, _, _, _, .typ, _, _, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subA]
    | Γ, _, .str r, .str r', .str (n := n) ht g, sk, sw, sf, sr, tk, tw, tf, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hrec := recA_of ht (fsub_rf g (fieldsOk_of true sk sw sf sr)
          (fieldsOk_of false tk tw tf tr) f' (by omega))
        simp only [subA]
        split <;> first | rfl | exact hrec
    | _, _, .rcomp _, _, .rcomp _ _, _, _, sf, _, _, _, _, _, _, _ => sf.elim
    | Γ, _, .sig x, .sig y, .sig (n := n) h₁ h₂ _, sk, sw, sf, sr, tk, tw, tf, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have a := asubA_rf h₁ sk sw sf sr.1 tk tw tf tr.2 f' (by omega)
        have b := asubA_rf h₂ tk tw tf tr.1 sk sw sf sr.2 f' (by omega)
        simp only [subA]
        split
        · rfl
        · simp [a, b]
    | Γ, _, .fct ks s₀ x, .fct ks' s' x', .fct (n := n) ts rs he d c, sk, sw, sf, sr, tk, tw, tf, tr,
        f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hok := ExactWits.ok he tk.1 tw.2.1
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks ++ Γ) sw.2.1 sr.1
          (fun i hi L hkd => (noRow sf.1 i hi L hkd).elim) d
        obtain ⟨e₁, e₂⟩ := inst_agree (Γ := Γ) (m := ks'.length) hts hrs
        have a := subA_rf d tk.1 tw.2.1 tf.2.1 tr.1 (Sig2.WK_subst hok s₀ sk.1)
          (Sig2.WF_subst hok s₀ sk.1 sw.2.1) (Sig2.RF_subst _ s₀ sf.2.1)
          (Sig2.RtN_subst _ s₀ sf.2.1 sr.2.1) f' (by omega)
        have b := asubA_rf c (ASig2.WK_subst hok x sk.2) (ASig2.WF_subst hok x sk.2 sw.2.2)
          (ASig2.RF_subst _ x sf.2.2) (ASig2.RtP_subst _ x sf.2.2 sr.2.2) tk.2 tw.2.2 tf.2.2 tr.2
          f' (by omega)
        have hfit : witFitsB (ks' ++ Γ) ks rs₀ = true :=
          witFitsB_complete (fun i hi L hkd => (noRow sf.1 i hi L hkd).elim)
        rw [← e₁ s₀ sk.1] at a
        rw [← e₂ x sk.2] at b
        simp only [subA]
        split
        · rfl
        · simp [hwits, hfit, a, b]
  theorem asubA_rf : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubXH Γ n x y →
      x.WK Γ → x.WF Γ → x.RF → x.RtP → y.WK Γ → y.WF Γ → y.RF → y.RtN →
      ∀ f, n ≤ f → asubA genSolver f Γ x y = true
    | Γ, _, .ex ks s, .ex ks' s', .ex (n := n) ts rs he d, xk, xw, xf, xr, yk, yw, yf, yr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hok := ExactWits.ok he xk xw.2
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks' ++ Γ) yw.2 yr.1
          (fun i hi L hkd => (noRow yf.1 i hi L hkd).elim) d
        obtain ⟨e₁, -⟩ := inst_agree (Γ := Γ) (m := ks.length) hts hrs
        have a := subA_rf d xk xw.2 xf.2 xr (Sig2.WK_subst hok s' yk) (Sig2.WF_subst hok s' yk yw.2)
          (Sig2.RF_subst _ s' yf.2) (Sig2.RtN_subst _ s' yf.2 yr.2) f' (by omega)
        have hfit : witFitsB (ks ++ Γ) ks' rs₀ = true :=
          witFitsB_complete (fun i hi L hkd => (noRow yf.1 i hi L hkd).elim)
        rw [← e₁ s' yk] at a
        simp [asubA, hwits, hfit, a]
  theorem fsub_rf : ∀ {Γ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Γ n r fs → FieldsOk Γ r true →
      (∀ p ∈ fs, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.RF ∧ p.2.RtN) →
      ∀ f, n ≤ f → ∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ subA genSolver f Γ s₁ p.2 = true
    | _, _, _, _, .nil, _, _, _, _, _, hp => by simp at hp
    | _, _, _, _, .cons (l := l) (s₁ := s₁) (s₂ := s₂) hl h g, hr, hfs, f, hf, p, hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · have o₁ := hr _ (List.mem_of_lookup hl)
          have o₂ := hfs _ List.mem_cons_self
          exact ⟨s₁, hl, subA_rf h o₁.1 o₁.2.1 o₁.2.2.1 o₁.2.2.2 o₂.1 o₂.2.1 o₂.2.2.1 o₂.2.2.2 f hf⟩
        · exact fsub_rf g hr (fun q hq => hfs q (List.mem_cons_of_mem _ hq)) f hf p hp
end

/-! ## The row-free rules -/

/-- Exact subtyping between row-free signatures, rooted by polarity; application of row-free
functors whose binders are rooted in their domain. -/
def rfRel : SubRel where
  sub Γ a b := (∃ n, SubXH Γ n a b) ∧ a.RF ∧ b.RF ∧ a.RtP ∧ b.RtN
  asub Γ x y := (∃ n, ASubXH Γ n x y) ∧ x.RF ∧ y.RF ∧ x.RtP ∧ y.RtN
  app _ f := f.RF ∧ f.RtP

theorem checkerComplete_rf : CheckerCompleteFor rfRel := by
  intro Γ x y xk xw yk yw ⟨⟨n, h⟩, xf, yf, xr, yr⟩
  exact ⟨n, fun f hf => asubA_rf h xk xw xf xr yk yw yf yr f hf⟩

theorem matchAppComplete_rf : MatchAppCompleteFor rfRel := by
  intro Γ s₂ ks s x ts rs s₂k s₂w fk fw ⟨ff, fr⟩ ⟨wo, ⟨n, hsub⟩, s₂f, sσf, s₂r, sσr⟩ hd
  obtain ⟨hall, sf, xf⟩ := ff
  obtain ⟨hroot, sr, xr⟩ := fr
  obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks ++ Γ) fw.2.1 hroot
    (fun i hi L hk => (noRow hall i hi L hk).elim) hsub
  obtain ⟨e₁, e₂⟩ := inst_agree (Γ := Γ) (m := 0) hts hrs
  have hok : Subst2.WitOk Γ ks ts rs := by
    intro i hi
    have := wo i hi
    split
    · rename_i hk; rw [hk] at this; exact this
    · rename_i L hk; exact (noRow hall i hi L hk).elim
  obtain ⟨sσw, sσk⟩ := Sig2.WF_inst hok fk.1 fw.2.1
  refine ⟨n, fun f hf => ⟨ts₀, rs₀, ?_, ?_, ?_, e₂ x fk.2⟩⟩
  · have hc := subA_rf hsub s₂k s₂w s₂f s₂r sσk sσw sσf sσr f hf
    rw [← e₁ s fk.1] at hc
    have hfit : witFitsB Γ ks rs₀ = true :=
      witFitsB_complete (fun i hi L hk => (noRow hall i hi L hk).elim)
    simp [matchApp, hwits, hfit, hc]
  · refine witWKB_of (fun i hi hk => ?_) (fun i hi L hk => (noRow hall i hi L hk).elim)
    rw [hts i hi hk]; have := wo i hi; rw [hk] at this; exact this
  · exact exactRowsB_complete (fun i hi L hk => (noRow hall i hi L hk).elim)

/-- **Completeness of elaboration for the row-free rules**, no hypotheses: if they give a closed
`M : Ξ`, the elaborator returns `Ξ` for all large enough fuel. -/
theorem elab_complete_rf {f : Nat} {M : ModE2} {x : ASig2} (d : DeclM rfRel ⟨[], [], [], f⟩ M x) :
    ∃ f₀, ∀ f' ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f'⟩ M = some (x, e) :=
  elabM2_complete joinFlexWF checkerComplete_rf matchAppComplete_rf d
    (by constructor <;> intro _ h <;> cases h)

end RowModules
