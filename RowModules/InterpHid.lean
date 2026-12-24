import RowModules.InterpFct
import RowModules.LeastSound
import RowModules.SubW

/-!
# Results that hide rows and use them inside functors (2026-12-24)

`∀ks. s → ∃kx. C` against `∀ks'. s' → ∃ky. C'`, where the hidden rows `ky` may occur anywhere in `C'`, and the
parameters `ks` anywhere in `s` and `C`. If rows without binders solve the problem, and they are not larger than
`rowCap`, the checker accepts it (`leT_fct_least`). The rows it finds are part of any such solution.
-/

namespace Interp
open RowModules

/-- A row where the binder is a row, nothing elsewhere. -/
def rowsAt (ks : List Kind2) (rs : Nat → Tail2) (i : Nat) : Tail2 :=
  match ks[i]? with
  | some (.row _) => rs i
  | _ => .nest .nil

theorem rowsAt_row {ks : List Kind2} {rs : Nat → Tail2} {i : Nat} (hi : i < ks.length) {L} (hk : ks[i] = .row L) :
    rowsAt ks rs i = rs i := by simp [rowsAt, List.getElem?_eq_getElem hi, hk]

theorem rowsAt_cases (ks : List Kind2) (rs : Nat → Tail2) (i : Nat) :
    (∃ hi : i < ks.length, ∃ L, ks[i] = .row L ∧ rowsAt ks rs i = rs i) ∨ rowsAt ks rs i = .nest .nil := by
  by_cases h : ∃ L, ks[i]? = some (.row L)
  · obtain ⟨L, h⟩ := h
    obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp h
    exact .inl ⟨hi, L, hk, rowsAt_row hi hk⟩
  · right; unfold rowsAt
    split
    · rename_i L e; exact absurd ⟨L, e⟩ h
    · rfl

/-! ### All unknown rows at once -/

/-- `C`'s parameters, moved behind `b` hidden rows. -/
theorem joint₁ (b n : Nat) (T : Nat → Ty) (J : Nat → Tail2) (s : Sig2) :
    (s.rename (· + b)).subst (Subst2.inst (b + n) 0 T J) = s.subst (Subst2.inst n 0 (fun i => T (b + i)) fun i => J (b + i)) := by
  rw [Sig2.subst_rename]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s
  all_goals
    simp only [Subst2.precomp, Subst2.inst]
    by_cases h : i < n
    · simp only [h, show i + b < b + n by omega, ite_true]; rw [Nat.add_comm i b]
    · simp only [h, show ¬ i + b < b + n by omega, ite_false]; congr 1; omega

theorem joint₂ (b n : Nat) (T : Nat → Ty) (J : Nat → Tail2) (s : Sig2) :
    (s.rename (Ren.lift (· + n) b)).subst (Subst2.inst (b + n) 0 T J) = s.subst (Subst2.inst b 0 T J) := by
  rw [Sig2.subst_rename]
  refine Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s
  all_goals
    simp only [Subst2.precomp, Subst2.inst, Ren.lift]
    by_cases h : i < b
    · simp only [h, show i < b + n by omega, ite_true]
    · simp only [h, show ¬ i - b + n + b < b + n by omega, ite_false]; congr 1; omega

theorem joint₃ (d : Nat) (T : Nat → Ty) (J : Nat → Tail2) (s : Sig2) :
    (s.rename (· + d)).subst (Subst2.inst d 0 T J) = s := by
  rw [Sig2.subst_rename]
  refine (Sig2.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s).trans (Sig2.subst_id s)
  all_goals
    simp only [Subst2.precomp, Subst2.inst, show ¬ i + d < d by omega, ite_false, Nat.add_sub_cancel, Nat.add_zero]
    rfl

theorem RowFO_unren {k m : Nat} {s : Sig2} (h : (s.rename (Ren.lift (· + m) k)).RowFO k) : s.RowFO k := by
  have := Sig2.RowFO_ren (n := k) (g := fun i => if i < k then i else if i < k + m then k else i - m)
    (fun i hi => by
      simp only [show ¬ i < k by omega, ite_false]
      split <;> omega) h
  rw [Sig2_rename_rename] at this
  have e : (fun i => if Ren.lift (· + m) k i < k then Ren.lift (· + m) k i else
      if Ren.lift (· + m) k i < k + m then k else Ren.lift (· + m) k i - m) = fun i => i := by
    funext i; simp only [Ren.lift]
    by_cases hi : i < k
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, show ¬ i - k + m + k < k by omega, show ¬ i - k + m + k < k + m by omega]; omega
  rw [e, Sig2.rename_eq_subst] at this
  rwa [show s.subst (Subst2.ofRen fun i => i) = s from Sig2.subst_id s] at this

/-- The size of the rows among the witnesses. -/
def rowsSize (ks : List Kind2) (rs : Nat → Tail2) : Nat := total ks.length (rowsAt ks rs)

mutual
  theorem Sig2.wt_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).wt = s.wt
    | .val _ | .typ _ => rfl
    | .sig x => by simp only [Sig2.rename, Sig2.wt, ASig2.wt_rename f x]
    | .str r => by simp only [Sig2.rename, Sig2.wt, Row2.wt_rename f r]
    | .rcomp r => by simp only [Sig2.rename, Sig2.wt, Row2.wt_rename f r]
    | .fct ks s x => by simp only [Sig2.rename, Sig2.wt, Sig2.wt_rename _ s, ASig2.wt_rename _ x]
  theorem ASig2.wt_rename (f : Nat → Nat) : ∀ s : ASig2, (s.rename f).wt = s.wt
    | .ex ks s => by simp only [ASig2.rename, ASig2.wt, Sig2.wt_rename _ s]
  theorem Row2.wt_rename (f : Nat → Nat) : ∀ s : Row2, (s.rename f).wt = s.wt
    | .nil => rfl
    | .cons _ s r => by simp only [Row2.rename, Row2.wt, Sig2.wt_rename f s, Row2.wt_rename f r]
    | .tail t => by simp only [Row2.rename, Row2.wt, Tail2.wt_rename f t]
  theorem Tail2.wt_rename (f : Nat → Nat) : ∀ s : Tail2, (s.rename f).wt = s.wt
    | .var _ => rfl
    | .nest r => by simp only [Tail2.rename, Tail2.wt, Row2.wt_rename f r]
end

mutual
  theorem Sig2.ssz_rename' (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).ssz = s.ssz
    | .val _ | .typ _ => rfl
    | .sig x => by simp only [Sig2.rename, Sig2.ssz, ASig2.ssz_rename' f x]
    | .str r => by simp only [Sig2.rename, Sig2.ssz, Row2.ssz_rename' f r]
    | .rcomp r => by simp only [Sig2.rename, Sig2.ssz, Row2.ssz_rename' f r]
    | .fct ks s x => by simp only [Sig2.rename, Sig2.ssz, Sig2.ssz_rename' _ s, ASig2.ssz_rename' _ x]
  theorem ASig2.ssz_rename' (f : Nat → Nat) : ∀ s : ASig2, (s.rename f).ssz = s.ssz
    | .ex ks s => by simp only [ASig2.rename, ASig2.ssz, Sig2.ssz_rename' _ s]
  theorem Row2.ssz_rename' (f : Nat → Nat) : ∀ s : Row2, (s.rename f).ssz = s.ssz
    | .nil => rfl
    | .cons _ s r => by simp only [Row2.rename, Row2.ssz, Sig2.ssz_rename' f s, Row2.ssz_rename' f r]
    | .tail t => by simp only [Row2.rename, Row2.ssz, Tail2.ssz_rename' f t]
  theorem Tail2.ssz_rename' (f : Nat → Nat) : ∀ s : Tail2, (s.rename f).ssz = s.ssz
    | .var _ => rfl
    | .nest r => by simp only [Tail2.rename, Tail2.ssz, Row2.ssz_rename' f r]
end

theorem total_add (b n : Nat) (J : Nat → Tail2) : total (b + n) J = total b J + total n fun i => J (b + i) := by
  simp only [total, List.range_add, List.map_append, List.sum_append, List.map_map, Function.comp_def]

/-- A solution of the problem, as the specification asks: witnesses for the parameters and for what is hidden. The
rows have no binders inside. -/
structure PlainSol (Γ : Ctx2) (ks ks' kx ky : List Kind2) (s C s' C' : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2)
    (ty : Nat → Ty) (ry : Nat → Tail2) : Prop where
  par : Subst2.WitSpec (ks' ++ Γ) ks ts rs
  hid : Subst2.WitSpec (kx ++ (ks' ++ Γ)) ky ty ry
  dom : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs))
  cod : Sub2 (kx ++ (ks' ++ Γ)) (C.subst ((Subst2.inst ks.length ks'.length ts rs).lift kx.length))
    (C'.subst (Subst2.inst ky.length kx.length ty ry))
  parMono : ∀ i (hi : i < ks.length) L, ks[i] = .row L → ∀ p ∈ (rs i).fields, p.2.Mono
  hidMono : ∀ i (hi : i < ky.length) L, ky[i] = .row L → ∀ p ∈ (ry i).fields, p.2.Mono

theorem rowsAt_mono {ks : List Kind2} {rs : Nat → Tail2}
    (h : ∀ i (hi : i < ks.length) L, ks[i] = .row L → ∀ p ∈ (rs i).fields, p.2.Mono) (i : Nat) :
    ∀ p ∈ (rowsAt ks rs i).fields, p.2.Mono := by
  rcases rowsAt_cases ks rs i with ⟨hi, L, hk, e⟩ | e
  · rw [e]; exact h i hi L hk
  · rw [e]; intro p hp; simp [Tail2.fields, Row2.fields] at hp

theorem WitSpec.rows {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} (h : Subst2.WitSpec Γ ks ts rs) :
    (∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Γ) ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Γ ∧ (rs i).WF Γ :=
  ⟨fun i hi hk => by have := h.1 i hi; rw [hk] at this; exact this,
    fun i hi L hk => by have := h.1 i hi; rw [hk] at this; exact ⟨this.1, this.2.1⟩⟩

theorem RThin_refl {t : Tail2} (n : t.labels.Nodup) (h : ∀ p ∈ t.fields, p.2.Mono) : RThin t t :=
  RThin_iff.mpr ⟨n, n, fun _ h => h, fun l x y hx hy => Tail2.mem_unique n hx hy ▸ Thin.refl (h _ hx), fun _ h => h⟩

/-- **Completeness for functors whose result hides rows**, wherever the rows occur. -/
theorem fns_fct_least {K : Nat} {m₀ : LV K} {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2}
    (hm : LexF (K + 2) (muS maxLv K (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) 1) m₀.v)
    (hK : (Sig2.fct ks s (.ex kx C)).tl maxLv ≤ K) (hK' : (Sig2.fct ks' s' (.ex ky C')).tl maxLv ≤ K)
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hty' : TyRooted ky C')
    (inside : ¬(C'.RowFO ky.length ∧ ((C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])))
    {ts ty : Nat → Ty} {rs ry : Nat → Tail2} (P : PlainSol Γ ks ks' kx ky s C s' C' ts rs ty ry)
    (small : rowsSize ks rs + rowsSize ky ry ≤ rowCap [C, C', s, s']) :
    (fns m₀).le Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = true := by
  let F := Sig2.fct ks s (.ex kx C)
  let G := Sig2.fct ks' s' (.ex ky C')
  let Δ := ks' ++ Γ
  let Δ' := kx ++ Δ
  rw [fns]
  simp only [leS]
  split
  · rfl
  rename_i hne
  generalize hmm : (⟨muS maxLv K (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) 1⟩ : LV K) = mm
  obtain ⟨hwS, hyS, hd, hc, fmP, fmH⟩ := P
  have hw := hwS.2
  have hcA : ASub2 Δ ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length ts rs)) (.ex ky C') := by
    obtain ⟨_, c⟩ := hc; exact ⟨_, .ex ty ry hyS.2 c⟩
  obtain ⟨ts₀, rs₀, hw₀, hts⟩ := wits_of_sub (m := ks'.length) fw.2.1 fw.1 hty gw.2.1 hd.choose_spec
  have tk := (wits_ok hw₀ gk.1 gw.2.1).1
  have asub : ∀ σ : Subst2, (ASig2.ex kx C).subst σ = .ex kx (C.subst (σ.lift kx.length)) := fun _ => rfl
  -- instances with rows that are well-formed and without binders
  have inst : ∀ rs₂ : Nat → Tail2, WitLacks Δ ks rs₂ →
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs₂ i).WK Δ ∧ (rs₂ i).WF Δ) →
      (∀ i, ∀ p ∈ (rs₂ i).fields, p.2.Mono) →
      ((s.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).Mono ∧
        (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).WK Δ ∧
        (s.subst (Subst2.inst ks.length ks'.length ts₀ rs₂)).WF Δ) ∧
      ((C.subst ((Subst2.inst ks.length ks'.length ts₀ rs₂).lift kx.length)).Mono ∧
        (C.subst ((Subst2.inst ks.length ks'.length ts₀ rs₂).lift kx.length)).WK Δ' ∧
        (C.subst ((Subst2.inst ks.length ks'.length ts₀ rs₂).lift kx.length)).WF Δ') := by
    intro rs₂ fit ok fm
    refine ⟨good_inst tk fit ok fm ms fk.1 fw.2.1, ?_⟩
    have hok := (Subst2.inst_okL (Γ := Γ) (ks' := ks')
      (witWKB_of tk fun i hi L hk => (ok i hi L hk).1) fit (fun i hi L hk => (ok i hi L hk).2)).lift kx
    have wf := Sig2.WF_subst hok C fk.2 fw.2.2.2
    refine ⟨Mono_subst mC wf fun i p hp => ?_, Sig2.WK_subst hok C fk.2, wf⟩
    simp only [Subst2.lift, Subst2.inst] at hp
    split at hp
    · simp [Tail2.fields] at hp
    · rw [Tail2.shift, Tail2.rename_fields] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split at hq
      · exact Mono_rename (fm _ q hq) _
      · simp [Tail2.fields] at hq
  -- acceptance
  let p : Wit → Bool := fun w =>
    witFitsB (ks' ++ Γ) ks w.2 &&
      (fns mm).le (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) &&
      (fns mm).leA (ks' ++ Γ) ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length w.1 w.2))
        (.ex ky C')
  have acc : ∀ w : Wit, WitFits Δ ks w.2 → lvlWitsB maxLv ks w.2 = true →
      ((s.subst (Subst2.inst ks.length ks'.length w.1 w.2)).Mono ∧
        (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)).WK Δ ∧
        (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)).WF Δ) ∧
      ((C.subst ((Subst2.inst ks.length ks'.length w.1 w.2).lift kx.length)).Mono ∧
        (C.subst ((Subst2.inst ks.length ks'.length w.1 w.2).lift kx.length)).WK Δ' ∧
        (C.subst ((Subst2.inst ks.length ks'.length w.1 w.2).lift kx.length)).WF Δ') →
      Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length w.1 w.2)) →
      ASub2 Δ ((ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length w.1 w.2)) (.ex ky C') →
      p w = true := by
    intro w fit lvB ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ d' c'
    obtain ⟨t₁, t₂⟩ := fct_child_tl (ks' := ks') (ts := w.1) lvB hK
    have dD := dec_fct_dom (K := K) (ks' := ks') (s' := s') (x' := .ex ky C') (ts := w.1) lvB hK
    have dC := dec_fct_cod (K := K) (ks' := ks') (s' := s') (x' := .ex ky C') (ts := w.1) lvB hK
    have hG : s'.tl maxLv ≤ K ∧ (ASig2.ex ky C').tl maxLv ≤ K := by
      have := hK'
      simp only [G, Sig2.tl] at this
      omega
    simp only [p, Bool.and_eq_true]
    refine ⟨⟨witFitsB_complete fit, fns_le_mono (by rw [← hmm]; exact dD) ms' a₁ gk.1 gw.2.1 a₂ a₃
      hG.1 t₁ d'⟩, ?_⟩
    rw [asub] at dC t₂ c' ⊢
    exact fns_leA_rows (by rw [← hmm]; exact dC) b₁ mC' b₂ b₃ gk.2 gw.2.2 hty' t₂ hG.2 c'
  have hp : ∀ w w', sameWit ks.length w w' = true → p w = p w' := fun w w' e => by
    simp only [p, sameWit_inst e, sameWit_fits e]
  show (firstOk (solveF (fns mm) Δ ks ks' s (.ex kx C) s' (.ex ky C')) (ks' ++ Γ) ks (wits ks s' s)
    (fctProbs ks ks' s (.ex kx C) s' (.ex ky C')) p).isSome = true
  -- instances agree when rows do
  have agree : ∀ {ts₁ rs₁ ts₂ rs₂}, (∀ i (hi : i < ks.length), ks[i] = .ty → ts₁ i = ts₂ i) →
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₁ i = rs₂ i) →
      s.subst (Subst2.inst ks.length ks'.length ts₁ rs₁) =
          s.subst (Subst2.inst ks.length ks'.length ts₂ rs₂) ∧
        (ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length ts₁ rs₁) =
          (ASig2.ex kx C).subst (Subst2.inst ks.length ks'.length ts₂ rs₂) := fun h₁ h₂ =>
    have := inst_agree (Γ := Γ) (m := ks'.length) h₁ h₂
    ⟨this.1 s fk.1, this.2 _ fk.2⟩
  have unlift : ∀ {σ σ' : Subst2}, (ASig2.ex kx C).subst σ = (ASig2.ex kx C).subst σ' →
      C.subst (σ.lift kx.length) = C.subst (σ'.lift kx.length) := fun h => by
    rw [asub, asub, ASig2.ex.injEq] at h; exact h.2
  cases hr : ks.any Kind2.isRow with
  | false =>
    have noRow : ∀ i (hi : i < ks.length) L, ks[i] = .row L → False := fun i hi L hk => by
      have := List.any_eq_false.mp hr _ (List.getElem_mem hi)
      rw [hk] at this; exact this rfl
    obtain ⟨e₁, e₂⟩ := agree (ts₁ := ts₀) (rs₁ := rs₀) (ts₂ := ts) (rs₂ := rs) hts
      fun i hi L hk => (noRow i hi L hk).elim
    obtain ⟨e₃, e₄⟩ := agree (ts₁ := ts₀) (rs₁ := rs₀) (ts₂ := ts₀) (rs₂ := fun _ => .var 0)
      (fun _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim
    refine firstOk_of hp (.inl hw₀) (acc _ (fun i hi L hk => (noRow i hi L hk).elim)
      (lvlWitsB_of (rs := rs₀) hw₀ (fun _ _ _ _ => rfl) fun i hi L hk => (noRow i hi L hk).elim) ?_ ?_ ?_)
    · simp only
      rw [e₃, unlift e₄]
      exact inst _ (fun i hi L hk => (noRow i hi L hk).elim) (fun i hi L hk => (noRow i hi L hk).elim)
        fun _ _ hp => by simp [Tail2.fields] at hp
    · simp only; rw [e₁]; exact hd
    · simp only; rw [e₂]; exact hcA
  | true =>
    -- under the binders of the left result
    let a := kx.length
    let C₁ := C.rename (pull a ks.length ks'.length)
    let C'₁ := C'.rename (Ren.lift (· + a) ky.length)
    let s₁ := s.rename (Ren.lift (· + (a + ks'.length)) ks.length)
    let up : (Nat → Tail2) → Nat → Tail2 := fun r i => (r i).shift a
    let upT : (Nat → Ty) → Nat → Ty := fun t i => (t i).shift a
    have hπ : Ctx2.RenOk (pull a ks.length ks'.length) (kx ++ (ks ++ Γ)) (ks ++ Δ') := pull_renOk
    have hsh : Ctx2.RenOk (· + a) Δ Δ' := renOk_shift kx Δ
    have hs₁ : Ctx2.RenOk (Ren.lift (· + (a + ks'.length)) ks.length) (ks ++ Γ) (ks ++ Δ') := by
      have := renOk_shift (kx ++ ks') Γ
      rw [List.length_append, List.append_assoc] at this
      exact this.lift ks
    have hC' : Ctx2.RenOk (Ren.lift (· + a) ky.length) (ky ++ Δ) (ky ++ Δ') := hsh.lift ky
    have kC₁ := Sig2.WK_rename hπ C fk.2
    have wC₁ := Sig2.WF_rename hπ C fw.2.2.2
    have kC'₁ := Sig2.WK_rename hC' C' gk.2
    have wC'₁ := Sig2.WF_rename hC' C' gw.2.2.2
    -- the result, at the given witnesses
    have c₁ : Sub2 Δ' (C₁.subst (Subst2.inst ks.length 0 (upT ts) (up rs)))
        (C'₁.subst (Subst2.inst ky.length 0 ty ry)) := by
      rw [pull_inst, Sig2.rename_lift_inst]; exact hc
    -- the types behind the result's binders are those of the argument's own fields
    let own := ownRows Δ ks rs₀
    have hown := own_ok ms fw.2.1 fw.1 gk.1 gw.2.1 hw hw₀ hd
    have okOwn : (Subst2.inst ks.length 0 (upT ts₀) (up own)).Ok (ks ++ Δ') Δ' :=
      Subst2.inst_okL (Γ := Δ') (ks' := []) (witWKB_of (fun i hi hk => Ty.WK_rename hsh _ (tk i hi hk))
        fun i hi L hk => Tail2.WK_rename hsh _ (hown i hi L hk).2.2.1)
        (fun i hi L hk => Tail2.Fits_rename hsh (hown i hi L hk).2.1)
        fun i hi L hk => Tail2.WF_rename hsh _ (hown i hi L hk).2.2.2
    let C₀ := C₁.subst (Subst2.inst ks.length 0 (upT ts₀) (up own))
    have kC₀ : C₀.WK Δ' := Sig2.WK_subst okOwn _ kC₁
    have wC₀ : C₀.WF Δ' := Sig2.WF_subst okOwn _ kC₁ wC₁
    have c₀ : PathLe C₀ (C'₁.subst (Subst2.inst ky.length 0 ty ry)) := by
      let rsA : Nat → Tail2 := fun j => match ks[j]? with | some (.row _) => rs j | _ => own j
      have ge : ∀ j < ks.length, RowGe Δ' (up own j) (up rsA j) := fun j hj => by
        refine RowGe_shift kx ?_
        simp only [rsA, List.getElem?_eq_getElem hj]
        cases hk : ks[j] with
        | ty => exact RowGe.refl _ _
        | row L => exact (hown j hj L hk).1
      intro p u hu
      refine inst_pathLe (ts := upT ts₀) ge p (Mono_rename mC _) wC₀ ?_ u hu
      rw [(inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (ts' := upT ts₀) (rs := up rs) (rs' := up rsA)
        (fun i hi hk => by simp only [upT, hts i hi hk])
        (fun i hi L hk => by simp only [up, rsA, List.getElem?_eq_getElem hi, hk])).1 C₁ kC₁]
      exact c₁
    have mC'₁ : C'₁.Mono := Mono_rename mC' _
    obtain ⟨tv, rv, hv, htv⟩ := wits_of_path (m := 0) wC'₁ (Sig2.RootsAll_rename _ gw.2.2.1)
      (hty'.rename_lift _) c₀
    have tvk := (wits_ok hv kC₀ wC₀).1
    -- all unknown rows at once: first the hidden ones, then the parameters
    let n := ks.length
    let b := ky.length
    let J : Nat → Tail2 := fun i => if i < b then rowsAt ky ry i else up (rowsAt ks rs) (i - b)
    let T : Nat → Ty := fun i => if i < b then tv i else upT ts₀ (i - b)
    let cs : List (Sig2 × Sig2) := [(C₁.rename (· + b), C'₁.rename (Ren.lift (· + n) b)),
      ((s'.rename (· + a)).rename (· + (b + n)), s₁.rename (· + b))]
    have kS₁ := Sig2.WK_rename hs₁ s fk.1
    have instP : ∀ (R : Nat → Tail2) (t : Sig2), t.WK (ks ++ Δ') → (∀ i (hi : i < ks.length) L, ks[i] = .row L → R (b + i) = J (b + i)) →
        (t.rename (· + b)).subst (Subst2.rows (b + n) T R) = t.subst (Subst2.inst n 0 (upT ts) (up rs)) := fun R t ht hR => by
      rw [show Subst2.rows (b + n) T R = Subst2.inst (b + n) 0 T R from rfl, joint₁]
      exact (inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (rs := up rs)
        (fun i hi hk => by simp only [T, show ¬ b + i < b by omega, ite_false, Nat.add_sub_cancel_left, upT, hts i hi hk])
        fun i hi L hk => by
          simp only [hR i hi L hk, J, show ¬ b + i < b by omega, ite_false, Nat.add_sub_cancel_left, up, rowsAt_row hi hk]).1 t ht
    have instH : (C'₁.rename (Ren.lift (· + n) b)).subst (Subst2.rows (b + n) T J) =
        C'₁.subst (Subst2.inst b 0 ty ry) := by
      rw [show Subst2.rows (b + n) T J = Subst2.inst (b + n) 0 T J from rfl, joint₂]
      exact (inst_agree (Γ := Δ') (m := 0) (ts := ty) (rs := ry)
        (fun i hi hk => by simp only [T, show i < b from hi, ite_true, htv i hi hk])
        fun i hi L hk => by simp only [J, show i < b from hi, ite_true, rowsAt_row hi hk]).1 C'₁ kC'₁
    have instD : ∀ R, ((s'.rename (· + a)).rename (· + (b + n))).subst (Subst2.rows (b + n) T R) = s'.rename (· + a) :=
      fun R => joint₃ _ _ _ _
    have hwUp : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (up rs i).FitsK Δ' L := fun i hi L hk =>
      Tail2.FitsK_rename hsh (hw i hi L hk)
    have wS := WitSpec.rows hwS
    have wY := WitSpec.rows hyS
    have d₁ : Sub2 Δ' (s'.rename (· + a)) (s₁.subst (Subst2.inst n 0 (upT ts) (up rs))) := by
      rw [dom_inst]; exact Sub2_weaken kx hd
    -- the given rows, without binders
    have monoP : ∀ {t : Sig2}, t.Mono → t.WK (ks ++ Δ') → t.WF (ks ++ Δ') →
        (t.subst (Subst2.inst n 0 (upT ts) (up rs))).Mono := fun {t} mt kt wt => by
      have := (good_inst (Γ := Δ') (ks' := []) (ts := upT ts) (rs := up (rowsAt ks rs))
        (fun i hi hk => Ty.WK_rename hsh _ (wS.1 i hi hk))
        (fun i hi L hk => by simp only [up, rowsAt_row hi hk]; exact (hwUp i hi L hk).1)
        (fun i hi L hk => by
          simp only [up, rowsAt_row hi hk]
          exact ⟨Tail2.WK_rename hsh _ (wS.2 i hi L hk).1, Tail2.WF_rename hsh _ (wS.2 i hi L hk).2⟩)
        (fun i p hp => by
          simp only [up, Tail2.shift, Tail2.rename_fields] at hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact Mono_rename (rowsAt_mono fmP i q hq) _) mt kt wt).1
      rw [List.length_nil] at this
      rwa [(inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (ts' := upT ts) (rs := up rs) (rs' := up (rowsAt ks rs))
        (fun _ _ _ => rfl) (fun i hi L hk => by simp only [up, rowsAt_row hi hk])).1 t kt] at this
    have monoH : (C'₁.subst (Subst2.inst b 0 ty ry)).Mono := by
      have := (good_inst (Γ := Δ') (ks' := []) (ts := ty) (rs := rowsAt ky ry) wY.1
        (fun i hi L hk => by rw [rowsAt_row hi hk]; exact (hyS.2 i hi L hk).1)
        (fun i hi L hk => by rw [rowsAt_row hi hk]; exact wY.2 i hi L hk) (rowsAt_mono fmH) mC'₁ kC'₁ wC'₁).1
      rw [List.length_nil] at this
      rwa [(inst_agree (Γ := Δ') (m := 0) (ts := ty) (ts' := ty) (rs := ry) (rs' := rowsAt ky ry)
        (fun _ _ _ => rfl) (fun i hi L hk => rowsAt_row hi hk)).1 C'₁ kC'₁] at this
    have wfS₁ := Sig2.WF_rename hs₁ s fw.2.1
    have sol : Sol (b + n) T cs J := by
      refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun j hj => ?_⟩
      · simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨Mono_rename (Mono_rename mC _) _, Mono_rename mC'₁ _⟩
        · exact ⟨Mono_rename (Mono_rename ms' _) _, Mono_rename (Mono_rename ms _) _⟩
      · simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp only; rw [instP J C₁ kC₁ fun _ _ _ _ => rfl, instH]
          exact ⟨monoP (Mono_rename mC _) kC₁ wC₁, monoH⟩
        · simp only; rw [instD, instP J s₁ kS₁ fun _ _ _ _ => rfl]
          exact ⟨Mono_rename ms' _, monoP (Mono_rename ms _) kS₁ wfS₁⟩
      · simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simp only; rw [instP J C₁ kC₁ fun _ _ _ _ => rfl, instH]
          exact c₁.le (monoP (Mono_rename mC _) kC₁ wC₁) monoH
        · simp only; rw [instD, instP J s₁ kS₁ fun _ _ _ _ => rfl]
          exact d₁.le (Mono_rename ms' _) (monoP (Mono_rename ms _) kS₁ wfS₁)
      · simp only [J]
        split
        · refine RThin_refl ?_ (rowsAt_mono fmH j)
          rcases rowsAt_cases ky ry j with ⟨hi, L, hk, e⟩ | e
          · rw [e]; exact (hyS.2 j hi L hk).1.1
          · rw [e]; simp [Tail2.labels, Tail2.fields, Row2.fields]
        · refine RThin_refl ?_ fun p hp => ?_
          · rcases rowsAt_cases ks rs (j - b) with ⟨hi, L, hk, e⟩ | e
            · simp only [up, e]; exact (hwUp _ hi L hk).1.1
            · simp only [up, e]; simp [Tail2.labels, Tail2.fields, Row2.fields, Tail2.shift, Tail2.rename, Row2.rename]
          · simp only [up, Tail2.shift, Tail2.rename_fields] at hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
            exact Mono_rename (rowsAt_mono fmP _ q hq) _
    have cap : total (b + n) J ≤ rowCap [C₁.rename (· + b), C'₁.rename (Ren.lift (· + n) b), s₁.rename (· + b),
        (s'.rename (· + a)).rename (· + (b + n))] := by
      have e₁ : total b J = rowsSize ky ry := by
        unfold rowsSize total
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        simp only [J, show j < b from List.mem_range.mp hj, ite_true]
      have e₂ : (total n fun i => J (b + i)) = rowsSize ks rs := by
        unfold rowsSize total
        refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
        simp only [J, show ¬ b + j < b by omega, ite_false, Nat.add_sub_cancel_left, up, Tail2.shift, Tail2.wt_rename]
      rw [total_add, e₁, e₂]
      simp only [rowCap, List.map_cons, List.map_nil, C₁, C'₁, s₁, Sig2.ssz_rename'] at small ⊢
      omega
    obtain ⟨l, hl, len, part, all⟩ := solveLeast_ok sol cap
    -- the rows found are part of the given ones, so they fit and do not mention the result's binders
    let R : Nat → Tail2 := fun i => l.getD (b + i) (.var 0)
    have hR : ∀ i < n, R i = ofList l (b + i) := fun i hi => by simp [R, ofList, List.getD, show b + i < l.length by omega]
    have partP : ∀ i (hi : i < ks.length) L, ks[i] = .row L → RThin (R i) (up rs i) := fun i hi L hk => by
      have := part (b + i) (Nat.add_lt_add_left hi b)
      rw [← hR i hi] at this
      simpa only [J, show ¬ b + i < b by omega, ite_false, Nat.add_sub_cancel_left, up, rowsAt_row hi hk] using this
    have fit : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (R i).FitsK Δ' L := fun i hi L hk =>
      (partP i hi L hk).fitsK (hwUp i hi L hk)
    have ok : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (R i).WK Δ' ∧ (R i).WF Δ' ∧ ∀ p ∈ (R i).fields, p.2.Mono :=
      fun i hi L hk => ⟨(partP i hi L hk).wk (Tail2.WK_rename hsh _ (wS.2 i hi L hk).1),
        (partP i hi L hk).wf (Tail2.WF_rename hsh _ (wS.2 i hi L hk).2), (partP i hi L hk).monoF⟩
    have fr : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (R i).rename (fun i => i - a + a) = R i := fun i hi L hk => by
      refine (partP i hi L hk).free ?_
      simp only [up, Tail2.shift, Tail2.rename_rename]
      congr 1; funext i; omega
    obtain ⟨M, hM, rowM, otherM⟩ := mapM_rows' (ks := ks)
      (g := fun i _ => unshiftT? a (R i))
      (fun i hi L hk => by obtain ⟨u, e, -⟩ := unshiftT?_of (fr i hi L hk); exact ⟨u, e⟩)
    have hMs : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
        (M.getD i (.var 0)).shift a = R i := fun i hi L hk => by
      obtain ⟨u, e, e'⟩ := unshiftT?_of (fr i hi L hk)
      have := rowM i hi L hk
      rw [e] at this
      rw [← Option.some.inj this]; exact e'
    have hMa : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
        M.getD i (.var 0) = (R i).subst (away a) := fun i hi L hk => by
      rw [← hMs i hi L hk, shift_away]
    have fitM : WitFits Δ ks fun i => M.getD i (.var 0) := fun i hi L hk => by
      simp only
      rw [hMa i hi L hk]
      exact Tail2.FitsK_subst (away_lok kx Δ) (fit i hi L hk)
    have okM : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
        (M.getD i (.var 0)).WK Δ ∧ (M.getD i (.var 0)).WF Δ := fun i hi L hk => by
      rw [hMa i hi L hk]
      exact ⟨Tail2.WK_subst (away_ok kx Δ) _ (ok i hi L hk).1,
        Tail2.WF_subst (away_ok kx Δ) _ (ok i hi L hk).1 (ok i hi L hk).2.1⟩
    have fmM : ∀ i, ∀ p ∈ (M.getD i (Tail2.var 0)).fields, p.2.Mono := by
      intro i p hp
      by_cases hL : ∃ L, ks[i]? = some (.row L)
      · obtain ⟨L, hL⟩ := hL
        obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hL
        rw [hMa i hi L hk] at hp
        have wf := Tail2.WF_subst (away_ok kx Δ) _ (ok i hi L hk).1 (ok i hi L hk).2.1
        have hwp := (Tail2.WF_iff _ _).mp wf p hp
        rw [Tail2.subst_fields] at hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          refine Mono_subst ((ok i hi L hk).2.2 q hq) hwp fun j r hr => ?_
          simp only [away, Subst2.inst] at hr
          split at hr <;> simp [nilRows, Tail2.fields, Row2.fields] at hr
        · split at hp
          · simp only [away, Subst2.inst] at hp
            split at hp <;> simp [nilRows, Tail2.fields, Row2.fields] at hp
          · cases hp
      · rw [otherM i fun L h => hL ⟨L, h⟩] at hp; simp [Tail2.fields] at hp
    have jointR : ∀ {t : Sig2}, t.WK (ks ++ Δ') → (t.rename (· + b)).subst (Subst2.rows (b + n) T (ofList l)) =
        t.subst (Subst2.inst n 0 (upT ts) (up fun i => M.getD i (.var 0))) := fun {t} ht => by
      rw [show Subst2.rows (b + n) T (ofList l) = Subst2.inst (b + n) 0 T (ofList l) from rfl, joint₁]
      exact (inst_agree (Γ := Δ') (m := 0) (ts := upT ts) (rs := up fun i => M.getD i (.var 0))
        (fun i hi hk => by simp only [T, show ¬ b + i < b by omega, ite_false, Nat.add_sub_cancel_left, upT, hts i hi hk])
        fun i hi L hk => by simp only [up]; rw [hMs i hi L hk, hR i hi]).1 t ht
    have monoR : ∀ {t : Sig2}, t.Mono → t.WK (ks ++ Δ') → t.WF (ks ++ Δ') →
        (t.subst (Subst2.inst n 0 (upT ts) (up fun i => M.getD i (.var 0)))).Mono := fun {t} mt kt wt => by
      rw [← jointR kt]
      refine (subst_thin (rs' := J) part (Mono_rename mt _) ?_).mono
      rw [instP J t kt fun _ _ _ _ => rfl]; exact monoP mt kt wt
    -- the premises
    have dM : Sub2 Δ s' (s.subst (Subst2.inst ks.length ks'.length ts fun i => M.getD i (.var 0))) := by
      have := all _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at this
      rw [instD, jointR kS₁] at this
      have := this.sub2 (Γ := Δ') (Mono_rename ms' _) (monoR (Mono_rename ms _) kS₁ wfS₁)
      rw [dom_inst] at this
      have := Sub2.subst (away_lok kx Δ) this
      rwa [rename_away, rename_away] at this
    have cM : ASub2 Δ ((ASig2.ex kx C).subst
        (Subst2.inst ks.length ks'.length ts fun i => M.getD i (.var 0))) (.ex ky C') := by
      rw [asub]
      refine ASub2.ex_of tv (ofList l) (fun i hi L hk => ?_) ?_
      · have := part i (Nat.lt_add_right n hi)
        simp only [J, show i < b from hi, ite_true, rowsAt_row hi hk] at this
        exact this.fitsK (hyS.2 i hi L hk)
      · rw [← Sig2.rename_lift_inst, ← pull_inst]
        have h := all _ (List.mem_cons_self ..)
        simp only at h
        have mH : ((C'₁.rename (Ren.lift (· + n) b)).subst (Subst2.rows (b + n) T (ofList l))).Mono := by
          refine (subst_thin (rs' := J) part (Mono_rename mC'₁ _) ?_).mono
          rw [instH]; exact monoH
        have eH : (C'₁.rename (Ren.lift (· + n) b)).subst (Subst2.rows (b + n) T (ofList l)) =
            C'₁.subst (Subst2.inst b 0 tv (ofList l)) := by
          rw [show Subst2.rows (b + n) T (ofList l) = Subst2.inst (b + n) 0 T (ofList l) from rfl, joint₂]
          exact (inst_agree (Γ := Δ') (m := 0) (ts := tv) (rs := ofList l)
            (fun i hi hk => by simp only [T, show i < b from hi, ite_true]) fun _ _ _ _ => rfl).1 C'₁ kC'₁
        rw [eH] at h mH
        rw [jointR kC₁] at h
        exact h.sub2 (Γ := Δ') (monoR (Mono_rename mC _) kC₁ wC₁) mH
    obtain ⟨e₁, e₂⟩ := agree (ts₁ := ts₀) (rs₁ := fun i => M.getD i (.var 0)) (ts₂ := ts)
      (rs₂ := fun i => M.getD i (.var 0)) hts fun _ _ _ _ => rfl
    refine firstOk_of_itp (w := (ts₀, fun i => M.getD i (.var 0))) hp hr ?_
      (witOkB_of tk okM) (acc _ fitM (lvlWitsB_of_lv fitM fun i hi hk => ?_)
        (inst _ fitM.lacks okM fmM) ?_ ?_)
    · -- this is what the solver computes
      rw [hw₀]
      have hv' : wits ky (C₁.subst (Subst2.inst ks.length 0 (fun i => (ts₀ i).shift kx.length)
          fun i => (ownRows Δ ks rs₀ i).shift kx.length)) C'₁ = some (tv, rv) := hv
      simp only [solveF, Option.orElse_some, Option.bind_some, Option.map_some, Option.getD_some]
      show (match wits ky (C₁.subst (Subst2.inst ks.length 0 (fun i => (ts₀ i).shift kx.length)
          fun i => (ownRows Δ ks rs₀ i).shift kx.length)) C'₁ with | none => _ | some v => _) = _
      rw [hv']
      have ht : (tailsOnly ky.length C'₁ && (kx.isEmpty || tailsOnly ks.length C₁)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
        exact inside ⟨RowFO_unren (tailsOnly_iff.mp h.1), h.2.symm.imp (fun h => tailsOnly_iff.mp h) id⟩
      show ((if !(tailsOnly ky.length C'₁ && (kx.isEmpty || tailsOnly ks.length C₁)) then _ else _ : Option _).bind _) = _
      rw [ht]
      have hs : solveHid ks ky (fun i => (ts₀ i).shift a) tv C₁ C'₁ s₁ (s'.rename (· + a)) =
          some (fun _ => .int, R) := by
        simp only [solveHid]
        exact Option.map_eq_some_iff.mpr ⟨l, hl, rfl⟩
      show (solveHid ks ky (fun i => (ts₀ i).shift a) tv C₁ C'₁ s₁ (s'.rename (· + a))).bind _ = _
      rw [hs]
      exact Option.map_eq_some_iff.mpr ⟨M, hM, rfl⟩
    · simp only
      rw [otherM i (by rw [List.getElem?_eq_getElem hi, hk]; simp)]; rfl
    · simp only; rw [e₁]; exact dM
    · simp only; rw [e₂]; exact cM

/-- **Completeness for functors whose result hides rows and uses them inside functors.** -/
theorem leT_fct_least {Γ : Ctx2} {ks ks' kx ky : List Kind2} {s C s' C' : Sig2}
    (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (fk : (Sig2.fct ks s (.ex kx C)).WK Γ) (fw : (Sig2.fct ks s (.ex kx C)).WF Γ)
    (gk : (Sig2.fct ks' s' (.ex ky C')).WK Γ) (gw : (Sig2.fct ks' s' (.ex ky C')).WF Γ)
    (hty : TyRooted ks s) (hty' : TyRooted ky C')
    {ts ty : Nat → Ty} {rs ry : Nat → Tail2} (P : PlainSol Γ ks ks' kx ky s C s' C' ts rs ty ry)
    (small : rowsSize ks rs + rowsSize ky ry ≤ rowCap [C, C', s, s']) :
    leT Γ (.fct ks s (.ex kx C)) (.fct ks' s' (.ex ky C')) = true := by
  by_cases h : C'.RowFO ky.length ∧ ((C.rename (pull kx.length ks.length ks'.length)).RowFO ks.length ∨ kx = [])
  · obtain ⟨_, d⟩ := P.dom
    obtain ⟨_, c⟩ := P.cod
    exact leT_fct_complete ms mC ms' mC' fk fw gk gw hty h.2 hty' h.1
      (Sub2.fct_of ts rs P.par.2 P.dom ⟨_, .ex ty ry P.hid.2 c⟩)
  · exact fns_fct_least (mvec_tag (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.lt_succ_self 1))
      (Nat.le_max_left _ _) (Nat.le_max_right _ _) ms mC ms' mC' fk fw gk gw hty hty' h P small

/-! ## Misses found while proving this (2026-12-24)

The previous solver, tested on 3,979 problems, refused the three below: bounds that mentioned a parameter were left out,
and so were those met only inside a parameter's own field. -/
namespace HidMiss
def rr (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def I : Sig2 := .val .int
def r (k : Nat) : Sig2 := rr [] (some k)
def lo : Sig2 := fn (rr []) (rr [("G", .fct [.row ⟨[], 0⟩] (r 0) (.ex [] (r 0))), ("a", I)])
def mid : Sig2 := fn (rr []) (rr [("a", I)])
/-- `∀ρ₀ρ₁. {p : {..ρ₀}, q : {..ρ₁}} → C` against `{p : a, q : b} → ∃ρ'. C'`. -/
def ok (C a b C' : Sig2) : Bool :=
  leT [] (.fct [.row ⟨[], 0⟩, .row ⟨[], 0⟩] (rr [("p", r 0), ("q", r 1)]) (.ex [] C))
    (.fct [] (rr [("p", a), ("q", b)]) (.ex [.row ⟨[], 0⟩] C'))

-- `ρ' ≤ {G : {..ρ₀}}` and `ρ₁ ≤ {h : {..ρ'}}`
#guard ok (rr [("f", fn (rr [("G", r 0)]) (rr [])), ("g", r 1)]) (rr []) (rr [("h", rr [("G", rr [])]), ("x", lo)])
  (rr [("f", fn (r 0) (rr [])), ("g", rr [("h", r 0), ("x", mid)])])
-- the same, with a demand on `ρ₀`
#guard ok (rr [("f", fn (rr [("G", r 0)]) (rr [])), ("g", r 1), ("k", r 0)]) (rr [("x", lo)])
  (rr [("h", rr [("G", rr [("x", lo)])]), ("x", lo)])
  (rr [("f", fn (r 0) (rr [])), ("g", rr [("h", r 0), ("x", mid)]), ("k", rr [("x", mid)])])
-- `ρ'` is met only inside the field `k` that is demanded of `ρ₁`
#guard ok (rr [("H", r 0), ("g", r 1)]) (rr [("y", I), ("x", lo)]) (rr [("k", fn (rr [("y", I)]) (rr [])), ("x", lo)])
  (rr [("H", r 0), ("g", rr [("k", fn (r 0) (rr [])), ("x", mid)])])
-- no finite rows: `ρ ≤ {a : {..ρ'}}` and `ρ' ≤ {..ρ}`. Refused, and quickly
#guard !leT [] (.fct [.row ⟨[], 0⟩] (rr [("u", r 0)]) (.ex [] (rr [("H", r 0), ("R", fn (r 0) (rr []))])))
  (.fct [] (rr [("u", rr [("a", rr [("a", rr [])])])]) (.ex [.row ⟨["a"], 0⟩] (rr [("H", rr [("a", r 0)]), ("R", fn (r 0) (rr []))])))
end HidMiss

end Interp
