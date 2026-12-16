import RowModules.Join2bFv

/-!
# Principality of the 2b join: the body (J4 2b, step e)

Below a sharing σ, the lower bound's body is below the join's body under witnesses read off the
sharing σ (extended on the solver's fresh rows) through the inverse of the output renaming
(`joinFlex_body`). The argument applies the meet's glb property (`Sig2.meetB_glb`) under the
composite "solution, then witnesses", whose hypotheses come from σ by generality and by the
free-variable bounds of `Join2bFv.lean`.
-/

namespace RowModules

/-! ## Agreement below a bound -/

/-- Two substitutions agree on the variables below `N`. -/
def AgreeBelow (N : Nat) (τ₁ τ₂ : Subst2) : Prop :=
  (∀ i < N, τ₁.ty i = τ₂.ty i) ∧ ∀ j < N, τ₁.row j = τ₂.row j

theorem AgreeBelow.sig {N : Nat} {τ₁ τ₂ : Subst2} (h : AgreeBelow N τ₁ τ₂) {s : Sig2}
    (ht : ∀ i ∈ s.tyFv, i < N) (hr : ∀ j ∈ s.rowFv, j < N) : s.subst τ₁ = s.subst τ₂ :=
  Sig2.subst_ext_fv s (fun i hi => h.1 i (ht i hi)) (fun j hj => h.2 j (hr j hj))

theorem AgreeBelow.flatI {N : Nat} {τ₁ τ₂ : Subst2} (h : AgreeBelow N τ₁ τ₂) {a : FRow}
    (ht : ∀ p ∈ a.1, ∀ i ∈ p.2.tyFv, i < N) (hr : FreshR N a) :
    flatI τ₁ a = flatI τ₂ a ∧ tailI τ₁ a = tailI τ₂ a := by
  obtain ⟨fs, t⟩ := a
  refine ⟨?_, ?_⟩
  · rw [flatI_eq, flatI_eq]
    congr 1
    · exact List.map_congr_left fun p hp => by rw [h.sig (ht p hp) (hr.1 p hp)]
    · cases t with
      | none => rfl
      | some j => simp only [tailF]; rw [h.2 j (hr.2 j rfl)]
  · cases t with
    | none => rfl
    | some j => simp only [tailI, Option.bind_some]; rw [h.2 j (hr.2 j rfl)]

theorem AgreeBelow.ndI {N : Nat} {τ₁ τ₂ : Subst2} (h : AgreeBelow N τ₁ τ₂) {a : FRow}
    (ht : ∀ p ∈ a.1, ∀ i ∈ p.2.tyFv, i < N) (hr : FreshR N a) (n : NdI τ₁ a) : NdI τ₂ a := by
  simp only [NdI, ← (h.flatI ht hr).1]; exact n

theorem AgreeBelow.viewEq {N : Nat} {τ₁ τ₂ : Subst2} (h : AgreeBelow N τ₁ τ₂) {a b : FRow}
    (hta : ∀ p ∈ a.1, ∀ i ∈ p.2.tyFv, i < N) (hra : FreshR N a)
    (htb : ∀ p ∈ b.1, ∀ i ∈ p.2.tyFv, i < N) (hrb : FreshR N b) (e : ViewEq τ₁ a b) :
    ViewEq τ₂ a b := by
  obtain ⟨fa, ta⟩ := h.flatI hta hra
  obtain ⟨fb, tb⟩ := h.flatI htb hrb
  exact ⟨by rw [← ta, ← tb]; exact e.1, fun p => by simp only [viewI, ← fa, ← fb]; exact e.2 p⟩

/-! ## Composition -/

theorem Subst2.comp_assoc_eqv (σ τ υ : Subst2) : ((σ.comp τ).comp υ).Eqv (σ.comp (τ.comp υ)) :=
  ⟨fun i => by simp only [Subst2.comp, Ty.subst_comp]; rfl, fun j => by
    simp only [Subst2.comp]; exact Tail2.subst_comp τ υ (σ.row j)⟩

theorem Subst2.comp_eqv_left {σ σ' : Subst2} (h : σ.Eqv σ') (τ : Subst2) :
    (σ.comp τ).Eqv (σ'.comp τ) :=
  ⟨fun i => by simp [Subst2.comp, h.1 i], fun j => by simp [Subst2.comp, h.2 j]⟩

theorem Subst2.Eqv.trans {σ τ υ : Subst2} (h : σ.Eqv τ) (h' : τ.Eqv υ) : σ.Eqv υ :=
  ⟨fun i => (h.1 i).trans (h'.1 i), fun j => (h.2 j).trans (h'.2 j)⟩

/-! ## The body -/

/-- The inverse of the output renaming on the result's prefix: fresh rows first, then the
operands' binders. -/
def joinIn (n g B : Nat) (p : Nat) : Nat := if p < B then p + n + g else p - B

theorem joinIn_out {n g B : Nat} {j : Nat} (hj : j < n + g + B) (hn : j < n ∨ n + g ≤ j) :
    joinIn n g B (joinOut n g B j) = j := by
  simp only [joinIn, joinOut]
  split <;> split <;> omega

/-- **The body, abstractly.** Below a sharing σ for the meet of `s₁` and `s₂` (in the solver's
context Δ' of length `n + g`), the lower bound's body is below the join's body under the
witnesses `σ' ∘ joinIn`, for σ' the sharing σ extended on the solver's fresh rows. -/
theorem body_below {Γ' Δ' Θ : Ctx2} {flex : Nat → Bool} {n g kz c : Nat} {s₁ s₂ m Z : Sig2}
    {o : MeetOut} {σ : Subst2} {φ : RBind} {P : List (Sig2 × Sig2)} {c' : Nat} {θ : Subst}
    (hlen : Δ'.length = n + g) (hw₁ : s₁.WK Δ') (hw₂ : s₂.WK Δ')
    (hl₁ : LNd (s₁.subst σ)) (hl₂ : LNd (s₂.subst σ))
    (hs : Sharing flex c n kz o σ) (hreq : ∀ x ∈ o.absorb, ReqEq σ x)
    (hrowΓ : ∀ j, n ≤ j → j < n + g → σ.row j = .var (j - n + kz))
    (hc0 : n + g ≤ c) (hm : Sig2.meetB Γ' flex (n + g) s₁ s₂ = some (m, o, c))
    (fz : Z.WF Θ) (low₁ : Sub2 Θ Z (s₁.subst σ)) (low₂ : Sub2 Θ Z (s₂.subst σ))
    (hsol : solveRows flex c o.roweqs o.absorb = some (φ, P, c'))
    (hθ : unifyD n (o.eqs ++ pairEqs P) = some θ) :
    ∃ σ' : Subst2, Below c σ σ' ∧ Resp σ' φ ∧ FreshB c' φ ∧ c ≤ c' ∧ FreshSub flex c c' σ' ∧
      (∀ s : Sig2, (∀ i ∈ s.tyFv, i < c) → (∀ j ∈ s.rowFv, j < c) → LNd (s.subst σ) →
        (s.subst σ).flatSort = ((s.subst (joinSol flex θ φ (joinOut n g (c' - (n + g))))).subst
          (Subst2.inst (c' - (n + g) + n) kz (fun p => σ'.ty (joinIn n g (c' - (n + g)) p))
            (fun p => σ'.row (joinIn n g (c' - (n + g)) p)))).flatSort) ∧
      Sub2 Θ Z ((m.subst (joinSol flex θ φ (joinOut n g (c' - (n + g))))).subst
        (Subst2.inst (c' - (n + g) + n) kz (fun p => σ'.ty (joinIn n g (c' - (n + g)) p))
          (fun p => σ'.row (joinIn n g (c' - (n + g)) p)))) := by
  obtain ⟨φ₂, P₂, c₂, hsol₂, hcc, σ', hb, hφ', fφ', hP', hfs⟩ :=
    solveRows_complete hs.rig hs.fresh hs.roweqs hs.reqs
  rw [hsol] at hsol₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hsol₂
  obtain ⟨rfl, rfl, rfl⟩ := hsol₂
  refine ⟨σ', hb, hφ', fφ', hcc, hfs, ?_⟩
  -- the solver's input is well-kinded in the solver's context
  have hQ : CompClosed (fun s : Sig2 => s.WK Δ') :=
    ⟨fun r p h hp => ((Row2.WK_iff r Δ').mp h).1 p hp, fun r h => h⟩
  obtain ⟨pe, pa⟩ := Sig2.meetB_parts hQ _ _ _ _ _ _ hm hw₁ hw₂
  have hQf : ∀ e ∈ o.roweqs, (∀ p ∈ e.1.fields, p.2.WK Δ') ∧ ∀ p ∈ e.2.fields, p.2.WK Δ' :=
    fun e he => ⟨((Row2.WK_iff _ Δ').mp (pe e he).1).1, ((Row2.WK_iff _ Δ').mp (pe e he).2).1⟩
  have hAf : ∀ x ∈ o.absorb, ∀ p ∈ x.2.1, p.2.WK Δ' := fun x hx p hp => by
    obtain ⟨r, hr, hpr⟩ := (pa x hx).2.2.1 p hp
    exact ((Row2.WK_iff r Δ').mp hr).1 p hpr
  obtain ⟨hPwk, hφwk⟩ := solveRows_wk hQf hAf hsol
  have tyB : ∀ {s : Sig2}, s.WK Δ' → ∀ i ∈ s.tyFv, i < n + g := fun h i hi => by
    have := tyFv_lt_of_wk h i hi; omega
  have rowB : ∀ {s : Sig2}, s.WK Δ' → ∀ j ∈ s.rowFv, j < n + g := fun h j hj => by
    have := (Sig2.fv_lt h).2 j hj; omega
  have hEB : DEqnB (n + g) (o.eqs ++ pairEqs P) := by
    rw [← hlen]; exact (Sig2.meetB_eqsB _ _ _ _ _ _ hm hw₁ hw₂).append (pairEqs_deqnB hPwk)
  -- the witnesses, through the inverse of the output renaming
  let B := c' - (n + g)
  let f := joinOut n g B
  let W := Subst2.inst (B + n) kz (fun p => σ'.ty (joinIn n g B p)) (fun p => σ'.row (joinIn n g B p))
  have hty : σ'.ty = σ.ty := hb.1
  have hWr : ∀ j < c', W.row (f j) = σ'.row j := by
    intro j hj
    simp only [W, f, Subst2.inst, joinOut, joinIn]
    by_cases h1 : j < n + g
    · rw [if_pos h1]
      by_cases h2 : j < n
      · rw [if_pos (show j + B < B + n by omega), if_neg (show ¬ j + B < B by omega),
          Nat.add_sub_cancel]
      · rw [if_neg (show ¬ j + B < B + n by omega), hb.2 j (by omega), hrowΓ j (by omega) h1]
        congr 1; omega
    · rw [if_neg h1, if_pos (show j - (n + g) < B + n by omega), if_pos (show j - (n + g) < B by omega)]
      congr 1; omega
  have hWt : ∀ i < c', W.ty (f i) = σ'.ty i := by
    intro i hi
    simp only [W, f, Subst2.inst, joinOut, joinIn]
    by_cases h1 : i < n + g
    · rw [if_pos h1]
      by_cases h2 : i < n
      · rw [if_pos (show i + B < B + n by omega), if_neg (show ¬ i + B < B by omega),
          Nat.add_sub_cancel]
      · rw [if_neg (show ¬ i + B < B + n by omega), hty, hs.tyrig i (by omega)]
        congr 1; omega
    · rw [if_neg h1, if_pos (show i - (n + g) < B + n by omega), if_pos (show i - (n + g) < B by omega)]
      congr 1; omega
  -- θ is absorbed by the witnesses' type part
  let ρ : Subst := fun i => W.ty (f i)
  have hD : DHolds σ'.ty (o.eqs ++ pairEqs P) := DHolds.append.mpr ⟨hty ▸ hs.eqs, hP'.holds⟩
  have hDρ : DHolds ρ (o.eqs ++ pairEqs P) :=
    DHolds.ext hEB (fun i hi => (hWt i (by omega)).symm) hD
  have mgu := (unifyD_spec hθ).mgu ρ hDρ
  -- κ: the renaming, then the witnesses; it agrees with σ' below `c'`
  let κ := (joinRen θ f).comp W
  have hκ : AgreeBelow c' σ' κ := by
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · show σ'.ty i = ((θ i).rename f).subst W.ty
      rw [Ty.rename_eq_subst, Ty.subst_comp]
      have : (θ i).subst ρ = ρ i := mgu i
      rw [← hWt i hi]
      exact this.symm.trans rfl
    · show σ'.row j = (Tail2.var (f j)).subst W
      exact (hWr j hj).symm
  have hσσ' : AgreeBelow c σ σ' := ⟨fun i _ => by rw [hty], fun j hj => (hb.2 j hj).symm⟩
  -- κ respects the bindings
  have hRespκ : Resp κ φ := by
    intro x hx
    have tb : ∀ p ∈ x.2.1, ∀ i ∈ p.2.tyFv, i < c' := fun p hp i hi => by
      have := tyB (hφwk x hx p hp) i hi; omega
    have f₁ : FreshR c' ([], some x.1) :=
      ⟨fun _ h => by simp at h, fun j hj => by
        simp only [Option.mem_def, Option.some.injEq] at hj; subst hj; exact (fφ' x hx).1⟩
    obtain ⟨a, b, d⟩ := hφ' x hx
    exact ⟨hκ.viewEq (fun _ h => by simp at h) f₁ tb (fφ' x hx).2 a,
      hκ.ndI tb (fφ' x hx).2 b, hκ.ndI (fun _ h => by simp at h) f₁ d⟩
  have hSA : SortAgree κ ((sol flex φ).comp κ) :=
    rowsSubst_sortAgree (fun _ => rfl) (RBind.rows_agree hRespκ)
  have gen : ∀ s : Sig2, LNd (s.subst κ) →
      (s.subst κ).flatSort = (s.subst ((sol flex φ).comp κ)).flatSort :=
    fun s h => Sig2.flatSort_congr hSA s h
  -- the operands
  have opκ : ∀ {s : Sig2}, s.WK Δ' → s.subst σ = s.subst κ := fun {s} h => by
    rw [hσσ'.sig (fun i hi => by have := tyB h i hi; omega) (fun j hj => by have := rowB h j hj; omega)]
    exact hκ.sig (fun i hi => by have := tyB h i hi; omega) (fun j hj => by have := rowB h j hj; omega)
  have z₁ : Sub2 Θ Z (s₁.subst ((sol flex φ).comp κ)) :=
    Sub2.trans low₁ (Sub2.of_flatSort_eq (by rw [opκ hw₁]; exact gen s₁ (opκ hw₁ ▸ hl₁)))
  have z₂ : Sub2 Θ Z (s₂.subst ((sol flex φ).comp κ)) :=
    Sub2.trans low₂ (Sub2.of_flatSort_eq (by rw [opκ hw₂]; exact gen s₂ (opκ hw₂ ▸ hl₂)))
  -- the requests
  have hreq' : ∀ x ∈ o.absorb, ReqEq ((sol flex φ).comp κ) x := by
    intro x hx
    obtain ⟨-, n₁, n₂, fr₁, fr₂⟩ := hs.reqs x hx
    have tb : ∀ p ∈ x.2.1, ∀ i ∈ p.2.tyFv, i < c := fun p hp i hi => by
      have := tyB (hAf x hx p hp) i hi; omega
    have b₁ : ∀ i ∈ (Sig2.str (Row2.tail (.var x.1))).tyFv, i < c := fun i hi => by
      simp [Sig2.tyFv, Row2.tyFv, Tail2.tyFv] at hi
    have r₁ : ∀ j ∈ (Sig2.str (Row2.tail (.var x.1))).rowFv, j < c := fun j hj => by
      simp only [Sig2.rowFv, Row2.rowFv, Tail2.rowFv, List.mem_singleton] at hj
      subst hj; exact fr₁.2 _ rfl
    have b₂ : ∀ i ∈ (Sig2.str (Row2.ofFlat x.2.1 x.2.2)).tyFv, i < c := fun i hi => by
      simp only [Sig2.tyFv, Row2.tyFv_eq, Row2.ofFlat_fields, List.mem_flatMap] at hi
      obtain ⟨p, hp, hi⟩ := hi; exact tb p hp i hi
    have r₂ : ∀ j ∈ (Sig2.str (Row2.ofFlat x.2.1 x.2.2)).rowFv, j < c := fun j hj => by
      rcases Row2.rowFv_ofFlat hj with ⟨p, hp, hj⟩ | ht
      · exact fr₂.1 p hp j hj
      · exact fr₂.2 j ht
    have toκ : ∀ {s : Sig2}, (∀ i ∈ s.tyFv, i < c) → (∀ j ∈ s.rowFv, j < c) →
        s.subst σ = s.subst κ := fun {s} ht hr => by
      rw [hσσ'.sig ht hr]
      exact hκ.sig (fun i hi => by have := ht i hi; omega) (fun j hj => by have := hr j hj; omega)
    have e₀ := hreq x hx
    simp only [ReqEq] at e₀ ⊢
    have eA := toκ b₁ r₁
    have eB := toκ b₂ r₂
    simp only [Sig2.subst] at eA eB
    rw [eA, eB] at e₀
    have l₁ : LNd (Sig2.str ((Row2.tail (.var x.1)).subst κ)) := by
      have := Row2.lnd_of_ndI (σ := σ) (r := Row2.tail (.var x.1)) n₁
      simpa only [eA] using this
    have l₂ : LNd (Sig2.str ((Row2.ofFlat x.2.1 x.2.2).subst κ)) := by
      have := Row2.lnd_of_ndI (σ := σ) (r := Row2.ofFlat x.2.1 x.2.2)
        (by simp only [Row2.ofFlat_fields, Row2.ofFlat_tailVar]; exact n₂)
      simpa only [eB] using this
    have g₁ := gen (Sig2.str (Row2.tail (.var x.1))) l₁
    have g₂ := gen (Sig2.str (Row2.ofFlat x.2.1 x.2.2)) l₂
    simp only [Sig2.subst] at g₁ g₂
    rw [← g₁, ← g₂]; exact e₀
  -- rigid rows
  have hrig : ∀ k, flex k = false → ∃ j, ((sol flex φ).comp κ).row k = .var j := by
    intro k hk
    have hkc : k < c := Nat.lt_of_not_le fun h => by rw [hs.fresh k h] at hk; cases hk
    obtain ⟨j, hj⟩ := (hs.rig.below hb hs.fresh).var k hk
    refine ⟨j, ?_⟩
    show ((sol flex φ).row k).subst κ = _
    simp only [sol, rowsSubst, hk, Bool.false_eq_true, ite_false, Tail2.subst]
    rw [← hκ.2 k (by omega)]; exact hj
  have glb := Sig2.meetB_glb hrig (n + g) s₁ s₂ m o c hm hreq' Z fz z₁ z₂
  have eqv : ((joinSol flex θ φ f).comp W).Eqv ((sol flex φ).comp κ) :=
    (Subst2.comp_eqv_left (joinSol_eqv flex θ φ f) W).trans
      (Subst2.comp_assoc_eqv (sol flex φ) (joinRen θ f) W)
  refine ⟨fun s ht hr hl => ?_, ?_⟩
  · have e₁ : s.subst σ = s.subst κ := by
      rw [hσσ'.sig ht hr]
      exact hκ.sig (fun i hi => by have := ht i hi; omega) (fun j hj => by have := hr j hj; omega)
    rw [Sig2.subst_comp, Sig2.subst_ext eqv, e₁]
    exact gen s (e₁ ▸ hl)
  · rw [Sig2.subst_comp, Sig2.subst_ext eqv]
    exact glb

end RowModules
