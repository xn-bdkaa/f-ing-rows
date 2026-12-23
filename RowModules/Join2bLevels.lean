import RowModules.Join2bWFJ4

/-!
# The 2b join and levels (2026-12-23)

The join checks that the operands' rows respect their levels in the result (`JoinLvOk`, part of
`witFitsB`). A result row gets the least level of the solved rows that mention it (`joinLvs`).
Here, below a sharing lower bound:
* the check always passes (`joinLvOk_of_lower`), so **definedness** (`joinFlex_J4_defined`) needs
  no new condition: a lower bound already instantiates the rows within their levels;
* the lower bound's witnesses respect the result's levels (`joinWit_lv`), which gives
  **principality** (`joinFlex_J4_principal`).

The level side conditions are local: they concern one row and its image, and do not involve the
greatest lower bounds of the D8 solver.
-/

namespace RowModules

/-! ## Every fresh row of the meet is requested -/

section Req

variable {Γ : Ctx2} {flex : Nat → Bool}

theorem meetTail_req {c c' : Nat} {K₁ K₂ : List Label} {k₁ k₂ : List (Label × Sig2)}
    {t₁ t₂ t : Option Nat} {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (h : meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some (t, A, c')) :
    ∀ j, c ≤ j → j < c' → ∃ x ∈ A, x.2.2 = some j ∧ flex x.1 = true ∧
      (t₁ = some x.1 ∨ t₂ = some x.1) := by
  intro j hj hj'
  cases t₁ <;> cases t₂ <;> simp only [meetTail] at h <;> revert h <;> repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨-, rfl, rfl⟩ := h
       first
        | omega
        | (obtain rfl : j = c := by omega
           exact ⟨_, List.mem_cons_self, rfl, by assumption, by simp⟩))

mutual
  /-- Each fresh row `j` the meet draws is the tail of a request `(v, K, j)` for a flexible tail
  `v` of one of the operands' records. -/
  theorem Sig2.meetB_req {N : Nat} : ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
      Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → (∀ v ∈ s₁.rowFv, v < N) →
      (∀ v ∈ s₂.rowFv, v < N) → ∀ j, c ≤ j → j < c' →
        ∃ x ∈ o.absorb, x.2.2 = some j ∧ flex x.1 = true ∧ x.1 < N
    | c, .str r₁, .str r₂, m, o, c', h, b₁, b₂ => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            intro j hj hj'
            by_cases hjc : j < c₁
            · obtain ⟨x, hx, e⟩ := Row2.meetLB_req c r₁ r₂ fs o₀ c₁ hm b₁ b₂ j hj hjc
              exact ⟨x, by simp [MeetOut.app, hx], e⟩
            · obtain ⟨x, hx, e, f, w⟩ := meetTail_req ht j (by omega) hj'
              refine ⟨x, by simp [MeetOut.app, hx], e, f, ?_⟩
              rcases w with w | w
              · exact b₁ _ (Row2.tailVar_rowFv r₁ _ w)
              · exact b₂ _ (Row2.tailVar_rowFv r₂ _ w)
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h, _, _ | c, .typ _, .typ _, m, o, c', h, _, _
    | c, .sig _, .sig _, m, o, c', h, _, _ | c, .rcomp _, .rcomp _, m, o, c', h, _, _
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        intro j a b; omega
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
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _
    | c, .fct _ _ _, .val _, _, _, _, h, _, _ | c, .fct _ _ _, .typ _, _, _, _, h, _, _
    | c, .fct _ _ _, .str _, _, _, _, h, _, _ | c, .fct _ _ _, .sig _, _, _, _, h, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_req {N : Nat} : ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2))
      (o : MeetOut) (c' : Nat), Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
      (∀ v ∈ r₁.rowFv, v < N) → (∀ v ∈ r₂.rowFv, v < N) → ∀ j, c ≤ j → j < c' →
        ∃ x ∈ o.absorb, x.2.2 = some j ∧ flex x.1 = true ∧ x.1 < N
    | c, .nil, _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        intro j a b; omega
    | c, .cons l s r, r₂, fs, o, c', h, b₁, b₂ => by
        simp only [Row2.meetLB] at h
        have b₁' : ∀ v ∈ r.rowFv, v < N := fun v hv => b₁ v (List.mem_append_right _ hv)
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact Row2.meetLB_req c r r₂ m o₀ c₁ hr b₁' b₂
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              intro j a b
              by_cases hj : j < c₁
              · obtain ⟨x, hx, e⟩ := Row2.meetLB_req c r r₂ m o₀ c₁ hr b₁' b₂ j a hj
                exact ⟨x, by simp [MeetOut.app, hx], e⟩
              · obtain ⟨x, hx, e⟩ := Sig2.meetB_req c₁ s s' ms o' c₂ hms
                  (fun v hv => b₁ v (List.mem_append_left _ hv))
                  (fun v hv => b₂ v (Row2.rowFv_fields r₂ _ (List.mem_of_lookup hl) v hv))
                  j (by omega) b
                exact ⟨x, by simp [MeetOut.app, hx], e⟩
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        intro j a b; omega
    | c, .tail (.nest r), r₂, fs, o, c', h, b₁, b₂ => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_req c r r₂ fs o c' h b₁ b₂
end

end Req

/-! ## Levels under a sharing σ -/

/-- The level of an operand's row, or of a fresh one. -/
def ownLv (ks : List Kind2) (u : Nat) : Nat := if u < ks.length then Kind2.rowLv ks[u]? else maxLv ks

theorem ownLv_le (ks : List Kind2) (u : Nat) : ownLv ks u ≤ maxLv ks := by
  simp only [ownLv]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem h]
    cases hk : ks[u] with
    | ty => simp [Kind2.rowLv]
    | row K => exact le_maxLv (hk ▸ List.getElem_mem h)
  · exact Nat.le_refl _

theorem flex_of_row {ks : List Kind2} {g u : Nat} {K : RowK} (h : ks[u]? = some (.row K)) :
    joinFlexOf ks g u = true := by
  simp only [joinFlexOf, lt_of_getElem?_eq_some h, decide_true, h, Kind2.isRowO, Bool.true_and,
    Bool.true_or]

/-- Renaming the rows of a tail renames its row variables. -/
theorem Tail2.mem_rowFv_ren {θ : Subst} {f : Nat → Nat} {t : Tail2} {u : Nat} (h : u ∈ t.rowFv) :
    f u ∈ (t.subst (joinRen θ f)).rowFv := by
  have e : (joinRen θ f).Eqv (Subst2.tr (joinRen θ f).ty fun j => some (f j)) :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  rw [Tail2.subst_ext e, Tail2.rowFv_tr]
  exact List.mem_filterMap.mpr ⟨u, h, rfl⟩

theorem flex_row {ks : List Kind2} {g u : Nat} (hf : joinFlexOf ks g u = true) (hu : u < ks.length) :
    ∃ K, ks[u]? = some (.row K) := by
  simp only [joinFlexOf, hu, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at hf
  rcases hf with h | h
  · revert h
    cases hK : ks[u]? with
    | none => intro h; cases h
    | some k => cases k with
      | ty => intro h; cases h
      | row K => exact fun _ => ⟨K, rfl⟩
  · omega

/-- The meet's fresh rows have at most the operands' highest level: each is part of the image of
an operand's row (`Sig2.meetB_req`). -/
theorem LowerUnder.meet_lv {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2} {m : Sig2} {o : MeetOut} {c : Nat} (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ)
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hS : MeetSat o σ) : ∀ j, (ks₂ ++ ks₁).length + Γ.length ≤ j → j < c →
      (σ.row j).LvLe (kZ ++ Γ) (maxLv (ks₂ ++ ks₁)) := by
  intro j hj hj'
  have b₁ := (Sig2.fv_lt (Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx)).2
  have b₂ := (Sig2.fv_lt (Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky)).2
  obtain ⟨⟨v, K, t⟩, hx, ht, fv, hv⟩ := Sig2.meetB_req _ _ _ _ _ _ hm b₁ b₂ j hj hj'
  simp only at ht fv hv
  subst ht
  have hvn : v < (ks₂ ++ ks₁).length := by
    simp only [List.length_append] at hv hj ⊢
    refine Nat.lt_of_not_le fun hge => ?_
    have : joinFlexOf (ks₂ ++ ks₁) Γ.length v = false := by
      simp only [joinFlexOf, List.length_append]
      simp only [show ¬ v < ks₂.length + ks₁.length by omega,
        show ¬ ks₂.length + ks₁.length + Γ.length ≤ v by omega, decide_false, Bool.false_and,
        Bool.or_self]
    rw [this] at fv; cases fv
  obtain ⟨Kv, hKv⟩ := flex_row fv hvn
  have lv : (σ.row v).LvLe (kZ ++ Γ) (maxLv (ks₂ ++ ks₁)) :=
    Tail2.LvLe.mono (le_maxLv (List.mem_of_getElem? hKv)) _ (hL.lv v Kv hKv)
  have e := Sig2.LvLe_of_flatSort_eq (hS.reqs _ hx) (show (Sig2.str _).LvLe _ _ from lv)
  exact Row2.LvLe_vars _ (show ((Row2.ofFlat K (some j)).subst σ).LvLe _ _ from e) j
    (Row2.mem_rowFv_ofFlat (.inr rfl))

section WitLv

variable {Γ Θ : Ctx2} {ks : List Kind2} {c c' : Nat} {m : Sig2} {σ σ' : Subst2} {φ : RBind}
  {θ : Subst}

/-- A bound row's image, through its solution. -/
theorem sol_flat {flex : Nat → Bool} (hφ : Resp σ φ) {v : Nat} (hv : NdI σ ([], some v)) :
    (Sig2.str (.tail (σ.row v))).flatSort =
      (Sig2.str (.tail (((sol flex φ).row v).subst σ))).flatSort := by
  have hA : SortAgree σ ((sol flex φ).comp σ) :=
    rowsSubst_sortAgree (fun _ => rfl) (RBind.rows_agree hφ)
  have hv' : NdI σ (fr (Row2.tail (.var v))) := hv
  exact Sig2.flatSort_congr hA (.str (.tail (.var v))) (Row2.lnd_of_ndI hv')

/-- The variables of a solution are unbound and below the counter. -/
theorem sol_vars {flex : Nat → Bool} (hI : BindInv φ) (hk : ∀ x ∈ φ, flex x.1 = true)
    (hφ : Resp σ φ) (fφ : FreshB c' φ) (hcomp : ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < c')
    {v : Nat} (hv : v < c') : ∀ w ∈ ((sol flex φ).row v).rowFv, w < c' ∧ φ.lookup w = none := by
  intro w hw
  have e : ((joinSol flex Ty.var φ id).row v) = ((sol flex φ).row v).subst (joinRen Ty.var id) :=
    (joinSol_eqv flex Ty.var φ id).2 v
  have hw' : w ∈ ((joinSol flex Ty.var φ id).row v).rowFv := by
    rw [e]
    have hid : (joinRen Ty.var id).Eqv Subst2.id := ⟨fun i => by
      simp [joinRen, Subst2.id, Ty.rename], fun _ => rfl⟩
    rw [Tail2.subst_ext hid, Tail2.subst_id]; exact hw
  obtain ⟨u, hu, hl, rfl⟩ := joinSol_vars hI hk hφ fφ hcomp Ty.var id v hv w hw'
  exact ⟨hu, hl⟩

/-- Under a sharing σ', every flexible row's image has at most its own level. -/
theorem image_lv (hc0 : ks.length + Γ.length ≤ c) (hcc : c ≤ c') (hb : Below c σ σ')
    (hfs : FreshSub (joinFlexOf ks Γ.length) c c' σ')
    (hlv : ∀ v K, ks[v]? = some (.row K) → (σ.row v).LvLe Θ K.lv)
    (hmeet : ∀ j, ks.length + Γ.length ≤ j → j < c → (σ.row j).LvLe Θ (maxLv ks)) :
    ∀ u < c', joinFlexOf ks Γ.length u = true → (σ'.row u).LvLe Θ (ownLv ks u) := by
  have base : ∀ u < c, joinFlexOf ks Γ.length u = true → (σ'.row u).LvLe Θ (ownLv ks u) := by
    intro u hu hf
    rw [hb.2 u hu]
    by_cases hun : u < ks.length
    · obtain ⟨K, hK⟩ := flex_row hf hun
      simpa only [ownLv, hun, ite_true, hK, Kind2.rowLv] using hlv u K hK
    · have hge : ks.length + Γ.length ≤ u := by simpa [joinFlexOf, hun] using hf
      simpa only [ownLv, hun, ite_false] using hmeet u hge hu
  intro u hu hf
  by_cases huc : u < c
  · exact base u huc hf
  · obtain ⟨v, hv, fv, sv⟩ := hfs u (by omega) hu
    have h := sv.lvLe (Tail2.LvLe.mono (ownLv_le ks v) _ (base v hv fv))
    simpa only [ownLv, show ¬ u < ks.length by omega, ite_false] using h

/-- **The witnesses read off a sharing σ respect the levels of the join's result.** -/
theorem joinWit_lv (hc0 : ks.length + Γ.length ≤ c) (hcc : c ≤ c')
    (hb : Below c σ σ') (hφ : Resp σ' φ) (fφ : FreshB c' φ)
    (hfs : FreshSub (joinFlexOf ks Γ.length) c c' σ')
    (hI : BindInv φ) (hk : ∀ x ∈ φ, joinFlexOf ks Γ.length x.1 = true)
    (hlv : ∀ v K, ks[v]? = some (.row K) → (σ.row v).LvLe Θ K.lv)
    (hmeet : ∀ j, ks.length + Γ.length ≤ j → j < c → (σ.row j).LvLe Θ (maxLv ks))
    (hcomp : ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < c') :
    let n := ks.length
    let g := Γ.length
    let B := c' - (n + g)
    let τ := joinSol (joinFlexOf ks g) θ φ (joinOut n g B)
    ∀ i (hi : i < (joinKs Γ ks φ τ B m).length) K, (joinKs Γ ks φ τ B m)[i] = .row K →
      (σ'.row (joinIn n g B i)).LvLe Θ K.lv := by
  intro n g B τ i hi K hK
  let f := joinOut n g B
  have good := image_lv hc0 hcc hb hfs hlv hmeet
  have hlen := joinKs_length Γ ks φ τ B m
  rw [hlen] at hi
  let u := joinIn n g B i
  have hfu : f u = i := joinOut_joinIn hi
  have huc : u < c' := by simp only [u, joinIn]; split <;> omega
  have finj : ∀ a b, a < c' → b < c' → f a = f b → a = b := by
    intro a b ha hb e
    simp only [f, joinOut] at e
    split at e <;> split at e <;> omega
  have hK' : (joinKs Γ ks φ τ B m)[i]? = some (.row K) := by
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi), hK]
  rw [joinKs, joinKinds_getElem?] at hK'
  obtain ⟨k₀, hk₀, hk₀'⟩ := Option.map_eq_some_iff.mp hK'
  cases k₀ with
  | ty => cases hk₀'
  | row L₀ =>
  have hu₀ : joinFlexOf ks g u = true ∧ ownLv ks u = L₀.lv := by
    by_cases hiB : i < B
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos hiB] at hk₀
      cases hk₀
      have : ks.length + g ≤ u := by simp only [u, joinIn, if_pos hiB]; omega
      exact ⟨by simp only [joinFlexOf, Bool.or_eq_true, decide_eq_true_eq]; exact .inr this,
        by simp only [ownLv, show ¬ u < ks.length by omega, ite_false]⟩
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at hk₀
      have hu : u = i - B := by simp only [u, joinIn, if_neg hiB]
      rw [← hu] at hk₀
      have hun : u < ks.length := lt_of_getElem?_eq_some hk₀
      have e : ks[u] = .row L₀ := by simpa [List.getElem?_eq_getElem hun] using hk₀
      exact ⟨by simp [joinFlexOf, hun, e, Kind2.isRowO],
        by simp only [ownLv, hun, ite_true, hk₀, Kind2.rowLv]⟩
  have gu := good u huc hu₀.1
  rw [hu₀.2] at gu
  simp only at hk₀'
  by_cases hsv : i ∈ φ.map fun e => joinOut ks.length Γ.length B e.1
  · rw [if_pos hsv, Kind2.row.injEq] at hk₀'; subst hk₀'; exact gu
  · rw [if_neg hsv, Kind2.row.injEq] at hk₀'; subst hk₀'
    refine joinLv_intro (P := fun k => (σ'.row u).LvLe Θ k) gu fun x hx hix => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have hec := (fφ e he).1
    -- `u` occurs in `e`'s solution
    have hτ : τ.row e.1 = ((sol (joinFlexOf ks g) φ).row e.1).subst (joinRen θ f) :=
      (joinSol_eqv _ θ φ f).2 e.1
    simp only [hτ] at hix
    obtain ⟨w, hw, hiw⟩ := Tail2.mem_rowFv_subst _ _ _ hix
    simp only [joinRen, Tail2.rowFv, List.mem_singleton] at hiw
    have hwc := (sol_vars hI hk hφ fφ hcomp hec w hw).1
    have hwu : w = u := finj _ _ hwc huc (hiw.symm.trans hfu.symm)
    have h := Sig2.LvLe_of_flatSort_eq (sol_flat (flex := joinFlexOf ks g) hφ (hφ e he).2.2)
      (show (Sig2.str (.tail (σ'.row e.1))).LvLe Θ (ownLv ks e.1) from good e.1 hec (hk e he))
    exact Tail2.LvLe_vars _ (show (((sol (joinFlexOf ks g) φ).row e.1).subst σ').LvLe Θ _ from h) u (hwu ▸ hw)

/-- **The join's level check passes** when σ' instantiates the operands' rows within their levels. -/
theorem joinLvOk_of_image (hc0 : ks.length + Γ.length ≤ c) (hcc : c ≤ c')
    (hb : Below c σ σ') (hφ : Resp σ' φ) (fφ : FreshB c' φ)
    (hI : BindInv φ) (hk : ∀ x ∈ φ, joinFlexOf ks Γ.length x.1 = true)
    (hlv : ∀ v K, ks[v]? = some (.row K) → (σ.row v).LvLe Θ K.lv)
    (hrig : ∀ u, joinFlexOf ks Γ.length u = false → ∃ u', σ'.row u = .var u')
    (hrigK : ∀ u u' L, joinFlexOf ks Γ.length u = false → σ'.row u = .var u' →
      Θ[u']? = some (.row L) → Θ[u']? = (ks ++ Γ)[u]?)
    (hcomp : ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < c') :
    let B := c' - (ks.length + Γ.length)
    JoinLvOk Γ ks φ (joinSol (joinFlexOf ks Γ.length) θ φ (joinOut ks.length Γ.length B)) B m := by
  intro B v K hv
  let flex := joinFlexOf ks Γ.length
  let f := joinOut ks.length Γ.length B
  let τ := joinSol flex θ φ f
  have hvn : v < ks.length := lt_of_getElem?_eq_some hv
  have hfv : flex v = true := flex_of_row hv
  have hτ : τ.row v = ((sol flex φ).row v).subst (joinRen θ f) := (joinSol_eqv flex θ φ f).2 v
  have hlen := joinKs_length Γ ks φ τ B m
  have finj : ∀ a b, a < c' → b < c' → f a = f b → a = b := by
    intro a b ha hb e
    simp only [f, joinOut] at e
    split at e <;> split at e <;> omega
  -- the result kind at an unbound flexible row that `v` mentions, or `v` itself
  have kindAt : ∀ u, u < c' → flex u = true → φ.lookup u = none →
      (f u ∈ (τ.row v).rowFv ∧ (v ∈ φ.map (·.1)) ∨ u = v) →
      ∃ K', (joinKs Γ ks φ τ B m ++ Γ)[f u]? = some (.row K') ∧ K'.lv ≤ K.lv := by
    intro u hu hf hl hc
    have hns : f u ∉ φ.map fun e => joinOut ks.length Γ.length B e.1 := by
      intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      exact (lookup_eq_none_iff.mp hl) (List.mem_map.mpr ⟨x, hx, finj _ _ (fφ x hx).1 hu e⟩)
    have hbase : ∃ K₀, (List.replicate B (Kind2.row ⟨[], maxLv ks⟩) ++ ks)[f u]? = some (.row K₀) ∧
        (u = v → K₀ = K) ∧ f u < B + ks.length := by
      by_cases hun : u < ks.length
      · have hfu : f u = u + B := by
          simp only [f, joinOut]; rw [if_pos (show u < ks.length + Γ.length by omega)]
        obtain ⟨K₀, hK₀⟩ := flex_row hf hun
        refine ⟨K₀, ?_, fun e => ?_, by omega⟩
        · rw [hfu, List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel]
          exact hK₀
        · rw [e, hv] at hK₀; simpa using hK₀.symm
      · have hge : ks.length + Γ.length ≤ u := by simpa [flex, joinFlexOf, hun] using hf
        have hfu : f u = u - (ks.length + Γ.length) := by
          simp only [f, joinOut]; rw [if_neg (by omega)]
        refine ⟨⟨[], maxLv ks⟩, ?_, fun e => by omega, by omega⟩
        rw [hfu, List.getElem?_append_left (by simp only [List.length_replicate]; omega),
          List.getElem?_replicate, if_pos (by omega)]
    obtain ⟨K₀, hK₀, hown, hlt⟩ := hbase
    obtain ⟨K', h₁, -, -, h₂⟩ := joinKinds_row (lvOf := joinLvs ks φ τ)
      (sol := φ.map fun e => (Kind2.rowLabels ks[e.1]?, τ.row e.1)) (body := m.subst τ) hK₀ hns
    refine ⟨K', by rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]; exact h₁, ?_⟩
    rw [h₂]
    rcases hc with ⟨hc, hvb⟩ | rfl
    · obtain ⟨x, hx, ex⟩ := List.mem_map.mp hvb
      refine joinLv_le (m := K.lv) (t := τ.row v) (List.mem_map.mpr ⟨x, hx, ?_⟩) hc
      simp only [ex, hvn, ite_true, hv, Kind2.rowLv]
    · rw [← hown rfl]; exact joinLv_le_own
  show (τ.row v).LvLe _ _
  cases hl : φ.lookup v with
  | none =>
    have hsol : (sol flex φ).row v = .var v := sol_unbound hl
    rw [hτ, hsol]
    exact kindAt v (by omega) hfv hl (.inr rfl)
  | some b =>
    have hx : (v, b) ∈ φ := mem_of_lookup_eq_some hl
    have hvm : v ∈ φ.map (·.1) := List.mem_map.mpr ⟨_, hx, rfl⟩
    have lv₀ : (σ'.row v).LvLe Θ K.lv := by rw [hb.2 v (by omega)]; exact hlv v K hv
    have h := Sig2.LvLe_of_flatSort_eq (sol_flat (flex := flex) hφ (hφ _ hx).2.2)
      (show (Sig2.str (.tail (σ'.row v))).LvLe Θ K.lv from lv₀)
    rw [hτ]
    refine Tail2.LvLe_change (σ := σ') _ (fun u hu hsu => ?_)
      (show (((sol flex φ).row v).subst σ').LvLe Θ _ from h)
    obtain ⟨huc, hlu⟩ := sol_vars hI hk hφ fφ hcomp (show v < c' by omega) u hu
    show (Tail2.var (f u)).LvLe _ _
    cases hfu : flex u
    · -- a row of Γ
      obtain ⟨u', hu'⟩ := hrig u hfu
      rw [hu'] at hsu
      obtain ⟨K', hK', hle⟩ := hsu
      have hK := hrigK u u' K' hfu hu' hK'
      have hun : ks.length ≤ u := by
        refine Nat.le_of_not_lt fun hlt => ?_
        rw [hK, List.getElem?_append_left hlt] at hK'
        have : flex u = true := flex_of_row hK'
        rw [hfu] at this; cases this
      have hug : u < ks.length + Γ.length := by
        refine Nat.lt_of_not_le fun hge => ?_
        have : flex u = true := by simp [flex, joinFlexOf, hge]
        rw [hfu] at this; cases this
      have hfu' : f u = u + B := by simp only [f, joinOut]; rw [if_pos hug]
      refine ⟨K', ?_, hle⟩
      rw [hfu', List.getElem?_append_right (by rw [hlen]; omega), hlen, ← hK', hK,
        List.getElem?_append_right hun]
      congr 1; omega
    · refine kindAt u huc hfu hlu (.inl ⟨?_, hvm⟩)
      rw [hτ]
      exact Tail2.mem_rowFv_ren hu

end WitLv

/-- The level check, for a sharing lower bound (J4's hypotheses). -/
theorem joinLvOk_of_lower {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2} {m : Sig2} {o : MeetOut} {c c' : Nat} {φ : RBind} {P : List (Sig2 × Sig2)}
    {θ : Subst}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (fz : Z.WF (kZ ++ Γ)) (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ)
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hS : MeetSat o σ)
    (hsol : solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c'))
    (hθ : unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ) :
    let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
    JoinLvOk Γ (ks₂ ++ ks₁) φ
      (joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ (joinOut (ks₂ ++ ks₁).length Γ.length B))
      B m := by
  have hs := sharing_of_lower hkx hky hfx hfy hm hL hS
  obtain ⟨φ₂, P₂, c₂, hsol₂, hcc, σ', hb, hφ', fφ', -, -⟩ :=
    solveRows_complete hs.rig hs.fresh hs.roweqs hs.reqs
  rw [hsol] at hsol₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hsol₂
  obtain ⟨rfl, rfl, rfl⟩ := hsol₂
  obtain ⟨hI, hk⟩ := solveRows_bindInv hs.rig hs.fresh hs.roweqs hs.reqs hsol
  have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
  have rigLt : ∀ u, joinFlexOf (ks₂ ++ ks₁) Γ.length u = false → u < c := fun u hu => by
    refine Nat.lt_of_not_le fun hge => ?_
    have : joinFlexOf (ks₂ ++ ks₁) Γ.length u = true := by
      simp only [joinFlexOf, Bool.or_eq_true, decide_eq_true_eq]; exact .inr (by omega)
    rw [hu] at this; cases this
  exact joinLvOk_of_image hc0 hcc hb hφ' fφ' hI hk hL.lv (hs.rig.below hb hs.fresh).var
    (fun u u' L hu e hL' => by rw [hb.2 u (rigLt u hu)] at e; exact hL.fits.2 u u' L hu e hL')
    (fun x hx q hq w hw =>
      Nat.lt_of_lt_of_le (joinComp_lt hkx hky hm hsol x hx q hq w hw) (by omega))

/-! ## J4 2b -/

/-- **J4 2b, principality.** Let the operands `∃ks₁. {r₁}` and `∃ks₂. {r₂}` be well-kinded and
well-formed, and let σ instantiate them so that the well-formed `Z` is below both
(`LowerUnder`) and satisfy the meet's constraints (`MeetSat`): `∃kZ. Z` is a sharing lower
bound. Then, whenever the join is defined, `∃kZ. Z` is below it. -/
theorem joinFlex_J4_principal {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2} {m : Sig2} {o : MeetOut} {c : Nat} {J : ASig2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (fz : Z.WF (kZ ++ Γ)) (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ)
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hS : MeetSat o σ) (hJ : ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ = some J) :
    ASub2 Γ (.ex kZ Z) J := by
  have hs := sharing_of_lower hkx hky hfx hfy hm hL hS
  obtain ⟨φ, P, c', θ, hsol, hθ, -, -⟩ := joinFlex_sharing hs (Sig2.meetB_obls _ _ _ _ _ _ hm)
  -- the join's result
  let ks := ks₂ ++ ks₁
  let n := ks.length
  let g := Γ.length
  let B := c' - (n + g)
  let τ := joinSol (joinFlexOf ks g) θ φ (joinOut n g B)
  have e : ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ =
      if (o.checks ++ P).all (fun p => (p.1.subst τ).nf = (p.2.subst τ).nf) &&
          o.obls.all (oblB τ) then
        (if joinLacksOk Γ ks₁ ks₂ φ τ m B then
          (if ((ASig2.ex (joinKs Γ ks φ τ B m) (m.subst τ)).nf).wfB Γ then
            some (ASig2.ex (joinKs Γ ks φ τ B m) (m.subst τ)).nf
          else none)
        else none)
      else none := by
    simp only [ASig2.joinFlex]
    rw [show (fun k => (decide (k < (ks₂ ++ ks₁).length) && Kind2.isRowO (ks₂ ++ ks₁)[k]?) ||
        decide ((ks₂ ++ ks₁).length + Γ.length ≤ k)) = joinFlexOf (ks₂ ++ ks₁) Γ.length from rfl,
      hm]
    simp only [hsol, hθ]
    rfl
  have hJ' : J = (ASig2.ex (joinKs Γ ks φ τ B m) (m.subst τ)).nf := by
    rw [e] at hJ
    split at hJ
    · split at hJ
      · split at hJ
        · exact (Option.some.inj hJ).symm
        · cases hJ
      · cases hJ
    · cases hJ
  -- the operands in the solver's context, instantiated by σ
  let Θ := kZ ++ Γ
  have wk₁ := Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx
  have wk₂ := Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky
  have w₁ := Sig2.WF_subst hL.ok _ wk₁ (Sig2.WF_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hfx)
  have w₂ := Sig2.WF_subst hL.ok _ wk₂ (Sig2.WF_rename (joinRight_renOk ks₁ ks₂ Γ) _ hfy)
  have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
  obtain ⟨σ', hb, hφ', fφ', hcc, hfs, htr, hsub⟩ :=
    body_below (Γ' := ks ++ Γ) (Θ := Θ) (by simp; omega) wk₁ wk₂
      (Sig2.lnd_of_wf _ w₁) (Sig2.lnd_of_wf _ w₂) hs (fun x hx => hS.reqs x hx)
      (fun j a b => hL.rowΓ j a b) hc0 hm fz hL.low₁ hL.low₂ hsol hθ
  -- the meet is well-formed under σ
  have hmw : (m.subst σ).WF Θ := by
    refine Sig2.meetB_wf hs.rig.var (fun k j L hk hj hl => ?_) _ _ _ _ _ _ hm
      (fun x hx => hS.reqs x hx) w₁ w₂
    obtain ⟨L', hk', hs'⟩ := hl
    obtain ⟨k', hk'', e'⟩ := hL.rigidCtx.var k L' hk hk'
    rw [hj, Tail2.var.injEq] at hk''; subst hk''
    exact ⟨L', e'.trans hk', hs'⟩
  -- its variables are below the counter
  let Γ'' := ks ++ Γ ++ List.replicate (c - (n + g)) (Kind2.row ⟨[], 0⟩)
  have hΓ'' : Γ''.length = c := by
    have h' := hc0; simp only [List.length_append] at h'; simp [Γ'', ks, n, g]; omega
  have mwk : m.WK Γ'' := Sig2.meetB_wk _ _ _ _ _ _ hm Γ'' (fun j a b => ⟨⟨[], 0⟩, by
      have a' : (ks ++ Γ).length ≤ j := by simp only [ks, List.length_append] at a ⊢; omega
      simp only [Γ'']
      rw [List.getElem?_append_right a', List.getElem?_replicate,
        if_pos (by simp only [ks, n, g, List.length_append] at a' b ⊢; omega)]⟩)
    (Sig2.WK_rename ((joinLeft_renOk ks₁ ks₂ Γ).ext _) _ hkx)
    (Sig2.WK_rename ((joinRight_renOk ks₁ ks₂ Γ).ext _) _ hky)
  have hbody := Sig2.WF_of_flatSort_eq
    (htr m (fun i hi => hΓ'' ▸ tyFv_lt_of_wk mwk i hi) (fun j hj => hΓ'' ▸ (Sig2.fv_lt mwk).2 j hj)
      (Sig2.lnd_of_wf _ hmw)) hmw
  obtain ⟨hI, hk⟩ := solveRows_bindInv hs.rig hs.fresh hs.roweqs hs.reqs hsol
  have fits := joinWit_fits (Γ := Γ) (ks := ks) (kz := kZ.length) (m := m) (θ := θ) hc0 hcc hb hφ'
    fφ' hfs hI hk hL.fits.1 hmw (fun j a b => Sig2.meetB_occ _ _ _ _ _ _ hm j a b) hbody
  -- the witnesses' levels
  have hcomp : ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < c' := fun x hx q hq w hw =>
    Nat.lt_of_lt_of_le (joinComp_lt hkx hky hm hsol x hx q hq w hw) (by omega)
  have lvs := joinWit_lv (Γ := Γ) (ks := ks) (m := m) (θ := θ) hc0 hcc hb hφ' fφ' hfs hI hk
    hL.lv (hL.meet_lv hkx hky hm hS) hcomp
  -- assemble
  rw [hJ']
  refine ASub2.trans ?_ (ASig2.nf_eqv _ Γ).1
  obtain ⟨h, sh⟩ := hsub
  have hlen := joinKs_length Γ ks φ τ B m
  refine ⟨h + 1, .ex (fun p => σ'.ty (joinIn n g B p)) (fun p => σ'.row (joinIn n g B p))
    (fun i hi L hL' => ?_) ?_⟩
  · have := fits i hi L hL'
    have lv := lvs i hi L hL'
    rw [hlen] at hi
    simp only [Subst2.inst, show i < c' - (ks.length + Γ.length) + ks.length from hi,
      ite_true] at this
    exact ⟨this, lv⟩
  · rw [hlen]; exact sh

/-- **J4 2b definedness** (spec J4): for well-formed operands whose row binders are rooted and a
sharing lower bound, the meet is defined, and the join is defined exactly when the shared
components agree by normal form. The join's well-formedness check (user decision 2026-12-17)
always passes here (`joinResult_wfB`), and so does its level check (`joinLvOk_of_lower`): a sharing
lower bound instantiates the operands' rows within their levels. -/
theorem joinFlex_J4_defined {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (hrt₁ : (Sig2.str r₁).RootsAll ks₁) (hrt₂ : (Sig2.str r₂).RootsAll ks₂)
    (fz : Z.WF (kZ ++ Γ)) (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ) :
    ∃ m o c, Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
        ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
        ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c) ∧
      (MeetSat o σ →
        ∃ φ P c' θ, solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c') ∧
          unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ ∧
          let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
          let τ := joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ
            (joinOut (ks₂ ++ ks₁).length Γ.length B)
          ((ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂).isSome ↔ ∀ p ∈ o.checks ++ P, NfEq τ p)) := by
  obtain ⟨m, o, c, hm, h⟩ := joinFlex_J4_defined_wf hkx hky hfx hfy fz hL
  refine ⟨m, o, c, hm, fun hS => ?_⟩
  obtain ⟨φ, P, c', θ, hsol, hθ, hiff⟩ := h hS
  exact ⟨φ, P, c', θ, hsol, hθ, hiff.trans ⟨fun h => h.1, fun h =>
    ⟨h, joinLvOk_of_lower hkx hky hfx hfy fz hL hm hS hsol hθ,
      joinResult_wfB hkx hky hfx hfy hrt₁ hrt₂ fz hL hm hS hsol hθ h⟩⟩⟩

end RowModules
