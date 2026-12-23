import RowModules.Join2bAssemble
import RowModules.LevelLemmas

/-!
# Lacks constraints of the 2b join (J4 2b, step d)

Below a sharing σ whose row witnesses fit their constraints, the join's lacks check passes
(`joinLacksOk_of_sharing`). An operand's row witness, under the join's substitution, is
* unbound: a row variable of the result whose kind keeps the binder's constraint;
* bound to a row ending in a flexible row: `joinKinds` gives that row the constraint and the
  labels of every binding resolving to it;
* bound to a row ending in a rigid row of Γ: σ factors through the solution, so the labels are
  among σ's and σ's tail is that rigid row; σ's witness fits, so Γ's constraint covers them.
-/

namespace RowModules

/-! ## Row renamings keep labels -/

theorem Tail2.subst_rowRen_fields {τ : Subst2} {g : Nat → Nat} (hτ : RowRen τ g) (X : Tail2) :
    (X.subst τ).fields = X.fields.map (fun p => (p.1, p.2.subst τ)) := by
  rw [Tail2.subst_fields]
  cases X.tailVar with
  | none => simp
  | some k => simp [hτ k, Tail2.fields]

theorem Tail2.subst_rowRen_labels {τ : Subst2} {g : Nat → Nat} (hτ : RowRen τ g) (X : Tail2) :
    (X.subst τ).labels = X.labels := by
  simp [Tail2.labels, Tail2.subst_rowRen_fields hτ]

theorem Tail2.subst_rowRen_tailVar {τ : Subst2} {g : Nat → Nat} (hτ : RowRen τ g) (X : Tail2) :
    (X.subst τ).tailVar = X.tailVar.map g := by
  rw [Tail2.subst_tailVar]
  cases X.tailVar with
  | none => rfl
  | some k => simp [hτ k, Tail2.tailVar]

/-! ## The kinds of the result -/

theorem joinKinds_row {ks : List Kind2} {solved : List Nat} {sol : List (List Label × Tail2)}
    {lvOf : Nat → Nat → Nat} {body : Sig2} {i : Nat} {L : RowK} (h : ks[i]? = some (.row L))
    (hi : i ∉ solved) :
    ∃ L' : RowK, (joinKinds ks solved sol lvOf body)[i]? = some (.row L') ∧
      (∀ l ∈ L.lacks, l ∈ L'.lacks) ∧
      (∀ L'' t, (L'', t) ∈ sol → t.tailVar = some i → ∀ l ∈ L'' ++ t.labels, l ∈ L'.lacks) ∧
      L'.lv = lvOf i L.lv := by
  refine ⟨_, by simp [joinKinds, List.getElem?_mapIdx, h, hi]; rfl, fun l hl => ?_, ?_, rfl⟩
  · simp [List.mem_eraseDups, hl]
  · intro L'' t hm ht l hl
    simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    exact .inr (.inl ⟨(L'', t), hm, by simp [ht, hl]⟩)

/-! ## The solution's rows, against a sharing σ -/

theorem sortF_labels_perm (fs : List (Label × Sig2)) :
    ((sortF (viewL fs)).map Prod.fst).Perm (fs.map Prod.fst) := by
  rw [← labels_viewL fs]; exact (sortF_perm _).map _

/-- A bound row's solution has labels among σ's, none repeated, and σ's tail is the image of
its tail. -/
theorem sol_vs_sharing {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {v : Nat} (hφ : Resp σ φ)
    (hv : NdI σ ([], some v)) :
    (∀ l ∈ ((sol flex φ).row v).labels, l ∈ (σ.row v).labels) ∧
      ((sol flex φ).row v).labels.Nodup ∧
      ∀ u, ((sol flex φ).row v).tailVar = some u → (σ.row v).tailVar = (σ.row u).tailVar := by
  have hA : SortAgree σ ((sol flex φ).comp σ) :=
    rowsSubst_sortAgree (fun _ => rfl) (RBind.rows_agree hφ)
  have hv' : NdI σ (fr (Row2.tail (.var v))) := hv
  have e := Sig2.flatSort_congr hA (.str (.tail (.var v))) (Row2.lnd_of_ndI hv')
  simp only [Sig2.subst, Row2.subst, Tail2.subst, Subst2.comp, Sig2.flatSort_str] at e
  obtain ⟨e₁, e₂⟩ := Row2.ofFlat_inj (Sig2.str.inj e)
  simp only [Row2.fsFields, Row2.tailVar, Tail2.fsFields_eq] at e₁ e₂
  have perm : ((σ.row v).fields.map Prod.fst).Perm
      ((((sol flex φ).row v).subst σ).fields.map Prod.fst) :=
    (sortF_labels_perm _).symm.trans (by rw [e₁]; exact sortF_labels_perm _)
  have hsub := Tail2.subst_fields σ ((sol flex φ).row v)
  have nd₀ : ((σ.row v).fields.map Prod.fst).Nodup := by
    have := hv.1; rw [flatI_var] at this; exact this
  have nd₁ := perm.nodup_iff.mp nd₀
  rw [hsub, List.map_append, List.map_map] at nd₁ perm
  refine ⟨fun l hl => ?_, ?_, fun u hu => ?_⟩
  · simp only [Tail2.labels] at hl ⊢
    refine perm.symm.mem_iff.mp (List.mem_append_left _ ?_)
    simpa [Function.comp_def] using hl
  · simpa [Tail2.labels, Function.comp_def] using (List.nodup_append.mp nd₁).1
  · rw [e₂, Tail2.subst_tailVar, hu]; rfl

/-! ## Each operand's row witness fits -/

section Fit

variable {Γ Δ : Ctx2} {ks : List Kind2} {φ : RBind} {θ : Subst} {c' : Nat} {σ : Subst2} {m : Sig2}

/-- The join's result kinds, as `joinFlex` builds them (prefix `fresh(B) ++ ks`). -/
def joinKs (Γ : Ctx2) (ks : List Kind2) (φ : RBind) (τ : Subst2) (B : Nat) (m : Sig2) : List Kind2 :=
  joinKinds (List.replicate B (.row ⟨[], maxLv ks⟩) ++ ks) (φ.map fun e => joinOut ks.length Γ.length B e.1)
    (φ.map fun e => (Kind2.rowLabels ks[e.1]?, τ.row e.1)) (joinLvs ks φ τ) (m.subst τ)

theorem joinKs_length (Γ : Ctx2) (ks : List Kind2) (φ : RBind) (τ : Subst2) (B : Nat) (m : Sig2) :
    (joinKs Γ ks φ τ B m).length = B + ks.length := by
  simp [joinKs, joinKinds, List.length_mapIdx]

/-- **An operand's row witness fits its constraint in the result**, below a sharing σ whose
witnesses fit (in the lower bound's context Δ) and which keeps Γ's rows as Γ's. -/
theorem witness_fits (hI : BindInv φ) (hk : ∀ x ∈ φ, joinFlexOf ks Γ.length x.1 = true)
    (hφ : Resp σ φ) (fφ : FreshB c' φ) (hc : ks.length + Γ.length ≤ c')
    (hfit : ∀ v L, ks[v]? = some (.row L) → (σ.row v).Fits Δ L.lacks)
    (hrigV : ∀ u, joinFlexOf ks Γ.length u = false → ∃ u', σ.row u = .var u')
    (hrigK : ∀ u u' L, joinFlexOf ks Γ.length u = false → σ.row u = .var u' →
      Δ[u']? = some (.row L) → Δ[u']? = (ks ++ Γ)[u]?)
    {v : Nat} {L : RowK} (hv : ks[v]? = some (.row L)) :
    let B := c' - (ks.length + Γ.length)
    let τ := joinSol (joinFlexOf ks Γ.length) θ φ (joinOut ks.length Γ.length B)
    (τ.row v).fitsB (joinKs Γ ks φ τ B m ++ Γ) L.lacks = true := by
  intro B τ
  let flex := joinFlexOf ks Γ.length
  let f := joinOut ks.length Γ.length B
  have hvn : v < ks.length := lt_of_getElem?_eq_some hv
  have hfv : flex v = true := by
    simp [flex, joinFlexOf, hvn, Kind2.isRowO]
    rw [List.getElem?_eq_getElem hvn] at hv; simp at hv; simp [hv]
  have hτv : τ.row v = ((sol flex φ).row v).subst (joinRen θ f) := (joinSol_eqv flex θ φ f).2 v
  have keys : ∀ x ∈ φ, x.1 < c' := fun x hx => (fφ x hx).1
  have hlen := joinKs_length Γ ks φ τ B m
  -- `f` is injective below `c'`
  have finj : ∀ a b, a < c' → b < c' → f a = f b → a = b := by
    intro a b ha hb e
    simp only [f, joinOut] at e
    split at e <;> split at e <;> omega
  have notSolved : ∀ u, u < c' → φ.lookup u = none →
      f u ∉ φ.map fun e => joinOut ks.length Γ.length B e.1 := by
    intro u hu hl hm
    obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
    have := finj _ _ (keys x hx) hu e
    exact (lookup_eq_none_iff.mp hl) (List.mem_map.mpr ⟨x, hx, this⟩)
  -- kinds of the result at a flexible unbound row
  have kindAt : ∀ u, u < c' → flex u = true → φ.lookup u = none →
      ∃ L', (joinKs Γ ks φ τ B m ++ Γ)[f u]? = some (.row L') ∧
        (∀ l ∈ Kind2.rowLabels ks[u]?, l ∈ L'.lacks) ∧
        ∀ e ∈ φ, (τ.row e.1).tailVar = some (f u) →
          ∀ l ∈ Kind2.rowLabels ks[e.1]? ++ (τ.row e.1).labels, l ∈ L'.lacks := by
    intro u hu hf hl
    have hB : B = c' - (ks.length + Γ.length) := rfl
    have hk' : ∃ K, (List.replicate B (Kind2.row ⟨[], maxLv ks⟩) ++ ks)[f u]? = some (.row K) ∧
        Kind2.rowLabels ks[u]? = K.lacks ∧ f u < B + ks.length := by
      by_cases hun : u < ks.length
      · have hfu : f u = u + B := by
          simp only [f, joinOut]; rw [if_pos (show u < ks.length + Γ.length by omega)]
        have hku : Kind2.isRowO ks[u]? = true := by
          simp only [flex, joinFlexOf, hun, decide_true, Bool.true_and] at hf
          rcases Bool.or_eq_true_iff.mp hf with h | h
          · exact h
          · simp at h; omega
        rw [List.getElem?_eq_getElem hun] at hku ⊢
        cases hK : ks[u] with
        | ty => rw [hK] at hku; simp [Kind2.isRowO] at hku
        | row K =>
          refine ⟨K, ?_, by simp [Kind2.rowLabels], by omega⟩
          rw [hfu, List.getElem?_append_right (by simp), List.length_replicate,
            Nat.add_sub_cancel, List.getElem?_eq_getElem hun, hK]
      · have hge : ks.length + Γ.length ≤ u := by
          simpa [flex, joinFlexOf, hun] using hf
        have hfu : f u = u - (ks.length + Γ.length) := by
          simp only [f, joinOut]; rw [if_neg (by omega)]
        refine ⟨⟨[], maxLv ks⟩, ?_, by simp [List.getElem?_eq_none (show ks.length ≤ u by omega), Kind2.rowLabels],
          by omega⟩
        rw [hfu, List.getElem?_append_left (by simp only [List.length_replicate]; omega),
          List.getElem?_replicate, if_pos (by omega)]
    obtain ⟨K, hK, hKl, hlt⟩ := hk'
    obtain ⟨L', h₁, h₂, h₃, -⟩ := joinKinds_row (lvOf := joinLvs ks φ τ) (sol := φ.map fun e => (Kind2.rowLabels ks[e.1]?, τ.row e.1))
      (body := m.subst τ) hK (notSolved u hu hl)
    refine ⟨L', ?_, fun l hl' => h₂ l (hKl ▸ hl'), fun e he ht l hl' => h₃ _ _
      (List.mem_map.mpr ⟨e, he, rfl⟩) ht l hl'⟩
    rw [List.getElem?_append_left (by rw [hlen]; exact hlt)]
    exact h₁
  have hτlab : (τ.row v).labels = ((sol flex φ).row v).labels := by
    rw [hτv]; exact Tail2.subst_rowRen_labels (joinRen_rowRen θ f) _
  have hτtail : (τ.row v).tailVar = ((sol flex φ).row v).tailVar.map f := by
    rw [hτv]; exact Tail2.subst_rowRen_tailVar (joinRen_rowRen θ f) _
  have hLv : Kind2.rowLabels ks[v]? = L.lacks := by simp [hv, Kind2.rowLabels]
  cases hl : φ.lookup v with
  | none =>
    obtain ⟨L', hk, hL, -⟩ := kindAt v (by omega) hfv hl
    have hsol : (sol flex φ).row v = .var v := sol_unbound hl
    rw [hsol] at hτlab hτtail
    apply Tail2.fitsB_complete
    refine ⟨by rw [hτlab]; simp [Tail2.labels, Tail2.fields],
      by rw [hτlab]; simp [Tail2.labels, Tail2.fields],
      by rw [hτlab]; simp [Tail2.labels, Tail2.fields], fun k hk' => ?_⟩
    simp only [hτtail, Tail2.tailVar, Option.map_some, Option.some.injEq] at hk'
    subst hk'
    exact ⟨⟨L', hk, fun l h => hL l (hLv ▸ h)⟩, ⟨L', hk, by rw [hτlab]; simp [Tail2.labels, Tail2.fields]⟩⟩
  | some b =>
    have hx : (v, b) ∈ φ := mem_of_lookup_eq_some hl
    have nd : NdI σ ([], some v) := (hφ _ hx).2.2
    obtain ⟨hsub, hnd, htl⟩ := sol_vs_sharing (flex := flex) hφ nd
    have F := hfit v L hv
    apply Tail2.fitsB_complete
    refine ⟨hτlab ▸ hnd, fun h => F.2.1 (hsub _ (hτlab ▸ h)),
      fun l h => F.2.2.1 l (hsub _ (hτlab ▸ h)), fun k hk' => ?_⟩
    rw [hτtail] at hk'
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hk'
    -- `u` is the unbound end of `v`'s resolution, below `c'`
    have tu : (φ.resolve [] (some v)).2 = some u := by
      rw [← (sol_tail (flex := flex) hI hk hφ (some v)).2]; exact hu
    have hlu : φ.lookup u = none := resolve_unb hI ([], some v) u tu
    have huc : u < c' := (resolveR_fresh fφ _ [] (some v)
      ⟨fun _ h => by simp at h, fun j hj => by
        simp only [Option.mem_def, Option.some.injEq] at hj; subst hj; omega⟩).2 u tu
    cases hfu : flex u
    · -- a rigid tail: Γ's row, through σ
      obtain ⟨u', hu'⟩ := hrigV u hfu
      have tσ : (σ.row v).tailVar = some u' := by rw [htl u hu, hu']; rfl
      obtain ⟨⟨L₁, h₁, s₁⟩, ⟨L₂, h₂, s₂⟩⟩ := F.2.2.2 u' tσ
      have hK := hrigK u u' L₁ hfu hu' h₁
      have hun : ks.length ≤ u := by
        refine Nat.le_of_not_lt fun hlt => ?_
        rw [hK, List.getElem?_append_left hlt] at h₁
        have e : ks[u] = .row L₁ := by simpa [List.getElem?_eq_getElem hlt] using h₁
        have : flex u = true := by simp [flex, joinFlexOf, hlt, e, Kind2.isRowO]
        rw [hfu] at this; cases this
      have hug : u < ks.length + Γ.length := by
        refine Nat.lt_of_not_le fun hge => ?_
        have : flex u = true := by simp [flex, joinFlexOf, hge]
        rw [hfu] at this; cases this
      have hfu' : f u = u + B := by
        simp only [f, joinOut]; rw [if_pos hug]
      have e : (joinKs Γ ks φ τ B m ++ Γ)[f u]? = Δ[u']? := by
        rw [hK, hfu', List.getElem?_append_right (by omega), hlen,
          List.getElem?_append_right hun]
        congr 1; omega
      exact ⟨⟨L₁, e ▸ h₁, s₁⟩, ⟨L₂, e ▸ h₂, fun l h => s₂ l (hsub _ (hτlab ▸ h))⟩⟩
    · -- a flexible tail: the result kind inherits from `v`'s binding
      obtain ⟨L', hk₁, -, hL₂⟩ := kindAt u huc hfu hlu
      have ht : (τ.row (v, b).1).tailVar = some (f u) := by rw [hτtail, hu]; rfl
      exact ⟨⟨L', hk₁, fun l h => hL₂ _ hx ht l (List.mem_append_left _ (hLv ▸ h))⟩,
        ⟨L', hk₁, fun l h => hL₂ _ hx ht l (List.mem_append_right _ h)⟩⟩

end Fit

/-- The operands' row witnesses respect their levels in the result: the join's level check. -/
def JoinLvOk (Γ : Ctx2) (ks : List Kind2) (φ : RBind) (τ : Subst2) (B : Nat) (m : Sig2) : Prop :=
  ∀ v L, ks[v]? = some (.row L) → (τ.row v).LvLe (joinKs Γ ks φ τ B m ++ Γ) L.lv

/-- The check passes once every operand row witness fits and respects its level. -/
theorem joinLacksOk_of_fits {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {φ : RBind} {τ : Subst2} {m : Sig2}
    {B : Nat} (h : ∀ v L, (ks₂ ++ ks₁)[v]? = some (.row L) →
      (τ.row v).fitsB (joinKs Γ (ks₂ ++ ks₁) φ τ B m ++ Γ) L.lacks = true)
    (hlv : JoinLvOk Γ (ks₂ ++ ks₁) φ τ B m) :
    joinLacksOk Γ ks₁ ks₂ φ τ m B = true := by
  have h' : ∀ v L, (ks₂ ++ ks₁)[v]? = some (.row L) →
      (τ.row v).fitsKB (joinKs Γ (ks₂ ++ ks₁) φ τ B m ++ Γ) L = true := fun v L hv => by
    simp only [Tail2.fitsKB, Bool.and_eq_true]
    exact ⟨h v L hv, (Tail2.lvLeB_iff _).mpr (hlv v L hv)⟩
  simp only [joinLacksOk, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun i hi => ?_, List.all_eq_true.mpr fun i hi => ?_⟩
  · cases hk : ks₁[i]? with
    | none => rfl
    | some k =>
      cases k with
      | ty => rfl
      | row L =>
        simp only
        have e : (ks₂ ++ ks₁)[joinLeft ks₂.length i]? = some (.row L) := by
          simp only [joinLeft]
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hk
        exact h' _ L e
  · have hi' : i < ks₂.length := List.mem_range.mp hi
    cases hk : ks₂[i]? with
    | none => rfl
    | some k =>
      cases k with
      | ty => rfl
      | row L =>
        simp only
        have e : (ks₂ ++ ks₁)[joinRight ks₁.length ks₂.length i]? = some (.row L) := by
          simp only [joinRight, hi', ite_true]
          rw [List.getElem?_append_left hi']; exact hk
        exact h' _ L e

/-- The check includes the level check. -/
theorem JoinLvOk.of_check {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {φ : RBind} {τ : Subst2} {m : Sig2}
    {B : Nat} (h : joinLacksOk Γ ks₁ ks₂ φ τ m B = true) :
    JoinLvOk Γ (ks₂ ++ ks₁) φ τ B m := by
  simp only [joinLacksOk, Bool.and_eq_true] at h
  have h₁ := witFitsB_sound h.1
  have h₂ := witFitsB_sound h.2
  intro v L hv
  have hvn := lt_of_getElem?_eq_some hv
  by_cases hi : v < ks₂.length
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.some.injEq] at hv
    have := (h₂ v hi L hv).2
    simp only [joinRight, hi, ite_true] at this
    exact this
  · have hv₁ : v - ks₂.length < ks₁.length := by simp at hvn; omega
    rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem hv₁,
      Option.some.injEq] at hv
    have := (h₁ _ hv₁ L hv).2
    simp only [joinLeft, Nat.sub_add_cancel (Nat.le_of_not_lt hi)] at this
    exact this

/-! ## The meet's fresh counter only grows -/

theorem meetTail_mono {Γ : Ctx2} {flex : Nat → Bool} {c c' : Nat} {K₁ K₂ : List Label}
    {k₁ k₂ : List (Label × Sig2)} {t₁ t₂ t : Option Nat}
    {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (h : meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some (t, A, c')) : c ≤ c' := by
  cases t₁ <;> cases t₂ <;> simp only [meetTail] at h <;> revert h <;> repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; omega)

mutual
  theorem Sig2.meetB_mono {Γ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → c ≤ c'
    | c, .str r₁, .str r₂, m, o, c', h => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          have := Row2.meetLB_mono c r₁ r₂ fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            have := meetTail_mono ht
            omega
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h | c, .typ _, .typ _, m, o, c', h
    | c, .sig _, .sig _, m, o, c', h | c, .rcomp _, .rcomp _, m, o, c', h
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h; omega
    | c, .val _, .typ _, _, _, _, h | c, .val _, .str _, _, _, _, h | c, .val _, .sig _, _, _, _, h
    | c, .val _, .rcomp _, _, _, _, h | c, .val _, .fct _ _ _, _, _, _, h
    | c, .typ _, .val _, _, _, _, h | c, .typ _, .str _, _, _, _, h | c, .typ _, .sig _, _, _, _, h
    | c, .typ _, .rcomp _, _, _, _, h | c, .typ _, .fct _ _ _, _, _, _, h
    | c, .str _, .val _, _, _, _, h | c, .str _, .typ _, _, _, _, h | c, .str _, .sig _, _, _, _, h
    | c, .str _, .rcomp _, _, _, _, h | c, .str _, .fct _ _ _, _, _, _, h
    | c, .sig _, .val _, _, _, _, h | c, .sig _, .typ _, _, _, _, h | c, .sig _, .str _, _, _, _, h
    | c, .sig _, .rcomp _, _, _, _, h | c, .sig _, .fct _ _ _, _, _, _, h
    | c, .rcomp _, .val _, _, _, _, h | c, .rcomp _, .typ _, _, _, _, h
    | c, .rcomp _, .str _, _, _, _, h | c, .rcomp _, .sig _, _, _, _, h
    | c, .rcomp _, .fct _ _ _, _, _, _, h
    | c, .fct _ _ _, .val _, _, _, _, h | c, .fct _ _ _, .typ _, _, _, _, h
    | c, .fct _ _ _, .str _, _, _, _, h | c, .fct _ _ _, .sig _, _, _, _, h
    | c, .fct _ _ _, .rcomp _, _, _, _, h => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_mono {Γ : Ctx2} {flex : Nat → Bool} :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') → c ≤ c'
    | c, .nil, _, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h; omega
    | c, .cons l s r, r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          have := Row2.meetLB_mono c r r₂ m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
          · rename_i s' _
            split at h
            · rename_i ms o' c₂ hms
              have := Sig2.meetB_mono c₁ s s' ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
            · cases h
    | c, .tail (.var _), _, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h; omega
    | c, .tail (.nest r), r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_mono c r r₂ fs o c' h
end

/-! ## Definedness without the lacks condition -/

/-- **J4 2b, definedness** (weakened as J3 in 2a, user decision 2026-12-16): below a sharing σ
whose row witnesses fit their constraints in the lower bound's context Δ and which sends Γ's
rows to Δ's row variables of the same kind, the meet's output gives a solver run and a type
unification that succeed, and the join is defined exactly when the shared components (the
meet's checks and the solver's pairs) agree by normal form, the operands' rows respect their
levels in the result (`JoinLvOk`), and the result is well-formed (the
join checks it, user decision 2026-12-17; that the check always passes here is not yet proved). -/
theorem joinFlex_defined_full {Γ Δ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {m : Sig2}
    {o : MeetOut} {c k : Nat} {σ : Subst2}
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hs : Sharing (joinFlexOf (ks₂ ++ ks₁) Γ.length) c (ks₂ ++ ks₁).length k o σ)
    (hfit : ∀ v L, (ks₂ ++ ks₁)[v]? = some (.row L) → (σ.row v).Fits Δ L.lacks)
    (hrigK : ∀ u u' L, joinFlexOf (ks₂ ++ ks₁) Γ.length u = false → σ.row u = .var u' →
      Δ[u']? = some (.row L) → Δ[u']? = (ks₂ ++ ks₁ ++ Γ)[u]?) :
    ∃ φ P c' θ, solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c') ∧
      unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ ∧
      let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
      let τ := joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ (joinOut (ks₂ ++ ks₁).length Γ.length B)
      ((ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂).isSome ↔
        (∀ p ∈ o.checks ++ P, NfEq τ p) ∧ JoinLvOk Γ (ks₂ ++ ks₁) φ τ B m ∧
          (joinResult Γ ks₁ ks₂ φ τ m B).wfB Γ = true) := by
  obtain ⟨φ, P, c', θ, hsol, hθ, hiff⟩ := joinFlex_defined hm hs
  refine ⟨φ, P, c', θ, hsol, hθ, ?_⟩
  intro B τ
  obtain ⟨φ₂, P₂, c₂, hsol₂, hc₂, σ', hb, hφ', fφ', -, -⟩ :=
    solveRows_complete hs.rig hs.fresh hs.roweqs hs.reqs
  rw [hsol] at hsol₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hsol₂
  obtain ⟨rfl, rfl, rfl⟩ := hsol₂
  obtain ⟨hI, hk⟩ := solveRows_bindInv hs.rig hs.fresh hs.roweqs hs.reqs hsol
  have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
  have rig' := hs.rig.below hb hs.fresh
  have rigLt : ∀ u, joinFlexOf (ks₂ ++ ks₁) Γ.length u = false → u < c := fun u hu => by
    refine Nat.lt_of_not_le fun hge => ?_
    have : joinFlexOf (ks₂ ++ ks₁) Γ.length u = true := by
      simp only [joinFlexOf, Bool.or_eq_true, decide_eq_true_eq]; exact .inr (by omega)
    rw [hu] at this; cases this
  have fits : ∀ v L, (ks₂ ++ ks₁)[v]? = some (.row L) →
      (τ.row v).fitsB (joinKs Γ (ks₂ ++ ks₁) φ τ B m ++ Γ) L.lacks = true := fun v L hv =>
    witness_fits (θ := θ) (m := m) (Δ := Δ) hI hk hφ' fφ' (by omega)
      (fun v L hv => by
        have hvn := lt_of_getElem?_eq_some hv
        rw [hb.2 v (by omega)]; exact hfit v L hv)
      rig'.var
      (fun u u' L hu e hL => by rw [hb.2 u (rigLt u hu)] at e; exact hrigK u u' L hu e hL) hv
  exact hiff.trans ⟨fun h => ⟨h.1, .of_check h.2.1, h.2.2⟩,
    fun h => ⟨h.1, joinLacksOk_of_fits fits h.2.1, h.2.2⟩⟩

end RowModules
