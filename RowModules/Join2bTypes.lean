import RowModules.Join2bRemy
import RowModules.Join2Glb

/-!
# The solver's type equations hold under a sharing σ (J4 2b, step b)

The solver turns each pair of components with equal flat views (other than rows) into the
equations `structEqs 0 a.flatSort b.flatSort`. This file proves that σ solves them
(`GenOk.holds`): flat-sorting keeps "no repeated label" (`Sig2.lnd_flatSort`), commutes with
substitution up to flat-sorting (`Sig2.flatSort_subst_flatSort`), and `structEqs` of two
signatures holds under any σ that gives them equal flat-sorted forms (`Sig2.structEqs_flat`).
-/

namespace RowModules

/-! ## Sorting -/

theorem sortF_eq_of_perm {l l' : List (Label × Sig2)} (h : l.Perm l') (hn : (l.map Prod.fst).Nodup) :
    sortF l = sortF l' := by
  have n₁ : ((sortF l).map Prod.fst).Nodup := ((sortF_perm l).map Prod.fst).nodup_iff.mpr hn
  have n₂ : ((sortF l').map Prod.fst).Nodup :=
    ((sortF_perm l').map Prod.fst).nodup_iff.mpr ((h.map Prod.fst).nodup_iff.mp hn)
  exact List.eq_of_pairwise_lt Prod.fst (SortedF.strict (sortF_sorted l) n₁)
    (SortedF.strict (sortF_sorted l') n₂) fun x => by
      rw [(sortF_perm l).mem_iff, (sortF_perm l').mem_iff, h.mem_iff]

theorem Row2.allRowsF_ofFlat : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).allRowsF = fs.flatMap fun p => p.2.allRows
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by
      simp [Row2.ofFlat, Row2.allRowsF, Row2.allRowsF_ofFlat fs t]

theorem labels_viewL (fs : List (Label × Sig2)) : (viewL fs).map Prod.fst = fs.map Prod.fst := by
  simp [viewL]

/-! ## Flat-sorting keeps "no repeated label" -/

mutual
  theorem Sig2.lnd_flatSort : ∀ s : Sig2, LNd s → LNd s.flatSort
    | .val _, _ => fun _ h => by simp [Sig2.flatSort, Sig2.allRows] at h
    | .typ _, _ => fun _ h => by simp [Sig2.flatSort, Sig2.allRows] at h
    | .sig x, h => by
        have := ASig2.lnd_flatSort x (fun r hr => h r (by simpa [Sig2.allRows] using hr))
        exact fun r hr => this r (by simpa [Sig2.flatSort, Sig2.allRows] using hr)
    | .str r, h => by
        have hf := Row2.lnd_flatSort_fields r (fun x hx => h x (by simp [Sig2.allRows, hx]))
        intro x hx
        simp only [Sig2.flatSort, Sig2.allRows, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [Row2.ofFlat_fields]
          refine ((sortF_perm _).map Prod.fst).nodup_iff.mpr ?_
          rw [Row2.fsFields_eq, labels_viewL]
          exact h r (by simp [Sig2.allRows])
        · rw [Row2.allRowsF_ofFlat, List.mem_flatMap] at hx
          obtain ⟨p, hp, hx⟩ := hx
          rw [(sortF_perm _).mem_iff, Row2.fsFields_eq, viewL, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          exact hf q hq x hx
    | .rcomp r, h => by
        have hf := Row2.lnd_flatSort_fields r (fun x hx => h x (by simp [Sig2.allRows, hx]))
        intro x hx
        simp only [Sig2.flatSort, Sig2.allRows, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [Row2.ofFlat_fields]
          refine ((sortF_perm _).map Prod.fst).nodup_iff.mpr ?_
          rw [Row2.fsFields_eq, labels_viewL]
          exact h r (by simp [Sig2.allRows])
        · rw [Row2.allRowsF_ofFlat, List.mem_flatMap] at hx
          obtain ⟨p, hp, hx⟩ := hx
          rw [(sortF_perm _).mem_iff, Row2.fsFields_eq, viewL, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          exact hf q hq x hx
    | .fct ks s x, h => by
        have a := Sig2.lnd_flatSort s (fun r hr => h r (by simp [Sig2.allRows, hr]))
        have b := ASig2.lnd_flatSort x (fun r hr => h r (by simp [Sig2.allRows, hr]))
        intro r hr
        simp only [Sig2.flatSort, Sig2.allRows, List.mem_append] at hr
        exact hr.elim (a r) (b r)
  theorem ASig2.lnd_flatSort : ∀ x : ASig2, (∀ r ∈ x.allRows, (r.fields.map Prod.fst).Nodup) →
      ∀ r ∈ x.flatSort.allRows, (r.fields.map Prod.fst).Nodup
    | .ex ks s, h => by
        have := Sig2.lnd_flatSort s (fun r hr => h r (by simpa [ASig2.allRows] using hr))
        exact fun r hr => this r (by simpa [ASig2.flatSort, ASig2.allRows] using hr)
  theorem Row2.lnd_flatSort_fields : ∀ r : Row2, (∀ x ∈ r.allRowsF, (x.fields.map Prod.fst).Nodup) →
      ∀ p ∈ r.fields, LNd p.2.flatSort
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, h, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.lnd_flatSort s (fun x hx => h x (by simp [Row2.allRowsF, hx]))
        · exact Row2.lnd_flatSort_fields r (fun x hx => h x (by simp [Row2.allRowsF, hx])) p hp
    | .tail (.var _), _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), h, p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.lnd_flatSort_fields r (fun x hx => h x (by simpa [Row2.allRowsF] using hx)) p hp
end

/-! ## Flat-sorting commutes with substitution -/

theorem Row2.subst_mem (τ : Subst2) {r : Row2} {p : Label × Sig2} (hp : p ∈ r.fields) :
    (p.1, p.2.subst τ) ∈ (r.subst τ).fields := by
  rw [Row2.subst_fields]; exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)

theorem LNd.str_row {r : Row2} (h : LNd (Sig2.str r)) : (r.fields.map Prod.fst).Nodup :=
  h r (by simp [Sig2.allRows])

theorem LNd.str_field {r : Row2} (h : LNd (Sig2.str r)) {p : Label × Sig2} (hp : p ∈ r.fields) :
    LNd p.2 := fun x hx => h x (by
  simp only [Sig2.allRows, List.mem_cons]; exact .inr (Row2.allRows_fields r p hp x hx))

theorem LNd.rcomp_str {r : Row2} (h : LNd (Sig2.rcomp r)) : LNd (Sig2.str r) := fun x hx =>
  h x (by simpa [Sig2.allRows] using hx)

/-- The record case of the commutation. -/
theorem Row2.flatSort_subst_row (τ : Subst2) (r : Row2) (h : LNd (Sig2.str (r.subst τ)))
    (ih : ∀ p ∈ r.fields, ((p.2.flatSort).subst τ).flatSort = (p.2.subst τ).flatSort) :
    Row2.ofFlat (sortF ((Row2.ofFlat (sortF r.fsFields) r.tailVar).subst τ).fsFields)
        ((Row2.ofFlat (sortF r.fsFields) r.tailVar).subst τ).tailVar =
      Row2.ofFlat (sortF (r.subst τ).fsFields) (r.subst τ).tailVar := by
  let sub : Label × Sig2 → Label × Sig2 := fun p => (p.1, p.2.subst τ)
  let T : List (Label × Sig2) := match r.tailVar with | some j => (τ.row j).fields | none => []
  have eL : ((Row2.ofFlat (sortF r.fsFields) r.tailVar).subst τ).fsFields =
      viewL ((sortF r.fsFields).map sub) ++ viewL T := by
    rw [Row2.fsFields_eq, Row2.subst_fields, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
    simp only [viewL, List.map_append]; rfl
  have eR : (r.subst τ).fsFields = viewL (r.fields.map sub) ++ viewL T := by
    rw [Row2.fsFields_eq, Row2.subst_fields]
    simp only [viewL, List.map_append]; rfl
  congr 1
  · rw [eL, eR]
    have hperm : (viewL ((sortF r.fsFields).map sub) ++ viewL T).Perm
        (viewL (r.fields.map sub) ++ viewL T) := by
      refine List.Perm.append_right _ ?_
      have hp : (viewL ((sortF r.fsFields).map sub)).Perm (viewL (r.fsFields.map sub)) := by
        simp only [viewL]; exact ((sortF_perm _).map _).map _
      refine hp.trans (List.Perm.of_eq ?_)
      rw [Row2.fsFields_eq]
      simp only [viewL, List.map_map]
      exact List.map_congr_left fun p hp => by simp only [Function.comp, sub, ih p hp]
    have hnd : ((viewL (r.fields.map sub) ++ viewL T).map Prod.fst).Nodup := by
      rw [← eR, Row2.fsFields_eq, labels_viewL]; exact h.str_row
    exact sortF_eq_of_perm hperm ((hperm.map Prod.fst).nodup_iff.mpr hnd)
  · rw [Row2.subst_tailVar, Row2.subst_tailVar, Row2.ofFlat_tailVar]

mutual
  theorem Sig2.flatSort_subst_flatSort (τ : Subst2) : ∀ s : Sig2, LNd (s.subst τ) →
      ((s.flatSort).subst τ).flatSort = (s.subst τ).flatSort
    | .val _, _ => rfl
    | .typ _, _ => rfl
    | .sig x, h => by
        simp only [Sig2.flatSort, Sig2.subst]
        rw [ASig2.flatSort_subst_flatSort τ x (fun r hr => h r (by simpa [Sig2.subst, Sig2.allRows] using hr))]
    | .str r, h => by
        simp only [Sig2.flatSort, Sig2.subst]
        rw [Row2.flatSort_subst_row τ r h (Row2.fields_flatSort_subst τ r (fun p hp => by
          have := h.str_field (Row2.subst_mem τ hp); exact this))]
    | .rcomp r, h => by
        simp only [Sig2.flatSort, Sig2.subst]
        have h' := LNd.rcomp_str h
        rw [Row2.flatSort_subst_row τ r h' (Row2.fields_flatSort_subst τ r (fun p hp => by
          have := h'.str_field (Row2.subst_mem τ hp); exact this))]
    | .fct ks s x, h => by
        simp only [Sig2.flatSort, Sig2.subst]
        rw [Sig2.flatSort_subst_flatSort _ s (fun r hr => h r (by simp [Sig2.subst, Sig2.allRows, hr])),
          ASig2.flatSort_subst_flatSort _ x (fun r hr => h r (by simp [Sig2.subst, Sig2.allRows, hr]))]
  theorem ASig2.flatSort_subst_flatSort (τ : Subst2) : ∀ x : ASig2,
      (∀ r ∈ (x.subst τ).allRows, (r.fields.map Prod.fst).Nodup) →
      ((x.flatSort).subst τ).flatSort = (x.subst τ).flatSort
    | .ex ks s, h => by
        simp only [ASig2.flatSort, ASig2.subst]
        rw [Sig2.flatSort_subst_flatSort _ s (fun r hr => h r (by simpa [ASig2.subst, ASig2.allRows] using hr))]
  theorem Row2.fields_flatSort_subst (τ : Subst2) : ∀ r : Row2,
      (∀ p ∈ r.fields, LNd (p.2.subst τ)) →
      ∀ p ∈ r.fields, ((p.2.flatSort).subst τ).flatSort = (p.2.subst τ).flatSort
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, h, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatSort_subst_flatSort τ s (h (l, s) (by simp [Row2.fields]))
        · exact Row2.fields_flatSort_subst τ r
            (fun q hq => h q (by simp [Row2.fields, hq])) p hp
    | .tail (.var _), _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), h, p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_flatSort_subst τ r
          (fun q hq => h q (by simpa [Row2.fields, Tail2.fields] using hq)) p hp
end

/-! ## `structEqs` holds on equal flat-sorted forms -/

/-- Equal flat-sorted records: the components at a label agree. -/
theorem Row2.flat_comp {τ : Subst2} {r r' : Row2}
    (h : Row2.ofFlat (sortF (r.subst τ).fsFields) (r.subst τ).tailVar =
      Row2.ofFlat (sortF (r'.subst τ).fsFields) (r'.subst τ).tailVar)
    (hn : LNd (Sig2.str (Row2.ofFlat (sortF (r'.subst τ).fsFields) (r'.subst τ).tailVar)))
    {l : Label} {c c' : Sig2} (hc : (l, c) ∈ r.fields) (hc' : (l, c') ∈ r'.fields) :
    LNd (c'.subst τ).flatSort ∧ (c.subst τ).flatSort = (c'.subst τ).flatSort := by
  obtain ⟨a, _⟩ := Row2.ofFlat_inj h
  have m : (l, (c.subst τ).flatSort) ∈ sortF (r'.subst τ).fsFields := by
    rw [← a, (sortF_perm _).mem_iff, Row2.fsFields_eq]
    exact List.mem_map.mpr ⟨_, Row2.subst_mem τ hc, rfl⟩
  have m' : (l, (c'.subst τ).flatSort) ∈ sortF (r'.subst τ).fsFields := by
    rw [(sortF_perm _).mem_iff, Row2.fsFields_eq]
    exact List.mem_map.mpr ⟨_, Row2.subst_mem τ hc', rfl⟩
  have nd := hn.str_row
  rw [Row2.ofFlat_fields] at nd
  refine ⟨?_, key_unique nd m m'⟩
  have := hn.str_field (p := (l, (c'.subst τ).flatSort)) (by rw [Row2.ofFlat_fields]; exact m')
  exact this

mutual
  theorem Sig2.structEqs_flat (σ : Subst2) : ∀ (d : Nat) (s t : Sig2) (E : List DEqn),
      Sig2.structEqs d s t = some E → LNd (t.subst (σ.lift d)).flatSort →
      (s.subst (σ.lift d)).flatSort = (t.subst (σ.lift d)).flatSort → DHolds σ.ty E
    | d, .val a, t, E, h, _, he => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h
        simp only [Sig2.subst, Sig2.flatSort, Sig2.val.injEq] at he
        exact DHolds.single.mpr he
    | d, .typ a, t, E, h, _, he => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h
        simp only [Sig2.subst, Sig2.flatSort, Sig2.typ.injEq] at he
        exact DHolds.single.mpr he
    | d, .sig x, t, E, h, hn, he => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        rename_i y
        simp only [Sig2.subst, Sig2.flatSort, Sig2.sig.injEq] at he
        exact ASig2.structEqs_flat σ d x y E h (fun r hr => hn r (by
          simpa [Sig2.subst, Sig2.flatSort, Sig2.allRows] using hr)) he
    | d, .str r, t, E, h, hn, he => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        rename_i r'
        simp only [Sig2.subst, Sig2.flatSort, Sig2.str.injEq] at he hn
        exact Row2.structEqs_flat σ d r r' E h fun l c c' hc hc' => Row2.flat_comp he hn hc hc'
    | d, .rcomp r, t, E, h, hn, he => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        rename_i r'
        simp only [Sig2.subst, Sig2.flatSort, Sig2.rcomp.injEq] at he hn
        exact Row2.structEqs_flat σ d r r' E h fun l c c' hc hc' =>
          Row2.flat_comp he (LNd.rcomp_str hn) hc hc'
    | d, .fct ks s x, t, E, h, hn, he => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        rename_i ks' s' x'
        split at h
        · rename_i hk
          subst hk
          split at h
          · rename_i E₁ E₂ h₁ h₂
            simp only [Option.some.injEq] at h
            subst h
            simp only [Sig2.subst, Sig2.flatSort, Sig2.fct.injEq, true_and] at he hn
            rw [Sig2.subst_ext (Subst2.lift_lift σ d _), Sig2.subst_ext (Subst2.lift_lift σ d _),
              ASig2.subst_ext (Subst2.lift_lift σ d _), ASig2.subst_ext (Subst2.lift_lift σ d _)] at he
            have hn₁ : LNd (s'.subst (σ.lift (d + ks.length))).flatSort := fun r hr => hn r (by
              rw [← Sig2.subst_ext (Subst2.lift_lift σ d _)] at hr
              simp [Sig2.allRows, hr])
            have hn₂ : ∀ r ∈ (x'.subst (σ.lift (d + ks.length))).flatSort.allRows,
                (r.fields.map Prod.fst).Nodup := fun r hr => hn r (by
              rw [← ASig2.subst_ext (Subst2.lift_lift σ d _)] at hr
              simp [Sig2.allRows, hr])
            exact DHolds.append.mpr ⟨Sig2.structEqs_flat σ _ s s' E₁ h₁ hn₁ he.1,
              ASig2.structEqs_flat σ _ x x' E₂ h₂ hn₂ he.2⟩
          · cases h
        · cases h
  theorem ASig2.structEqs_flat (σ : Subst2) : ∀ (d : Nat) (x y : ASig2) (E : List DEqn),
      ASig2.structEqs d x y = some E →
      (∀ r ∈ ((y.subst (σ.lift d)).flatSort).allRows, (r.fields.map Prod.fst).Nodup) →
      (x.subst (σ.lift d)).flatSort = (y.subst (σ.lift d)).flatSort → DHolds σ.ty E
    | d, .ex ks s, .ex ks' s', E, h, hn, he => by
        simp only [ASig2.structEqs] at h
        split at h
        · rename_i hk
          subst hk
          simp only [ASig2.subst, ASig2.flatSort, ASig2.ex.injEq, true_and] at he hn
          rw [Sig2.subst_ext (Subst2.lift_lift σ d _), Sig2.subst_ext (Subst2.lift_lift σ d _)] at he
          refine Sig2.structEqs_flat σ _ s s' E h (fun r hr => hn r ?_) he
          rw [← Sig2.subst_ext (Subst2.lift_lift σ d _)] at hr
          simpa [ASig2.allRows] using hr
        · cases h
  theorem Row2.structEqs_flat (σ : Subst2) : ∀ (d : Nat) (r r' : Row2) (E : List DEqn),
      Row2.structEqs d r r' = some E →
      (∀ l c c', (l, c) ∈ r.fields → (l, c') ∈ r'.fields →
        LNd (c'.subst (σ.lift d)).flatSort ∧
          (c.subst (σ.lift d)).flatSort = (c'.subst (σ.lift d)).flatSort) →
      DHolds σ.ty E
    | d, .nil, r', E, h, _ => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h; exact DHolds.nil _
    | d, .cons l s r, r', E, h, hc => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq] at h
        rename_i l' s' r'
        split at h
        · rename_i hl
          subst hl
          split at h
          · rename_i E₁ E₂ h₁ h₂
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨n, e⟩ := hc l s s' (by simp [Row2.fields]) (by simp [Row2.fields])
            exact DHolds.append.mpr ⟨Sig2.structEqs_flat σ d s s' E₁ h₁ n e,
              Row2.structEqs_flat σ d r r' E₂ h₂ fun l c c' a b =>
                hc l c c' (by simp [Row2.fields, a]) (by simp [Row2.fields, b])⟩
          · cases h
        · cases h
    | d, .tail t, r', E, h, hc => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq] at h
        rename_i t'
        exact Tail2.structEqs_flat σ d t t' E h fun l c c' a b =>
          hc l c c' (by simpa [Row2.fields] using a) (by simpa [Row2.fields] using b)
  theorem Tail2.structEqs_flat (σ : Subst2) : ∀ (d : Nat) (t t' : Tail2) (E : List DEqn),
      Tail2.structEqs d t t' = some E →
      (∀ l c c', (l, c) ∈ t.fields → (l, c') ∈ t'.fields →
        LNd (c'.subst (σ.lift d)).flatSort ∧
          (c.subst (σ.lift d)).flatSort = (c'.subst (σ.lift d)).flatSort) →
      DHolds σ.ty E
    | d, .var j, t', E, h, _ => by
        cases t' <;> simp only [Tail2.structEqs, reduceCtorEq] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; exact DHolds.nil _
        · cases h
    | d, .nest r, t', E, h, hc => by
        cases t' <;> simp only [Tail2.structEqs, reduceCtorEq] at h
        rename_i r'
        exact Row2.structEqs_flat σ d r r' E h fun l c c' a b =>
          hc l c c' (by simpa [Tail2.fields] using a) (by simpa [Tail2.fields] using b)
end

/-- **The solver's type equations hold under σ.** -/
theorem GenOk.holds {σ : Subst2} {c : Nat} {P : List (Sig2 × Sig2)} (h : GenOk σ c P) :
    DHolds σ.ty (pairEqs P) := by
  intro e he
  obtain ⟨q, hq, hm⟩ := List.mem_flatMap.mp he
  obtain ⟨eq, _, l₂, _, _⟩ := h q hq
  cases hs : Sig2.structEqs 0 q.1.flatSort q.2.flatSort with
  | none => simp [hs] at hm
  | some E₀ =>
    rw [hs, Option.getD_some] at hm
    have z := Subst2.lift_zero σ
    refine Sig2.structEqs_flat σ 0 _ _ E₀ hs ?_ ?_ e hm
    · rw [Sig2.subst_ext z, Sig2.flatSort_subst_flatSort σ _ l₂]
      exact Sig2.lnd_flatSort _ l₂
    · rw [Sig2.subst_ext z, Sig2.subst_ext z, Sig2.flatSort_subst_flatSort σ _ l₂,
        Sig2.flatSort_subst_flatSort σ _ ‹LNd (q.1.subst σ)›]
      exact eq

end RowModules
