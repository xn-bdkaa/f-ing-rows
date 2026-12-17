import RowModules.Join2bBody

/-!
# Principality of the 2b join: the witnesses fit (J4 2b, step e)

* Well-formedness only sees flat views: a signature is well-formed exactly when its flat-sorted
  form is (`Sig2.WF_flatSort_iff`), so it carries across equal flat-sorted forms
  (`Sig2.WF_of_flatSort_eq`).
* In a well-formed instance, an occurring row variable's witness fits the labels next to it
  (`Sig2.adj_fits`).
* The meet is well-formed under a sharing σ (`Sig2.meetB_wf`), well-kinded once its fresh rows
  are in context (`Sig2.meetB_wk`), and every fresh row it draws occurs in it (`Sig2.meetB_occ`).
* The witnesses of `body_below` fit the result's kinds (`joinWit_fits`).
* **J4 2b, principality** (`joinFlex_J4_principal`): every sharing lower bound is below the join.
-/

namespace RowModules

/-! ## Well-formedness and flat-sorting -/

theorem mem_sortF_viewL {fs : List (Label × Sig2)} {p : Label × Sig2} :
    p ∈ sortF (viewL fs) ↔ ∃ x, (p.1, x) ∈ fs ∧ x.flatSort = p.2 :=
  (sortF_perm _).mem_iff.trans mem_viewL

theorem labels_sortF_viewL (fs : List (Label × Sig2)) :
    ((sortF (viewL fs)).map Prod.fst).Perm (fs.map Prod.fst) := by
  rw [← labels_viewL fs]; exact (sortF_perm _).map _

mutual
  theorem Sig2.Rooted_flatSort_iff (j : Nat) : ∀ s : Sig2, s.flatSort.Rooted j ↔ s.Rooted j
    | .str r => by
        simp only [Sig2.flatSort, Sig2.Rooted, Row2.ofFlat_tailVar, Row2.RootedIn_iff,
          Row2.ofFlat_fields, Row2.fsFields_eq]
        refine or_congr Iff.rfl ⟨fun ⟨p, hp, hr⟩ => ?_, fun ⟨p, hp, hr⟩ => ?_⟩
        · obtain ⟨x, hx, ex⟩ := mem_sortF_viewL.mp hp
          exact ⟨_, hx, (Row2.Rooted_flatSort_iff j r _ hx).mp (ex ▸ hr)⟩
        · exact ⟨(p.1, p.2.flatSort), mem_sortF_viewL.mpr ⟨p.2, hp, rfl⟩,
            (Row2.Rooted_flatSort_iff j r p hp).mpr hr⟩
    | .rcomp r => by simp only [Sig2.flatSort, Sig2.Rooted, Row2.ofFlat_tailVar]
    | .val _ | .typ _ | .sig _ | .fct _ _ _ => by simp [Sig2.flatSort, Sig2.Rooted]
  theorem Row2.Rooted_flatSort_iff (j : Nat) : ∀ r : Row2, ∀ p ∈ r.fields,
      p.2.flatSort.Rooted j ↔ p.2.Rooted j
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.Rooted_flatSort_iff j s
        · exact Row2.Rooted_flatSort_iff j r p hp
    | .tail (.var _), _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.Rooted_flatSort_iff j r p hp
end

theorem Row2.flatSort_rec_iff {Γ : Ctx2} (r : Row2)
    (ih : ∀ p ∈ r.fields, p.2.flatSort.WF Γ ↔ p.2.WF Γ) :
    ((Row2.ofFlat (sortF r.fsFields) r.tailVar).LabelsOk ∧
      (∀ j, (Row2.ofFlat (sortF r.fsFields) r.tailVar).tailVar = some j →
        Γ.Lacks j (Row2.ofFlat (sortF r.fsFields) r.tailVar).labels) ∧
      (Row2.ofFlat (sortF r.fsFields) r.tailVar).WF Γ) ↔
    (r.LabelsOk ∧ (∀ j, r.tailVar = some j → Γ.Lacks j r.labels) ∧ r.WF Γ) := by
  have perm := labels_sortF_viewL r.fields
  simp only [Row2.LabelsOk, Row2.ofFlat_labels, Row2.ofFlat_tailVar, Row2.fsFields_eq,
    Row2.WF_iff, Row2.ofFlat_fields]
  simp only [Row2.labels] at perm ⊢
  refine and_congr (and_congr perm.nodup_iff (not_congr perm.mem_iff)) (and_congr
    (forall_congr' fun j => imp_congr_right fun _ =>
      ⟨fun h => h.mono fun l hl => perm.symm.mem_iff.mp hl,
        fun h => h.mono fun l hl => perm.mem_iff.mp hl⟩) ⟨fun h p hp => ?_, fun h p hp => ?_⟩)
  · exact (ih p hp).mp (h (p.1, p.2.flatSort) (mem_sortF_viewL.mpr ⟨p.2, hp, rfl⟩))
  · obtain ⟨x, hx, ex⟩ := mem_sortF_viewL.mp hp
    rw [← ex]; exact (ih _ hx).mpr (h _ hx)

mutual
  theorem Sig2.WF_flatSort_iff : ∀ (s : Sig2) (Γ : Ctx2), s.flatSort.WF Γ ↔ s.WF Γ
    | .val _, _ => Iff.rfl
    | .typ _, _ => Iff.rfl
    | .sig x, Γ => ASig2.WF_flatSort_iff x Γ
    | .str r, Γ => Row2.flatSort_rec_iff r (Row2.fields_WF_flatSort_iff r Γ)
    | .rcomp r, Γ => Row2.flatSort_rec_iff r (Row2.fields_WF_flatSort_iff r Γ)
    | .fct ks s x, Γ => by
        simp only [Sig2.flatSort, Sig2.WF, Sig2.RootsAll, Sig2.Rooted_flatSort_iff,
          Sig2.WF_flatSort_iff s, ASig2.WF_flatSort_iff x]
  theorem ASig2.WF_flatSort_iff : ∀ (x : ASig2) (Γ : Ctx2), x.flatSort.WF Γ ↔ x.WF Γ
    | .ex ks s, Γ => by
        simp only [ASig2.flatSort, ASig2.WF, Sig2.RootsAll, Sig2.Rooted_flatSort_iff,
          Sig2.WF_flatSort_iff s]
  theorem Row2.fields_WF_flatSort_iff : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields,
      p.2.flatSort.WF Γ ↔ p.2.WF Γ
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.WF_flatSort_iff s Γ
        · exact Row2.fields_WF_flatSort_iff r Γ p hp
    | .tail (.var _), _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), Γ, p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_WF_flatSort_iff r Γ p hp
end

theorem Sig2.WF_of_flatSort_eq {Γ : Ctx2} {a b : Sig2} (e : a.flatSort = b.flatSort)
    (h : a.WF Γ) : b.WF Γ :=
  (Sig2.WF_flatSort_iff b Γ).mp (e ▸ (Sig2.WF_flatSort_iff a Γ).mpr h)

/-! ## Fits from a well-formed instance -/

theorem Tail2.Fits.append {Γ : Ctx2} {t : Tail2} {A B : List Label} (ha : t.Fits Γ A)
    (hb : t.Fits Γ B) : t.Fits Γ (A ++ B) :=
  ⟨ha.1, ha.2.1, fun l hl h => (List.mem_append.mp h).elim (ha.2.2.1 l hl) (hb.2.2.1 l hl),
    fun k hk => ⟨(ha.2.2.2 k hk).1.append (hb.2.2.2 k hk).1, (ha.2.2.2 k hk).2⟩⟩

theorem Tail2.Fits.nil {Γ : Ctx2} {t : Tail2} {A : List Label} (h : t.Fits Γ A) : t.Fits Γ [] :=
  ⟨h.1, h.2.1, fun _ _ h => (by cases h), fun k hk => ⟨(h.2.2.2 k hk).1.mono (by simp), (h.2.2.2 k hk).2⟩⟩

theorem Tail2.Fits.mono {Γ : Ctx2} {t : Tail2} {A B : List Label} (h : t.Fits Γ A)
    (hs : ∀ l ∈ B, l ∈ A) : t.Fits Γ B :=
  ⟨h.1, h.2.1, fun l hl hb => h.2.2.1 l hl (hs l hb),
    fun k hk => ⟨(h.2.2.2 k hk).1.mono hs, (h.2.2.2 k hk).2⟩⟩

theorem Tail2.Fits.flatMap {Γ : Ctx2} {t : Tail2} {α : Type} {g : α → List Label} :
    ∀ {xs : List α}, t.Fits Γ [] → (∀ x ∈ xs, t.Fits Γ (g x)) → t.Fits Γ (xs.flatMap g)
  | [], h, _ => h
  | x :: xs, h, hx => by
      rw [List.flatMap_cons]
      exact (hx x List.mem_cons_self).append
        (Tail2.Fits.flatMap h fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- Fits under binders: the shifted tail fits in the extended context. -/
theorem Tail2.Fits.unshift {Γ : Ctx2} {ks : List Kind2} {t : Tail2} {L : List Label}
    (h : (t.shift ks.length).Fits (ks ++ Γ) L) : t.Fits Γ L := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [Tail2.shift, Tail2.rename_labels] at a b c d
  refine ⟨a, b, c, fun k hk => ?_⟩
  have := d (k + ks.length) (by rw [Tail2.rename_tailVar, hk]; rfl)
  have back : ∀ {L'}, Ctx2.Lacks (ks ++ Γ) (k + ks.length) L' → Γ.Lacks k L' := fun ⟨L₀, h₀, s₀⟩ =>
    ⟨L₀, by rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel] at h₀, s₀⟩
  exact ⟨back this.1, back this.2⟩

mutual
  theorem Row2.mem_rowFv {j : Nat} : ∀ r : Row2,
      j ∈ r.rowFv → (∃ p ∈ r.fields, j ∈ p.2.rowFv) ∨ r.tailVar = some j
    | .nil, h => by simp [Row2.rowFv] at h
    | .cons l s r, h => by
        simp only [Row2.rowFv, List.mem_append] at h
        rcases h with h | h
        · exact .inl ⟨(l, s), by simp [Row2.fields], h⟩
        · rcases Row2.mem_rowFv r h with ⟨p, hp, h⟩ | h
          · exact .inl ⟨p, by simp [Row2.fields, hp], h⟩
          · exact .inr (by simpa [Row2.tailVar] using h)
    | .tail t, h => by
        simp only [Row2.rowFv] at h
        simpa [Row2.fields, Row2.tailVar] using Tail2.mem_rowFv t h
  theorem Tail2.mem_rowFv {j : Nat} : ∀ t : Tail2,
      j ∈ t.rowFv → (∃ p ∈ t.fields, j ∈ p.2.rowFv) ∨ t.tailVar = some j
    | .var k, h => by simp [Tail2.rowFv] at h; subst h; exact .inr rfl
    | .nest r, h => by simpa [Tail2.fields, Tail2.tailVar] using Row2.mem_rowFv r h
end

mutual
  theorem Row2.adjF_eq (i : Nat) : ∀ r : Row2, r.adjF i = r.fields.flatMap fun p => p.2.adj i
    | .nil => rfl
    | .cons l s r => by simp [Row2.adjF, Row2.fields, Row2.adjF_eq i r]
    | .tail (.var _) => rfl
    | .tail (.nest r) => by simp only [Row2.adjF, Row2.fields, Tail2.fields]; exact Row2.adjF_eq i r
end

mutual
  /-- A variable that does not occur has no neighbours. -/
  theorem Sig2.adj_nil (i : Nat) : ∀ s : Sig2, i ∉ s.rowFv → s.adj i = []
    | .val _, _ | .typ _, _ => rfl
    | .sig x, h => ASig2.adj_nil i x h
    | .str r, h => by
        simp only [Sig2.adj, Sig2.rowFv] at h ⊢
        rw [ite_cond_eq_false _ _ (eq_false fun e => h (Row2.tailVar_rowFv r i e)), Row2.adjF_eq, List.nil_append,
          List.flatMap_eq_nil_iff]
        exact fun p hp => Row2.fields_adj_nil i r p hp fun h' => h (Row2.rowFv_fields r p hp i h')
    | .rcomp r, h => by
        simp only [Sig2.adj, Sig2.rowFv] at h ⊢
        rw [ite_cond_eq_false _ _ (eq_false fun e => h (Row2.tailVar_rowFv r i e)), Row2.adjF_eq, List.nil_append,
          List.flatMap_eq_nil_iff]
        exact fun p hp => Row2.fields_adj_nil i r p hp fun h' => h (Row2.rowFv_fields r p hp i h')
    | .fct ks s x, h => by
        simp only [Sig2.adj, Sig2.rowFv, mem_unbind2_iff, List.mem_append, not_or] at h ⊢
        rw [Sig2.adj_nil _ s h.1, ASig2.adj_nil _ x h.2]; rfl
  theorem ASig2.adj_nil (i : Nat) : ∀ x : ASig2, i ∉ x.rowFv → x.adj i = []
    | .ex ks s, h => by
        simp only [ASig2.adj, ASig2.rowFv, mem_unbind2_iff] at h ⊢
        exact Sig2.adj_nil _ s h
  theorem Row2.fields_adj_nil (i : Nat) : ∀ r : Row2, ∀ p ∈ r.fields, i ∉ p.2.rowFv → p.2.adj i = []
    | .nil, _, hp, _ => by simp [Row2.fields] at hp
    | .cons l s r, p, hp, h => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.adj_nil i s h
        · exact Row2.fields_adj_nil i r p hp h
    | .tail (.var _), _, hp, _ => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), p, hp, h => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_adj_nil i r p hp h
end

/-- A record's tail variable `i`: in a well-formed instance, `i`'s witness fits the record's own
labels. -/
theorem Row2.tail_fits {Γ : Ctx2} {W : Subst2} {r : Row2} {i : Nat} (ht : r.tailVar = some i)
    (hlab : (r.subst W).LabelsOk)
    (hlk : ∀ j, (r.subst W).tailVar = some j → Γ.Lacks j (r.subst W).labels) :
    (W.row i).Fits Γ r.labels := by
  have hl : (r.subst W).labels = r.labels ++ (W.row i).labels := by
    rw [Row2.subst_labels, ht]; rfl
  have htv : (r.subst W).tailVar = (W.row i).tailVar := by
    rw [Row2.subst_tailVar, ht]; rfl
  obtain ⟨nd, nb⟩ := hlab
  rw [hl] at nd nb
  refine ⟨(List.nodup_append.mp nd).2.1, fun h => nb (List.mem_append_right _ h),
    fun l hl' hr => (List.nodup_append.mp nd).2.2 l hr l hl' rfl, fun k hk => ?_⟩
  have := hlk k (htv ▸ hk)
  rw [hl] at this
  exact ⟨this.mono fun l h => List.mem_append_left _ h, this.mono fun l h => List.mem_append_right _ h⟩

/-- The record case of `Sig2.adj_fits`, given the claim for the fields. -/
theorem Row2.adj_fits {Γ : Ctx2} {W : Subst2} {r : Row2} {i : Nat}
    (hlab : (r.subst W).LabelsOk)
    (hlk : ∀ j, (r.subst W).tailVar = some j → Γ.Lacks j (r.subst W).labels)
    (hw : (r.subst W).WF Γ) (hi : i ∈ r.rowFv)
    (ih : ∀ p ∈ r.fields, (p.2.subst W).WF Γ → i ∈ p.2.rowFv → (W.row i).Fits Γ (p.2.adj i)) :
    (W.row i).Fits Γ ((if r.tailVar = some i then r.labels else []) ++ r.adjF i) := by
  have fld : ∀ p ∈ r.fields, i ∈ p.2.rowFv → (W.row i).Fits Γ (p.2.adj i) := fun p hp h =>
    ih p hp ((Row2.WF_iff _ Γ).mp hw _ (Row2.subst_mem W hp)) h
  have base : (W.row i).Fits Γ [] := by
    rcases Row2.mem_rowFv r hi with ⟨p, hp, h⟩ | h
    · exact (fld p hp h).nil
    · exact (Row2.tail_fits h hlab hlk).nil
  refine Tail2.Fits.append ?_ ?_
  · split
    · exact Row2.tail_fits (by assumption) hlab hlk
    · exact base
  · rw [Row2.adjF_eq]
    refine base.flatMap fun p hp => ?_
    by_cases h : i ∈ p.2.rowFv
    · exact fld p hp h
    · rw [Row2.fields_adj_nil i r p hp h]; exact base

mutual
  /-- **In a well-formed instance, each occurring row variable's witness fits the labels next
  to it.** -/
  theorem Sig2.adj_fits : ∀ (s : Sig2) (Γ : Ctx2) (W : Subst2) (i : Nat),
      (s.subst W).WF Γ → i ∈ s.rowFv → (W.row i).Fits Γ (s.adj i)
    | .val _, _, _, _, _, h | .typ _, _, _, _, _, h => by simp [Sig2.rowFv] at h
    | .sig x, Γ, W, i, hw, h => ASig2.adj_fits x Γ W i hw h
    | .str r, Γ, W, i, ⟨hlab, hlk, hw⟩, h =>
        Row2.adj_fits hlab hlk hw h fun p hp => Row2.fields_adj_fits r p hp Γ W i
    | .rcomp r, Γ, W, i, ⟨hlab, hlk, hw⟩, h =>
        Row2.adj_fits hlab hlk hw h fun p hp => Row2.fields_adj_fits r p hp Γ W i
    | .fct ks s x, Γ, W, i, ⟨_, hs, hx⟩, h => by
        simp only [Sig2.rowFv, mem_unbind2_iff, List.mem_append] at h
        simp only [Sig2.adj]
        have up : ∀ {L}, ((W.lift ks.length).row (i + ks.length)).Fits (ks ++ Γ) L →
            (W.row i).Fits Γ L := fun hf => Tail2.Fits.unshift (by rwa [← lift_row_outer])
        rcases h with h | h
        · have a := up (Sig2.adj_fits s _ _ _ hs h)
          by_cases h' : i + ks.length ∈ x.rowFv
          · exact a.append (up (ASig2.adj_fits x _ _ _ hx h'))
          · rw [ASig2.adj_nil _ x h', List.append_nil]; exact a
        · have b := up (ASig2.adj_fits x _ _ _ hx h)
          by_cases h' : i + ks.length ∈ s.rowFv
          · exact (up (Sig2.adj_fits s _ _ _ hs h')).append b
          · rw [Sig2.adj_nil _ s h', List.nil_append]; exact b
  theorem ASig2.adj_fits : ∀ (x : ASig2) (Γ : Ctx2) (W : Subst2) (i : Nat),
      (x.subst W).WF Γ → i ∈ x.rowFv → (W.row i).Fits Γ (x.adj i)
    | .ex ks s, Γ, W, i, ⟨_, hs⟩, h => by
        simp only [ASig2.rowFv, mem_unbind2_iff] at h
        simp only [ASig2.adj]
        exact Tail2.Fits.unshift (by rw [← lift_row_outer]; exact Sig2.adj_fits s _ _ _ hs h)
  theorem Row2.fields_adj_fits : ∀ (r : Row2), ∀ p ∈ r.fields, ∀ (Γ : Ctx2) (W : Subst2) (i : Nat),
      (p.2.subst W).WF Γ → i ∈ p.2.rowFv → (W.row i).Fits Γ (p.2.adj i)
    | .nil, _, hp, _, _, _, _, _ => by simp [Row2.fields] at hp
    | .cons l s r, p, hp, Γ, W, i, hw, h => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.adj_fits s Γ W i hw h
        · exact Row2.fields_adj_fits r p hp Γ W i hw h
    | .tail (.var _), _, hp, _, _, _, _, _ => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), p, hp, Γ, W, i, hw, h => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_adj_fits r p hp Γ W i hw h
end

/-! ## The meet is well-formed under a sharing σ -/

/-- The labels of a tail's contribution under σ. -/
abbrev tailL (σ : Subst2) (t : Option Nat) : List Label := (tailF σ t).map Prod.fst

/-- What a well-formed instance of a record says about its explicit labels and its tail. -/
structure RecWF (Θ : Ctx2) (σ : Subst2) (r : Row2) : Prop where
  nd : (r.labels ++ tailL σ r.tailVar).Nodup
  nb : tailLabel ∉ r.labels ++ tailL σ r.tailVar
  lk : ∀ j, tailI σ ([], r.tailVar) = some j → Θ.Lacks j (r.labels ++ tailL σ r.tailVar)
  fe : ∀ p ∈ r.fields, (p.2.subst σ).WF Θ
  ft : ∀ p ∈ tailF σ r.tailVar, p.2.WF Θ

theorem Row2.subst_labels' (σ : Subst2) (r : Row2) :
    (r.subst σ).labels = r.labels ++ tailL σ r.tailVar := by
  simp only [Row2.labels, (Row2.subst_flatI σ r).1, flatI_eq, List.map_append, labels_substF]

theorem RecWF.of_wf {Θ : Ctx2} {σ : Subst2} {r : Row2} (h : (Sig2.str (r.subst σ)).WF Θ) :
    RecWF Θ σ r := by
  obtain ⟨⟨nd, nb⟩, lk, w⟩ := h
  have hf := (Row2.WF_iff _ Θ).mp w
  rw [Row2.subst_labels'] at nd nb lk
  refine ⟨nd, nb, fun j hj => lk j (by rw [Row2.subst_tailVar]; exact hj),
    fun p hp => hf _ (Row2.subst_mem σ hp), fun p hp => hf p ?_⟩
  rw [(Row2.subst_flatI σ r).1, flatI_eq]; exact List.mem_append_right _ hp

/-- A request's labels: the requested row's are those of `K` and of the tail. -/
theorem ReqEq.perm {σ : Subst2} {k : Nat} {K : List (Label × Sig2)} {t : Option Nat}
    (h : ReqEq σ (k, K, t)) : (tailL σ (some k)).Perm (K.map Prod.fst ++ tailL σ t) := by
  have e := h
  simp only [ReqEq, Sig2.flatSort_str, Sig2.str.injEq] at e
  obtain ⟨e₁, -⟩ := Row2.ofFlat_inj e
  rw [Row2.fsFields_eq, Row2.fsFields_eq] at e₁
  have p₁ := sortF_labels_perm ((Row2.tail (.var k)).subst σ).fields
  have p₂ := sortF_labels_perm ((Row2.ofFlat K t).subst σ).fields
  rw [e₁] at p₁
  have := p₁.symm.trans p₂
  have a : ((Row2.tail (.var k)).subst σ).fields = tailF σ (some k) := rfl
  have b : ((Row2.ofFlat K t).subst σ).fields = K.map (fun p => (p.1, p.2.subst σ)) ++ tailF σ t := by
    rw [(Row2.subst_flatI σ _).1, Row2.ofFlat_fields, Row2.ofFlat_tailVar, flatI_eq]
  rw [a, b, List.map_append, labels_substF] at this
  exact this

/-- The meet's tail is well-formed with the explicit labels `r₁.labels ++ K₂`. -/
structure TailWF (Θ : Ctx2) (σ : Subst2) (A K : List Label) (t : Option Nat) : Prop where
  ft : ∀ p ∈ tailF σ t, p.2.WF Θ
  nd : (tailL σ t).Nodup
  dA : ∀ l ∈ tailL σ t, l ∉ A
  dK : ∀ l ∈ tailL σ t, l ∉ K
  nb : tailLabel ∉ tailL σ t
  lk : ∀ j, tailI σ ([], t) = some j → Θ.Lacks j (A ++ K ++ tailL σ t)

theorem tailL_rigid {σ : Subst2} {k j : Nat} (h : σ.row k = .var j) : tailF σ (some k) = [] := by
  simp [tailF, h, Tail2.fields]

theorem tailI_rigid {σ : Subst2} {k j : Nat} (h : σ.row k = .var j) :
    tailI σ ([], some k) = some j := by
  simp [tailI, h, Tail2.tailVar]

theorem TailWF.rigid {Θ : Ctx2} {σ : Subst2} {A K : List Label} {k j : Nat}
    (h : σ.row k = .var j) (hl : Θ.Lacks j (A ++ K)) : TailWF Θ σ A K (some k) := by
  have e := tailL_rigid h
  refine ⟨by simp [e], by simp [tailL, e], by simp [tailL, e], by simp [tailL, e], by simp [tailL, e],
    fun j' hj => ?_⟩
  rw [tailI_rigid h, Option.some.injEq] at hj; subst hj
  simpa [tailL, e] using hl

/-- A request from the left tail `k` with the right operand's extra fields `K`. -/
theorem TailWF.left {Θ : Ctx2} {σ : Subst2} {A : List Label} {k : Nat}
    {K : List (Label × Sig2)} {t : Option Nat} (hr : ReqEq σ (k, K, t))
    (nd : (A ++ tailL σ (some k)).Nodup) (nb : tailLabel ∉ A ++ tailL σ (some k))
    (lk : ∀ j, tailI σ ([], some k) = some j → Θ.Lacks j (A ++ tailL σ (some k)))
    (ft : ∀ p ∈ tailF σ (some k), p.2.WF Θ) : TailWF Θ σ A (K.map Prod.fst) t := by
  have pm := hr.perm
  obtain ⟨cv, ct⟩ := hr.cover
  have sub : ∀ l ∈ tailL σ t, l ∈ tailL σ (some k) := fun l hl =>
    pm.symm.mem_iff.mp (List.mem_append_right _ hl)
  have subK : ∀ l ∈ K.map Prod.fst, l ∈ tailL σ (some k) := fun l hl =>
    pm.symm.mem_iff.mp (List.mem_append_left _ hl)
  have ndk := (List.nodup_append.mp nd).2.1
  have ndr := pm.nodup_iff.mp ndk
  refine ⟨fun p hp => ?_, (List.nodup_append.mp ndr).2.1,
    fun l hl ha => (List.nodup_append.mp nd).2.2 l ha l (sub l hl) rfl,
    fun l hl hK => (List.nodup_append.mp ndr).2.2 l hK l hl rfl,
    fun h => nb (List.mem_append_right _ (sub _ h)), fun j hj => ?_⟩
  · obtain ⟨y, hy, ey⟩ := cv p hp
    exact Sig2.WF_of_flatSort_eq ey (ft _ hy)
  · rw [ct] at hj
    refine (lk j hj).mono fun l hl => ?_
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (subK l hl)
    · exact List.mem_append_right _ (sub l hl)

/-- A request from the right tail `k` with the left operand's extra fields: the explicit labels
`A` are the right operand's `B` or the extra ones. -/
theorem TailWF.right {Θ : Ctx2} {σ : Subst2} {A B : List Label} {k : Nat}
    {K₁ : List (Label × Sig2)} {t : Option Nat} (hr : ReqEq σ (k, K₁, t))
    (hA : ∀ l ∈ A, l ∈ B ∨ l ∈ K₁.map Prod.fst) {K : List Label} (hK : ∀ l ∈ K, l ∈ B)
    (nd : (B ++ tailL σ (some k)).Nodup) (nb : tailLabel ∉ B ++ tailL σ (some k))
    (lk : ∀ j, tailI σ ([], some k) = some j → Θ.Lacks j (B ++ tailL σ (some k)))
    (ft : ∀ p ∈ tailF σ (some k), p.2.WF Θ) : TailWF Θ σ A K t := by
  have h := TailWF.left hr nd nb lk ft
  refine ⟨h.ft, h.nd, fun l hl ha => ?_, fun l hl hk => h.dA l hl (hK l hk), h.nb, fun j hj => ?_⟩
  · rcases hA l ha with h' | h'
    · exact h.dA l hl h'
    · exact h.dK l hl h'
  · have pm := hr.perm
    refine (h.lk j hj).mono fun l hl => ?_
    rcases List.mem_append.mp hl with hl | hl
    · rcases List.mem_append.mp hl with hl | hl
      · rcases hA l hl with h' | h'
        · exact List.mem_append_left _ (List.mem_append_left _ h')
        · exact List.mem_append_left _ (List.mem_append_right _ h')
      · exact List.mem_append_left _ (List.mem_append_left _ (hK l hl))
    · exact List.mem_append_right _ hl

theorem filter_labels (r : Row2) (L : List Label) :
    (r.fields.filter (fun p => decide (p.1 ∉ L))).map Prod.fst = r.labels.filter (fun l => decide (l ∉ L)) := by
  simp only [Row2.labels, List.filter_map]; rfl

/-- **The meet's tail is well-formed** under σ satisfying the requests, with rigid rows going
to row variables that keep their lacks constraints. -/
theorem meetTail_wf {Γ Θ : Ctx2} {flex : Nat → Bool} {σ : Subst2} {c c' : Nat}
    {r₁ r₂ : Row2} {t : Option Nat} {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (hvar : ∀ k, flex k = false → ∃ j, σ.row k = .var j)
    (hlk : ∀ k j L, flex k = false → σ.row k = .var j → Γ.Lacks k L → Θ.Lacks j L)
    (h : meetTail Γ flex c (r₁.labels.filter (· ∉ r₂.labels)) (r₂.labels.filter (· ∉ r₁.labels))
      (r₁.fields.filter (·.1 ∉ r₂.labels)) (r₂.fields.filter (·.1 ∉ r₁.labels))
      r₁.tailVar r₂.tailVar = some (t, A, c'))
    (hA : ∀ x ∈ A, ReqEq σ x) (w₁ : RecWF Θ σ r₁) (w₂ : RecWF Θ σ r₂) :
    TailWF Θ σ r₁.labels (r₂.labels.filter (· ∉ r₁.labels)) t := by
  have hK₂ := filter_labels r₂ r₁.labels
  have hK₁ := filter_labels r₁ r₂.labels
  -- the explicit labels of the left operand: shared ones or extra ones
  have hAB : ∀ l ∈ r₁.labels, l ∈ r₂.labels ∨
      l ∈ (r₁.fields.filter (fun p => decide (p.1 ∉ r₂.labels))).map Prod.fst := fun l hl => by
    rw [hK₁]
    by_cases h' : l ∈ r₂.labels
    · exact .inl h'
    · exact .inr (List.mem_filter.mpr ⟨hl, by simpa using h'⟩)
  have inB : ∀ l ∈ r₂.labels.filter (fun l => decide (l ∉ r₁.labels)), l ∈ r₂.labels :=
    fun l hl => (List.mem_filter.mp hl).1
  -- a request from the left
  have left : ∀ k, r₁.tailVar = some k →
      ReqEq σ (k, r₂.fields.filter (fun p => decide (p.1 ∉ r₁.labels)), t) →
      TailWF Θ σ r₁.labels (r₂.labels.filter (· ∉ r₁.labels)) t := fun k e hr => by
    have := TailWF.left hr (e ▸ w₁.nd) (e ▸ w₁.nb) (e ▸ w₁.lk) (e ▸ w₁.ft)
    rwa [hK₂] at this
  have right : ∀ k, r₂.tailVar = some k →
      ReqEq σ (k, r₁.fields.filter (fun p => decide (p.1 ∉ r₂.labels)), t) →
      TailWF Θ σ r₁.labels (r₂.labels.filter (· ∉ r₁.labels)) t := fun k e hr =>
    TailWF.right hr hAB inB (e ▸ w₂.nd) (e ▸ w₂.nb) (e ▸ w₂.lk) (e ▸ w₂.ft)
  -- a rigid left tail kept
  have rigL : ∀ k, r₁.tailVar = some k → flex k = false →
      Γ.Lacks k (r₂.labels.filter (· ∉ r₁.labels)) →
      TailWF Θ σ r₁.labels (r₂.labels.filter (· ∉ r₁.labels)) (some k) := fun k e hk hl => by
    obtain ⟨j, hj⟩ := hvar k hk
    have l₁ := w₁.lk j (by rw [e]; exact tailI_rigid hj)
    rw [e, show tailL σ (some k) = [] by simp [tailL, tailL_rigid hj], List.append_nil] at l₁
    exact TailWF.rigid hj (l₁.append (hlk k j _ hk hj hl))
  have rigR : ∀ k, r₂.tailVar = some k → flex k = false →
      Γ.Lacks k (r₁.labels.filter (· ∉ r₂.labels)) →
      TailWF Θ σ r₁.labels (r₂.labels.filter (· ∉ r₁.labels)) (some k) := fun k e hk hl => by
    obtain ⟨j, hj⟩ := hvar k hk
    have l₂ := w₂.lk j (by rw [e]; exact tailI_rigid hj)
    rw [e, show tailL σ (some k) = [] by simp [tailL, tailL_rigid hj], List.append_nil] at l₂
    obtain ⟨L₂, h₂, s₂⟩ := l₂
    obtain ⟨L₁, h₁, s₁⟩ := hlk k j _ hk hj hl
    obtain rfl : L₁ = L₂ := by rw [h₁] at h₂; simpa using h₂
    refine TailWF.rigid hj ⟨L₁, h₁, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · rcases hAB l hl with h' | h'
      · exact s₂ l h'
      · rw [hK₁] at h'; exact s₁ l h'
    · exact s₂ l (inB l hl)
  generalize e₁ : r₁.tailVar = t₁ at h
  generalize e₂ : r₂.tailVar = t₂ at h
  cases t₁ with
  | none =>
    cases t₂ with
    | none =>
      simp only [meetTail, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨by simp [tailF], by simp [tailL, tailF], by simp [tailL, tailF], by simp [tailL, tailF],
        by simp [tailL, tailF], fun j hj => by simp [tailI] at hj⟩
    | some k =>
      simp only [meetTail] at h
      cases hk : flex k
      · simp only [hk, Bool.false_eq_true, ite_false] at h
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact rigR k e₂ hk (Ctx2.lacksB_sound hl)
        · cases h
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact right k e₂ (hA _ (by simp))
  | some k =>
    cases t₂ with
    | none =>
      simp only [meetTail] at h
      cases hk : flex k
      · simp only [hk, Bool.false_eq_true, ite_false] at h
        split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact rigL k e₁ hk (Ctx2.lacksB_sound hl)
        · cases h
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact left k e₁ (hA _ (by simp))
    | some k' =>
      simp only [meetTail] at h
      cases hk : flex k <;> cases hk' : flex k' <;> simp only [hk, hk'] at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact rigL k e₁ hk ((Ctx2.lacksB_sound hc.2).mono fun l hl => List.mem_append_right _ hl)
        · cases h
      · split at h
        · rename_i hl
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact rigL k e₁ hk (Ctx2.lacksB_sound hl)
        · cases h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact left k e₁ (hA _ (by simp))
        · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact left k e₁ (hA _ (by simp))

section MeetWF

variable {Γ Θ : Ctx2} {flex : Nat → Bool} {σ : Subst2}

/-- The meet's record is well-formed, given its fields are. -/
theorem meetRec_wf {r₁ r₂ : Row2} {fs : List (Label × Sig2)} {t : Option Nat}
    (hl : fs.map Prod.fst = r₁.labels) (hf : ∀ p ∈ fs, (p.2.subst σ).WF Θ)
    (w₁ : RecWF Θ σ r₁) (w₂ : RecWF Θ σ r₂)
    (tw : TailWF Θ σ r₁.labels (r₂.labels.filter (· ∉ r₁.labels)) t) :
    (Sig2.str ((Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t).subst σ)).WF Θ := by
  have hK := filter_labels r₂ r₁.labels
  have hL : (Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t).labels =
      r₁.labels ++ r₂.labels.filter (· ∉ r₁.labels) := by
    rw [Row2.ofFlat_labels, List.map_append, hl, hK]
  have nd₁ : r₁.labels.Nodup := (List.nodup_append.mp w₁.nd).1
  have nd₂ : (r₂.labels.filter (· ∉ r₁.labels)).Nodup :=
    (List.nodup_append.mp w₂.nd).1.filter _
  have inB : ∀ l ∈ r₂.labels.filter (fun l => decide (l ∉ r₁.labels)), l ∈ r₂.labels :=
    fun l hl => (List.mem_filter.mp hl).1
  refine ⟨⟨?_, ?_⟩, fun j hj => ?_, ?_⟩
  · rw [Row2.subst_labels', hL, Row2.ofFlat_tailVar, List.nodup_append, List.nodup_append]
    refine ⟨⟨nd₁, nd₂, fun a ha b hb e => ?_⟩, tw.nd, fun a ha b hb e => ?_⟩
    · subst e; exact (by simpa using (List.mem_filter.mp hb).2 : a ∉ r₁.labels) ha
    · subst e
      rcases List.mem_append.mp ha with ha | ha
      · exact tw.dA a hb ha
      · exact tw.dK a hb ha
  · rw [Row2.subst_labels', hL, Row2.ofFlat_tailVar]
    intro h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact w₁.nb (List.mem_append_left _ h)
      · exact w₂.nb (List.mem_append_left _ (inB _ h))
    · exact tw.nb h
  · rw [Row2.subst_labels', hL, Row2.ofFlat_tailVar]
    rw [Row2.subst_tailVar, Row2.ofFlat_tailVar] at hj
    exact tw.lk j hj
  · rw [Row2.WF_iff, (Row2.subst_flatI σ _).1, Row2.ofFlat_fields, Row2.ofFlat_tailVar, flatI_eq]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hq with hq | hq
      · exact hf q hq
      · exact w₂.fe q (List.mem_filter.mp hq).1
    · exact tw.ft p hp

mutual
  /-- **The 2b meet is well-formed under σ** when both instantiated sides are, σ satisfies the
  meet's requests with equal flat-sorted forms, and rigid rows go to row variables keeping
  their lacks constraints. -/
  theorem Sig2.meetB_wf (hvar : ∀ k, flex k = false → ∃ j, σ.row k = .var j)
      (hlk : ∀ k j L, flex k = false → σ.row k = .var j → Γ.Lacks k L → Θ.Lacks j L) :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
      Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → (∀ x ∈ o.absorb, ReqEq σ x) →
      (s₁.subst σ).WF Θ → (s₂.subst σ).WF Θ → (m.subst σ).WF Θ
    | c, .str r₁, .str r₂, m, o, c', h, hA, w₁, w₂ => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            have hA₀ : ∀ x ∈ o₀.absorb, ReqEq σ x := fun x hx =>
              hA x (by simp only [MeetOut.app]; exact List.mem_append_left _ hx)
            have hAt : ∀ x ∈ A, ReqEq σ x := fun x hx =>
              hA x (by simp only [MeetOut.app]; exact List.mem_append_right _ hx)
            have v₁ := RecWF.of_wf w₁
            have v₂ := RecWF.of_wf w₂
            obtain ⟨hl, hf⟩ := Row2.meetLB_wf hvar hlk c r₁ r₂ fs o₀ c₁ hm hA₀ v₁.fe v₂.fe
            exact meetRec_wf hl hf v₁ v₂ (meetTail_wf hvar hlk ht hAt v₁ v₂)
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h, _, w₁, _ | c, .typ _, .typ _, m, o, c', h, _, w₁, _
    | c, .sig _, .sig _, m, o, c', h, _, w₁, _ | c, .rcomp _, .rcomp _, m, o, c', h, _, w₁, _
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, w₁, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact w₁
    | c, .val _, .typ _, _, _, _, h, _, _, _ | c, .val _, .str _, _, _, _, h, _, _, _
    | c, .val _, .sig _, _, _, _, h, _, _, _ | c, .val _, .rcomp _, _, _, _, h, _, _, _
    | c, .val _, .fct _ _ _, _, _, _, h, _, _, _ | c, .typ _, .val _, _, _, _, h, _, _, _
    | c, .typ _, .str _, _, _, _, h, _, _, _ | c, .typ _, .sig _, _, _, _, h, _, _, _
    | c, .typ _, .rcomp _, _, _, _, h, _, _, _ | c, .typ _, .fct _ _ _, _, _, _, h, _, _, _
    | c, .str _, .val _, _, _, _, h, _, _, _ | c, .str _, .typ _, _, _, _, h, _, _, _
    | c, .str _, .sig _, _, _, _, h, _, _, _ | c, .str _, .rcomp _, _, _, _, h, _, _, _
    | c, .str _, .fct _ _ _, _, _, _, h, _, _, _ | c, .sig _, .val _, _, _, _, h, _, _, _
    | c, .sig _, .typ _, _, _, _, h, _, _, _ | c, .sig _, .str _, _, _, _, h, _, _, _
    | c, .sig _, .rcomp _, _, _, _, h, _, _, _ | c, .sig _, .fct _ _ _, _, _, _, h, _, _, _
    | c, .rcomp _, .val _, _, _, _, h, _, _, _ | c, .rcomp _, .typ _, _, _, _, h, _, _, _
    | c, .rcomp _, .str _, _, _, _, h, _, _, _ | c, .rcomp _, .sig _, _, _, _, h, _, _, _
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _, _
    | c, .fct _ _ _, .val _, _, _, _, h, _, _, _ | c, .fct _ _ _, .typ _, _, _, _, h, _, _, _
    | c, .fct _ _ _, .str _, _, _, _, h, _, _, _ | c, .fct _ _ _, .sig _, _, _, _, h, _, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_wf (hvar : ∀ k, flex k = false → ∃ j, σ.row k = .var j)
      (hlk : ∀ k j L, flex k = false → σ.row k = .var j → Γ.Lacks k L → Θ.Lacks j L) :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut)
      (c' : Nat), Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') → (∀ x ∈ o.absorb, ReqEq σ x) →
      (∀ p ∈ r₁.fields, (p.2.subst σ).WF Θ) → (∀ p ∈ r₂.fields, (p.2.subst σ).WF Θ) →
      fs.map Prod.fst = r₁.labels ∧ ∀ p ∈ fs, (p.2.subst σ).WF Θ
    | c, .nil, _, fs, o, c', h, _, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ⟨rfl, fun p hp => by simp at hp⟩
    | c, .cons l s r, r₂, fs, o, c', h, hA, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        have w₁' : ∀ p ∈ r.fields, (p.2.subst σ).WF Θ := fun p hp => w₁ p (by simp [Row2.fields, hp])
        have ws : (s.subst σ).WF Θ := w₁ (l, s) (by simp [Row2.fields])
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            obtain ⟨hl, hf⟩ := Row2.meetLB_wf hvar hlk c r r₂ m o₀ c₁ hr hA w₁' w₂
            refine ⟨by simp [Row2.labels, Row2.fields] at hl ⊢; exact hl, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ws
            · exact hf p hp
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              obtain ⟨hl', hf⟩ := Row2.meetLB_wf hvar hlk c r r₂ m o₀ c₁ hr
                (fun x hx => hA x (by simp only [MeetOut.app]; exact List.mem_append_right _ hx))
                w₁' w₂
              refine ⟨by simp [Row2.labels, Row2.fields] at hl' ⊢; exact hl', fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact Sig2.meetB_wf hvar hlk c₁ s s' ms o' c₂ hms
                  (fun x hx => hA x (by simp only [MeetOut.app]; exact List.mem_append_left _ hx))
                  ws (w₂ (l, s') (List.mem_of_lookup hl))
              · exact hf p hp
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ⟨by simp [Row2.labels, Row2.fields, Tail2.fields], fun p hp => by simp at hp⟩
    | c, .tail (.nest r), r₂, fs, o, c', h, hA, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        have := Row2.meetLB_wf hvar hlk c r r₂ fs o c' h hA
          (fun p hp => w₁ p (by simpa [Row2.fields, Tail2.fields] using hp)) w₂
        simpa [Row2.labels, Row2.fields, Tail2.fields] using this
end

end MeetWF

/-! ## The meet's variables -/

/-- The meet's tail is absent, one of the operands', or the fresh row it draws. -/
theorem meetTail_shape {Γ : Ctx2} {flex : Nat → Bool} {c c' : Nat} {K₁ K₂ : List Label}
    {k₁ k₂ : List (Label × Sig2)} {t₁ t₂ t : Option Nat}
    {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (h : meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some (t, A, c')) :
    (t = none ∨ t = t₁ ∨ t = t₂ ∨ (c' = c + 1 ∧ t = some c)) ∧
      (c' = c ∨ (c' = c + 1 ∧ t = some c)) := by
  cases t₁ <;> cases t₂ <;> simp only [meetTail] at h <;> revert h <;> repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, -, rfl⟩ := h
       simp_all)

theorem Row2.mem_rowFv_ofFlat {j : Nat} {F : List (Label × Sig2)} {t : Option Nat}
    (h : (∃ p ∈ F, j ∈ p.2.rowFv) ∨ t = some j) : j ∈ (Row2.ofFlat F t).rowFv := by
  rcases h with ⟨p, hp, h⟩ | h
  · exact Row2.rowFv_fields _ p (by rw [Row2.ofFlat_fields]; exact hp) j h
  · exact Row2.tailVar_rowFv _ j (by rw [Row2.ofFlat_tailVar]; exact h)

section MeetVars

variable {Γ : Ctx2} {flex : Nat → Bool}

mutual
  /-- The meet is well-kinded where its operands are and its fresh rows are rows. -/
  theorem Sig2.meetB_wk : ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
      Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → ∀ Γ' : Ctx2,
      (∀ j, c ≤ j → j < c' → ∃ L, Γ'[j]? = some (.row L)) → s₁.WK Γ' → s₂.WK Γ' → m.WK Γ'
    | c, .str r₁, .str r₂, m, o, c', h, Γ', hf, w₁, w₂ => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            have m₁ := Row2.meetLB_mono c r₁ r₂ fs o₀ c₁ hm
            have m₂ := meetTail_mono ht
            obtain ⟨v₁, t₁⟩ := (Row2.WK_iff r₁ Γ').mp w₁
            obtain ⟨v₂, t₂⟩ := (Row2.WK_iff r₂ Γ').mp w₂
            have hfs := Row2.meetLB_wk c r₁ r₂ fs o₀ c₁ hm Γ' (fun j a b => hf j a (by omega)) v₁ v₂
            show (Row2.ofFlat _ t).WK Γ'
            rw [Row2.WK_iff, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
            refine ⟨fun p hp => ?_, fun j hj => ?_⟩
            · rcases List.mem_append.mp hp with hp | hp
              · exact hfs p hp
              · exact v₂ p (List.mem_filter.mp hp).1
            · obtain ⟨sh, -⟩ := meetTail_shape ht
              rcases sh with e | e | e | e
              · rw [e] at hj; cases hj
              · exact t₁ j (e ▸ hj)
              · exact t₂ j (e ▸ hj)
              · obtain ⟨cc, e⟩ := e
                rw [e, Option.some.injEq] at hj; subst hj
                exact hf _ m₁ (by omega)
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h, _, _, w₁, _ | c, .typ _, .typ _, m, o, c', h, _, _, w₁, _
    | c, .sig _, .sig _, m, o, c', h, _, _, w₁, _ | c, .rcomp _, .rcomp _, m, o, c', h, _, _, w₁, _
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, _, w₁, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact w₁
    | c, .val _, .typ _, _, _, _, h, _, _, _, _ | c, .val _, .str _, _, _, _, h, _, _, _, _
    | c, .val _, .sig _, _, _, _, h, _, _, _, _ | c, .val _, .rcomp _, _, _, _, h, _, _, _, _
    | c, .val _, .fct _ _ _, _, _, _, h, _, _, _, _ | c, .typ _, .val _, _, _, _, h, _, _, _, _
    | c, .typ _, .str _, _, _, _, h, _, _, _, _ | c, .typ _, .sig _, _, _, _, h, _, _, _, _
    | c, .typ _, .rcomp _, _, _, _, h, _, _, _, _ | c, .typ _, .fct _ _ _, _, _, _, h, _, _, _, _
    | c, .str _, .val _, _, _, _, h, _, _, _, _ | c, .str _, .typ _, _, _, _, h, _, _, _, _
    | c, .str _, .sig _, _, _, _, h, _, _, _, _ | c, .str _, .rcomp _, _, _, _, h, _, _, _, _
    | c, .str _, .fct _ _ _, _, _, _, h, _, _, _, _ | c, .sig _, .val _, _, _, _, h, _, _, _, _
    | c, .sig _, .typ _, _, _, _, h, _, _, _, _ | c, .sig _, .str _, _, _, _, h, _, _, _, _
    | c, .sig _, .rcomp _, _, _, _, h, _, _, _, _ | c, .sig _, .fct _ _ _, _, _, _, h, _, _, _, _
    | c, .rcomp _, .val _, _, _, _, h, _, _, _, _ | c, .rcomp _, .typ _, _, _, _, h, _, _, _, _
    | c, .rcomp _, .str _, _, _, _, h, _, _, _, _ | c, .rcomp _, .sig _, _, _, _, h, _, _, _, _
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _, _, _
    | c, .fct _ _ _, .val _, _, _, _, h, _, _, _, _ | c, .fct _ _ _, .typ _, _, _, _, h, _, _, _, _
    | c, .fct _ _ _, .str _, _, _, _, h, _, _, _, _ | c, .fct _ _ _, .sig _, _, _, _, h, _, _, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_wk : ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut)
      (c' : Nat), Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') → ∀ Γ' : Ctx2,
      (∀ j, c ≤ j → j < c' → ∃ L, Γ'[j]? = some (.row L)) →
      (∀ p ∈ r₁.fields, p.2.WK Γ') → (∀ p ∈ r₂.fields, p.2.WK Γ') → ∀ p ∈ fs, p.2.WK Γ'
    | c, .nil, _, fs, o, c', h, _, _, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro p hp; simp at hp
    | c, .cons l s r, r₂, fs, o, c', h, Γ', hf, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        have w₁' : ∀ p ∈ r.fields, p.2.WK Γ' := fun p hp => w₁ p (by simp [Row2.fields, hp])
        have ws : s.WK Γ' := w₁ (l, s) (by simp [Row2.fields])
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          have m₁ := Row2.meetLB_mono c r r₂ m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ih := Row2.meetLB_wk c r r₂ m o₀ c₁ hr Γ' hf w₁' w₂
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ws
            · exact ih p hp
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have m₂ := Sig2.meetB_mono c₁ s s' ms o' c₂ hms
              have ih := Row2.meetLB_wk c r r₂ m o₀ c₁ hr Γ' (fun j a b => hf j a (by omega)) w₁' w₂
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact Sig2.meetB_wk c₁ s s' ms o' c₂ hms Γ' (fun j a b => hf j (by omega) b) ws
                  (w₂ (l, s') (List.mem_of_lookup hl))
              · exact ih p hp
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro p hp; simp at hp
    | c, .tail (.nest r), r₂, fs, o, c', h, Γ', hf, w₁, w₂ => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_wk c r r₂ fs o c' h Γ' hf
          (fun p hp => w₁ p (by simpa [Row2.fields, Tail2.fields] using hp)) w₂
end

mutual
  /-- Every fresh row the meet draws occurs in it. -/
  theorem Sig2.meetB_occ : ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
      Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → ∀ j, c ≤ j → j < c' → j ∈ m.rowFv
    | c, .str r₁, .str r₂, m, o, c', h => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            intro j hj hj'
            show j ∈ (Row2.ofFlat _ t).rowFv
            apply Row2.mem_rowFv_ofFlat
            by_cases hjc : j < c₁
            · obtain ⟨p, hp, h⟩ := Row2.meetLB_occ c r₁ r₂ fs o₀ c₁ hm j hj hjc
              exact .inl ⟨p, List.mem_append_left _ hp, h⟩
            · obtain ⟨-, cc⟩ := meetTail_shape ht
              rcases cc with cc | ⟨cc, e⟩
              · omega
              · exact .inr (by rw [e]; congr 1; omega)
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h | c, .typ _, .typ _, m, o, c', h
    | c, .sig _, .sig _, m, o, c', h | c, .rcomp _, .rcomp _, m, o, c', h
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        intro j a b; omega
    | c, .val _, .typ _, _, _, _, h | c, .val _, .str _, _, _, _, h
    | c, .val _, .sig _, _, _, _, h | c, .val _, .rcomp _, _, _, _, h
    | c, .val _, .fct _ _ _, _, _, _, h | c, .typ _, .val _, _, _, _, h
    | c, .typ _, .str _, _, _, _, h | c, .typ _, .sig _, _, _, _, h
    | c, .typ _, .rcomp _, _, _, _, h | c, .typ _, .fct _ _ _, _, _, _, h
    | c, .str _, .val _, _, _, _, h | c, .str _, .typ _, _, _, _, h
    | c, .str _, .sig _, _, _, _, h | c, .str _, .rcomp _, _, _, _, h
    | c, .str _, .fct _ _ _, _, _, _, h | c, .sig _, .val _, _, _, _, h
    | c, .sig _, .typ _, _, _, _, h | c, .sig _, .str _, _, _, _, h
    | c, .sig _, .rcomp _, _, _, _, h | c, .sig _, .fct _ _ _, _, _, _, h
    | c, .rcomp _, .val _, _, _, _, h | c, .rcomp _, .typ _, _, _, _, h
    | c, .rcomp _, .str _, _, _, _, h | c, .rcomp _, .sig _, _, _, _, h
    | c, .rcomp _, .fct _ _ _, _, _, _, h
    | c, .fct _ _ _, .val _, _, _, _, h | c, .fct _ _ _, .typ _, _, _, _, h
    | c, .fct _ _ _, .str _, _, _, _, h | c, .fct _ _ _, .sig _, _, _, _, h
    | c, .fct _ _ _, .rcomp _, _, _, _, h => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_occ : ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut)
      (c' : Nat), Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
      ∀ j, c ≤ j → j < c' → ∃ p ∈ fs, j ∈ p.2.rowFv
    | c, .nil, _, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        intro j a b; omega
    | c, .cons l s r, r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            intro j a b
            obtain ⟨p, hp, h⟩ := Row2.meetLB_occ c r r₂ m o₀ c₁ hr j a b
            exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              intro j a b
              by_cases hj : j < c₁
              · obtain ⟨p, hp, h⟩ := Row2.meetLB_occ c r r₂ m o₀ c₁ hr j a hj
                exact ⟨p, List.mem_cons_of_mem _ hp, h⟩
              · exact ⟨(l, ms), List.mem_cons_self, Sig2.meetB_occ c₁ s s' ms o' c₂ hms j (by omega) b⟩
            · cases h
    | c, .tail (.var _), _, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        intro j a b; omega
    | c, .tail (.nest r), r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_occ c r r₂ fs o c' h
end

end MeetVars

/-! ## The witnesses fit the result's kinds -/

theorem SubRowT.fits {Θ : Ctx2} {X Y : Tail2} (h : SubRowT X Y) (hY : Y.Fits Θ []) : X.Fits Θ [] :=
  ⟨h.2.1, fun hb => hY.2.1 (h.1 _ hb), fun _ _ h => (by cases h), fun k hk =>
    ⟨(hY.2.2.2 k (h.2.2 ▸ hk)).1, (hY.2.2.2 k (h.2.2 ▸ hk)).2.mono h.1⟩⟩

/-- A part `X` of `Y` (the rest being `S`) fits what `Y` fits, and also `S`. -/
theorem Tail2.Fits.part {Θ : Ctx2} {X Y : Tail2} {L S : List Label} (hY : Y.Fits Θ L)
    (hp : Y.labels.Perm (S ++ X.labels)) (ht : X.tailVar = Y.tailVar) : X.Fits Θ (L ++ S) := by
  have nd := hp.nodup_iff.mp hY.1
  have sub : ∀ l ∈ X.labels, l ∈ Y.labels := fun l hl => hp.symm.mem_iff.mp (List.mem_append_right _ hl)
  have subS : ∀ l ∈ S, l ∈ Y.labels := fun l hl => hp.symm.mem_iff.mp (List.mem_append_left _ hl)
  refine ⟨(List.nodup_append.mp nd).2.1, fun h => hY.2.1 (sub _ h), fun l hl h => ?_, fun k hk => ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact hY.2.2.1 l (sub l hl) h
    · exact (List.nodup_append.mp nd).2.2 l h l hl rfl
  · obtain ⟨a, b⟩ := hY.2.2.2 k (ht ▸ hk)
    exact ⟨a.append (b.mono subS), b.mono sub⟩

/-- A bound row's image is its solution's labels followed by the image of the solution's tail. -/
theorem sol_perm {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {v u : Nat} (hφ : Resp σ φ)
    (hv : NdI σ ([], some v)) (hu : ((sol flex φ).row v).tailVar = some u) :
    (σ.row v).labels.Perm (((sol flex φ).row v).labels ++ (σ.row u).labels) ∧
      (σ.row v).tailVar = (σ.row u).tailVar := by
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
  rw [Tail2.subst_fields, hu, List.map_append, List.map_map] at perm
  refine ⟨?_, by rw [e₂, Tail2.subst_tailVar, hu]; rfl⟩
  simpa [Tail2.labels, Function.comp_def] using perm

theorem joinKinds_getElem? (ks : List Kind2) (solved : List Nat) (sol : List (List Label × Tail2))
    (body : Sig2) (i : Nat) :
    (joinKinds ks solved sol body)[i]? = ks[i]?.map fun k => match k with
      | .ty => .ty
      | .row L => if i ∈ solved then .row L else
          .row (L ++ sol.flatMap (fun (L', t) => if t.tailVar = some i then L' ++ t.labels else []) ++
            body.adj i).eraseDups := by
  simp only [joinKinds, List.getElem?_mapIdx]
  cases ks[i]? with
  | none => rfl
  | some k => cases k <;> rfl

theorem joinOut_joinIn {n g B i : Nat} (h : i < B + n) : joinOut n g B (joinIn n g B i) = i := by
  simp only [joinOut, joinIn]
  split <;> split <;> omega

section WitFit

variable {Γ Θ : Ctx2} {ks : List Kind2} {kz c c' : Nat} {m : Sig2} {σ σ' : Subst2} {φ : RBind}
  {θ : Subst}

/-- **The witnesses read off a sharing σ fit the join's result kinds**: the kinds of the
result's prefix `fresh(B) ++ ks` (`joinKs`), with the witnesses `σ' ∘ joinIn` of `body_below`.
Every flexible row's image fits its own constraint (an operand's: σ's fit; the meet's fresh
rows: they occur in the meet, which is well-formed under σ; the solver's fresh rows: parts of
earlier ones, `FreshSub`). A result row's inherited labels come from the rows resolving to it
(`sol_perm`), and its adjacent labels from the well-formed instantiated body (`Sig2.adj_fits`). -/
theorem joinWit_fits (hc0 : ks.length + Γ.length ≤ c) (hcc : c ≤ c')
    (hb : Below c σ σ') (hφ : Resp σ' φ) (fφ : FreshB c' φ)
    (hfs : FreshSub (joinFlexOf ks Γ.length) c c' σ')
    (hI : BindInv φ) (hk : ∀ x ∈ φ, joinFlexOf ks Γ.length x.1 = true)
    (hfit : ∀ v L, ks[v]? = some (.row L) → (σ.row v).Fits Θ L)
    (hmw : (m.subst σ).WF Θ) (hocc : ∀ j, ks.length + Γ.length ≤ j → j < c → j ∈ m.rowFv) :
    let n := ks.length
    let g := Γ.length
    let B := c' - (n + g)
    let τ := joinSol (joinFlexOf ks g) θ φ (joinOut n g B)
    let W := Subst2.inst (B + n) kz (fun p => σ'.ty (joinIn n g B p)) (fun p => σ'.row (joinIn n g B p))
    ((m.subst τ).subst W).WF Θ → WitFits Θ (joinKs Γ ks φ τ B m) W.row := by
  intro n g B τ W hbody
  let flex := joinFlexOf ks g
  let f := joinOut n g B
  have keys : ∀ x ∈ φ, x.1 < c' := fun x hx => (fφ x hx).1
  have finj : ∀ a b, a < c' → b < c' → f a = f b → a = b := by
    intro a b ha hb e
    simp only [f, joinOut] at e
    split at e <;> split at e <;> omega
  -- every flexible row's image fits its own constraint
  have good₀ : ∀ u < c, flex u = true → (σ'.row u).Fits Θ (Kind2.rowLabels ks[u]?) := by
    intro u hu hf
    rw [hb.2 u hu]
    by_cases hun : u < n
    · have hun' : u < ks.length := hun
      have hk' : Kind2.isRowO ks[u]? = true := by
        simp only [flex, joinFlexOf, hun', decide_true, Bool.true_and] at hf
        rcases Bool.or_eq_true_iff.mp hf with h | h
        · exact h
        · simp at h; omega
      cases hK : ks[u]? with
      | none => rw [hK] at hk'; cases hk'
      | some k =>
        cases k with
        | ty => rw [hK] at hk'; cases hk'
        | row L => exact hfit u L hK
    · have hun' : ¬ u < ks.length := hun
      have hge : n + g ≤ u := by simpa [flex, joinFlexOf, hun'] using hf
      rw [List.getElem?_eq_none (by omega)]
      exact (Sig2.adj_fits m Θ σ u hmw (hocc u hge hu)).nil
  have good : ∀ u < c', flex u = true → (σ'.row u).Fits Θ (Kind2.rowLabels ks[u]?) := by
    intro u hu hf
    by_cases huc : u < c
    · exact good₀ u huc hf
    · obtain ⟨v, hv, fv, sv⟩ := hfs u (by omega) hu
      rw [List.getElem?_eq_none (by omega)]
      exact sv.fits (good₀ v hv fv).nil
  have hτv : ∀ v, τ.row v = ((sol flex φ).row v).subst (joinRen θ f) := fun v =>
    (joinSol_eqv flex θ φ f).2 v
  have hlen := joinKs_length Γ ks φ τ B m
  intro i hi L hL
  rw [hlen] at hi
  have hW : W.row i = σ'.row (joinIn n g B i) := by
    show (if i < B + n then _ else _) = _; rw [if_pos hi]
  rw [hW]
  let u := joinIn n g B i
  have hfu : f u = i := joinOut_joinIn hi
  have huc : u < c' := by
    simp only [u, joinIn]; split <;> omega
  -- the kind at `i`
  have hK : (joinKs Γ ks φ τ B m)[i]? = some (.row L) := by
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi), hL]
  rw [joinKs, joinKinds_getElem?] at hK
  obtain ⟨k₀, hk₀, hk₀'⟩ := Option.map_eq_some_iff.mp hK
  cases k₀ with
  | ty => cases hk₀'
  | row L₀ =>
  -- `u` is flexible with constraint `L₀`
  have hu₀ : flex u = true ∧ Kind2.rowLabels ks[u]? = L₀ := by
    by_cases hiB : i < B
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        if_pos hiB] at hk₀
      cases hk₀
      have : ks.length + g ≤ u := by simp only [u, joinIn, if_pos hiB]; omega
      refine ⟨by simp only [flex, joinFlexOf, Bool.or_eq_true, decide_eq_true_eq]; exact .inr this, ?_⟩
      rw [List.getElem?_eq_none (by omega)]; rfl
    · rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at hk₀
      have hu : u = i - B := by simp only [u, joinIn, if_neg hiB]
      rw [← hu] at hk₀
      have hun : u < ks.length := lt_of_getElem?_eq_some hk₀
      have e : ks[u] = .row L₀ := by simpa [List.getElem?_eq_getElem hun] using hk₀
      exact ⟨by simp [flex, joinFlexOf, hun, e, Kind2.isRowO], by simp [hk₀, Kind2.rowLabels]⟩
  obtain ⟨hfu', hL₀⟩ := hu₀
  have gu := good u huc hfu'
  rw [hL₀] at gu
  simp only at hk₀'
  by_cases hsv : i ∈ φ.map fun e => joinOut ks.length Γ.length B e.1
  · rw [if_pos hsv, Kind2.row.injEq] at hk₀'; subst hk₀'; exact gu
  · rw [if_neg hsv, Kind2.row.injEq] at hk₀'; subst hk₀'
    refine Tail2.Fits.mono (A := L₀ ++ _ ++ (m.subst τ).adj i) ?_ fun l hl => List.mem_eraseDups.mp hl
    refine Tail2.Fits.append (Tail2.Fits.append gu ?_) ?_
    · -- inherited labels
      refine gu.nil.flatMap fun x hx => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      simp only
      split
      · rename_i ht
        rw [hτv, Tail2.subst_rowRen_tailVar (joinRen_rowRen θ f)] at ht
        obtain ⟨u', hu', hfu''⟩ := Option.map_eq_some_iff.mp ht
        have tu : (φ.resolve [] (some e.1)).2 = some u' := by
          rw [← (sol_tail (flex := flex) hI hk hφ (some e.1)).2]; exact hu'
        have hu'c : u' < c' := (resolveR_fresh fφ _ [] (some e.1)
          ⟨fun _ h => by simp at h, fun j hj => by
            simp only [Option.mem_def, Option.some.injEq] at hj; subst hj; exact keys e he⟩).2 u' tu
        obtain rfl : u' = u := finj _ _ hu'c huc (hfu''.trans hfu.symm)
        obtain ⟨pm, tl⟩ := sol_perm (flex := flex) hφ (hφ e he).2.2 hu'
        rw [hτv, Tail2.subst_rowRen_labels (joinRen_rowRen θ f)]
        exact (good e.1 (keys e he) (hk e he)).part pm tl.symm
      · exact gu.nil
    · -- adjacent labels
      by_cases hin : i ∈ (m.subst τ).rowFv
      · have := Sig2.adj_fits (m.subst τ) Θ W i hbody hin
        rwa [hW] at this
      · rw [Sig2.adj_nil i _ hin]; exact gu.nil

end WitFit

/-! ## J4 2b, principality -/

theorem Ctx2.RenOk.ext {f : Nat → Nat} {Δ Γ : Ctx2} (h : Ctx2.RenOk f Δ Γ) (E : Ctx2) :
    Ctx2.RenOk f Δ (Γ ++ E) := fun i k hi => by
  have := h i k hi
  rw [List.getElem?_append_left (lt_of_getElem?_eq_some this)]; exact this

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
  let Γ'' := ks ++ Γ ++ List.replicate (c - (n + g)) (Kind2.row [])
  have hΓ'' : Γ''.length = c := by
    have h' := hc0; simp only [List.length_append] at h'; simp [Γ'', ks, n, g]; omega
  have mwk : m.WK Γ'' := Sig2.meetB_wk _ _ _ _ _ _ hm Γ'' (fun j a b => ⟨[], by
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
  -- assemble
  rw [hJ']
  refine ASub2.trans ?_ (ASig2.nf_eqv _ Γ).1
  obtain ⟨h, sh⟩ := hsub
  have hlen := joinKs_length Γ ks φ τ B m
  refine ⟨h + 1, .ex (fun p => σ'.ty (joinIn n g B p)) (fun p => σ'.row (joinIn n g B p))
    (fun i hi L hL' => ?_) ?_⟩
  · have := fits i hi L hL'
    rw [hlen] at hi
    simp only [Subst2.inst, show i < c' - (ks.length + Γ.length) + ks.length from hi,
      ite_true] at this
    exact this
  · rw [hlen]; exact sh

end RowModules
