import RowModules.Decl2Sound
import RowModules.ElabWK

/-!
# Elaboration builds well-formed signatures (M1.3, step 3)

Completeness needs every signature the elaborator builds to be well-formed (`WF`: distinct
labels, tails lacking their neighbours, row binders rooted), since coercion completeness
(`coe2_complete_gen`) asks for it. User decision (2026-12-17): prove it, the joins included.

## `nf` with rootedness only where binders occur

`ASig2.nf_wf` asks every row binder to be rooted. After `where row` and in the joins, a
substituted row binder still sits in the prefix without occurring; `nf` drops it. So the lemma
here asks rootedness only of the row binders that occur (`Sig2.RootsOcc`).
-/

namespace RowModules

/-- Every row binder among `ks` that occurs in `s` is rooted in `s`. -/
def Sig2.RootsOcc (ks : List Kind2) (s : Sig2) : Prop :=
  ∀ i (h : i < ks.length), ks[i].isRow → i ∈ s.rowFv → s.Rooted i

theorem Sig2.RootsAll.occ {ks : List Kind2} {s : Sig2} (h : s.RootsAll ks) : s.RootsOcc ks :=
  fun i hi hr _ => h i hi hr

/-- The row variable `i` sent to `∅`, everything else kept. -/
def dropRow (i : Nat) : Subst2 :=
  Subst2.simple some (fun j => if j = i then none else some j)

/-- **`nf` adds no free row variables.** -/
theorem Sig2.rowFv_nf (s : Sig2) : ∀ i ∈ s.nf.rowFv, i ∈ s.rowFv := by
  intro i hi
  refine Classical.byContradiction fun hn => ?_
  have hs : s.subst (dropRow i) = s := by
    refine (Sig2.subst_ext_fv (σ := dropRow i) (τ := Subst2.id) _ (fun j _ => rfl)
      (fun j hj => ?_)).trans (Sig2.subst_id _)
    have : j ≠ i := fun e => hn (e ▸ hj)
    simp [dropRow, Subst2.simple, this, Subst2.id]
  have e := Sig2.nf_simple s some (fun j => if j = i then none else some j)
  change (s.subst (dropRow i)).nf = _ at e
  rw [hs] at e
  rw [e, (Sig2.flatInv _).2.1] at hi
  obtain ⟨j, _, hj⟩ := Sig2.mem_rowFv_subst _ _ _ hi
  by_cases hji : j = i
  · subst hji
    simp [Subst2.simple, Tail2.rowFv, Row2.rowFv] at hj
  · simp [Subst2.simple, hji, Tail2.rowFv] at hj
    exact hji hj.symm

/-- Kept row binders are rooted, given rootedness for the kept ones only. -/
theorem canon2_rootsAll' {ks : List Kind2} {order : List Nat} {s : Sig2} (hnd : order.Nodup)
    (hn : ∀ i ∈ order, i < ks.length)
    (h : ∀ i ∈ order, ∀ (hi : i < ks.length), ks[i].isRow → s.Rooted i) :
    ((s.subst (canon2 ks.length order)).flatten).RootsAll (nfKinds ks order) := by
  intro k hk hrow
  have hk' : k < order.length := by rw [nfKinds_length] at hk; exact hk
  have hm : order.getD k 0 ∈ order := by simp [List.getElem?_eq_getElem hk']
  have hlt := hn _ hm
  have e : (nfKinds ks order)[k]? = some (ks.getD (order.getD k 0) .ty).norm :=
    nfKinds_getElem? hk'
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
  rw [e, Kind2.isRow_norm] at hrow
  have htv : ((canon2 ks.length order).row (order.getD k 0)).tailVar = some k := by
    simp only [canon2, hlt, ite_true, idxOf?_getD_nodup hnd hk', Tail2.tailVar]
  generalize order.getD k 0 = i at hlt hrow htv hm
  have hrow' : ks[i].isRow = true := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hrow
  exact Sig2.Rooted_flatten _ _ (Sig2.Rooted_subst' _ htv s (h _ hm hlt hrow'))

theorem ASig2.nfEx_wf' {Γ : Ctx2} {ks : List Kind2} {s : Sig2} (hk : (ASig2.ex ks s).WK Γ)
    (hr : s.RootsOcc ks) (hw : s.WF (ks ++ Γ)) : (ASig2.nfEx ks s).WF Γ := by
  refine ⟨canon2_rootsAll' (nfOrder_nodup _ _ _ _) (fun _ hi => (mem_nfOrder.mp hi).2.1)
    (fun i hi hlt hrow => ?_), Sig2.flatten_wf _ _ (Sig2.WF_subst canon2_ok s hk hw)⟩
  have hfv := Sig2.WK_fv s hk
  rcases List.mem_append.mp (mem_nfOrder.mp hi).1 with ht | hrw
  · exfalso
    have hty : i ∈ s.tyFv := by
      rcases List.mem_append.mp ht with h | h
      · exact Sig2.tyRoots_sub s i h
      · exact h
    have := hfv.1 i hty
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at this
    rw [this] at hrow; cases hrow
  · refine hr i hlt hrow ?_
    rcases List.mem_append.mp hrw with h | h
    · rcases List.mem_append.mp h with h | h
      · exact Sig2.compRoots_sub s i h
      · exact Sig2.tailRoots_sub s i h
    · exact h

/-- **`nf` of an `∃` whose occurring row binders are rooted is well-formed.** -/
theorem ASig2.nf_wf' {Γ : Ctx2} {ks : List Kind2} {s : Sig2} (hk : (ASig2.ex ks s).WK Γ)
    (hr : s.RootsOcc ks) (hw : s.WF (ks ++ Γ)) : (ASig2.ex ks s).nf.WF Γ :=
  ASig2.nfEx_wf' (s := s.nf) (Sig2.nf_wk s _ hk)
    (fun i hi hrow hfv => Sig2.Rooted_nf i s (hr i hi hrow (Sig2.rowFv_nf s i hfv)))
    (Sig2.nf_wf s _ hk hw)

/-! ## Lacks -/

theorem Ctx2.Lacks.union {Γ : Ctx2} {k : Nat} {A B C : List Label} (hA : Γ.Lacks k A)
    (hB : Γ.Lacks k B) (hs : ∀ l ∈ C, l ∈ A ∨ l ∈ B) : Γ.Lacks k C := by
  obtain ⟨L₁, h₁, a⟩ := hA; obtain ⟨L₂, h₂, b⟩ := hB
  rw [h₁] at h₂; cases h₂
  exact ⟨L₁, h₁, fun l hl => (hs l hl).elim (a l) (b l)⟩

/-! ## The stage 2a meet and join -/

mutual
  theorem Sig2.meet_wf {Γ : Ctx2} : ∀ (s₁ s₂ m : Sig2) (E : List DEqn) (C : List (Sig2 × Sig2)),
      Sig2.meet Γ s₁ s₂ = some (m, E, C) → s₁.WF Γ → s₂.WF Γ → m.WF Γ
    | .val _, .val _, m, E, C, h, _, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h; trivial
    | .typ _, .typ _, m, E, C, h, _, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h; trivial
    | .sig x, .sig _, m, E, C, h, w₁, _ => by
        simp only [Sig2.meet] at h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h; exact w₁
    | .rcomp _, .rcomp _, m, E, C, h, w₁, _ => by
        simp only [Sig2.meet] at h
        obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h; exact w₁
    | .fct _ _ _, .fct _ _ _, m, E, C, h, w₁, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h; exact w₁
    | .str r₁, .str r₂, m, E, C, h, w₁, w₂ => by
        simp only [Sig2.meet] at h
        split at h
        · rename_i fs E₀ C₀ hm
          obtain ⟨⟨nd₁, b₁⟩, lk₁, fw₁⟩ := w₁
          obtain ⟨⟨nd₂, b₂⟩, lk₂, fw₂⟩ := w₂
          obtain ⟨hl, hf⟩ := Row2.meetL_wf r₁ r₂ fs E₀ C₀ hm fw₁ (Row2.WF_of_fields fw₂)
          obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          let F := fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)
          have hlab : (Row2.ofFlat F t).labels = r₁.labels ++ (r₂.labels.filter (· ∉ r₁.labels)) := by
            rw [Row2.labels_ofFlat]
            simp only [F, List.map_append, hl, Row2.labels, List.filter_map]
            rfl
          have hsub : ∀ l ∈ (Row2.ofFlat F t).labels, l ∈ r₁.labels ∨ l ∈ r₂.labels := by
            intro l hl'
            rw [hlab, List.mem_append, List.mem_filter] at hl'
            exact hl'.imp id (fun h => h.1)
          refine ⟨⟨?_, ?_⟩, ?_, Row2.WF_ofFlat _ _ (fun p hp => ?_)⟩
          · rw [hlab]
            refine List.nodup_append.mpr ⟨nd₁, nd₂.filter _, fun a ha b hb e => ?_⟩
            subst e
            simp only [List.mem_filter, decide_eq_true_eq] at hb
            exact hb.2 ha
          · intro hb
            rcases hsub _ hb with h | h
            · exact b₁ h
            · exact b₂ h
          · intro j hj
            rw [Row2.ofFlat_tailVar] at hj
            subst hj
            split at ht
            · cases ht
            · rename_i k k' h₁ h₂
              split at ht
              · rename_i hc
                cases ht
                obtain ⟨rfl, -⟩ := hc
                exact Ctx2.Lacks.union (lk₁ _ h₁) (lk₂ _ h₂) hsub
              · cases ht
            · rename_i k h₁ h₂
              split at ht
              · rename_i hc
                cases ht
                refine Ctx2.Lacks.union (lk₁ _ h₁) (Ctx2.lacksB_sound hc) (fun l hl' => ?_)
                rw [hlab, List.mem_append, List.mem_filter] at hl'
                rcases hl' with h | h
                · exact .inl h
                · exact .inr (List.mem_filter.mpr ⟨h.1, h.2⟩)
              · cases ht
            · rename_i k h₁ h₂
              split at ht
              · rename_i hc
                cases ht
                refine Ctx2.Lacks.union (lk₂ _ h₂) (Ctx2.lacksB_sound hc) (fun l hl' => ?_)
                rcases hsub l hl' with h | h
                · by_cases h' : l ∈ r₂.labels
                  · exact .inl h'
                  · exact .inr (List.mem_filter.mpr ⟨h, by simpa using h'⟩)
                · exact .inl h
              · cases ht
          · rcases List.mem_append.mp hp with hp | hp
            · exact hf p hp
            · exact Row2.WF_of_fields fw₂ p (List.mem_filter.mp hp).1
        · cases h
    | .val _, .typ _, _, _, _, h, _, _ | .val _, .sig _, _, _, _, h, _, _
    | .val _, .str _, _, _, _, h, _, _ | .val _, .rcomp _, _, _, _, h, _, _
    | .val _, .fct _ _ _, _, _, _, h, _, _ | .typ _, .val _, _, _, _, h, _, _
    | .typ _, .sig _, _, _, _, h, _, _ | .typ _, .str _, _, _, _, h, _, _
    | .typ _, .rcomp _, _, _, _, h, _, _ | .typ _, .fct _ _ _, _, _, _, h, _, _
    | .sig _, .val _, _, _, _, h, _, _ | .sig _, .typ _, _, _, _, h, _, _
    | .sig _, .str _, _, _, _, h, _, _ | .sig _, .rcomp _, _, _, _, h, _, _
    | .sig _, .fct _ _ _, _, _, _, h, _, _ | .str _, .val _, _, _, _, h, _, _
    | .str _, .typ _, _, _, _, h, _, _ | .str _, .sig _, _, _, _, h, _, _
    | .str _, .rcomp _, _, _, _, h, _, _ | .str _, .fct _ _ _, _, _, _, h, _, _
    | .rcomp _, .val _, _, _, _, h, _, _ | .rcomp _, .typ _, _, _, _, h, _, _
    | .rcomp _, .sig _, _, _, _, h, _, _ | .rcomp _, .str _, _, _, _, h, _, _
    | .rcomp _, .fct _ _ _, _, _, _, h, _, _ | .fct _ _ _, .val _, _, _, _, h, _, _
    | .fct _ _ _, .typ _, _, _, _, h, _, _ | .fct _ _ _, .sig _, _, _, _, h, _, _
    | .fct _ _ _, .str _, _, _, _, h, _, _ | .fct _ _ _, .rcomp _, _, _, _, h, _, _ => by
        simp [Sig2.meet] at h
  /-- The left fields, met with the right's: the left's labels, well-formed fields. -/
  theorem Row2.meetL_wf {Γ : Ctx2} : ∀ (r₁ r₂ : Row2) (fs : List (Label × Sig2))
      (E : List DEqn) (C : List (Sig2 × Sig2)), Row2.meetL Γ r₁ r₂ = some (fs, E, C) →
      r₁.WF Γ → (∀ p ∈ r₂.fields, p.2.WF Γ) →
      fs.map Prod.fst = r₁.labels ∧ ∀ p ∈ fs, p.2.WF Γ
    | .nil, _, fs, E, C, h, _, _ => by
        simp only [Row2.meetL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ⟨rfl, fun _ h => by simp at h⟩
    | .tail (.var _), _, fs, E, C, h, _, _ => by
        simp only [Row2.meetL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact ⟨rfl, fun _ h => by simp at h⟩
    | .tail (.nest r), r₂, fs, E, C, h, w, w₂ => by
        simp only [Row2.meetL] at h
        exact Row2.meetL_wf r r₂ fs E C h w w₂
    | .cons l s r, r₂, fs, E, C, h, ⟨ws, wr⟩, w₂ => by
        simp only [Row2.meetL] at h
        split at h
        · cases h
        · rename_i m E₁ C₁ hm
          obtain ⟨hl, hf⟩ := Row2.meetL_wf r r₂ m E₁ C₁ hm wr w₂
          have hlab : (Row2.cons l s r).labels = l :: r.labels := rfl
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, -⟩ := h
            refine ⟨by simp [hl, hlab], fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp
            · exact ws
            · exact hf p hp
          · rename_i s' hs'
            split at h
            · rename_i ms E' C' hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -, -⟩ := h
              refine ⟨by simp [hl, hlab], fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact Sig2.meet_wf s s' ms E' C' hms ws (w₂ _ (List.mem_of_lookup hs'))
              · exact hf p hp
            · cases h
end

/-- **The stage 2a join is well-formed.** -/
theorem ASig2.join_wf {Γ : Ctx2} {x y z : ASig2} (hkx : x.WK Γ) (hky : y.WK Γ) (hx : x.WF Γ)
    (hy : y.WF Γ) (h : ASig2.join Γ x y = some z) : z.WF Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.join, reduceCtorEq] at h
  rename_i r₁ r₂
  split at h
  · rename_i hall
    split at h
    · rename_i m E C hm
      split at h
      · rename_i θ hθ
        split at h
        · cases h
          have a := ASig2.left_wk (ks₂ := ks₂) hkx
          have b := ASig2.right_wk (ks₁ := ks₁) hky
          obtain ⟨hmw, hE⟩ := Sig2.meet_wk _ _ m E C hm a b
          have hwk := Sig2.WK_substK (ofTy_kok (unifyD_wk hE hθ)) m hmw
          have hmf := Sig2.meet_wf _ _ m E C hm (ASig2.left_wf (ks₂ := ks₂) hx.2)
            (ASig2.right_wf (ks₁ := ks₁) hy.2)
          have hmf' : (m.subst (Subst2.ofTy θ)).WF (ks₂ ++ ks₁ ++ Γ) := by
            refine Sig2.WF_tyIrrel (σ := Subst2.id) (σ' := Subst2.ofTy θ) rfl m ?_
            rw [Sig2.subst_id]; exact hmf
          refine ASig2.nf_wf' (ks := ks₂ ++ ks₁)
            (by show Sig2.WK ((ks₂ ++ ks₁) ++ Γ) _; exact hwk)
            (fun i hi hrow _ => ?_) hmf'
          simp only [Bool.and_eq_true] at hall
          have hty : (ks₂ ++ ks₁)[i] = .ty := by
            rw [List.getElem_append]
            split
            · exact Kind2.allTy_spec hall.2 _ _
            · exact Kind2.allTy_spec hall.1 _ _
          rw [hty] at hrow; cases hrow
        · cases h
      · cases h
    · cases h
  · cases h

end RowModules
