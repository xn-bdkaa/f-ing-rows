import RowModules.Decl2Sound
import RowModules.ElabWK
import RowModules.Match2GenSolverOk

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

/-! ## The 2b join, as a hypothesis for now -/

/-- The stage 2b join returns well-formed signatures (proved in `JoinFlexWF.lean`). -/
def JoinFlexWF : Prop :=
  ∀ (Γ : Ctx2) (ks₁ ks₂ : List Kind2) (r₁ r₂ : Row2) (z : ASig2),
    (ASig2.ex ks₁ (.str r₁)).WK Γ → (ASig2.ex ks₂ (.str r₂)).WK Γ →
    (ASig2.ex ks₁ (.str r₁)).WF Γ → (ASig2.ex ks₂ (.str r₂)).WF Γ →
    ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ = some z → z.WF Γ

theorem ASig2.joinB_wf (hj : JoinFlexWF) {Γ : Ctx2} {x y z : ASig2} (hkx : x.WK Γ)
    (hky : y.WK Γ) (hx : x.WF Γ) (hy : y.WF Γ) (h : ASig2.joinB Γ x y = some z) : z.WF Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.joinB, reduceCtorEq] at h
  split at h
  · exact ASig2.join_wf hkx hky hx hy h
  · exact hj _ _ _ _ _ _ hkx hky hx hy h

/-! ## Records -/

theorem Row2.access_mem {l : Label} : ∀ {r : Row2} {p : List Label} {c : Sig2},
    r.access l = some (p, c) → (l, c) ∈ r.fields
  | .nil, _, _, h => by simp [Row2.access] at h
  | .cons k c' rest, p, c, h => by
      simp only [Row2.access] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rename_i hk; subst hk; simp [Row2.fields]
      · split at h
        · simp at h
        · simp only [Row2.fields]; exact List.mem_cons_of_mem _ (Row2.access_mem h)
  | .tail (.var _), _, _, h => by simp [Row2.access] at h
  | .tail (.nest r), p, c, h => by
      simp only [Row2.access, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', c'⟩, h', e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact Row2.access_mem (r := r) h'

theorem Sig2.rooted_str_iff {i : Nat} {r : Row2} :
    (Sig2.str r).Rooted i ↔ r.tailVar = some i ∨ ∃ p ∈ r.fields, p.2.Rooted i := by
  refine ⟨fun h => h.imp id Row2.mem_of_RootedIn, fun h => h.imp id ?_⟩
  rintro ⟨⟨l, c⟩, hp, hc⟩; exact Row2.RootedIn_of_mem hp hc

theorem Sig2.WF_str_ofFlat {Γ : Ctx2} {fs : List (Label × Sig2)} {t : Option Nat}
    (hnd : (fs.map Prod.fst).Nodup) (hb : tailLabel ∉ fs.map Prod.fst)
    (hlk : ∀ j, t = some j → Γ.Lacks j (fs.map Prod.fst)) (hw : ∀ p ∈ fs, p.2.WF Γ) :
    (Sig2.str (Row2.ofFlat fs t)).WF Γ := by
  refine ⟨⟨?_, ?_⟩, fun j hj => ?_, Row2.WF_ofFlat _ _ hw⟩
  · rw [Row2.labels_ofFlat]; exact hnd
  · rw [Row2.labels_ofFlat]; exact hb
  · rw [Row2.ofFlat_tailVar] at hj; rw [Row2.labels_ofFlat]; exact hlk j hj

theorem closedRec_one_wf {Γ : Ctx2} {l : Label} {s : Sig2} (hl : l ≠ tailLabel) (h : s.WF Γ) :
    (closedRec [(l, s)]).WF Γ :=
  Sig2.WF_str_ofFlat (by simp) (by simpa [eq_comm] using hl) (fun _ h => by cases h)
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h)

theorem closedRec_one_rooted {l : Label} {s : Sig2} {i : Nat} (h : s.Rooted i) :
    (closedRec [(l, s)]).Rooted i :=
  Sig2.rooted_str_iff.mpr (.inr ⟨(l, s), by simp [Row2.ofFlat_fields], h⟩)

theorem closedRec_labels {fs : List (Label × Sig2)} :
    (match closedRec fs with | .str r => r.labels | _ => []) = fs.map Prod.fst := by
  simp [closedRec, Row2.labels_ofFlat]

/-! ## Sequencing records -/

theorem seqRow_noTail {Γc : Ctx2} {ovr : Bool} {curS rB R : Row2}
    (h : seqRow Γc ovr curS rB = some R) : tailLabel ∉ rB.labels := by
  simp only [seqRow] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simpa using hc.2
  · cases h

theorem seqRow_wf {Γc : Ctx2} {ovr : Bool} {curS rB R : Row2} (hc : (Sig2.str curS).WF Γc)
    (hb : (Sig2.str rB).WF Γc) (h : seqRow Γc ovr curS rB = some R) : (Sig2.str R).WF Γc := by
  obtain ⟨⟨ndc, bc⟩, lkc, fwc⟩ := hc
  obtain ⟨⟨ndb, bb⟩, lkb, fwb⟩ := hb
  simp only [seqRow] at h
  split at h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    let fsY := curS.fields.filter (·.1 ∉ rB.labels)
    have hY : fsY.map Prod.fst = curS.labels.filter (· ∉ rB.labels) := by
      simp only [fsY, Row2.labels, List.filter_map]; rfl
    have hlab : (fsY ++ rB.fields).map Prod.fst = curS.labels.filter (· ∉ rB.labels) ++ rB.labels := by
      rw [List.map_append, hY]; rfl
    have hsub : ∀ l ∈ (fsY ++ rB.fields).map Prod.fst, l ∈ curS.labels ∨ l ∈ rB.labels := by
      intro l hl
      rw [hlab, List.mem_append, List.mem_filter] at hl
      exact hl.imp (fun h => h.1) id
    refine Sig2.WF_str_ofFlat ?_ ?_ (fun j hj => ?_) (fun p hp => ?_)
    · rw [hlab]
      refine List.nodup_append.mpr ⟨ndc.filter _, ndb, fun a ha b hb e => ?_⟩
      subst e
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact ha.2 hb
    · intro hm
      rcases hsub _ hm with h | h
      · exact bc h
      · exact bb h
    · subst hj
      split at ht
      · cases ht
      · rename_i k hk _
        split at ht
        · rename_i hl
          cases ht
          refine Ctx2.Lacks.union (lkc _ hk) (Ctx2.lacksB_sound hl) (fun l hl' => ?_)
          rcases hsub l hl' with h | h
          · exact .inl h
          · exact .inr h
        · cases ht
      · rename_i k _ hk
        split at ht
        · rename_i hl
          cases ht
          refine Ctx2.Lacks.union (lkb _ hk) (Ctx2.lacksB_sound hl) (fun l hl' => ?_)
          rw [hlab, List.mem_append] at hl'
          rcases hl' with h | h
          · exact .inr (by rw [← hY] at h; exact h)
          · exact .inl h
        · cases ht
      · cases ht
    · rcases List.mem_append.mp hp with hp | hp
      · exact Row2.WF_of_fields fwc p (List.mem_filter.mp hp).1
      · exact Row2.WF_of_fields fwb p hp
  · cases h

/-- Without shadowing, rooted variables stay rooted. -/
theorem seqRow_rooted {Γc : Ctx2} {curS rB R : Row2} {i : Nat}
    (h : seqRow Γc false curS rB = some R)
    (hi : (Sig2.str curS).Rooted i ∨ (Sig2.str rB).Rooted i) : (Sig2.str R).Rooted i := by
  simp only [seqRow] at h
  split at h
  · rename_i hc
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hall : curS.fields.filter (·.1 ∉ rB.labels) = curS.fields :=
      List.filter_eq_self.mpr (by
        have := hc.1
        rw [List.length_filter_eq_length_iff] at this
        exact this)
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hall] at ht ⊢
    rw [Sig2.rooted_str_iff, Row2.ofFlat_tailVar, Row2.ofFlat_fields]
    rcases hi with hi | hi <;> rw [Sig2.rooted_str_iff] at hi
    · rcases hi with hi | ⟨p, hp, hr⟩
      · left
        cases hB : rB.tailVar with
        | none =>
            simp only [hi, hB] at ht
            split at ht
            · cases ht; rfl
            · cases ht
        | some _ => simp [hi, hB] at ht
      · exact .inr ⟨p, List.mem_append_left _ hp, hr⟩
    · rcases hi with hi | ⟨p, hp, hr⟩
      · left
        cases hC : curS.tailVar with
        | none =>
            simp only [hi, hC] at ht
            split at ht
            · cases ht; rfl
            · cases ht
        | some _ => simp [hi, hC] at ht
      · exact .inr ⟨p, List.mem_append_right _ hp, hr⟩
  · cases h

/-! ## Contexts and name resolution -/

/-- The environment's signatures are well-formed in the context's kinds. -/
def EnvWF (Γ : Ctx2) (E : Env2) : Prop := ∀ e ∈ E, e.sig.WF Γ

/-- The invariant of elaboration contexts: well-kinded and well-formed environment. -/
def CxOk (C : Cx) : Prop := CxWK C ∧ EnvWF C.kinds C.env

theorem CxOk.bind {C : Cx} (h : CxOk C) (ks : List Kind2) (ns : List (Option String)) :
    CxOk (C.bind ks ns) := by
  refine ⟨h.1.bind ks ns, fun e he => ?_⟩
  simp only [Cx.bind, Env2.shift, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact Sig2.WF_rename (Ctx2.RenOk.shift C.kinds ks) _ (h.2 e₀ he₀)

theorem CxOk.push {C : Cx} (h : CxOk C) {e : Entry2} (hk : e.sig.WK C.kinds)
    (hw : e.sig.WF C.kinds) : CxOk (C.push e) := by
  refine ⟨h.1.push hk, fun e' he' => ?_⟩
  simp only [Cx.push, List.mem_cons] at he'
  rcases he' with rfl | he'
  · exact hw
  · exact h.2 e' he'

theorem walkPath2_wf {Γ : Ctx2} :
    ∀ (p : SPath) (t : Tm) (s : Sig2) (t' : Tm) (s' : Sig2),
      s.WF Γ → walkPath2 p (t, s) = some (t', s') → s'.WF Γ
  | [], t, s, t', s', hs, h => by
      simp only [walkPath2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact hs
  | l :: p, t, .str r, t', s', hs, h => by
      simp only [walkPath2] at h
      split at h
      · rename_i q c hac
        exact walkPath2_wf p _ c t' s' (Row2.WF_of_mem hs.2.2 (Row2.access_mem hac)) h
      · cases h
  | _ :: _, _, .val _, _, _, _, h | _ :: _, _, .typ _, _, _, _, h
  | _ :: _, _, .sig _, _, _, _, h | _ :: _, _, .rcomp _, _, _, _, h
  | _ :: _, _, .fct _ _ _, _, _, _, h => by simp [walkPath2] at h

theorem Env2.find_wf {Γ : Ctx2} (x : String) :
    ∀ (E : Env2) (k : Nat) (t : Tm) (s : Sig2), EnvWF Γ E →
      E.find x k = some (t, s) → s.WF Γ
  | [], _, _, _, _, h => by simp [Env2.find] at h
  | e :: E, k, t, s, hE, h => by
      have hrec : Env2.find x E (k + 1) = some (t, s) → s.WF Γ := fun h' =>
        Env2.find_wf x E (k + 1) t s (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) h'
      have he := hE e List.mem_cons_self
      simp only [Env2.find] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; exact he
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i q c hac
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            rw [hr] at he
            exact Row2.WF_of_mem he.2.2 (Row2.access_mem hac)
          · exact hrec h
        · exact hrec h

theorem Env2.resolve_wf {Γ : Ctx2} {E : Env2} {p : SPath} {t : Tm} {s : Sig2}
    (hE : EnvWF Γ E) (h : E.resolve p = some (t, s)) : s.WF Γ := by
  cases p with
  | nil => simp [Env2.resolve] at h
  | cons x p =>
      simp only [Env2.resolve, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t₀, s₀⟩, hf, h⟩ := h
      exact walkPath2_wf p t₀ s₀ t s (Env2.find_wf x E 0 t₀ s₀ hE hf) h

/-! ## Signatures -/

/-- The body of `∃ks. Σ` is well-formed (rootedness not asked). -/
def ASig2.BodyWF (Γ : Ctx2) : ASig2 → Prop
  | .ex ks s => s.WF (ks ++ Γ)

theorem bin_wf {Γ : Ctx2} {op : ASig2 → ASig2 → Option ASig2}
    (hop : ∀ x y z, x.WK Γ → y.WK Γ → x.WF Γ → y.WF Γ → op x y = some z → z.WF Γ)
    {a b : Option ASig2} (ha : ∀ x, a = some x → x.WK Γ ∧ x.WF Γ)
    (hb : ∀ y, b = some y → y.WK Γ ∧ y.WF Γ) {z : ASig2}
    (h : (do op (← a) (← b)) = some z) : z.WF Γ := by
  cases a with
  | none => simp at h
  | some x =>
    cases b with
    | none => simp at h
    | some y =>
      have hx := ha x rfl; have hy := hb y rfl
      exact hop x y z hx.1 hy.1 hx.2 hy.2 h

theorem rowAt_ok {Δ : Ctx2} {j : Nat} {L : List Label} {r : Row2} (hj : Δ[j]? = some (.row L))
    (hk : r.WK Δ) (hw : r.WF Δ) (hf : (Tail2.nest r).Fits Δ L) : (rowAt j r).Ok Δ Δ := by
  refine ⟨fun i hi => by simp only [rowAt]; exact hi, fun i L' hi => ?_⟩
  simp only [rowAt]
  split
  · rename_i e; subst e
    rw [hj, Option.some.injEq, Kind2.row.injEq] at hi; subst hi
    exact ⟨hk, hw, hf⟩
  · exact ⟨⟨L', hi⟩, trivial, Tail2.var_fits hi⟩

mutual
  theorem elabS2_wf (hj : JoinFlexWF) : ∀ (C : Cx) (S : SigE2) (x : ASig2), CxOk C →
      elabS2 C S = some x → x.WF C.kinds
    | C, .path p, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i t x' hr
          cases h
          exact Env2.resolve_wf hC.2 hr
        · cases h
    | C, .decls Ds tl, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks r hd
          have hw := (elabDs2_wf hj C false [] .nil Ds _ hC trivial
            (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
              (fun _ h => by cases h))
            (fun _ i hi => by simp at hi) hd).2 rfl
          split at h
          · cases h; exact hw
          · rename_i ρ
            split at h
            · rename_i j hjj
              split at h
              · rename_i hc
                cases h
                obtain ⟨hn, hl⟩ := hc
                obtain ⟨hr, ⟨⟨nd, b⟩, _, fw⟩⟩ := hw
                refine ⟨fun i hi hrow => ?_, ?_⟩
                · rcases hr i hi hrow with h | h
                  · rw [hn] at h; cases h
                  · obtain ⟨p, hp, hpr⟩ := Row2.mem_of_RootedIn h
                    exact Sig2.rooted_str_iff.mpr (.inr ⟨p, by rw [Row2.ofFlat_fields]; exact hp, hpr⟩)
                · exact Sig2.WF_str_ofFlat nd b
                    (fun k hk => by cases hk; exact Ctx2.lacksB_sound hl)
                    (Row2.WF_of_fields fw)
              · cases h
            · cases h
        · cases h
    | C, .fct rows X S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s hs
          have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
          have hsk := elabS2_wk _ S₁ _ hC₁.1 hs
          have hsw := elabS2_wf hj _ S₁ _ hC₁ hs
          have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s })
            hsk hsw.2
          obtain ⟨x₀, hx₀, h⟩ := Option.bind_eq_some_iff.mp h
          have hxw := elabS2_wf hj _ S₂ _ hC₂ hx₀
          split at h
          · rename_i hr
            cases h
            simp only [Cx.push, Cx.bind] at hsw hxw
            refine ⟨fun i hi => by simp at hi, ?_⟩
            show Sig2.WF _ (.fct _ _ _)
            simp only [List.nil_append]
            refine ⟨Sig2.rootsAllB_sound hr, ?_, ?_⟩
            · rw [List.append_assoc]; exact hsw.2
            · rw [List.append_assoc]; exact hxw
          · cases h
        · cases h
    | C, .ext S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wf (fun _ _ _ _ _ hx hy hz => (ASig2.ext_sub hx hy hz).1)
          (fun x hx => ⟨elabS2_wk C S₁ x hC.1 hx, elabS2_wf hj C S₁ x hC hx⟩)
          (fun y hy => ⟨elabS2_wk C S₂ y hC.1 hy, elabS2_wf hj C S₂ y hC hy⟩) h
    | C, .remove S p, x, hC, h => by
        simp only [elabS2] at h
        cases hS : elabS2 C S with
        | none => simp [hS] at h
        | some y =>
          simp only [hS, Option.bind_some] at h
          exact (ASig2.remove_sub p (elabS2_wk C S y hC.1 hS) (elabS2_wf hj C S y hC hS) h).1
    | C, .diff S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wf (fun _ _ _ hkx _ hx _ hz => (ASig2.diff_sub hkx hx hz).1)
          (fun x hx => ⟨elabS2_wk C S₁ x hC.1 hx, elabS2_wf hj C S₁ x hC hx⟩)
          (fun y hy => ⟨elabS2_wk C S₂ y hC.1 hy, elabS2_wf hj C S₂ y hC hy⟩) h
    | C, .over S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wf (fun _ _ _ hkx hky hx hy hz => (ASig2.override_sub hkx hky hx hy hz).1)
          (fun x hx => ⟨elabS2_wk C S₁ x hC.1 hx, elabS2_wf hj C S₁ x hC hx⟩)
          (fun y hy => ⟨elabS2_wk C S₂ y hC.1 hy, elabS2_wf hj C S₂ y hC hy⟩) h
    | C, .join S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wf (fun _ _ _ hkx hky hx hy hz => ASig2.joinB_wf hj hkx hky hx hy hz)
          (fun x hx => ⟨elabS2_wk C S₁ x hC.1 hx, elabS2_wf hj C S₁ x hC hx⟩)
          (fun y hy => ⟨elabS2_wk C S₂ y hC.1 hy, elabS2_wf hj C S₂ y hC hy⟩) h
    | C, .with_ S Ds, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks r hS
          have hk := elabS2_wk C S _ hC.1 hS
          have hw := elabS2_wf hj C S _ hC hS
          obtain ⟨⟨ks', s'⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
          have hbk := elabDs2_wk C true ks r Ds _ hC.1 hk hy
          have hbw := (elabDs2_wf hj C true ks r Ds _ hC hk hw.2 (fun h => by cases h) hy).1
          obtain ⟨zk, zw, -⟩ := ASig2.close_spec hbk hbw hz
          exact ASig2.nf_wf _ _ zk zw
        · cases h
    | C, .whereRow S p S', x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s r hS hS'
          have hsk : s.WK (ks ++ C.kinds) := elabS2_wk C S _ hC.1 hS
          have hsw := elabS2_wf hj C S _ hC hS
          have hrk : r.WK C.kinds := by
            have := elabS2_wk C S' _ hC.1 hS'
            simpa [ASig2.WK, Sig2.WK] using this
          have hrw : (Sig2.str r).WF C.kinds := by
            have := elabS2_wf hj C S' _ hC hS'
            simpa [ASig2.WF] using this.2
          split at h
          · split at h
            · rename_i rc j _ _
              split at h
              · rename_i L hL
                split at h
                · rename_i hfit
                  cases h
                  have hlt : j < ks.length := (List.getElem?_eq_some_iff.mp hL).1
                  have hΔ : (ks ++ C.kinds)[j]? = some (.row L) := by
                    rw [List.getElem?_append_left hlt]; exact hL
                  have hren := Ctx2.RenOk.shift C.kinds ks
                  have hok := rowAt_ok (r := r.rename (· + ks.length)) hΔ
                    (Row2.WK_rename hren r hrk) (Row2.WF_rename hren r hrw.2.2)
                    (by
                      have := Tail2.Fits_rename hren (Tail2.fitsB_sound hfit)
                      simpa [Tail2.rename] using this)
                  refine ASig2.nf_wf' (ks := ks)
                    (Sig2.WK_substK (rowAt_kok (Row2.WK_rename hren r hrk)) s hsk)
                    (fun i hi hrow hfv => ?_) (Sig2.WF_subst hok s hsk hsw.2)
                  have hij : i ≠ j := by
                    intro e; subst e
                    obtain ⟨k, hk, hik⟩ := Sig2.mem_rowFv_subst _ _ _ hfv
                    simp only [rowAt] at hik
                    split at hik
                    · -- inside the substituted row: its variables are above `ks`
                      simp only [Tail2.rowFv] at hik
                      have hfv' : i ∈ (Sig2.str (r.rename (· + ks.length))).rowFv := hik
                      rw [Row2.rename_eq_subst] at hfv'
                      obtain ⟨m, -, hm⟩ := Sig2.mem_rowFv_subst (.str r) _ _ hfv'
                      simp [Subst2.ofRen, Tail2.rowFv] at hm
                      omega
                    · simp only [Tail2.rowFv, List.mem_singleton] at hik
                      rename_i hne; subst hik
                      have hk' := hsw.1 _ hi hrow
                      exact absurd rfl hne
                  have hroot := hsw.1 i hi hrow
                  exact Sig2.Rooted_subst' _ (by simp [rowAt, hij, Tail2.tailVar]) s hroot
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
    | C, .whereType S p T, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s τ hS hT
          have hsk : s.WK (ks ++ C.kinds) := elabS2_wk C S _ hC.1 hS
          have hsw := elabS2_wf hj C S _ hC hS
          have hτ := elabTy2_wk hC.1 T τ hT
          split at h
          · rename_i k _
            split at h
            · cases h
              have hσk := tyAt_kok (k := k) (Ty.WK_rename (Ctx2.RenOk.shift C.kinds ks) τ hτ)
              refine ASig2.nf_wf _ _ (Sig2.WK_substK hσk s hsk) ⟨fun i hi hrow => ?_, ?_⟩
              · exact Sig2.Rooted_tyIrrel (σ := Subst2.id)
                  (σ' := tyAt k (τ.rename (· + ks.length))) rfl s
                  (by rw [Sig2.subst_id]; exact hsw.1 i hi hrow)
              · exact Sig2.WF_tyIrrel (σ := Subst2.id) (σ' := tyAt k (τ.rename (· + ks.length)))
                  rfl s (by rw [Sig2.subst_id]; exact hsw.2)
            · cases h
          · cases h
        · cases h
  theorem elabD2_wf (hj : JoinFlexWF) : ∀ (C : Cx) (D : DeclE2) (x : ASig2), CxOk C →
      elabD2 C D = some x → ∀ ks r, x = .ex ks (.str r) → tailLabel ∉ r.labels → x.WF C.kinds
    | C, .val l T, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2] at h
        obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun _ hi => by simp at hi, closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩
    | C, .typ l, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2, Option.some.injEq] at h
        subst h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        refine ⟨fun i hi hrow => ?_, closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩
        simp at hi; subst hi; cases hrow
    | C, .typEq l T, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2] at h
        obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun _ hi => by simp at hi, closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩
    | C, .module l S, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2] at h
        obtain ⟨⟨ks₀, s⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have hw := elabS2_wf hj C S _ hC hy
        exact ⟨fun i hi hrow => closedRec_one_rooted (hw.1 i hi hrow),
          closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) hw.2⟩
    | C, .sig l S, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun _ hi => by simp at hi,
          closedRec_one_wf (s := .sig y) (by simpa [Row2.labels_ofFlat, eq_comm] using hl)
            (elabS2_wf hj C S y hC hy)⟩
    | C, .include S, x, hC, h, _, _, _, _ => by
        simp only [elabD2] at h
        exact elabS2_wf hj C S x hC h
    | C, .rowAbs l L, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2, Option.some.injEq] at h
        subst h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        refine ⟨fun i hi _ => ?_, closedRec_one_wf (s := .rcomp (.tail (.var 0)))
          (by simpa [Row2.labels_ofFlat, eq_comm] using hl) ?_⟩
        · simp at hi; subst hi
          exact closedRec_one_rooted (s := .rcomp (.tail (.var 0))) rfl
        · exact ⟨⟨List.nodup_nil, by simp [Row2.labels, Row2.fields, Tail2.fields]⟩,
            fun j hj => by
              simp only [Row2.tailVar, Tail2.tailVar, Option.some.injEq] at hj
              subst hj; exact ⟨L, rfl, fun l hl => by simp [Row2.labels, Row2.fields, Tail2.fields] at hl⟩,
            trivial⟩
    | C, .rowEq l S, x, hC, h, ks, r, hx, hl => by
        simp only [elabD2] at h
        split at h
        · rename_i r₀ hS
          cases h
          simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          have hw := elabS2_wf hj C S _ hC hS
          exact ⟨fun _ hi => by simp at hi,
            closedRec_one_wf (s := .rcomp r₀) (by simpa [Row2.labels_ofFlat, eq_comm] using hl)
              (by simpa [ASig2.WF, Sig2.WF] using hw.2)⟩
        · cases h
  theorem elabDs2_wf (hj : JoinFlexWF) : ∀ (C : Cx) (ovr : Bool) (ks : List Kind2) (cur : Row2)
      (Ds : Decls2) (x : ASig2), CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) →
      (Sig2.str cur).WF (ks ++ C.kinds) → (ovr = false → (Sig2.str cur).RootsAll ks) →
      elabDs2 C ovr ks cur Ds = some x → x.BodyWF C.kinds ∧ (ovr = false → x.WF C.kinds)
    | C, ovr, ks, cur, .nil, x, hC, hk, hw, hr, h => by
        simp only [elabDs2, Option.some.injEq] at h
        subst h; exact ⟨hw, fun e => ⟨hr e, hw⟩⟩
    | C, ovr, ks, cur, .cons D Ds, x, hC, hk, hw, hr, h => by
        simp only [elabDs2] at h
        split at h
        · rename_i kd rD hD
          have hC' := (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hk hw
          have hdk := elabD2_wk _ D _ hC'.1 hD
          simp only [Cx.push, Cx.bind] at hdk
          split at h
          · rename_i cur' hs
            have hdw := elabD2_wf hj _ D _ hC' hD kd rD rfl (seqRow_noTail hs)
            simp only [Cx.push, Cx.bind] at hdw
            have hren := Ctx2.RenOk.shift (ks ++ C.kinds) kd
            have hcurk := Row2.WK_rename hren cur hk
            have hcurw := Sig2.WF_rename hren (.str cur) hw
            have h₁ := seqRow_wk (Γc := kd ++ ks ++ C.kinds)
              (by simpa [List.append_assoc] using hcurk)
              (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using hdk) hs
            have h₂ := seqRow_wf (Γc := kd ++ ks ++ C.kinds)
              (by simpa [Sig2.rename, List.append_assoc] using hcurw)
              (by simpa [ASig2.WF, List.append_assoc] using hdw.2) hs
            refine elabDs2_wf hj C ovr (kd ++ ks) cur' Ds x hC h₁
              (by simpa [List.append_assoc] using h₂) (fun e i hi hrow => ?_) h
            subst e
            refine seqRow_rooted hs ?_
            by_cases hik : i < kd.length
            · right
              have := hdw.1 i hik (by simpa [List.getElem_append_left hik] using hrow)
              exact this
            · left
              have hi' : i - kd.length < ks.length := by simp at hi; omega
              have hrow' : ks[i - kd.length].isRow := by
                rw [List.getElem_append_right (by omega)] at hrow; exact hrow
              have := Sig2.Rooted_rename (· + kd.length) _ _ (hr rfl _ hi' hrow')
              simp only [show i - kd.length + kd.length = i by omega] at this
              exact this
          · cases h
        · cases h
end

/-! ## Modules -/

theorem witWKB_row {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : witWKB Γ ks ts rs = true) {i : Nat} (hi : i < ks.length) {L : List Label}
    (hk : ks[i] = .row L) : (rs i).WK Γ := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, hk] at this
  exact Tail2.wkB_sound _ this

/-- `finishM` returns a well-formed signature when the body is well-kinded and well-formed. -/
theorem finishM_wf {kt : Bool} {C : Cx} {ks : List Kind2} {s : Sig2} {e e' : Tm} {y : ASig2}
    (hk : s.WK (ks ++ C.kinds)) (hw : s.WF (ks ++ C.kinds))
    (h : finishM kt C (.ex ks s) e = some (y, e')) : y.WF C.kinds :=
  (ASig2.close_spec hk hw (finishM_close h)).2.1

mutual
  theorem elabM2_wf (hj : JoinFlexWF) : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm), CxOk C →
      elabM2 C M = some (x, e) → x.WF C.kinds
    | C, .path p, x, e, hC, h => by
        simp only [elabM2] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨fun _ hi => by simp at hi, by simpa using Env2.resolve_wf hC.2 hr⟩
    | C, .struct Bs, x, e, hC, h => by
        simp only [elabM2] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        have hk := (elabBs2_ws C [] .nil _ Bs _ e₀ hC.1 trivial
          (pack0_ws (t := .rnil) (T := .rnil) trivial trivial) hb).1
        have hw := elabBs2_wf hj C [] .nil _ Bs _ e₀ hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h)) hb
        exact finishM_wf hk hw h
    | C, .fct rows X S M, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s hs
          have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
          have hsk := elabS2_wk _ S _ hC₁.1 hs
          have hsw := elabS2_wf hj _ S _ hC₁ hs
          have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s })
            hsk hsw.2
          obtain ⟨⟨x₀, e₀⟩, hx₀, h⟩ := Option.bind_eq_some_iff.mp h
          have hxw := elabM2_wf hj _ M _ _ hC₂ hx₀
          split at h
          · rename_i hr
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp only [Cx.push, Cx.bind] at hsw hxw
            refine ⟨fun i hi => by simp at hi, ?_⟩
            show Sig2.WF _ (.fct _ _ _)
            simp only [List.nil_append]
            refine ⟨Sig2.rootsAllB_sound hr, ?_, ?_⟩
            · rw [List.append_assoc]; exact hsw.2
            · rw [List.append_assoc]; exact hxw
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts rs hm
            split at h
            · rename_i hchk
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨⟨⟨⟨⟨hs₂, hs⟩, hx⟩, hw⟩, -⟩, hex⟩ := hchk
              obtain ⟨c, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              have hf := Env2.resolve_wf hC.2 hr₁
              have hs₂w := Env2.resolve_wf hC.2 hr₂
              have hs₂k := Sig2.wkB_sound _ hs₂
              obtain ⟨hfit, -⟩ := matchApp_sound hm
              have hok : Subst2.WitOk C.kinds ks ts rs := by
                intro i hi
                split
                · rename_i hk; exact witWKB_ty hw hi hk
                · rename_i L hk
                  exact ⟨witWKB_row hw hi hk,
                    (rowWit_ok (exactRowsB_sound hex hi hk) hs₂k hs₂w).2, hfit i hi L hk⟩
              exact (ASig2.WF_inst hok (ASig2.wkB_sound _ hx) hf.2.2).1
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i x₀ e₀ y hM hS
          split at h
          · obtain ⟨c, _, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact elabS2_wf hj C S _ hC hS
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hext
            split at h
            · obtain ⟨body, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact (ASig2.ext_sub (elabM2_wf hj _ _ _ _ hC h₁) (elabM2_wf hj _ _ _ _ hC h₂) hext).1
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hov
            split at h
            · obtain ⟨body, _, h⟩ := Option.bind_eq_some_iff.mp h
              have ho : ASig2.override C.kinds (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) = some x := by
                rw [ASig2.override, ASig2.overrideWith_eq, hov]
                exact finishM_close h
              exact (ASig2.override_sub (elabM2_ws _ _ _ _ hC.1 h₁).1 (elabM2_ws _ _ _ _ hC.1 h₂).1
                (elabM2_wf hj _ _ _ _ hC h₁) (elabM2_wf hj _ _ _ _ hC h₂) ho).1
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · rename_i s' t s'' hs' _
            split at h
            · have hr : ASig2.remove p (.ex ks s) = some x := by
                simp only [ASig2.remove, hs', Option.bind_some]
                exact finishM_close h
              exact (ASig2.remove_sub p (elabM2_ws _ _ _ _ hC.1 hM).1
                (elabM2_wf hj _ _ _ _ hC hM) hr).1
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks r e₀ hM
          obtain ⟨hk₀, he₀⟩ := elabM2_ws _ _ _ _ hC.1 hM
          have hw₀ := elabM2_wf hj _ _ _ _ hC hM
          obtain ⟨⟨⟨ks', s'⟩, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          have hk := (elabBs2_ws C ks r e₀ Bs _ e₁ hC.1 hk₀ he₀ hb).1
          have hw := elabBs2_wf hj C ks r e₀ Bs _ e₁ hC hk₀ hw₀.2 hb
          exact finishM_wf hk hw h
        · cases h
  theorem elabB2_wf (hj : JoinFlexWF) : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm), CxOk C →
      elabB2 C B = some (x, e) → ∀ ks r, x = .ex ks (.str r) → tailLabel ∉ r.labels →
      x.WF C.kinds
    | C, .val l E, x, e, hC, h, ks, r, hx, hl => by
        simp only [elabB2] at h
        obtain ⟨⟨τ, t⟩, _, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun _ hi => by simp at hi, closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩
    | C, .typ l T, x, e, hC, h, ks, r, hx, hl => by
        simp only [elabB2] at h
        obtain ⟨τ, _, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun _ hi => by simp at hi, closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩
    | C, .module l M, x, e, hC, h, ks, r, hx, hl => by
        simp only [elabB2] at h
        split at h
        · rename_i ks₀ s e₀ hM
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          have hw := elabM2_wf hj C M _ _ hC hM
          exact ⟨fun i hi hrow => closedRec_one_rooted (hw.1 i hi hrow),
            closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) hw.2⟩
        · cases h
    | C, .sig l S, x, e, hC, h, ks, r, hx, hl => by
        simp only [elabB2] at h
        obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun _ hi => by simp at hi,
          closedRec_one_wf (s := .sig y) (by simpa [Row2.labels_ofFlat, eq_comm] using hl)
            (elabS2_wf hj C S y hC hy)⟩
    | C, .include M, x, e, hC, h, _, _, _, _ => by
        simp only [elabB2] at h
        exact elabM2_wf hj C M x e hC h
    | C, .row l S, x, e, hC, h, ks, r, hx, hl => by
        simp only [elabB2] at h
        split at h
        · rename_i r₀ hS
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          have hw := elabS2_wf hj C S _ hC hS
          exact ⟨fun _ hi => by simp at hi,
            closedRec_one_wf (s := .rcomp r₀) (by simpa [Row2.labels_ofFlat, eq_comm] using hl)
              (by simpa [ASig2.WF, Sig2.WF] using hw.2)⟩
        · cases h
  theorem elabBs2_wf (hj : JoinFlexWF) : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e₀ : Tm)
      (Bs : Binds2) (x : ASig2) (e : Tm), CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) →
      (Sig2.str cur).WF (ks ++ C.kinds) → elabBs2 C ks cur e₀ Bs = some (x, e) →
      x.BodyWF C.kinds
    | C, ks, cur, e₀, .nil, x, e, hC, hk, hw, h => by
        simp only [elabBs2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hw
    | C, ks, cur, e₀, .cons B Bs, x, e, hC, hk, hw, h => by
        simp only [elabBs2] at h
        split at h
        · rename_i kb rB eB hB
          have hC' := (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hk hw
          have hbk := (elabB2_ws _ B _ _ hC'.1 hB).1
          simp only [Cx.push, Cx.bind] at hbk
          split at h
          · rename_i R hR
            have hbw := elabB2_wf hj _ B _ _ hC' hB kb rB rfl (seqRow_noTail hR)
            simp only [Cx.push, Cx.bind] at hbw
            have hren := Ctx2.RenOk.shift (ks ++ C.kinds) kb
            have hcurk := Row2.WK_rename hren cur hk
            have hcurw := Sig2.WF_rename hren (.str cur) hw
            have h₁ := seqRow_wk (Γc := kb ++ ks ++ C.kinds)
              (by simpa [List.append_assoc] using hcurk)
              (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using hbk) hR
            have h₂ := seqRow_wf (Γc := kb ++ ks ++ C.kinds)
              (by simpa [Sig2.rename, List.append_assoc] using hcurw)
              (by simpa [ASig2.WF, List.append_assoc] using hbw.2) hR
            split at h
            · exact elabBs2_wf hj C (kb ++ ks) R _ Bs x e hC h₁
                (by simpa [List.append_assoc] using h₂) h
            · cases h
          · cases h
        · cases h
end

/-- **Elaboration builds well-formed signatures** (given the 2b join's). -/
theorem elab_wf_of (hj : JoinFlexWF) {f : Nat} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabM2 ⟨[], [], [], f⟩ M = some (x, e)) : x.WF [] :=
  elabM2_wf hj _ M x e (by constructor <;> intro _ h <;> cases h) h

end RowModules
