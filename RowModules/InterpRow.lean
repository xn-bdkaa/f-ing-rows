import RowModules.InterpMono

/-!
# Rows from two-sided bounds (step 2 of `docs/levels.md`, 2026-12-23)

For rule (fct) with row binders `ks`, on the fragment of M4 (`M4Fo.lean`: rows occur only as record
tails reached through record fields) with signatures without binders otherwise (`Sig2.Mono`).

M4 proposes the **largest** row, and everything follows from monotonicity. An interpolated row is not
comparable to the given one, so both premises are proved from the bounds themselves:
* `dom_new`: the domain holds if every field of the new row is above the argument's (`DomOk`);
* `cod_new`: the codomain holds if every demanded field is there, below its bound (`CodOk`);
* `rowI_core`: if some rows of the right levels pass the premises, then the rows with `midL` of the
  bounds at each field do. A row parameter may occur any number of times, in the domain and the codomain.
-/

namespace RowModules

/-! ## The solver for one row -/

/-- The bounds of all problems; `flip` collects the lower ones instead of the upper ones. -/
def collectAll (n f : Nat) (flip : Bool) (probs : List Prob) : Bounds :=
  probs.foldl (init := ([], [])) fun acc p =>
    let c := collectA n f 0 0 (p.2.2 != flip) p.1 p.2.1
    (acc.1 ++ c.1, acc.2 ++ c.2)

/-- Enough steps to walk the problems. -/
def probFuel (probs : List Prob) : Nat := (probs.map fun p => p.1.ssz).sum + 2

/-- Row `j` with the field `h l` at each demanded label, and the demanded tail. -/
def rowOf (h : Label → Option Sig2) (j : Nat) (b : Bounds) : Option Tail2 :=
  match ((b.1.filter (·.1 == j)).map (·.2.1)).eraseDups.mapM fun l => (h l).map (l, ·) with
  | none => none
  | some fs => match ((b.2.filter (·.1 == j)).map (·.2)).eraseDups with
    | [] => some (.nest (Row2.ofFlat fs none))
    | [π] => some (.nest (Row2.ofFlat fs (some π)))
    | _ => none

theorem rowOf_spec {h : Label → Option Sig2} {b : Bounds} {j : Nat}
    (hg : ∀ l U, (j, l, U) ∈ b.1 → ∃ G, h l = some G)
    (htail : ∀ π π', (j, π) ∈ b.2 → (j, π') ∈ b.2 → π = π') :
    ∃ fs t, rowOf h j b = some (.nest (Row2.ofFlat fs t)) ∧ (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ b.1) ∧ h p.1 = some p.2) ∧
      (∀ l U, (j, l, U) ∈ b.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ b.2) := by
  have hlab : ∀ l, l ∈ ((b.1.filter (·.1 == j)).map (·.2.1)).eraseDups ↔ ∃ U, (j, l, U) ∈ b.1 :=
    fun l => by
      simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨⟨j', l', U⟩, ⟨h, rfl⟩, rfl⟩; exact ⟨U, h⟩
      · rintro ⟨U, h⟩; exact ⟨(j, l, U), ⟨h, rfl⟩, rfl⟩
  have ndl := List.eraseDups_nodup' ((b.1.filter (·.1 == j)).map (·.2.1))
  unfold rowOf
  generalize ((b.1.filter (·.1 == j)).map (·.2.1)).eraseDups = labels at hlab ndl ⊢
  obtain ⟨fs, hfs, hkeys, hval⟩ := mapM_pairs (h := h) labels
    (fun l hl => by obtain ⟨U, hU⟩ := (hlab l).mp hl; exact hg l U hU)
  rw [hfs]
  have htl₀ : ∀ π, π ∈ ((b.2.filter (·.1 == j)).map (·.2)).eraseDups ↔ (j, π) ∈ b.2 := fun π => by
    simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨j', π'⟩, ⟨h, rfl⟩, rfl⟩; exact h
    · intro h; exact ⟨(j, π), ⟨h, rfl⟩, rfl⟩
  have nd₀ := List.eraseDups_nodup' ((b.2.filter (·.1 == j)).map (·.2))
  generalize ((b.2.filter (·.1 == j)).map (·.2)).eraseDups = tails at htl₀ nd₀ ⊢
  have c₁ : (fs.map Prod.fst).Nodup := by rw [hkeys]; exact ndl
  have c₂ : ∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ b.1) ∧ h p.1 = some p.2 := fun p hp =>
    ⟨(hlab p.1).mp (by rw [← hkeys]; exact List.mem_map.mpr ⟨p, hp, rfl⟩), hval p hp⟩
  have c₃ : ∀ l U, (j, l, U) ∈ b.1 → ∃ G, (l, G) ∈ fs := fun l U hU => by
    have : l ∈ fs.map Prod.fst := by rw [hkeys]; exact (hlab l).mpr ⟨U, hU⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.mp this
    exact ⟨p.2, by rw [← e]; exact hp⟩
  match tails, htl₀, nd₀ with
  | [], htl₀, _ =>
    refine ⟨fs, none, rfl, c₁, c₂, c₃, fun π => ?_⟩
    simp only [reduceCtorEq, false_iff]
    intro hπ; have := (htl₀ π).mpr hπ; simp at this
  | [π], htl₀, _ =>
    refine ⟨fs, some π, rfl, c₁, c₂, c₃, fun π' => ?_⟩
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact (htl₀ π).mp (by simp)
    · intro hπ'; have := (htl₀ π').mpr hπ'; simpa [eq_comm] using this
  | π :: π' :: rest, htl₀, nd₀ =>
    have e := htail π π' ((htl₀ π).mp (by simp)) ((htl₀ π').mp (by simp))
    subst e
    simp at nd₀

/-! ## Instances of well-formed records have distinct labels -/

section Rows
variable {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs rs' : Nat → Tail2}

theorem inst_nodup (hw : WitFits Δ ks rs) {r : Row2} (h : (Sig2.str r).WF (ks ++ Δ)) :
    (r.subst (Subst2.inst ks.length 0 ts rs)).labels.Nodup := by
  rw [Row2.subst_labels]
  cases ht : r.tailVar with
  | none => simpa using h.1.1
  | some j =>
    by_cases hj : j < ks.length
    · obtain ⟨L, hL, hsub⟩ := h.2.1 j ht
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
      have f := (hw j hj L hL).1
      simp only [Subst2.inst, hj, ite_true]
      refine List.nodup_append.mpr ⟨h.1.1, f.1, fun a ha b hb e => ?_⟩
      subst e; exact f.2.2.1 a hb (hsub a ha)
    · simpa [Subst2.inst, hj, Tail2.fields] using h.1.1

/-! ## The premises for a new row -/

/-- What a new row must give at a reached pair of the domain. -/
def DomOk (Δ : Ctx2) (rs' : Nat → Tail2) (j : Nat) (r r' : Row2) : Prop :=
  (∀ p ∈ (rs' j).fields, ∃ A, (p.1, A) ∈ r'.fields ∧ Sub2 Δ A p.2) ∧
    ((rs' j).tailVar = none ∨ (rs' j).tailVar = r'.tailVar)

/-- **The domain.** -/
theorem dom_new {s : Sig2} (hs : s.Mono) : s.RowFO ks.length → ∀ {s' : Sig2},
    Sub2 Δ s' (s.subst (Subst2.inst ks.length 0 ts rs)) →
    (∀ r r', Reach s s' r r' → ∀ j, r.tailVar = some j → j < ks.length → DomOk Δ rs' j r r') →
    Sub2 Δ s' (s.subst (Subst2.inst ks.length 0 ts rs')) := by
  induction hs with
  | val => exact fun _ _ h _ => h
  | typ => exact fun _ _ h _ => h
  | fct _ _ _ _ => intro hf s' h _; rw [inst_rows_out (rs' := rs) hf]; exact h
  | @str r hn _ ih =>
    intro hf s' h hc
    obtain ⟨r', rfl⟩ := SubH.str_right h.choose_spec
    obtain ⟨t, f⟩ := Sub2.str_inv' (b := r.subst _) h
    refine Sub2.of_fields (r' := r.subst _) (fun p hp => ?_) ?_
    · rw [Row2.subst_fields] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨⟨l, c⟩, hlc, rfl⟩ := List.mem_map.mp hp
        obtain ⟨c₀, hc₀, d⟩ := f (Row2.mem_subst_fields hlc)
        exact ⟨c₀, hc₀, ih _ hlc (Row2.RowFO_of_mem (r := r) hf hlc) d fun r₁ r₁' hr =>
          hc r₁ r₁' (.field (lookup_of_mem_nodupL hn hlc) hc₀ hr)⟩
      · cases ht : r.tailVar with
        | none => rw [ht] at hp; cases hp
        | some j =>
          rw [ht] at hp
          by_cases hj : j < ks.length
          · simp only [Subst2.inst, hj, ite_true] at hp
            exact (hc r r' .here j ht hj).1 p hp
          · simp [Subst2.inst, hj, Tail2.fields] at hp
    · unfold Row2.TailLe at t ⊢
      rw [Row2.subst_tailVar] at t ⊢
      cases ht : r.tailVar with
      | none => exact .inl rfl
      | some j =>
        rw [ht] at t
        by_cases hj : j < ks.length
        · simpa [Subst2.inst, hj] using (hc r r' .here j ht hj).2
        · simpa [Subst2.inst, hj] using t

/-- **The codomain.** -/
theorem cod_new (hw : WitFits Δ ks rs) {C : Sig2} (hC : C.Mono) : C.RowFO ks.length →
    C.WF (ks ++ Δ) → ∀ {C' : Sig2}, Sub2 Δ (C.subst (Subst2.inst ks.length 0 ts rs)) C' →
    (∀ r r', Reach C C' r r' → ∀ j, r.tailVar = some j → j < ks.length → CodOk Δ rs' j r r') →
    Sub2 Δ (C.subst (Subst2.inst ks.length 0 ts rs')) C' := by
  induction hC with
  | val => exact fun _ _ _ h _ => h
  | typ => exact fun _ _ _ h _ => h
  | fct _ _ _ _ => intro hf _ C' h _; rw [inst_rows_out (rs' := rs) hf]; exact h
  | @str r hn _ ih =>
    intro hf wf C' h hc
    obtain ⟨r', rfl⟩ := SubH.str_left (a := r.subst _) h.choose_spec
    obtain ⟨t, f⟩ := Sub2.str_inv' (a := r.subst _) h
    refine Sub2.of_fields (r := r.subst _) (fun p hp => ?_) ?_
    · obtain ⟨c₀, hc₀, d⟩ := f (l := p.1) (s₂ := p.2) hp
      by_cases hin : p.1 ∈ r.labels
      · obtain ⟨⟨l, c⟩, hlc, e⟩ := List.mem_map.mp hin
        simp only at e
        have hm := Row2.mem_subst_fields (σ := Subst2.inst ks.length 0 ts rs) hlc
        have nd := inst_nodup (ts := ts) hw wf
        have e₁ := Row2.lookup_of_mem nd (e ▸ hc₀)
        rw [Row2.lookup_of_mem nd hm, Option.some.injEq] at e₁
        subst e₁
        refine ⟨_, e ▸ Row2.mem_subst_fields hlc,
          ih _ hlc (Row2.RowFO_of_mem (r := r) hf hlc) (Row2.WF_of_fields wf.2.2 _ hlc) d
            fun r₁ r₁' hr => hc r₁ r₁' (.field (lookup_of_mem_nodupL hn hlc) (e ▸ hp) hr)⟩
      · rw [Row2.subst_fields] at hc₀
        rcases List.mem_append.mp hc₀ with hc₀ | hc₀
        · obtain ⟨q, hq, e⟩ := List.mem_map.mp hc₀
          exact absurd (List.mem_map.mpr ⟨q, hq, (congrArg Prod.fst e :)⟩) hin
        · cases ht : r.tailVar with
          | none => rw [ht] at hc₀; cases hc₀
          | some j =>
            rw [ht] at hc₀
            by_cases hj : j < ks.length
            · obtain ⟨G, hG, dG⟩ := (hc r r' .here j ht hj).1 p hp hin
              refine ⟨G, ?_, dG⟩
              rw [Row2.subst_fields, ht]
              simp only [Subst2.inst, hj, ite_true]
              exact List.mem_append_right _ hG
            · simp [Subst2.inst, hj, Tail2.fields] at hc₀
    · unfold Row2.TailLe at t ⊢
      cases hπ : r'.tailVar with
      | none => exact .inl rfl
      | some π =>
        right
        rcases t with t | t
        · rw [hπ] at t; cases t
        rw [hπ, Row2.subst_tailVar] at t
        rw [Row2.subst_tailVar]
        cases ht : r.tailVar with
        | none => rw [ht] at t; cases t
        | some j =>
          rw [ht] at t
          by_cases hj : j < ks.length
          · simp only [Option.bind_some, Subst2.inst, hj, ite_true]
            exact ((hc r r' .here j ht hj).2 π hπ).symm
          · simpa [Subst2.inst, hj] using t

/-! ## Reached pairs of a derivation -/

theorem reach_mono : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' → b.Mono → (Sig2.str r').Mono
  | _, _, _, _, .here, h => h
  | _, _, _, _, .field _ hb hr, h => by cases h with | str _ f => exact reach_mono hr (f _ hb)

theorem reach_fields {Γ : Ctx2} : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' → b.WK Γ → b.WF Γ →
    ∀ p ∈ r'.fields, p.2.WK Γ ∧ p.2.WF Γ
  | _, _, _, _, .here, h, w => fun p hp =>
      ⟨((Row2.WK_iff _ _).mp h).1 p hp, Row2.WF_of_fields w.2.2 p hp⟩
  | _, _, _, _, .field _ hb hr, h, w =>
      reach_fields hr (((Row2.WK_iff _ _).mp h).1 _ hb) (Row2.WF_of_fields w.2.2 _ hb)

theorem reach_cod (hw : WitFits Δ ks rs) : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' →
    a.WF (ks ++ Δ) → Sub2 Δ (a.subst (Subst2.inst ks.length 0 ts rs)) b →
    Sub2 Δ (.str (r.subst (Subst2.inst ks.length 0 ts rs))) (.str r') ∧ (Sig2.str r).WF (ks ++ Δ)
  | _, _, _, _, .here, w, h => ⟨h, w⟩
  | _, _, _, _, .field (r₀ := r₀) hl hb hr, w, h => by
      obtain ⟨-, f⟩ := Sub2.str_inv' (a := r₀.subst _) h
      obtain ⟨c₀, hc₀, d⟩ := f hb
      have nd := inst_nodup (ts := ts) hw w
      have hlc := List.mem_of_lookup hl
      have e := Row2.lookup_of_mem nd hc₀
      rw [Row2.lookup_of_mem nd (Row2.mem_subst_fields hlc), Option.some.injEq] at e
      subst e
      exact reach_cod hw hr (Row2.WF_of_fields w.2.2 _ hlc) d

theorem reach_dom : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' → a.WF (ks ++ Δ) → b.Mono →
    Sub2 Δ b (a.subst (Subst2.inst ks.length 0 ts rs)) →
    Sub2 Δ (.str r') (.str (r.subst (Subst2.inst ks.length 0 ts rs))) ∧ (Sig2.str r).WF (ks ++ Δ)
  | _, _, _, _, .here, w, _, h => ⟨h, w⟩
  | _, _, _, _, .field (r₀ := r₀) hl hb hr, w, hm, h => by
      obtain ⟨-, f⟩ := Sub2.str_inv' (b := r₀.subst _) h
      have hlc := List.mem_of_lookup hl
      obtain ⟨c₀, hc₀, d⟩ := f (Row2.mem_subst_fields hlc)
      cases hm with
      | str nd fm =>
        have e := lookup_of_mem_nodupL nd hc₀
        rw [lookup_of_mem_nodupL nd hb, Option.some.injEq] at e
        subst e
        exact reach_dom hr (Row2.WF_of_fields w.2.2 _ hlc) (fm _ hb) d

end Rows

theorem reach_free {d : Nat} : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' → b.Free d →
    (Sig2.str r').Free d
  | _, _, _, _, .here, h => h
  | _, _, _, _, .field _ hb hr, h => reach_free hr (Free_fields h _ hb)

/-! ## A row parameter occurs in the domain -/

theorem reach_root {Δ : Ctx2} {σ : Subst2} {i : Nat} {s : Sig2} (hs : s.Mono) : s.Rooted i →
    ∀ {s' : Sig2}, Sub2 Δ s' (s.subst σ) → ∃ r r', Reach s s' r r' ∧ r.tailVar = some i := by
  induction hs with
  | val | typ => exact fun h => h.elim
  | fct => exact fun h => h.elim
  | @str r hn _ ih =>
    intro h s' d
    obtain ⟨r', rfl⟩ := SubH.str_right (b := r.subst σ) d.choose_spec
    rcases h with h | h
    · exact ⟨r, r', .here, h⟩
    · obtain ⟨⟨l, c⟩, hm, hc⟩ := Row2.mem_of_RootedIn h
      obtain ⟨c₀, hc₀, dc⟩ := (Sub2.str_inv' (b := r.subst σ) d).2 (Row2.mem_subst_fields hm)
      obtain ⟨q, q', hq, ht⟩ := ih _ hm hc dc
      exact ⟨q, q', .field (lookup_of_mem_nodupL hn hm) hc₀ hq, ht⟩

/-! ## The core -/

section Core
variable {Δ : Ctx2} {ks : List Kind2} {s C s' C' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
  {f : Nat} {h : Nat → Nat → Label → Option Sig2}

/-- **The core.** If the rows `rs` pass the premises of (fct), the solved ones do. `h n j l` is the
field interpolated for row `j` of level `n`; it is asked only where a field exists. -/
theorem rowI_core (hw : WitFits Δ ks rs) (ms : s.Mono) (mC : C.Mono) (ms' : s'.Mono) (mC' : C'.Mono)
    (sw : s.WF (ks ++ Δ)) (Cw : C.WF (ks ++ Δ)) (sk' : s'.WK Δ) (sw' : s'.WF Δ) (Ck' : C'.WK Δ)
    (Cw' : C'.WF Δ) (fs : s.RowFO ks.length) (fC : C.RowFO ks.length)
    (sr : s.RootsAll ks) (hd : Sub2 Δ s' (s.subst (Subst2.inst ks.length 0 ts rs)))
    (hc : Sub2 Δ (C.subst (Subst2.inst ks.length 0 ts rs)) C')
    (hfs : s.recDepth < f) (hfC : C.recDepth < f)
    (hh : ∀ n j l, let As := boundsOf (collectS ks.length f 0 0 true s s') j l
      let Us := boundsOf (collectS ks.length f 0 0 true C C') j l
      As ≠ [] → Us ≠ [] → (∀ a ∈ As, a.Mono) → (∀ u ∈ Us, u.Mono) → (midL As Us).LvLe Δ n →
        h n j l = some (midL As Us)) :
    ∃ sol : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∃ w,
        rowOf (h L.lv j) j (collectS ks.length f 0 0 true C C') = some w,
      ∀ rs' : Nat → Tail2,
        (∀ j (hj : j < ks.length) L (hk : ks[j] = .row L), rs' j = (sol j hj L hk).choose) →
        WitFits Δ ks rs' ∧ Sub2 Δ s' (s.subst (Subst2.inst ks.length 0 ts rs')) ∧
          Sub2 Δ (C.subst (Subst2.inst ks.length 0 ts rs')) C' ∧
          (∀ d, s'.Free d → (∀ j < ks.length, ∀ π, (rs j).tailVar = some π → d ≤ π) →
            ∀ j (hj : j < ks.length) L, ks[j] = .row L → (rs' j).rename (fun i => i - d + d) = rs' j) ∧
          ∀ j (hj : j < ks.length) L, ks[j] = .row L →
            (rs' j).WK Δ ∧ (rs' j).WF Δ ∧ ∀ p ∈ (rs' j).fields, p.2.Mono := by
  let k := ks.length
  let B := collectS k f 0 0 true C C'
  let Lo := collectS k f 0 0 true s s'
  have sndB := collectS_pos_sound k f C C' fC
  have sndL := collectS_pos_sound k f s s' fs
  -- the given row at a reached pair of the codomain
  have atC : ∀ {r r' j}, Reach C C' r r' → r.tailVar = some j → j < k →
      (∀ p ∈ r'.fields, p.1 ∉ r.labels → ∃ c, (p.1, c) ∈ (rs j).fields ∧ Sub2 Δ c p.2) ∧
        ∀ π, r'.tailVar = some π → (rs j).tailVar = some π := fun {r r' j} hr ht hj => by
    obtain ⟨d, w⟩ := reach_cod hw hr Cw hc
    obtain ⟨t, g⟩ := Sub2.str_inv' (a := r.subst _) d
    refine ⟨fun p hp hn => ?_, fun π hπ => ?_⟩
    · obtain ⟨c₀, hc₀, d⟩ := g (l := p.1) (s₂ := p.2) hp
      rw [Row2.subst_fields, ht] at hc₀
      simp only [Subst2.inst, show j < ks.length from hj, ite_true] at hc₀
      rcases List.mem_append.mp hc₀ with hc₀ | hc₀
      · obtain ⟨q, hq, e⟩ := List.mem_map.mp hc₀
        exact absurd (List.mem_map.mpr ⟨q, hq, (congrArg Prod.fst e :)⟩) hn
      · exact ⟨c₀, hc₀, d⟩
    · rcases t with e | e
      · rw [hπ] at e; cases e
      · rw [hπ, Row2.subst_tailVar, ht] at e
        simpa [Subst2.inst, show j < ks.length from hj] using e.symm
  -- and at one of the domain
  have atD : ∀ {r r' j}, Reach s s' r r' → r.tailVar = some j → (hj : j < k) →
      ∀ L, ks[j] = .row L →
      (∀ p ∈ (rs j).fields, p.1 ∉ r.labels ∧ ∃ A, (p.1, A) ∈ r'.fields ∧ Sub2 Δ A p.2) ∧
        ((rs j).tailVar = none ∨ (rs j).tailVar = r'.tailVar) := fun {r r' j} hr ht hj L hk => by
    obtain ⟨d, w⟩ := reach_dom hr sw ms' hd
    obtain ⟨t, g⟩ := Sub2.str_inv' (b := r.subst _) d
    refine ⟨fun p hp => ⟨fun hin => ?_, g (l := p.1) (s₂ := p.2) ?_⟩, ?_⟩
    · obtain ⟨L', hL, hsub⟩ := w.2.1 j ht
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
      rw [hk] at hL; cases hL
      exact (hw j hj L hk).1.2.2.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩) (hsub _ hin)
    · rw [Row2.subst_fields, ht]
      simp only [Subst2.inst, show j < ks.length from hj, ite_true]
      exact List.mem_append_right _ hp
    · unfold Row2.TailLe at t
      rw [Row2.subst_tailVar, ht] at t
      simpa [Subst2.inst, show j < ks.length from hj] using t
  -- one field: the given one is above the lower bounds and below the upper ones
  have fld : ∀ j (hj : j < k) L, ks[j] = .row L → ∀ l U, (j, l, U) ∈ B.1 → ∃ c,
      (l, c) ∈ (rs j).fields ∧ boundsOf Lo j l ≠ [] ∧ boundsOf B j l ≠ [] ∧
        (∀ A ∈ boundsOf Lo j l, Sub2 Δ A c ∧ A.Mono ∧ A.WK Δ ∧ A.WF Δ) ∧
        (∀ U ∈ boundsOf B j l, Sub2 Δ c U ∧ U.Mono ∧ U.WK Δ ∧ U.WF Δ) := by
    intro j hj L hk l U hU
    obtain ⟨r, r', hr, ht, _, hm, hn⟩ := sndB.1 _ hU
    obtain ⟨c, hcm, -⟩ := (atC hr ht hj).1 (l, U) hm hn
    refine ⟨c, hcm, ?_, List.ne_nil_of_mem (mem_boundsOf.mpr hU), fun A hA => ?_, fun U' hU' => ?_⟩
    · obtain ⟨q, q', hq, ht'⟩ := reach_root ms (sr j hj (by rw [hk]; rfl)) hd
      obtain ⟨hn', A, hA, -⟩ := (atD hq ht' hj L hk).1 _ hcm
      exact List.ne_nil_of_mem (mem_boundsOf.mpr
        ((collectS_pos_complete k hq fs f hfs j ht' hj).1 (l, A) hA hn'))
    · obtain ⟨q, q', hq, ht', _, hm', _⟩ := sndL.1 _ (mem_boundsOf.mp hA)
      obtain ⟨_, A₂, hA₂, dA⟩ := (atD hq ht' hj L hk).1 _ hcm
      cases reach_mono hq ms' with
      | str nq fq =>
        have e := lookup_of_mem_nodupL nq hA₂
        rw [lookup_of_mem_nodupL nq hm', Option.some.injEq] at e
        simp only at e
        subst e
        exact ⟨dA, fq _ hm', reach_fields hq sk' sw' _ hm'⟩
    · obtain ⟨q, q', hq, ht', _, hm', hn'⟩ := sndB.1 _ (mem_boundsOf.mp hU')
      obtain ⟨c', hc', d⟩ := (atC hq ht' hj).1 (l, U') hm' hn'
      rw [Tail2.mem_unique (hw j hj L hk).1.1 hcm hc']
      cases reach_mono hq mC' with
      | str _ fq => exact ⟨d, fq _ hm', reach_fields hq Ck' Cw' _ hm'⟩
  -- the interpolant of its bounds
  have itp : ∀ j (hj : j < k) L, ks[j] = .row L → ∀ l U, (j, l, U) ∈ B.1 →
      h L.lv j l = some (midL (boundsOf Lo j l) (boundsOf B j l)) ∧
        MidOk Δ L.lv (boundsOf Lo j l) (boundsOf B j l) (midL (boundsOf Lo j l) (boundsOf B j l)) := by
    intro j hj L hk l U hU
    obtain ⟨c, hcm, nA, nU, hA, hU'⟩ := fld j hj L hk l U hU
    have lc := ((Tail2.LvLe_iff _).mp (hw j hj L hk).2).1 _ hcm
    have ok := midL_complete nA nU (fun a h => (hA a h).2.1) (fun u h => (hU' u h).2.1)
      (fun a h u h' => ⟨c, (hA a h).1, (hU' u h').1, lc⟩)
    exact ⟨hh L.lv j l nA nU (fun a h => (hA a h).2.1) (fun u h => (hU' u h).2.1) ok.2.2.2.1, ok⟩
  -- the solved rows
  have solved : ∀ j (hj : j < k) L, ks[j] = .row L → ∃ fs t,
      rowOf (h L.lv j) j B = some (.nest (Row2.ofFlat fs t)) ∧ (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ B.1) ∧ h L.lv j p.1 = some p.2) ∧
      (∀ l U, (j, l, U) ∈ B.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ B.2) :=
    fun j hj L hk => rowOf_spec
      (fun l U hU => ⟨_, (itp j hj L hk l U hU).1⟩)
      (fun π π' h₁ h₂ => by
        obtain ⟨r₁, r₁', hr₁, ht₁, _, hπ₁⟩ := sndB.2 (j, π) h₁
        obtain ⟨r₂, r₂', hr₂, ht₂, _, hπ₂⟩ := sndB.2 (j, π') h₂
        have a := (atC hr₁ ht₁ hj).2 π hπ₁
        rw [(atC hr₂ ht₂ hj).2 π' hπ₂] at a; exact (Option.some.inj a).symm)
  refine ⟨fun j hj L hk => by obtain ⟨fs, t, e, -⟩ := solved j hj L hk; exact ⟨_, e⟩, ?_⟩
  intro rs' hrs'
  -- a solved field is the interpolant of its bounds
  have solved' : ∀ j (hj : j < k) L, ks[j] = .row L → ∃ fs t, rs' j = .nest (Row2.ofFlat fs t) ∧
      (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ c, (p.1, c) ∈ (rs j).fields) ∧ (∀ A ∈ boundsOf Lo j p.1, Sub2 Δ A p.2) ∧
        (∀ U ∈ boundsOf B j p.1, Sub2 Δ p.2 U) ∧ p.2.LvLe Δ L.lv ∧
        p.2.Mono ∧ (p.2.WK Δ ∧ p.2.WF Δ) ∧ ∀ d, s'.Free d → p.2.Free d) ∧
      (∀ l U, (j, l, U) ∈ B.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ B.2) := by
    intro j hj L hk
    obtain ⟨fs, t, e, nd, hfs, hl, ht⟩ := solved j hj L hk
    refine ⟨fs, t, ?_, nd, fun p hp => ?_, hl, ht⟩
    · have hsp := Exists.choose_spec (p := fun w => rowOf (h L.lv j) j B = some w) ⟨_, e⟩
      rw [hrs' j hj L hk]
      exact Option.some.inj (hsp.symm.trans e)
    · obtain ⟨⟨U, hU⟩, e⟩ := hfs p hp
      obtain ⟨c, hcm, -, -, hA, hU'⟩ := fld j hj L hk p.1 U hU
      obtain ⟨e', fr, d₁, d₂, lm, m, ok⟩ := itp j hj L hk p.1 U hU
      rw [e', Option.some.injEq] at e
      rw [← e]
      exact ⟨⟨c, hcm⟩, d₁, d₂, lm, m, ok (fun a h => (hA a h).2.2) fun u h => (hU' u h).2.2,
        fun d hd => fr d (.inl fun A hA => by
          obtain ⟨q, q', hq, -, -, hm', -⟩ := sndL.1 _ (mem_boundsOf.mp hA)
          exact Free_fields (reach_free hq hd) _ hm')⟩
  have tailGiven : ∀ {j π}, j < k → (j, π) ∈ B.2 → (rs j).tailVar = some π := fun hj hπ => by
    obtain ⟨r, r', hr, ht, _, e⟩ := sndB.2 _ hπ
    exact (atC hr ht hj).2 _ e
  refine ⟨fun j hj L hk => ?_, dom_new ms fs hd ?_, cod_new hw mC fC Cw hc ?_, fun d hd ht' j hj L hk => ?_,
    fun j hj L hk => ?_⟩
  · -- the new row fits
    obtain ⟨fs, t, e, nd, hfs, -, ht⟩ := solved' j hj L hk
    have hR := hw j hj L hk
    rw [e]
    have sub : ∀ l ∈ (Tail2.nest (Row2.ofFlat fs t)).labels, l ∈ (rs j).labels := fun l hl => by
      simp only [Tail2.labels, Tail2.ofFlat_fields, List.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      obtain ⟨⟨c, hcm⟩, -⟩ := hfs p hp
      exact List.mem_map.mpr ⟨_, hcm, rfl⟩
    refine ⟨⟨by simp only [Tail2.labels, Tail2.ofFlat_fields]; exact nd,
      fun h => hR.1.2.1 (sub _ h), fun l hl => hR.1.2.2.1 l (sub l hl), fun π hπ => ?_⟩,
      (Tail2.LvLe_iff _).mpr ⟨fun p hp => ?_, fun π hπ => ?_⟩⟩
    · rw [Tail2.ofFlat_tailVar] at hπ
      obtain ⟨h₁, h₂⟩ := hR.1.2.2.2 π (tailGiven hj ((ht π).mp hπ))
      exact ⟨h₁, h₂.mono sub⟩
    · rw [Tail2.ofFlat_fields] at hp
      obtain ⟨-, -, -, l, -⟩ := hfs p hp
      exact l
    · rw [Tail2.ofFlat_tailVar] at hπ
      exact ((Tail2.LvLe_iff _).mp hR.2).2 π (tailGiven hj ((ht π).mp hπ))
  · -- the domain
    intro r r' hr j ht hj
    obtain ⟨L, hL, -⟩ := (reach_dom hr sw ms' hd).2.2.1 j ht
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
    obtain ⟨fs', t, e, -, hfs', -, ht'⟩ := solved' j hj L hL
    unfold DomOk
    rw [e, Tail2.ofFlat_fields, Tail2.ofFlat_tailVar]
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨⟨c, hcm⟩, dA, -⟩ := hfs' p hp
      obtain ⟨hn, A₂, hA₂, -⟩ := (atD hr ht hj L hL).1 _ hcm
      have hB := (collectS_pos_complete k hr fs f hfs j ht hj).1 (p.1, A₂) hA₂ hn
      exact ⟨_, hA₂, dA _ (mem_boundsOf.mpr hB)⟩
    · cases htt : t with
      | none => exact .inl rfl
      | some π =>
        right
        have hg := tailGiven hj ((ht' π).mp htt)
        rcases (atD hr ht hj L hL).2 with e' | e'
        · rw [hg] at e'; cases e'
        · rw [← e', hg]
  · -- the codomain
    intro r r' hr j ht hj
    obtain ⟨L, hL, -⟩ := (reach_cod hw hr Cw hc).2.2.1 j ht
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
    obtain ⟨fs', t, e, -, hfs', hl, ht'⟩ := solved' j hj L hL
    have cpl := collectS_pos_complete k hr fC f hfC j ht hj
    unfold CodOk
    rw [e, Tail2.ofFlat_fields, Tail2.ofFlat_tailVar]
    refine ⟨fun p hp hn => ?_, fun π hπ => (ht' π).mpr (cpl.2 π hπ)⟩
    have hB := cpl.1 p hp hn
    obtain ⟨G, hG⟩ := hl _ _ hB
    exact ⟨G, hG, (hfs' _ hG).2.2.1 _ (mem_boundsOf.mpr hB)⟩
  · obtain ⟨fs, t, e, -, hfs, -, ht⟩ := solved' j hj L hk
    rw [e]
    simp only [Tail2.rename, Tail2.nest.injEq]
    exact Free_ofFlat (fun p hp => (hfs p hp).2.2.2.2.2.2 d hd) fun π hπ =>
      ht' j hj π (tailGiven hj ((ht π).mp hπ))
  · obtain ⟨fs, t, e, -, hfs, -, ht⟩ := solved' j hj L hk
    rw [e]
    refine ⟨Row2.WK_ofFlat (fun p hp => ?_) fun π hπ => ?_,
      (Row2.WF_iff _ _).mpr fun p hp => ?_, fun p hp => ?_⟩
    · exact (hfs p hp).2.2.2.2.2.1.1
    · obtain ⟨⟨K, hK, -⟩, -⟩ := (hw j hj L hk).1.2.2.2 π (tailGiven hj ((ht π).mp hπ))
      exact ⟨K, hK⟩
    · rw [Row2.ofFlat_fields] at hp
      exact (hfs p hp).2.2.2.2.2.1.2
    · rw [Tail2.ofFlat_fields] at hp
      exact (hfs p hp).2.2.2.2.1

end Core

end RowModules
