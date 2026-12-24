import RowModules.InterpMonoComplete
import RowModules.InterpRows
import RowModules.CheckerExact

/-!
# The checker's own rows bind nothing inside (2026-12-24)

Where the signatures compared have no binders inside (`Sig2.Mono`), neither have the rows that the checker's
candidates consist of: the exact remainder (`wits_rowsMono`) and the largest row (`complSolver_rowsMono`). The
interpolated ones are treated with completeness (`InterpFct.lean`). Coherence compares such rows, so it speaks
about the checker's own coercions without a further condition (`coeT_rowsOk`, `CoherenceHide.lean`).
-/

open RowModules

namespace Interp

/-- The fields of the rows have no binders inside, and there is nothing where the binder is a type. -/
structure RowsMono (ks : List Kind2) (rs : Nat → Tail2) : Prop where
  mono : ∀ i, ∀ p ∈ (rs i).fields, p.2.Mono
  other : ∀ i, (∀ L, ks[i]? ≠ some (.row L)) → rs i = .var 0

theorem RowsMono.of {ks : List Kind2} {rs : Nat → Tail2}
    (h : ∀ i (hi : i < ks.length) L, ks[i] = .row L → ∀ p ∈ (rs i).fields, p.2.Mono)
    (o : ∀ i, (∀ L, ks[i]? ≠ some (.row L)) → rs i = .var 0) : RowsMono ks rs := by
  refine ⟨fun i p hp => ?_, o⟩
  by_cases hL : ∃ L, ks[i]? = some (.row L)
  · obtain ⟨L, hL⟩ := hL
    obtain ⟨hi, hk⟩ := List.getElem?_eq_some_iff.mp hL
    exact h i hi L hk p hp
  · rw [o i fun L h => hL ⟨L, h⟩] at hp; simp [Tail2.fields] at hp

theorem mapM_slots {ks : List Kind2} {g : Nat → RowK → Option Tail2} {rsL : List Tail2}
    (h : ((List.range ks.length).mapM fun i => match (ks[i]? : Option Kind2) with
        | some (.row K) => g i K
        | _ => some (.var 0)) = some rsL) :
    (∀ i (hi : i < ks.length) L, ks[i] = .row L → g i L = some (rsL.getD i (.var 0))) ∧
      ∀ i, (∀ L, ks[i]? ≠ some (.row L)) → rsL.getD i (.var 0) = .var 0 := by
  obtain ⟨hlen, hpt⟩ := List.mapM_option_spec _ _ _ h
  rw [List.length_range] at hlen
  refine ⟨fun i hi L hk => ?_, fun i hn => ?_⟩
  · obtain ⟨hi', e⟩ := hpt i (by simpa using hi)
    simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, e]
  · by_cases hi : i < ks.length
    · obtain ⟨hi', e⟩ := hpt i (by simpa using hi)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      cases hk : ks[i] with
      | ty =>
        simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at e
        exact (Option.some.inj e).symm
      | row L => exact absurd (by rw [List.getElem?_eq_getElem hi, hk]) (hn L)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

theorem Mono_rename {s : Sig2} (h : s.Mono) : ∀ g : Nat → Nat, (s.rename g).Mono :=by
  induction h with
  | val => exact fun _ => .val
  | typ => exact fun _ => .typ
  | @str r hn _ ih =>
    intro g
    refine .str (by rw [Row2.rename_labels]; exact hn) fun p hp => ?_
    rw [Row2.rename_fields] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ih q hq g
  | fct _ _ h₁ h₂ => intro g; exact .fct (h₁ _) (h₂ _)

theorem Mono_lookupPath : ∀ (p : List Label) {s u : Sig2}, s.Mono → s.lookupPath p = some u → u.Mono
  | [], _, _, h, e => by simp only [Sig2.lookupPath, Option.some.injEq] at e; exact e ▸ h
  | l :: p, _, u, h, e => by
      cases h with
      | @str r _ f =>
        simp only [Sig2.lookupPath] at e
        split at e
        · rename_i c hc; exact Mono_lookupPath p (f _ (List.mem_of_lookup hc)) e
        · cases e
      | _ => simp [Sig2.lookupPath] at e

/-! ## The exact remainder -/

theorem rowWit_mono {src tgt : Sig2} {j : Nat} {w : Tail2} (h : rowWit src tgt j = some w) (hs : src.Mono) :
    ∀ p ∈ w.fields, p.2.Mono := by
  simp only [rowWit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, -, st, -, ss, hss, h⟩ := h
  have m := Mono_lookupPath p hs hss
  split at h
  · rename_i rt rs
    cases m with
    | str _ f =>
      simp only [Row2.rem] at h
      split at h
      · cases h
        intro q hq
        simp only [Tail2.fields, Row2.ofFlat_fields] at hq
        exact f q (List.mem_filter.mp hq).1
      · cases h
  · cases m
  · cases h

theorem wits_rowsMono {ks : List Kind2} {src tgt : Sig2} {w : Wit} (h : wits ks src tgt = some w)
    (hs : src.Mono) : RowsMono ks w.2 := by
  refine .of (fun i hi L hk => rowWit_mono (wits_rows (ts := w.1) (rs := w.2) h i hi L hk) hs) ?_
  simp only [wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨tsL, -, rsL, hrs, rfl⟩ := h
  exact (mapM_slots (g := fun i _ => rowWit src tgt i) hrs).2

/-! ## The largest row -/

mutual
  theorem glbS_mono : ∀ (f : Nat) (Γ : Ctx2) (a b c : Sig2), glbS f Γ a b = some c → a.Mono → b.Mono → c.Mono
    | 0, _, _, _, _, h, _, _ => by simp [glbS] at h
    | f + 1, Γ, a, b, c, h, ma, mb => by
      cases ma with
      | val => cases mb <;> simp only [glbS, reduceCtorEq] at h
               split at h <;> cases h; exact .val
      | typ => cases mb <;> simp only [glbS, reduceCtorEq] at h
               split at h <;> cases h; exact .typ
      | @fct d₁ c₁ hd₁ hc₁ =>
        cases mb with
        | @fct d₂ c₂ hd₂ hc₂ =>
          simp only [glbS] at h
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
          refine .fct ?_ (glbS_mono f Γ c₁ c₂ u hu hc₁ hc₂)
          cases hl : lubS f d₁ d₂ with
          | none => exact .str (by simp [Row2.labels, Row2.fields]) fun p hp => by simp [Row2.fields] at hp
          | some L => exact lubS_mono f d₁ d₂ L hl hd₁ hd₂
        | _ => simp [glbS] at h
      | @str r₁ nd₁ f₁ =>
        cases mb with
        | @str r₂ nd₂ f₂ =>
          simp only [glbS] at h
          split at h
          · rename_i t fs htail hfs
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hlen, hpt⟩ := List.mapM_option_spec _ _ _ hfs
            have each : ∀ k (hk : k < r₁.fields.length), ∃ hk' : k < fs.length,
                fs[k].1 = r₁.fields[k].1 ∧ fs[k].2.Mono := by
              intro k hk
              obtain ⟨hk', e⟩ := hpt k hk
              refine ⟨hk', ?_⟩
              have nk := f₁ _ (List.getElem_mem hk)
              cases hl : r₂.fields.lookup r₁.fields[k].1 with
              | none =>
                simp only [hl, Option.some.injEq] at e
                rw [← e]; exact ⟨rfl, nk⟩
              | some c₂ =>
                simp only [hl] at e
                obtain ⟨g, hg, hge⟩ := Option.map_eq_some_iff.mp e
                rw [← hge]
                exact ⟨rfl, glbS_mono f Γ _ c₂ g hg nk (f₂ _ (List.mem_of_lookup hl))⟩
            have keys : fs.map Prod.fst = r₁.labels := by
              simp only [Row2.labels]
              refine List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => ?_
              simp only [List.getElem_map]
              exact (each k (by simpa using h₂)).2.1
            refine .str ?_ ?_
            · rw [Row2.labels, Row2.ofFlat_fields, List.map_append]
              simp only [fieldsNotIn]
              refine List.nodup_append.mpr ⟨?_, (List.filter_sublist.map Prod.fst).nodup nd₂, ?_⟩
              · rw [keys]; exact nd₁
              · intro a ha b hb e
                subst e
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
                have := (List.mem_filter.mp hq).2
                rw [keys] at ha
                simp only [decide_eq_true_eq] at this
                exact this ha
            · rw [Row2.ofFlat_fields]
              intro q hq
              rcases List.mem_append.mp hq with hq | hq
              · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
                exact (each k (by rw [← hlen]; exact hk)).2.2
              · exact f₂ q (List.mem_filter.mp hq).1
          · cases h
        | _ => simp [glbS] at h
  theorem lubS_mono : ∀ (f : Nat) (a b c : Sig2), lubS f a b = some c → a.Mono → b.Mono → c.Mono
    | 0, _, _, _, h, _, _ => by simp [lubS] at h
    | f + 1, a, b, c, h, ma, mb => by
      cases ma with
      | val => cases mb <;> simp only [lubS, reduceCtorEq] at h
               split at h <;> cases h; exact .val
      | typ => cases mb <;> simp only [lubS, reduceCtorEq] at h
               split at h <;> cases h; exact .typ
      | @fct d₁ c₁ hd₁ hc₁ =>
        cases mb with
        | @fct d₂ c₂ hd₂ hc₂ =>
          simp only [lubS] at h
          split at h
          · rename_i d c hd hc
            cases h
            exact .fct (glbS_mono f [] d₁ d₂ d hd hd₁ hd₂) (lubS_mono f c₁ c₂ c hc hc₁ hc₂)
          · cases h
        | _ => simp [lubS] at h
      | @str r₁ nd₁ f₁ =>
        cases mb with
        | @str r₂ nd₂ f₂ =>
          simp only [lubS, Option.some.injEq] at h
          subst h
          refine .str ?_ ?_
          · rw [Row2.labels, Row2.ofFlat_fields]
            have sub : ∀ l : List (Label × Sig2), ((l.filterMap fun p => (r₂.lookup p.1).bind fun c₂ =>
                (lubS f p.2 c₂).map (p.1, ·)).map Prod.fst).Sublist (l.map Prod.fst) := by
              intro l
              induction l with
              | nil => exact .slnil
              | cons p l ih =>
                simp only [List.filterMap_cons, List.map_cons]
                split
                · exact ih.cons _
                · rename_i q hq
                  obtain ⟨c₂, -, hq⟩ := Option.bind_eq_some_iff.mp hq
                  obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hq
                  exact ih.cons₂ _
            exact (sub _).nodup nd₁
          · rw [Row2.ofFlat_fields]
            intro q hq
            obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp hq
            obtain ⟨c₂, hc₂, e⟩ := Option.bind_eq_some_iff.mp e
            obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
            exact lubS_mono f p.2 c₂ u hu (f₁ p hp) (f₂ _ (List.mem_of_lookup hc₂))
        | _ => simp [lubS] at h
end

theorem glbList_mono {f : Nat} {Γ : Ctx2} {l : List Sig2} {c : Sig2} (h : glbList f Γ l = some c)
    (hl : ∀ s ∈ l, s.Mono) : c.Mono := by
  cases l with
  | nil => simp [glbList] at h
  | cons a l =>
    simp only [glbList] at h
    have ha := hl a (List.mem_cons_self ..)
    replace hl := fun s hs => hl s (List.mem_cons_of_mem a hs)
    induction l generalizing a with
    | nil => simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; exact h ▸ ha
    | cons b l ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      exact ih u h (glbS_mono f Γ a b u hu ha (hl b (List.mem_cons_self ..)))
        fun s hs => hl s (List.mem_cons_of_mem _ hs)

/-- Upper bounds are pieces of the side they are taken from. -/
theorem collectS_mono (n : Nat) : ∀ (f da db : Nat) (pos : Bool) (a b : Sig2), b.Mono →
    ∀ x ∈ (collectS n f da db pos a b).1, x.2.2.Mono
  | 0, _, _, _, _, _, _ => fun _ h => by simp [collectS] at h
  | f + 1, da, db, pos, a, b, mb => by
    cases mb with
    | val => cases a <;> simp [collectS]
    | typ => cases a <;> simp [collectS]
    | @fct s t ms mt =>
      cases a with
      | fct ka sa xa =>
        obtain ⟨kx, ta⟩ := xa
        simp only [collectS]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact collectS_mono n f _ _ _ _ _ ms x hx
        · cases f with
          | zero => simp [collectA] at hx
          | succ f => simp only [collectA] at hx; exact collectS_mono n f _ _ _ _ _ mt x hx
      | _ => simp [collectS]
    | @str rb _ fb =>
      cases a with
      | str ra =>
        simp only [collectS]
        intro x hx
        rcases foldl_lookup_mem (g := fun ca b => collectS n f da db pos ca b) _ _ hx with
          hx | ⟨p, hp, ca, hl, hx⟩
        · split at hx
          · split at hx
            · obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp hx
              obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
              simp only [Sig2.unshift?] at hu
              split at hu
              · cases hu; exact Mono_rename (fb p (List.mem_filter.mp hp).1) _
              · cases hu
            · simp at hx
          · simp at hx
        · exact collectS_mono n f _ _ _ _ _ (fb p hp) x hx
      | _ => simp [collectS]

theorem collectA_mono {n f da db : Nat} {pos : Bool} {x : ASig2} {ky : List Kind2} {b : Sig2} (mb : b.Mono) :
    ∀ e ∈ (collectA n f da db pos x (.ex ky b)).1, e.2.2.Mono := by
  obtain ⟨kx, a⟩ := x
  cases f with
  | zero => intro e h; simp [collectA] at h
  | succ f => simp only [collectA]; exact collectS_mono n f _ _ _ _ _ mb

theorem solveRow_mono {f : Nat} {Γ : Ctx2} {j : Nat} {b : Bounds} {w : Tail2} (h : solveRow f Γ j b = some w)
    (hb : ∀ e ∈ b.1, e.2.2.Mono) : ∀ p ∈ w.fields, p.2.Mono := by
  simp only [solveRow, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨fs, hfs, h⟩ := h
  have hf : ∀ p ∈ fs, p.2.Mono := by
    intro p hp
    obtain ⟨hlen, hpt⟩ := List.mapM_option_spec _ _ _ hfs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, e⟩ := hpt k (by rw [← hlen]; exact hk)
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp e
    rw [← e]
    refine glbList_mono hu fun s hs => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    exact hb q (List.mem_filter.mp (List.mem_filter.mp hq).1).1
  split at h
  · cases h; intro p hp; simp only [Tail2.fields, Row2.ofFlat_fields] at hp; exact hf p hp
  · cases h; intro p hp; simp only [Tail2.fields, Row2.ofFlat_fields] at hp; exact hf p hp
  · cases h

/-- A problem whose given side has no binders inside. -/
def ProbMono (p : Prob) : Prop := ∃ ky b, p.2.1 = .ex ky b ∧ b.Mono

theorem d8Solver_mono {f : Nat} {Γ : Ctx2} {ks : List Kind2} {ps : List Prob} {w : Wit}
    (h : d8Solver f Γ ks ps = some w) (hp : ∀ p ∈ ps, ProbMono p) : RowsMono ks w.2 := by
  simp only [d8Solver] at h
  obtain ⟨rsL, hrs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hb : ∀ e ∈ (ps.foldl (init := (([], []) : Bounds)) fun acc (a, b, pos) =>
      let (u, t) := collectA ks.length f 0 0 pos a b
      (acc.1 ++ u, acc.2 ++ t)).1, e.2.2.Mono := by
    have go : ∀ (qs : List Prob) (i : Bounds), (∀ p ∈ qs, ProbMono p) → (∀ e ∈ i.1, e.2.2.Mono) →
        ∀ e ∈ (qs.foldl (init := i) fun acc (a, b, pos) =>
          let (u, t) := collectA ks.length f 0 0 pos a b
          (acc.1 ++ u, acc.2 ++ t)).1, e.2.2.Mono := by
      intro qs
      induction qs with
      | nil => intro i _ hi; exact hi
      | cons q qs ih =>
        intro i hq hi
        obtain ⟨a, b, pos⟩ := q
        obtain ⟨ky, b', e, mb⟩ := hq _ (List.mem_cons_self ..)
        simp only at e; subst e
        simp only [List.foldl_cons]
        refine ih _ (fun p h => hq p (List.mem_cons_of_mem _ h)) fun e he => ?_
        rcases List.mem_append.mp he with he | he
        · exact hi e he
        · exact collectA_mono mb e he
    exact go ps ([], []) hp fun e he => by simp at he
  have sl := mapM_slots (g := fun i _ => solveRow f Γ i _) hrs
  exact .of (fun i hi L hk => solveRow_mono (sl.1 i hi L hk) hb) sl.2

theorem allTyRooted_of {ks : List Kind2} {s : Sig2} (h : TyRooted ks s) : allTyRooted ks s = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => obtain ⟨p, e⟩ := h i hi' hk; simp [Sig2.typeRoot_isSome e]
  | row L => simp

theorem guard_mono {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {ps : List Prob} {w : Wit}
    (h : sv.guard f Γ ks ps = some w) : ∃ t, sv f Γ ks ps = some (t, w.2) := by
  simp only [Solver.guard] at h
  split at h
  · rename_i ts rs e
    split at h
    · cases h; exact ⟨ts, e⟩
    · cases h
  · cases h

theorem complSolver_fct_mono {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2} {x : ASig2} {ky : List Kind2}
    {C' : Sig2} {w : Wit} (h : complSolver maxLv Γ ks (fctProbs ks ks' s x s' (.ex ky C')) = some w)
    (hty : TyRooted ks s) (ms' : s'.Mono) (mC' : C'.Mono) : RowsMono ks w.2 := by
  obtain ⟨t, h⟩ := guard_mono h
  simp only [rawGenSolver, fctProbs, allTyRooted_rename_lift, allTyRooted_of hty, ite_true] at h
  refine d8Solver_mono (w := (t, w.2)) h fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨ky, C', rfl, mC'⟩
  · exact ⟨[], s', rfl, ms'⟩

theorem complSolver_ex_mono {Γ : Ctx2} {kx ky : List Kind2} {a b : Sig2} {w : Wit}
    (h : complSolver maxLv Γ ky (exProbs kx ky a b) = some w) (hty : TyRooted ky b) (ma : a.Mono) :
    RowsMono ky w.2 := by
  obtain ⟨t, h⟩ := guard_mono h
  simp only [rawGenSolver, exProbs, allTyRooted_rename_lift, allTyRooted_of hty, ite_true] at h
  refine d8Solver_mono (w := (t, w.2)) h fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact ⟨[], a, rfl, ma⟩

/-- If all three candidates have such rows, so has the choice. -/
theorem firstOk_mono {itp : Option Wit → Option Wit} {Δ : Ctx2} {ks : List Kind2} {w₀ : Option Wit}
    {ps : List Prob} {p : Wit → Bool} (h₀ : ∀ w, w₀ = some w → RowsMono ks w.2)
    (h₁ : ∀ w, complSolver maxLv Δ ks ps = some w → RowsMono ks w.2)
    (h₂ : ks.any Kind2.isRow = true → ∀ w, itp (w₀.orElse fun _ => complSolver maxLv Δ ks ps) = some w → RowsMono ks w.2)
    {w : Wit} (h : firstOk itp Δ ks w₀ ps p = some w) : RowsMono ks w.2 := by
  unfold firstOk at h
  split at h
  · rename_i w' hw; cases h; exact h₀ _ (Option.filter_eq_some_iff.mp hw).1
  · simp only at h
    split at h
    · rename_i w' hw; cases h; exact h₁ _ (Option.filter_eq_some_iff.mp hw).1
    · split at h
      · cases h
      · rename_i hr
        exact h₂ (by simpa using hr) _ (Option.filter_eq_some_iff.mp h).1

end Interp
