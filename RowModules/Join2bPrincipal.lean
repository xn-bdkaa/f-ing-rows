import RowModules.Join2bSharing

/-!
# Principality of the 2b join (J4 2b, step e)

* Flat-sorting does not change normal forms (`Sig2.nf_flatSort`), so signatures with equal
  flat-sorted forms are equivalent (`Sub2.of_flatSort_eq`).
-/

namespace RowModules

/-! ## Flat-sorting and normal forms -/

theorem sortF_sortF (fs : List (Label × Sig2)) : sortF (sortF fs) = sortF fs :=
  sortF_of_sorted (sortF_sorted fs)

theorem Row2.nfFields_ofFlat (fs : List (Label × Sig2)) (t : Option Nat) :
    (Row2.ofFlat fs t).nfFields = sortF (fs.map fun p => (p.1, p.2.nf)) := by
  rw [Row2.nfFields_eq, Row2.ofFlat_fields]

mutual
  theorem Sig2.nf_flatSort : ∀ s : Sig2, s.flatSort.nf = s.nf
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp only [Sig2.flatSort, Sig2.nf, ASig2.nf_flatSort x]
    | .str r => by
        simp only [Sig2.flatSort, Sig2.nf, Row2.nfFields_ofFlat, Row2.ofFlat_tailVar]
        rw [Row2.nfFields_eq, ← sortF_map (fun s => s.nf), sortF_sortF, Row2.fsFields_eq]
        congr 2
        simp only [viewL, List.map_map]
        congr 1
        exact List.map_congr_left fun p hp => by
          simp only [Function.comp, Row2.fields_nf_flatSort r p hp]
    | .rcomp r => by
        simp only [Sig2.flatSort, Sig2.nf, Row2.nfFields_ofFlat, Row2.ofFlat_tailVar]
        rw [Row2.nfFields_eq, ← sortF_map (fun s => s.nf), sortF_sortF, Row2.fsFields_eq]
        congr 2
        simp only [viewL, List.map_map]
        congr 1
        exact List.map_congr_left fun p hp => by
          simp only [Function.comp, Row2.fields_nf_flatSort r p hp]
    | .fct ks s x => by simp only [Sig2.flatSort, Sig2.nf, Sig2.nf_flatSort s, ASig2.nf_flatSort x]
  theorem ASig2.nf_flatSort : ∀ x : ASig2, x.flatSort.nf = x.nf
    | .ex ks s => by simp only [ASig2.flatSort, ASig2.nf, Sig2.nf_flatSort s]
  theorem Row2.fields_nf_flatSort : ∀ r : Row2, ∀ p ∈ r.fields, p.2.flatSort.nf = p.2.nf
    | .nil, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.nf_flatSort s
        · exact Row2.fields_nf_flatSort r p hp
    | .tail (.var _), _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.fields_nf_flatSort r p hp
end

/-- Equal flat-sorted forms: below each other. -/
theorem Sub2.of_flatSort_eq {Γ : Ctx2} {a b : Sig2} (h : a.flatSort = b.flatSort) : Sub2 Γ a b :=
  Sub2.of_nf_eq (by rw [← Sig2.nf_flatSort a, h, Sig2.nf_flatSort])

/-! ## The meet is a greatest lower bound under a sharing σ -/

/-- A request satisfied with equal flat-sorted forms. -/
def ReqEq (σ : Subst2) (x : Nat × List (Label × Sig2) × Option Nat) : Prop :=
  (Sig2.str ((Row2.tail (.var x.1)).subst σ)).flatSort =
    (Sig2.str ((Row2.ofFlat x.2.1 x.2.2).subst σ)).flatSort

theorem ReqEq.cover {σ : Subst2} {k : Nat} {K : List (Label × Sig2)} {t : Option Nat}
    (h : ReqEq σ (k, K, t)) :
    (∀ p ∈ tailF σ t, ∃ y, (p.1, y) ∈ tailF σ (some k) ∧ y.flatSort = p.2.flatSort) ∧
      tailI σ ([], t) = tailI σ ([], some k) := by
  have e := h
  simp only [ReqEq, Sig2.flatSort_str, Sig2.str.injEq] at e
  have ve := Row2.viewEq_of_flatSort e
  simp only [Row2.ofFlat_fields, Row2.ofFlat_tailVar] at ve
  refine ⟨fun p hp => ?_, ve.1.symm⟩
  obtain ⟨y, hy, ey⟩ := ve.symm.comp (mem_flatI_tail (f := K) (p := p) hp)
  exact ⟨y, hy, ey⟩

/-- The meet's tail under σ: its fields come from the operands' tails (up to flat-sorting) and
its tail is absent or one of theirs. -/
theorem meetTail_glb {Γ : Ctx2} {flex : Nat → Bool} {σ : Subst2} {c c' : Nat}
    {K₁ K₂ : List Label} {k₁ k₂ : List (Label × Sig2)} {t₁ t₂ t : Option Nat}
    {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (hrig : ∀ k, flex k = false → ∃ j, σ.row k = .var j)
    (h : meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some (t, A, c')) (hA : ∀ x ∈ A, ReqEq σ x) :
    (∀ p ∈ tailF σ t, ∃ y, ((p.1, y) ∈ tailF σ t₁ ∨ (p.1, y) ∈ tailF σ t₂) ∧
      y.flatSort = p.2.flatSort) ∧
    (tailI σ ([], t) = none ∨ tailI σ ([], t) = tailI σ ([], t₁) ∨
      tailI σ ([], t) = tailI σ ([], t₂)) := by
  have rigid : ∀ k, flex k = false → tailF σ (some k) = [] := fun k hk => by
    obtain ⟨j, hj⟩ := hrig k hk; simp [tailF, hj, Tail2.fields]
  have left : ∀ k, (k, k₂, t) ∈ A → t₁ = some k → _ := fun k hk e => by
    obtain ⟨a, b⟩ := (hA _ hk).cover
    exact (⟨fun p hp => by obtain ⟨y, hy, ey⟩ := a p hp; exact ⟨y, .inl (e ▸ hy), ey⟩,
      .inr (.inl (e ▸ b))⟩ : (∀ p ∈ tailF σ t, ∃ y, ((p.1, y) ∈ tailF σ t₁ ∨ (p.1, y) ∈ tailF σ t₂) ∧
        y.flatSort = p.2.flatSort) ∧ (tailI σ ([], t) = none ∨ tailI σ ([], t) = tailI σ ([], t₁) ∨
          tailI σ ([], t) = tailI σ ([], t₂)))
  have right : ∀ k, (k, k₁, t) ∈ A → t₂ = some k → _ := fun k hk e => by
    obtain ⟨a, b⟩ := (hA _ hk).cover
    exact (⟨fun p hp => by obtain ⟨y, hy, ey⟩ := a p hp; exact ⟨y, .inr (e ▸ hy), ey⟩,
      .inr (.inr (e ▸ b))⟩ : (∀ p ∈ tailF σ t, ∃ y, ((p.1, y) ∈ tailF σ t₁ ∨ (p.1, y) ∈ tailF σ t₂) ∧
        y.flatSort = p.2.flatSort) ∧ (tailI σ ([], t) = none ∨ tailI σ ([], t) = tailI σ ([], t₁) ∨
          tailI σ ([], t) = tailI σ ([], t₂)))
  have kept₁ : ∀ k, flex k = false → t = some k → t₁ = some k → _ := fun k hk e e₁ =>
    (⟨fun p hp => (by rw [e, rigid k hk] at hp; cases hp), .inr (.inl (by rw [e, e₁]))⟩ :
      (∀ p ∈ tailF σ t, ∃ y, ((p.1, y) ∈ tailF σ t₁ ∨ (p.1, y) ∈ tailF σ t₂) ∧
        y.flatSort = p.2.flatSort) ∧ (tailI σ ([], t) = none ∨ tailI σ ([], t) = tailI σ ([], t₁) ∨
          tailI σ ([], t) = tailI σ ([], t₂)))
  have kept₂ : ∀ k, flex k = false → t = some k → t₂ = some k → _ := fun k hk e e₂ =>
    (⟨fun p hp => (by rw [e, rigid k hk] at hp; cases hp), .inr (.inr (by rw [e, e₂]))⟩ :
      (∀ p ∈ tailF σ t, ∃ y, ((p.1, y) ∈ tailF σ t₁ ∨ (p.1, y) ∈ tailF σ t₂) ∧
        y.flatSort = p.2.flatSort) ∧ (tailI σ ([], t) = none ∨ tailI σ ([], t) = tailI σ ([], t₁) ∨
          tailI σ ([], t) = tailI σ ([], t₂)))
  cases t₁ with
  | none =>
    cases t₂ with
    | none =>
      simp only [meetTail, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨fun p hp => by simp [tailF] at hp, .inl rfl⟩
    | some k =>
      simp only [meetTail] at h
      cases hk : flex k
      · simp only [hk, Bool.false_eq_true, ite_false] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact kept₂ k hk rfl rfl
        · cases h
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact right k (by simp) rfl
  | some k =>
    cases t₂ with
    | none =>
      simp only [meetTail] at h
      cases hk : flex k
      · simp only [hk, Bool.false_eq_true, ite_false] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact kept₁ k hk rfl rfl
        · cases h
      · simp only [hk, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact left k (by simp) rfl
    | some k' =>
      simp only [meetTail] at h
      cases hk : flex k <;> cases hk' : flex k' <;> simp only [hk, hk'] at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -, -⟩ := h
          exact kept₁ k hk rfl rfl
        · cases h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact kept₁ k hk rfl rfl
        · cases h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          exact kept₂ k' hk' rfl rfl
        · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact left k (by simp) rfl

section Glb

variable {Γ Θ : Ctx2} {flex : Nat → Bool} {σ : Subst2}

mutual
  /-- **The 2b meet is a greatest lower bound under a sharing σ**: anything well-formed below both
  instantiated sides is below the instantiated meet (given the meet's requests hold with equal
  flat-sorted forms and rigid rows go to row variables). -/
  theorem Sig2.meetB_glb (hrig : ∀ k, flex k = false → ∃ j, σ.row k = .var j) :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → (∀ x ∈ o.absorb, ReqEq σ x) →
        ∀ Z : Sig2, Z.WF Θ → Sub2 Θ Z (s₁.subst σ) → Sub2 Θ Z (s₂.subst σ) → Sub2 Θ Z (m.subst σ)
    | c, .str r₁, .str r₂, m, o, c', h, hA, Z, fz, z₁, z₂ => by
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
            simp only [Sig2.subst] at z₁ z₂ ⊢
            obtain ⟨ra, rfl, g₁, tl₁⟩ := Sub2.inv_tgt_str z₁
            obtain ⟨ra', e, g₂, tl₂⟩ := Sub2.inv_tgt_str z₂
            simp only [Sig2.str.injEq] at e; subst e
            obtain ⟨⟨nd, -⟩, -, hw⟩ := fz
            have key := Row2.meetLB_glb hrig c r₁ r₂ fs o₀ c₁ hm hA₀ ra nd
              ((Row2.WF_iff ra Θ).mp hw) g₁ g₂
            obtain ⟨tf, tt⟩ := meetTail_glb hrig ht hAt
            have tsub : ∀ (r : Row2) {p : Label × Sig2}, p ∈ tailF σ r.tailVar → p ∈ (r.subst σ).fields :=
              fun r p hp => by
                rw [Row2.subst_fields]; refine List.mem_append_right _ ?_
                cases h' : r.tailVar with
                | none => rw [h'] at hp; simp [tailF] at hp
                | some j => rw [h'] at hp; exact hp
            obtain ⟨n, g⟩ := FSubH.of_all (Γ := Θ) (r := ra)
              ((Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t).subst σ).fields (by
              intro p hp
              rw [Row2.subst_fields, Row2.ofFlat_fields, Row2.ofFlat_tailVar] at hp
              rcases List.mem_append.mp hp with hp | hp
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
                rcases List.mem_append.mp hq with hq | hq
                · exact key q hq
                · exact g₂ _ (Row2.subst_mem σ (List.mem_filter.mp hq).1)
              · have hp' : p ∈ tailF σ t := by cases t <;> simpa [tailF] using hp
                obtain ⟨y, hy, ey⟩ := tf p hp'
                rcases hy with hy | hy
                · obtain ⟨c₀, hc₀, s₀⟩ := g₁ _ (tsub r₁ hy)
                  exact ⟨c₀, hc₀, Sub2.trans s₀ (Sub2.of_flatSort_eq ey)⟩
                · obtain ⟨c₀, hc₀, s₀⟩ := g₂ _ (tsub r₂ hy)
                  exact ⟨c₀, hc₀, Sub2.trans s₀ (Sub2.of_flatSort_eq ey)⟩)
            refine ⟨n + 1, .str g ?_⟩
            simp only [Row2.TailLe]
            rw [Row2.subst_tailVar, Row2.ofFlat_tailVar]
            have e₁ : (r₁.subst σ).tailVar = tailI σ ([], r₁.tailVar) := Row2.subst_tailVar σ r₁
            have e₂ : (r₂.subst σ).tailVar = tailI σ ([], r₂.tailVar) := Row2.subst_tailVar σ r₂
            change tailI σ ([], t) = none ∨ tailI σ ([], t) = ra.tailVar
            rcases tt with h' | h' | h'
            · exact .inl h'
            · rw [h', ← e₁]; exact tl₁
            · rw [h', ← e₂]; exact tl₂
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h, _, Z, _, z₁, _ | c, .typ _, .typ _, m, o, c', h, _, Z, _, z₁, _
    | c, .sig _, .sig _, m, o, c', h, _, Z, _, z₁, _ | c, .rcomp _, .rcomp _, m, o, c', h, _, Z, _, z₁, _
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, Z, _, z₁, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        exact z₁
    | c, .val _, .typ _, _, _, _, h, _, _, _, _, _ | c, .val _, .str _, _, _, _, h, _, _, _, _, _
    | c, .val _, .sig _, _, _, _, h, _, _, _, _, _ | c, .val _, .rcomp _, _, _, _, h, _, _, _, _, _
    | c, .val _, .fct _ _ _, _, _, _, h, _, _, _, _, _ | c, .typ _, .val _, _, _, _, h, _, _, _, _, _
    | c, .typ _, .str _, _, _, _, h, _, _, _, _, _ | c, .typ _, .sig _, _, _, _, h, _, _, _, _, _
    | c, .typ _, .rcomp _, _, _, _, h, _, _, _, _, _ | c, .typ _, .fct _ _ _, _, _, _, h, _, _, _, _, _
    | c, .str _, .val _, _, _, _, h, _, _, _, _, _ | c, .str _, .typ _, _, _, _, h, _, _, _, _, _
    | c, .str _, .sig _, _, _, _, h, _, _, _, _, _ | c, .str _, .rcomp _, _, _, _, h, _, _, _, _, _
    | c, .str _, .fct _ _ _, _, _, _, h, _, _, _, _, _ | c, .sig _, .val _, _, _, _, h, _, _, _, _, _
    | c, .sig _, .typ _, _, _, _, h, _, _, _, _, _ | c, .sig _, .str _, _, _, _, h, _, _, _, _, _
    | c, .sig _, .rcomp _, _, _, _, h, _, _, _, _, _ | c, .sig _, .fct _ _ _, _, _, _, h, _, _, _, _, _
    | c, .rcomp _, .val _, _, _, _, h, _, _, _, _, _ | c, .rcomp _, .typ _, _, _, _, h, _, _, _, _, _
    | c, .rcomp _, .str _, _, _, _, h, _, _, _, _, _ | c, .rcomp _, .sig _, _, _, _, h, _, _, _, _, _
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _, _, _, _
    | c, .fct _ _ _, .val _, _, _, _, h, _, _, _, _, _ | c, .fct _ _ _, .typ _, _, _, _, h, _, _, _, _, _
    | c, .fct _ _ _, .str _, _, _, _, h, _, _, _, _, _ | c, .fct _ _ _, .sig _, _, _, _, h, _, _, _, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _, _, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_glb (hrig : ∀ k, flex k = false → ∃ j, σ.row k = .var j) :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') → (∀ x ∈ o.absorb, ReqEq σ x) →
        ∀ ra : Row2, ra.labels.Nodup → (∀ p ∈ ra.fields, p.2.WF Θ) →
        (∀ q ∈ (r₁.subst σ).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        (∀ q ∈ (r₂.subst σ).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        ∀ p ∈ fs, ∃ c, (p.1, c) ∈ ra.fields ∧ Sub2 Θ c (p.2.subst σ)
    | c, .nil, _, fs, o, c', h, _, _, _, _, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro p hp; simp at hp
    | c, .cons l s r, r₂, fs, o, c', h, hA, ra, nd, wf, g₁, g₂ => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          have g₁' : ∀ q ∈ (r.subst σ).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2 :=
            fun q hq => g₁ q (by simp [Row2.subst, Row2.fields, hq])
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            have ih := Row2.meetLB_glb hrig c r r₂ m o₀ c₁ hr hA ra nd wf g₁' g₂
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact g₁ (l, s.subst σ) (by simp [Row2.subst, Row2.fields])
            · exact ih p hp
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              have ih := Row2.meetLB_glb hrig c r r₂ m o₀ c₁ hr
                (fun x hx => hA x (by simp only [MeetOut.app]; exact List.mem_append_right _ hx))
                ra nd wf g₁' g₂
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · obtain ⟨c₁', hc₁, s₁⟩ := g₁ (l, s.subst σ) (by simp [Row2.subst, Row2.fields])
                obtain ⟨c₂', hc₂, s₂⟩ := g₂ (l, s'.subst σ)
                  (Row2.mem_subst_fields (List.mem_of_lookup hl))
                have e := Row2.mem_unique nd hc₁ hc₂
                subst e
                exact ⟨c₁', hc₁, Sig2.meetB_glb hrig c₁ s s' ms o' c₂ hms
                  (fun x hx => hA x (by simp only [MeetOut.app]; exact List.mem_append_left _ hx))
                  c₁' (wf _ hc₁) s₁ s₂⟩
              · exact ih p hp
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _, _, _, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro p hp; simp at hp
    | c, .tail (.nest r), r₂, fs, o, c', h, hA, ra, nd, wf, g₁, g₂ => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_glb hrig c r r₂ fs o c' h hA ra nd wf g₁ g₂
end

end Glb

end RowModules
