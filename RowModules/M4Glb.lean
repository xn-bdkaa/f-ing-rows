import RowModules.M4Fo

/-!
# The solver's ⊓ is a lower bound (M4, the proviso reduced to "greatest")

`glbS` is below both arguments and `lubS` above both, on *nice* signatures: records have distinct
labels, and the domains of monomorphic functors are records (when two domains have no lub, ⊓ falls
back to the domain `{}`, a lower bound only for record domains). So M4's proviso needs only that
the computed glbs be *greatest* (`m4_greatest`).
-/

namespace RowModules

mutual
  def Sig2.Nice : Sig2 → Prop
    | .str r => r.labels.Nodup ∧ r.NiceF
    | .fct [] d (.ex [] c) => (∃ rd, d = .str rd) ∧ d.Nice ∧ c.Nice
    | _ => True
  def Row2.NiceF : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.Nice ∧ r.NiceF
    | .tail (.var _) => True
    | .tail (.nest r) => r.NiceF
end

theorem Row2.NiceF_mem : ∀ {r : Row2}, r.NiceF → ∀ {p}, p ∈ r.fields → p.2.Nice
  | .nil, _, _, h => by simp [Row2.fields] at h
  | .cons _ s r, ⟨hs, hr⟩, _, h => by
      simp only [Row2.fields, List.mem_cons] at h
      rcases h with rfl | h
      · exact hs
      · exact Row2.NiceF_mem hr h
  | .tail (.var _), _, _, h => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), hr, _, h => Row2.NiceF_mem (r := r) hr h

theorem Row2.NiceF_ofFlat : ∀ (fs : List (Label × Sig2)) (t : Option Nat), (∀ p ∈ fs, p.2.Nice) →
    (Row2.ofFlat fs t).NiceF
  | [], none, _ => trivial
  | [], some _, _ => trivial
  | (l, s) :: fs, t, h =>
      ⟨h (l, s) List.mem_cons_self, Row2.NiceF_ofFlat fs t fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

theorem Sig2.subst_inst00 (ts : Nat → Ty) (rs : Nat → Tail2) (s : Sig2) :
    s.subst (Subst2.inst 0 0 ts rs) = s :=
  (Sig2.subst_ext ⟨fun i => by simp [Subst2.inst, Subst2.id],
    fun i => by simp [Subst2.inst, Subst2.id]⟩ s).trans (Sig2.subst_id s)

theorem ASig2.subst_inst00 (ts : Nat → Ty) (rs : Nat → Tail2) (x : ASig2) :
    x.subst (Subst2.inst 0 0 ts rs) = x :=
  (ASig2.subst_ext ⟨fun i => by simp [Subst2.inst, Subst2.id],
    fun i => by simp [Subst2.inst, Subst2.id]⟩ x).trans (ASig2.subst_id x)

/-- Monomorphic functors: contravariant domain, covariant codomain. -/
theorem Sub2.mono_fct {Δ : Ctx2} {d c d' c' : Sig2} (hd : Sub2 Δ d' d) (hc : Sub2 Δ c c') :
    Sub2 Δ (.fct [] d (.ex [] c)) (.fct [] d' (.ex [] c')) := by
  refine Sub2.fct_of (fun _ => .int) (fun _ => .var 0) (fun i hi => by simp at hi) ?_ ?_
  · simp only [List.length_nil, List.nil_append]; rw [Sig2.subst_inst00]; exact hd
  · simp only [List.length_nil, List.nil_append]; rw [ASig2.subst_inst00]
    exact ASub2.ex_of (ks := []) (ks' := []) (fun _ => .int) (fun _ => .var 0)
      (fun i hi => by simp at hi)
      (by rw [List.nil_append, List.length_nil, Sig2.subst_inst00]; exact hc)

theorem Sub2.str_nil {Δ : Ctx2} (r : Row2) : Sub2 Δ (.str r) (.str .nil) :=
  Sub2.of_fields (fun p hp => by simp [Row2.fields] at hp) (Or.inl rfl)

theorem filterMap_keys_sublist {g : Label × Sig2 → Option (Label × Sig2)}
    (hg : ∀ p q, g p = some q → q.1 = p.1) :
    ∀ l : List (Label × Sig2), ((l.filterMap g).map Prod.fst).Sublist (l.map Prod.fst)
  | [] => List.Sublist.slnil
  | p :: l => by
      simp only [List.filterMap_cons, List.map_cons]
      cases h : g p with
      | none => exact (filterMap_keys_sublist hg l).cons _
      | some q =>
        simp only [List.map_cons, hg p q h]
        exact (filterMap_keys_sublist hg l).cons₂ _

theorem nice_nil : (Sig2.str .nil).Nice := ⟨List.nodup_nil, trivial⟩

mutual
  /-- **⊓ is a lower bound** (on nice signatures), nice itself, and a record on records. -/
  theorem glbS_sound {Δ : Ctx2} : ∀ (f : Nat) (Γ : Ctx2) (s₁ s₂ G : Sig2),
      glbS f Γ s₁ s₂ = some G → s₁.Nice → s₂.Nice →
      Sub2 Δ G s₁ ∧ Sub2 Δ G s₂ ∧ G.Nice ∧
        ∀ r₁ r₂, s₁ = .str r₁ → s₂ = .str r₂ → ∃ rG, G = .str rG
    | 0, _, _, _, _, h, _, _ => by simp [glbS] at h
    | f + 1, Γ, s₁, s₂, G, h, n₁, n₂ => by
      simp only [glbS] at h
      split at h
      · rename_i t₁ t₂
        split at h
        · rename_i e; subst e; cases h
          exact ⟨Sub2.refl _ _, Sub2.refl _ _, trivial, fun _ _ h => by cases h⟩
        · cases h
      · rename_i t₁ t₂
        split at h
        · rename_i e; subst e; cases h
          exact ⟨Sub2.refl _ _, Sub2.refl _ _, trivial, fun _ _ h => by cases h⟩
        · cases h
      · rename_i d₁ c₁ d₂ c₂
        obtain ⟨⟨rd₁, hrd₁⟩, nd₁, nc₁⟩ := n₁
        obtain ⟨⟨rd₂, hrd₂⟩, nd₂, nc₂⟩ := n₂
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨c₁', c₂', nc, -⟩ := glbS_sound f Γ c₁ c₂ c hc nc₁ nc₂
        cases hl : lubS f d₁ d₂ with
        | none =>
          simp only [Option.getD_none]
          refine ⟨Sub2.mono_fct (hrd₁ ▸ Sub2.str_nil rd₁) c₁',
            Sub2.mono_fct (hrd₂ ▸ Sub2.str_nil rd₂) c₂', ⟨⟨_, rfl⟩, nice_nil, nc⟩,
            fun _ _ h => by cases h⟩
        | some L =>
          simp only [Option.getD_some]
          obtain ⟨l₁, l₂, nL, rec⟩ := lubS_sound (Δ := Δ) f d₁ d₂ L hl nd₁ nd₂
          exact ⟨Sub2.mono_fct l₁ c₁', Sub2.mono_fct l₂ c₂', ⟨rec rd₁ rd₂ hrd₁ hrd₂, nL, nc⟩,
            fun _ _ h => by cases h⟩
      · split at h
        · rename_i e; cases h
          exact ⟨Sub2.refl _ _, Sub2.of_nf_eq e, n₁, fun _ _ h => by cases h⟩
        · cases h
      · split at h
        · rename_i e; cases h
          exact ⟨Sub2.refl _ _, Sub2.of_nf_eq e, n₁, fun _ _ h => by cases h⟩
        · cases h
      · split at h
        · rename_i e; cases h
          exact ⟨Sub2.refl _ _, Sub2.of_nf_eq e, n₁, fun _ _ h => by cases h⟩
        · cases h
      · rename_i r₁ r₂
        obtain ⟨nd₁, nf₁⟩ := n₁
        obtain ⟨nd₂, nf₂⟩ := n₂
        split at h
        · rename_i t fs htail hfs
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hpt⟩ := List.mapM_option_spec _ _ _ hfs
          -- each source field, met
          have each : ∀ k (hk : k < r₁.fields.length), ∃ hk' : k < fs.length,
              fs[k].1 = r₁.fields[k].1 ∧ Sub2 Δ fs[k].2 r₁.fields[k].2 ∧ fs[k].2.Nice ∧
              ∀ c₂, r₂.fields.lookup r₁.fields[k].1 = some c₂ → Sub2 Δ fs[k].2 c₂ := by
            intro k hk
            obtain ⟨hk', e⟩ := hpt k hk
            refine ⟨hk', ?_⟩
            have nk := Row2.NiceF_mem nf₁ (List.getElem_mem hk)
            cases hl : r₂.fields.lookup r₁.fields[k].1 with
            | none =>
              simp only [hl, Option.some.injEq] at e
              rw [← e]
              exact ⟨rfl, Sub2.refl _ _, nk, fun _ h => by cases h⟩
            | some c₂ =>
              simp only [hl] at e
              obtain ⟨g, hg, hge⟩ := Option.map_eq_some_iff.mp e
              rw [← hge]
              obtain ⟨g₁, g₂, ng, -⟩ := glbS_sound f Γ _ c₂ g hg nk
                (Row2.NiceF_mem nf₂ (List.mem_of_lookup hl))
              exact ⟨rfl, g₁, ng, fun c h => by obtain rfl := Option.some.inj h; exact g₂⟩
          have hfields : (Row2.ofFlat (fs ++ fieldsNotIn r₂.fields r₁.labels) t).fields =
              fs ++ fieldsNotIn r₂.fields r₁.labels := Row2.ofFlat_fields _ _
          have keys : fs.map Prod.fst = r₁.labels := by
            simp only [Row2.labels]
            refine List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => ?_
            simp only [List.getElem_map]
            exact (each k (by simpa using h₂)).2.1
          refine ⟨Sub2.of_fields (fun q hq => ?_) ?_, Sub2.of_fields (fun q hq => ?_) ?_, ⟨?_, ?_⟩,
            fun _ _ _ _ => ⟨_, rfl⟩⟩
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
            obtain ⟨hk', e₁, e₂, -⟩ := each k hk
            refine ⟨fs[k].2, ?_, e₂⟩
            rw [hfields, ← e₁]
            exact List.mem_append_left _ (List.getElem_mem hk')
          · simp only [Row2.TailLe, Row2.ofFlat_tailVar]
            revert htail
            cases r₁.tailVar <;> cases r₂.tailVar <;> simp <;> (try split) <;> simp_all
          · by_cases hin : q.1 ∈ r₁.labels
            · rw [← keys] at hin
              obtain ⟨p, hp, hpq⟩ := List.mem_map.mp hin
              obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hp
              obtain ⟨_, e₁, _, _, e₄⟩ := each k (by rw [← hlen]; exact hk')
              refine ⟨fs[k].2, ?_, e₄ q.2 ?_⟩
              · rw [hfields, ← hpq]; exact List.mem_append_left _ (List.getElem_mem hk')
              · rw [← e₁, hpq]; exact List.lookup_of_mem_nodup nd₂ hq
            · refine ⟨q.2, ?_, Sub2.refl _ _⟩
              rw [hfields]
              exact List.mem_append_right _ (List.mem_filter.mpr ⟨hq, by simpa using hin⟩)
          · simp only [Row2.TailLe, Row2.ofFlat_tailVar]
            revert htail
            cases r₁.tailVar <;> cases r₂.tailVar <;> simp <;> (try split) <;> simp_all
          · rw [Row2.labels, hfields, List.map_append]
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
          · refine Row2.NiceF_ofFlat _ _ fun q hq => ?_
            rcases List.mem_append.mp hq with hq | hq
            · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
              exact (each k (by rw [← hlen]; exact hk)).2.2.2.1
            · exact Row2.NiceF_mem nf₂ (List.mem_filter.mp hq).1
        · cases h
      · cases h
  theorem lubS_sound {Δ : Ctx2} : ∀ (f : Nat) (s₁ s₂ L : Sig2), lubS f s₁ s₂ = some L →
      s₁.Nice → s₂.Nice → Sub2 Δ s₁ L ∧ Sub2 Δ s₂ L ∧ L.Nice ∧
        ∀ r₁ r₂, s₁ = .str r₁ → s₂ = .str r₂ → ∃ rL, L = .str rL
    | 0, _, _, _, h, _, _ => by simp [lubS] at h
    | f + 1, s₁, s₂, L, h, n₁, n₂ => by
      simp only [lubS] at h
      split at h
      · split at h
        · rename_i e; subst e; cases h
          exact ⟨Sub2.refl _ _, Sub2.refl _ _, trivial, fun _ _ h => by cases h⟩
        · cases h
      · split at h
        · rename_i e; subst e; cases h
          exact ⟨Sub2.refl _ _, Sub2.refl _ _, trivial, fun _ _ h => by cases h⟩
        · cases h
      · rename_i d₁ c₁ d₂ c₂
        obtain ⟨⟨rd₁, hrd₁⟩, nd₁, nc₁⟩ := n₁
        obtain ⟨⟨rd₂, hrd₂⟩, nd₂, nc₂⟩ := n₂
        split at h
        · rename_i d c hd hc
          cases h
          obtain ⟨g₁, g₂, nd, rec⟩ := glbS_sound (Δ := Δ) f [] d₁ d₂ d hd nd₁ nd₂
          obtain ⟨l₁, l₂, nc, -⟩ := lubS_sound (Δ := Δ) f c₁ c₂ c hc nc₁ nc₂
          exact ⟨Sub2.mono_fct g₁ l₁, Sub2.mono_fct g₂ l₂, ⟨rec rd₁ rd₂ hrd₁ hrd₂, nd, nc⟩,
            fun _ _ h => by cases h⟩
        · cases h
      · split at h
        · rename_i e; cases h
          exact ⟨Sub2.refl _ _, Sub2.of_nf_eq e.symm, n₁, fun _ _ h => by cases h⟩
        · cases h
      · split at h
        · rename_i e; cases h
          exact ⟨Sub2.refl _ _, Sub2.of_nf_eq e.symm, n₁, fun _ _ h => by cases h⟩
        · cases h
      · split at h
        · rename_i e; cases h
          exact ⟨Sub2.refl _ _, Sub2.of_nf_eq e.symm, n₁, fun _ _ h => by cases h⟩
        · cases h
      · rename_i r₁ r₂
        obtain ⟨nd₁, nf₁⟩ := n₁
        obtain ⟨-, nf₂⟩ := n₂
        simp only [Option.some.injEq] at h
        subst h
        have from_src : ∀ q ∈ r₁.fields.filterMap (fun p => (r₂.lookup p.1).bind fun c₂ =>
            (lubS f p.2 c₂).map (p.1, ·)), ∃ p ∈ r₁.fields, ∃ c₂, r₂.lookup p.1 = some c₂ ∧
              q.1 = p.1 ∧ Sub2 Δ p.2 q.2 ∧ Sub2 Δ c₂ q.2 ∧ q.2.Nice := by
          intro q hq
          obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp hq
          obtain ⟨c₂, hc₂, e⟩ := Option.bind_eq_some_iff.mp e
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp e
          obtain ⟨l₁, l₂, nu, -⟩ := lubS_sound (Δ := Δ) f p.2 c₂ u hu (Row2.NiceF_mem nf₁ hp)
            (Row2.NiceF_mem nf₂ (List.mem_of_lookup hc₂))
          exact ⟨p, hp, c₂, hc₂, rfl, l₁, l₂, nu⟩
        refine ⟨Sub2.of_fields (fun q hq => ?_) ?_, Sub2.of_fields (fun q hq => ?_) ?_, ⟨?_, ?_⟩,
          fun _ _ _ _ => ⟨_, rfl⟩⟩
        · rw [Row2.ofFlat_fields] at hq
          obtain ⟨p, hp, c₂, -, e, h₁, -, -⟩ := from_src q hq
          exact ⟨p.2, by rw [e]; exact hp, h₁⟩
        · simp only [Row2.TailLe, Row2.ofFlat_tailVar]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · rw [Row2.ofFlat_fields] at hq
          obtain ⟨p, -, c₂, hc₂, e, -, h₂, -⟩ := from_src q hq
          exact ⟨c₂, by rw [e]; exact List.mem_of_lookup hc₂, h₂⟩
        · simp only [Row2.TailLe, Row2.ofFlat_tailVar]
          split
          · rename_i e; exact Or.inr e
          · exact Or.inl rfl
        · rw [Row2.labels, Row2.ofFlat_fields]
          refine (filterMap_keys_sublist (fun p q h => ?_) r₁.fields).nodup nd₁
          obtain ⟨c₂, -, e⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp e
          rfl
        · exact Row2.NiceF_ofFlat _ _ fun q hq => (from_src q hq).choose_spec.2.choose_spec.2.2.2.2
      · cases h
end

/-! ## The glb of a list, and M4 with "greatest" only -/

theorem foldlM_glb_sound {Δ Γ : Ctx2} {f : Nat} : ∀ (cs : List Sig2) (acc G : Sig2),
    cs.foldlM (init := acc) (fun a u => glbS f Γ a u) = some G → acc.Nice → (∀ u ∈ cs, u.Nice) →
    Sub2 Δ G acc ∧ (∀ u ∈ cs, Sub2 Δ G u) ∧ G.Nice
  | [], acc, G, h, na, _ => by
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨Sub2.refl _ _, fun _ h => by simp at h, na⟩
  | u :: cs, acc, G, h, na, nu => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨acc', h₁, h₂⟩ := h
      obtain ⟨g₁, g₂, na', -⟩ := glbS_sound (Δ := Δ) f Γ acc u acc' h₁ na (nu u List.mem_cons_self)
      obtain ⟨k₁, k₂, nG⟩ := foldlM_glb_sound cs acc' G h₂ na'
        (fun v hv => nu v (List.mem_cons_of_mem _ hv))
      refine ⟨Sub2.trans k₁ g₁, fun v hv => ?_, nG⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Sub2.trans k₁ g₂
      · exact k₂ v hv

theorem glbList_sound {Δ Γ : Ctx2} {f : Nat} {Us : List Sig2} {G : Sig2}
    (h : glbList f Γ Us = some G) (n : ∀ U ∈ Us, U.Nice) : ∀ U ∈ Us, Sub2 Δ G U := by
  cases Us with
  | nil => simp [glbList] at h
  | cons c cs =>
    obtain ⟨k₁, k₂, -⟩ := foldlM_glb_sound (Δ := Δ) cs c G h (n c List.mem_cons_self)
      (fun u hu => n u (List.mem_cons_of_mem _ hu))
    intro U hU
    rcases List.mem_cons.mp hU with rfl | hU
    · exact k₁
    · exact k₂ U hU

/-- The proviso, "greatest" only: the glb exists and every component below all the bounds is
below it. -/
def GlbGreatest (f : Nat) (Δ : Ctx2) (b : Bounds) (j : Nat) : Prop :=
  ∀ l U, (j, l, U) ∈ b.1 → ∃ G, glbList f Δ (boundsOf b j l) = some G ∧
    ∀ c, (∀ U ∈ boundsOf b j l, Sub2 Δ c U) → Sub2 Δ c G

theorem reach_nice : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' → b.Nice → (Sig2.str r').Nice
  | _, _, _, _, .here, h => h
  | _, _, _, _, .field _ hb hr, h => reach_nice hr (Row2.NiceF_mem h.2 hb)

theorem glbOk_of_greatest {f : Nat} {Δ : Ctx2} {k : Nat} {C₁ C' : Sig2} {j : Nat} {fc : Nat}
    (hfo : C₁.RowFO k) (hn : C'.Nice)
    (hg : GlbGreatest f Δ (collectS k fc 0 0 true C₁ C') j) :
    GlbOk f Δ (collectS k fc 0 0 true C₁ C') j := by
  intro l U hU
  obtain ⟨G, hG, greatest⟩ := hg l U hU
  refine ⟨G, hG, glbList_sound hG fun U' hU' => ?_, greatest⟩
  obtain ⟨r, r', hr, -, -, hm, -⟩ := (collectS_pos_sound k fc C₁ C' hfo).1 _ (mem_boundsOf.mp hU')
  exact Row2.NiceF_mem (reach_nice hr hn).2 hm

/-- **M4, first-order, with the proviso "the glbs are greatest"** (user decision 2026-12-19):
as `m4`, for a target codomain whose records are well-formed and whose monomorphic functors have
record domains (`Nice`). -/
theorem m4_greatest {Γ : Ctx2} {ks ks' : List Kind2} {s C s' C' : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {f : Nat}
    (fk : (Sig2.fct ks s (.ex [] C)).WK Γ) (fw : (Sig2.fct ks s (.ex [] C)).WF Γ)
    (gw : (Sig2.fct ks' s' (.ex [] C')).WF Γ) (hn : C'.Nice)
    (hty : TyRooted ks s) (hfo : s.RowFO ks.length) (hfoC : C.RowFO ks.length)
    (hok : (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ))
    (hd : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)))
    (hc : Sub2 (ks' ++ Γ) (C.subst (Subst2.inst ks.length ks'.length ts rs)) C')
    (hf : C.recDepth < f)
    (hg : ∀ j (hj : j < ks.length) L, ks[j] = .row L → GlbGreatest (f + 1) (ks' ++ Γ)
      (collectS ks.length f 0 0 true (C.rename (Ren.lift (· + ks'.length) ks.length)) C') j)
    (hlv : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∀ r, solveRow (f + 1) (ks' ++ Γ) j
      (collectS ks.length f 0 0 true (C.rename (Ren.lift (· + ks'.length) ks.length)) C') = some r →
        r.LvLe (ks' ++ Γ) L.lv) :
    ∃ ts' rs', d8Solver (f + 1) (ks' ++ Γ) ks (fctProbs ks ks' s (.ex [] C) s' (.ex [] C'))
        = some (ts', rs') ∧ WitFits (ks' ++ Γ) ks rs' ∧
      Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts' rs')) ∧
      Sub2 (ks' ++ Γ) (C.subst (Subst2.inst ks.length ks'.length ts' rs')) C' :=
  m4 fk fw gw hty hfo hfoC hok hd hc hf (fun j hj L hk =>
    glbOk_of_greatest (Sig2.RowFO_rename hfoC) hn (hg j hj L hk)) hlv

end RowModules
