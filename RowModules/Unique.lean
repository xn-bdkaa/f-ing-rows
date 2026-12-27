import RowModules.SubWSound

/-!
# A module has at most one signature (2026-12-27)

`DeclM.det` says so for the rules with exact subtyping. It holds for the specification's subtyping as well (`DeclM.unique`): subtyping
matters for the signature of a module only at applications. There rows are exact remainders, and the types that the result mentions are
found at value and type components, where subtyping is equality.
-/

namespace RowModules

/-- Below a structure there are only structures, which have its fields. -/
private theorem str_inv {Δ : Ctx2} {n s₂ R} (h : SubH Δ n s₂ (.str R)) : ∃ r₂, s₂ = .str r₂ ∧
    ∀ p ∈ R.fields, ∃ s₁, (p.1, s₁) ∈ r₂.fields ∧ SubH Δ n s₁ p.2 := by
  cases h with
  | refl => exact ⟨R, rfl, fun p hp => ⟨p.2, hp, .refl⟩⟩
  | str g _ => exact ⟨_, rfl, fun p hp => by
      obtain ⟨s₁, a, b⟩ := g.inv (l := p.1) (s₂ := p.2) hp
      exact ⟨s₁, a, b.mono (Nat.le_succ _)⟩⟩

private theorem mem_unique {l : Label} : ∀ {fs : List (Label × Sig2)}, (fs.map Prod.fst).Nodup → ∀ {a b}, (l,a) ∈ fs → (l,b) ∈ fs → a = b
  | (k,c)::fs, nd, a, b, ha, hb => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.mem_cons, Prod.mk.injEq] at ha hb
    rcases ha with ⟨rfl, rfl⟩ | ha <;> rcases hb with ⟨h, rfl⟩ | hb
    · rfl
    · exact absurd (List.mem_map.mpr ⟨_, hb, rfl⟩) nd.1
    · subst h; exact absurd (List.mem_map.mpr ⟨_, ha, rfl⟩) nd.1
    · exact mem_unique nd.2 ha hb

mutual
  theorem Sig2.det_agree2 {Δ : Ctx2} {σ σ' : Subst2} : ∀ (s s₂ : Sig2) {n n' : Nat} {Λ : Ctx2}, s₂.WF Λ → SubH Δ n s₂ (s.subst σ) →
      SubH Δ n' s₂ (s.subst σ') → ∀ i ∈ s.detVars, σ.ty i = σ'.ty i
    | .val t, s₂, _, _, _, _, h, h', i, hi => by
        simp only [Sig2.subst] at h h'
        have e₁ : s₂ = .val (t.subst σ.ty) := by cases h; rfl
        have e₂ : s₂ = .val (t.subst σ'.ty) := by cases h'; rfl
        exact Ty.subst_eq_agree t (Sig2.val.inj (e₁.symm.trans e₂)) i hi
    | .typ t, s₂, _, _, _, _, h, h', i, hi => by
        simp only [Sig2.subst] at h h'
        have e₁ : s₂ = .typ (t.subst σ.ty) := by cases h; rfl
        have e₂ : s₂ = .typ (t.subst σ'.ty) := by cases h'; rfl
        exact Ty.subst_eq_agree t (Sig2.typ.inj (e₁.symm.trans e₂)) i hi
    | .str r, _, _, _, _, w, h, h', i, hi => by
        simp only [Sig2.subst] at h h'
        obtain ⟨r₂, rfl, g⟩ := str_inv h
        obtain ⟨_, e, g'⟩ := str_inv h'
        cases e
        exact Row2.det_agree2 r r₂ w g g' i hi
    | .sig _, _, _, _, _, _, _, _, i, hi | .rcomp _, _, _, _, _, _, _, _, i, hi
    | .fct _ _ _, _, _, _, _, _, _, _, i, hi => by simp [Sig2.detVars] at hi
  theorem Row2.det_agree2 {Δ : Ctx2} {σ σ' : Subst2} : ∀ (r r₂ : Row2) {n n' : Nat} {Λ : Ctx2}, (Sig2.str r₂).WF Λ →
      (∀ p ∈ (r.subst σ).fields, ∃ s₁, (p.1, s₁) ∈ r₂.fields ∧ SubH Δ n s₁ p.2) →
      (∀ p ∈ (r.subst σ').fields, ∃ s₁, (p.1, s₁) ∈ r₂.fields ∧ SubH Δ n' s₁ p.2) → ∀ i ∈ r.detVars, σ.ty i = σ'.ty i
    | .cons l c rest, r₂, _, _, _, w, g, g', i, hi => by
        simp only [Row2.subst, Row2.fields, List.mem_cons, forall_eq_or_imp] at g g'
        simp only [Row2.detVars, List.mem_append] at hi
        rcases hi with hi | hi
        · obtain ⟨s₁, m, d⟩ := g.1
          obtain ⟨s₁', m', d'⟩ := g'.1
          cases mem_unique w.1.1 m m'
          exact Sig2.det_agree2 c s₁ (Row2.WF_of_fields w.2.2 _ m) d d' i hi
        · exact Row2.det_agree2 rest r₂ w g.2 g'.2 i hi
    | .nil, _, _, _, _, _, _, _, i, hi | .tail _, _, _, _, _, _, _, _, i, hi => by simp [Row2.detVars] at hi
end

/-- **A determined application has one result**, whatever types were chosen. -/
theorem AppWits.unique2 {R : SubRel} (hR : ∀ {Γ a b}, R.sub Γ a b → Sub2 Γ a b) {Γ : Ctx2} {s₂ s : Sig2} {ks : List Kind2} {x : ASig2} (w₂ : s₂.WF Γ)
    {ts ts' : Nat → Ty} {rs rs' : Nat → Tail2} (hx : x.WK (ks ++ Γ))
    (hw : AppWits R Γ s₂ ks s ts rs) (hw' : AppWits R Γ s₂ ks s ts' rs')
    (hd : AppDet ks s x) :
    x.subst (Subst2.inst ks.length 0 ts' rs') = x.subst (Subst2.inst ks.length 0 ts rs) := by
  obtain ⟨he, hs⟩ := hw
  obtain ⟨he', hs'⟩ := hw'
  obtain ⟨n, hs⟩ := hR hs
  obtain ⟨n', hs'⟩ := hR hs'
  refine ASig2.subst_ext_fv x (fun i hi => ?_) (fun i hi => ?_)
  · by_cases hlt : i < ks.length
    · exact (Sig2.det_agree2 s s₂ w₂ hs hs' i (hd i hi hlt)).symm
    · simp [Subst2.inst, hlt]
  · by_cases hlt : i < ks.length
    · obtain ⟨L, hL⟩ := (ASig2.WK_fv x hx).2 i hi
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hL
      have a := he i hlt
      have b := he' i hlt
      simp only [Subst2.inst, hlt, ite_true]
      simp only [Option.some.injEq] at hL
      rw [hL] at a b
      rw [a.1] at b
      exact (Option.some.inj b.1).symm
    · simp [Subst2.inst, hlt]

mutual
  theorem DeclM.unique' {R : SubRel} (hR : ∀ {Γ a b}, R.sub Γ a b → Sub2 Γ a b) : ∀ {C : Cx} {M : ModE2} {x y : ASig2}, DeclM R C M x → DeclM R C M y → CxOk C → x = y
    | _, _, _, _, .path h, .path h', _ => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .struct d h, .struct d' h', hC => by
        cases DeclBs.unique' hR d d' hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h) (fun _ h => by cases h))
        rw [h] at h'; cases h'; rfl
    | C, _, _, _, .fct (rows := rows) (X := X) (S := S) (ks := ks) (s := s) hS d hr, .fct hS' d' _, hC => by
        rw [hS] at hS'; cases hS'
        have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
        have hsk := elabS2_wk _ S _ hC₁.1 hS
        have hsw := elabS2_wf joinFlexWF _ S _ hC₁ hS
        rw [DeclM.unique' hR d d' ((hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) hsk hsw.2)]
    | _, _, _, _, .app ts rs h₁ h₂ _ _ hx _ hw hd, .app ts' rs' h₁' h₂' _ _ _ _ hw' _, hC => by
        rw [h₁] at h₁'; cases h₁'
        rw [h₂] at h₂'; cases h₂'
        exact (AppWits.unique2 hR (Env2.resolve_wf hC.2 h₂) hx hw hw' hd).symm
    | _, _, _, _, .seal _ hS _, .seal _ hS' _, _ => by rw [hS] at hS'; cases hS'; rfl
    | _, _, _, _, .ext d₁ d₂ h, .ext d₁' d₂' h', hC => by
        rw [DeclM.unique' hR d₁ d₁' hC, DeclM.unique' hR d₂ d₂' hC, h'] at h; cases h; rfl
    | _, _, _, _, .over d₁ d₂ h, .over d₁' d₂' h', hC => by
        rw [DeclM.unique' hR d₁ d₁' hC, DeclM.unique' hR d₂ d₂' hC, h'] at h; cases h; rfl
    | _, _, _, _, .remove d h, .remove d' h', hC => by
        rw [DeclM.unique' hR d d' hC, h'] at h; cases h; rfl
    | _, _, _, _, .with_ d b h, .with_ d' b' h', hC => by
        cases DeclM.unique' hR d d' hC
        obtain ⟨k, w⟩ := DeclM.ok d hC
        cases DeclBs.unique' hR b b' hC k w.2
        rw [h] at h'; cases h'; rfl
  theorem DeclB.unique' {R : SubRel} (hR : ∀ {Γ a b}, R.sub Γ a b → Sub2 Γ a b) : ∀ {C : Cx} {B : BindE2} {x y : ASig2}, DeclB R C B x → DeclB R C B y → CxOk C → x = y
    | _, _, _, _, .val h, .val h', _ => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .typ h, .typ h', _ => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .module d _, .module d' _, hC => by cases DeclM.unique' hR d d' hC; rfl
    | _, _, _, _, .sig h, .sig h', _ => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .include d, .include d', hC => DeclM.unique' hR d d' hC
    | _, _, _, _, .row h, .row h', _ => by rw [h] at h'; cases h'; rfl
  theorem DeclBs.unique' {R : SubRel} (hR : ∀ {Γ a b}, R.sub Γ a b → Sub2 Γ a b) : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x y : ASig2},
      DeclBs R C ks cur Bs x → DeclBs R C ks cur Bs y → CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) → (Sig2.str cur).WF (ks ++ C.kinds) → x = y
    | _, _, _, _, _, _, .nil, .nil, _, _, _ => rfl
    | _, _, _, _, _, _, .cons d h b, .cons d' h' b', hC, hk, hw => by
        cases DeclB.unique' hR d d' (hC.seqCx hk hw)
        rw [h] at h'; cases h'
        have hs := seqRow_ok (DeclB.ok d (hC.seqCx hk hw)) hk hw h
        exact DeclBs.unique' hR b b' hC hs.1 hs.2.1
end

/-- **A module has at most one signature**, by the rules with the specification's subtyping. -/
theorem DeclM.unique {C : Cx} {M : ModE2} {x y : ASig2} (h : DeclM wfRel C M x) (h' : DeclM wfRel C M y) (hC : CxOk C) : x = y :=
  DeclM.unique' (R := wfRel) SubW.sub2 h h' hC

end RowModules
