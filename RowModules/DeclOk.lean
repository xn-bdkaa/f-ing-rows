import RowModules.CheckerRooted

/-!
# What the declarative rules derive is well-kinded and well-formed (2026-12-23)

For any subtyping relation `R`, if `DeclM R C M x` in a well-formed context, then `x` is
well-kinded and well-formed (`DeclM.ok`). The elaborators' `elabM2_ws` and `elabM2_wf` say this of
their outputs; here it is a property of the rules, with no terms and no fuel, so every
elaborator sound for the rules inherits it.
-/

namespace RowModules

theorem CxOk.seqCx {C : Cx} (hC : CxOk C) {ks : List Kind2} {cur : Row2}
    (hk : (Sig2.str cur).WK (ks ++ C.kinds)) (hw : (Sig2.str cur).WF (ks ++ C.kinds)) :
    CxOk (C.seqCx ks cur) :=
  (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hk hw

/-- One step of sequencing: the new record is well-formed, and so are both parts. -/
theorem seqRow_ok {C : Cx} {ks kb : List Kind2} {cur rB cur' : Row2}
    (hB : (ASig2.ex kb (.str rB)).WK (C.seqCx ks cur).kinds ∧
      ∀ ks' r, ASig2.ex kb (.str rB) = .ex ks' (.str r) → tailLabel ∉ r.labels →
        (ASig2.ex kb (.str rB)).WF (C.seqCx ks cur).kinds)
    (hk : (Sig2.str cur).WK (ks ++ C.kinds)) (hw : (Sig2.str cur).WF (ks ++ C.kinds))
    (hR : seqRow (kb ++ ks ++ C.kinds) true (cur.rename (· + kb.length)) rB = some cur') :
    (Sig2.str cur').WK ((kb ++ ks) ++ C.kinds) ∧ (Sig2.str cur').WF ((kb ++ ks) ++ C.kinds) ∧
      rB.LabelsOk ∧ (cur.rename (· + kb.length)).LabelsOk := by
  obtain ⟨hbk, hbw'⟩ := hB
  have hbw := hbw' kb rB rfl (seqRow_noTail hR)
  simp only [Cx.seqCx, Cx.push, Cx.bind] at hbk hbw
  have hren := Ctx2.RenOk.shift (ks ++ C.kinds) kb
  have hcurk := Row2.WK_rename hren cur hk
  have hcurw := Sig2.WF_rename hren (.str cur) hw
  have h₁ := seqRow_wk (Γc := kb ++ ks ++ C.kinds)
    (by simpa [List.append_assoc] using hcurk)
    (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using hbk) hR
  have h₂ := seqRow_wf (Γc := kb ++ ks ++ C.kinds)
    (by simpa [Sig2.rename, List.append_assoc] using hcurw)
    (by simpa [ASig2.WF, List.append_assoc] using hbw.2) hR
  exact ⟨h₁, by simpa [List.append_assoc] using h₂, by simpa [ASig2.WF] using hbw.2.1,
    by simpa [Sig2.rename] using hcurw.1⟩

mutual
  theorem DeclM.ok {R : SubRel} : ∀ {C : Cx} {M : ModE2} {x : ASig2}, DeclM R C M x → CxOk C →
      x.WK C.kinds ∧ x.WF C.kinds
    | C, _, _, .path h, hC =>
        ⟨by simpa [ASig2.WK] using (Env2.resolve_wk (k := 0) hC.1 h).2,
          fun _ hi => by simp at hi, by simpa using Env2.resolve_wf hC.2 h⟩
    | C, _, _, .struct d h, hC => by
        obtain ⟨hk, hw⟩ := DeclBs.ok d hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h))
        exact ⟨ASig2.close_wk hk h, (ASig2.close_spec hk hw h).2.1⟩
    | C, _, _, .fct (rows := rows) (X := X) (S := S) (ks := ks) (s := s) hS d hr, hC => by
        have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
        have hsk := elabS2_wk _ S _ hC₁.1 hS
        have hsw := elabS2_wf joinFlexWF _ S _ hC₁ hS
        have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s })
          hsk hsw.2
        obtain ⟨xk, xw⟩ := DeclM.ok d hC₂
        simp only [ASig2.WK, Cx.push, Cx.bind, Cx.fctBody] at hsk hsw xk xw
        refine ⟨?_, fun i hi => by simp at hi, ?_⟩
        · show Sig2.WK _ (.fct _ _ _)
          simp only [List.nil_append]
          exact ⟨by rw [List.append_assoc]; exact hsk, by rw [List.append_assoc]; exact xk⟩
        · show Sig2.WF _ (.fct _ _ _)
          simp only [List.nil_append]
          exact ⟨hr, by rw [List.append_assoc]; exact hsw.2, by rw [List.append_assoc]; exact xw⟩
    | C, _, _, .app (ks := ks) ts rs h₁ h₂ hs₂k _ hx _ hw _, hC => by
        have hf := Env2.resolve_wf hC.2 h₁
        have hs₂w := Env2.resolve_wf hC.2 h₂
        have hok : Subst2.WitOk C.kinds ks ts rs := by
          intro i hi
          have := hw.1 i hi
          split
          · rename_i hk; rw [hk] at this; exact this
          · rename_i L hk; rw [hk] at this
            exact ⟨(rowWit_ok this.1 hs₂k hs₂w).1, (rowWit_ok this.1 hs₂k hs₂w).2, this.2⟩
        exact (ASig2.WF_inst hok hx hf.2.2).symm
    | C, _, _, .seal (S := S) (y := y) _ hS _, hC =>
        ⟨elabS2_wk C S y hC.1 hS, elabS2_wf joinFlexWF C S y hC hS⟩
    | C, _, _, .ext d₁ d₂ h, hC => by
        obtain ⟨k₁, w₁⟩ := DeclM.ok d₁ hC
        obtain ⟨k₂, w₂⟩ := DeclM.ok d₂ hC
        exact ⟨ASig2.ext_wk k₁ k₂ h, (ASig2.ext_sub w₁ w₂ h).1⟩
    | C, _, _, .over d₁ d₂ h, hC => by
        obtain ⟨k₁, w₁⟩ := DeclM.ok d₁ hC
        obtain ⟨k₂, w₂⟩ := DeclM.ok d₂ hC
        exact ⟨ASig2.override_wk k₁ k₂ h, (ASig2.override_sub k₁ k₂ w₁ w₂ h).1⟩
    | C, _, _, .remove (p := p) d h, hC => by
        obtain ⟨k, w⟩ := DeclM.ok d hC
        exact ⟨ASig2.remove_wk k h, (ASig2.remove_sub p k w h).1⟩
    | C, _, _, .with_ d b h, hC => by
        obtain ⟨k, w⟩ := DeclM.ok d hC
        obtain ⟨hk, hw⟩ := DeclBs.ok b hC k w.2
        exact ⟨ASig2.close_wk hk h, (ASig2.close_spec hk hw h).2.1⟩
  /-- A binding's record may be labelled `•`; sequencing excludes that. -/
  theorem DeclB.ok {R : SubRel} : ∀ {C : Cx} {B : BindE2} {x : ASig2}, DeclB R C B x → CxOk C →
      x.WK C.kinds ∧ ∀ ks r, x = .ex ks (.str r) → tailLabel ∉ r.labels → x.WF C.kinds
    | C, _, _, .val (l := l) (E := E) (τ := τ) (t := t) h, hC =>
        ⟨closedRec_one_wk (l := l) (s := .val τ) (elabE2_ws C.env E τ t hC.1 h).1,
          fun ks r hx hl => by
            simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨fun _ hi => by simp at hi, closedRec_one_wf
              (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩⟩
    | C, _, _, .typ (l := l) (T := T) (τ := τ) h, hC =>
        ⟨closedRec_one_wk (l := l) (s := .typ τ) (elabTy2_wk hC.1 T τ h),
          fun ks r hx hl => by
            simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨fun _ hi => by simp at hi, closedRec_one_wf
              (by simpa [Row2.labels_ofFlat, eq_comm] using hl) trivial⟩⟩
    | C, _, _, .module (l := l) (ks := ks) d _, hC => by
        obtain ⟨k, w⟩ := DeclM.ok d hC
        refine ⟨closedRec_one_wk (Γ := ks ++ C.kinds) (l := l) k, fun ks₀ r hx hl => ?_⟩
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨fun i hi hrow => closedRec_one_rooted (w.1 i hi hrow),
          closedRec_one_wf (by simpa [Row2.labels_ofFlat, eq_comm] using hl) w.2⟩
    | C, _, _, .sig (l := l) (S := S) (x := y) h, hC =>
        ⟨closedRec_one_wk (l := l) (s := .sig y) (elabS2_wk C S y hC.1 h), fun ks r hx hl => by
          simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨fun _ hi => by simp at hi,
            closedRec_one_wf (s := .sig y) (by simpa [Row2.labels_ofFlat, eq_comm] using hl)
              (elabS2_wf joinFlexWF C S y hC h)⟩⟩
    | _, _, _, .include d, hC =>
        ⟨(DeclM.ok d hC).1, fun _ _ _ _ => (DeclM.ok d hC).2⟩
    | C, _, _, .row (l := l) (S := S) (r := r₀) h, hC => by
        have hr : r₀.WK C.kinds := by
          have := elabS2_wk C S _ hC.1 h
          simpa [ASig2.WK, Sig2.WK] using this
        refine ⟨closedRec_one_wk (l := l) (s := .rcomp r₀) hr, fun ks r hx hl => ?_⟩
        simp only [closedRec, ASig2.ex.injEq, Sig2.str.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have hw := elabS2_wf joinFlexWF C S _ hC h
        exact ⟨fun _ hi => by simp at hi,
          closedRec_one_wf (s := .rcomp r₀) (by simpa [Row2.labels_ofFlat, eq_comm] using hl)
            (by simpa [ASig2.WF, Sig2.WF] using hw.2)⟩
  theorem DeclBs.ok {R : SubRel} : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2}
      {x : ASig2}, DeclBs R C ks cur Bs x → CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) →
      (Sig2.str cur).WF (ks ++ C.kinds) → x.WK C.kinds ∧ x.BodyWF C.kinds
    | _, _, _, _, _, .nil, _, hk, hw => ⟨hk, hw⟩
    | C, ks, cur, _, _, .cons (kb := kb) (rB := rB) d hR b, hC, hk, hw => by
        have hs := seqRow_ok (DeclB.ok d (hC.seqCx hk hw)) hk hw hR
        exact DeclBs.ok b hC hs.1 hs.2.1
end

end RowModules
