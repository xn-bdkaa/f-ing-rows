import OneML.Rules
import OneML.ElabWF

/-!
# OneML: what the checker accepts, the rules allow (theorem 3 of `docs/1ml.md`)

`sub_sound` for subtyping and `elabE_sound` for programs. The converse fails (`misses_AC`): the rules
allow any valid choice for a rest, and the checker tries one.
-/

namespace OneML

open RowModules (Label Tm)

mutual
  theorem Row.restAccess_rest : ∀ {r : Row} {p : List Label} {j : Nat},
      r.restAccess = some (p, j) → r.rest = some j
    | .nil, _, _, h => by simp [Row.restAccess] at h
    | .cons k s r, _, _, h => by
        simp only [Row.restAccess] at h
        split at h
        · cases h
        · exact Row.restAccess_rest (r := r) h
    | .tail t, _, _, h => Tail.restAccess_rest (t := t) (by simpa [Row.restAccess] using h)
  theorem Tail.restAccess_rest : ∀ {t : Tail} {p : List Label} {j : Nat},
      t.restAccess = some (p, j) → t.rest = some j
    | .var _, _, _, h => by simp only [Tail.restAccess] at h; cases h; rfl
    | .nest r, _, _, h => by
        simp only [Tail.restAccess, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h; exact Row.restAccess_rest (r := r) hq
end

/-! ## Subtyping -/

mutual
  theorem sub_sound' (Γ : KCtx) (s t : STy) (m : Nat × Nat × Nat) (hm : add3 s.w3 t.w3 = m) (e : Tm)
      (hs : s.Fine Γ) (ht : t.Fine Γ) (h : sub Γ s t = some e) : Sub Γ s t := by
    unfold sub at h
    split at h
    · split at h
      · rename_i e; subst e; exact .var
      · cases h
    · exact .int
    · exact .bool
    · rename_i x y
      split at h
      · rename_i h₁ h₂; exact .typ (subA_sound Γ x y _ hs ht h₁) (subA_sound Γ y x _ ht hs h₂)
      · cases h
    · rename_i r r'
      obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.mp h
      exact .str (subR_sound Γ r r' b ⟨hs.1, hs.2.2⟩ ⟨ht.1, ht.2.2⟩ hb)
    · rename_i ks s₀ x ks' s' x'
      split at h
      · cases h
      · rename_i w hw
        split at h
        · rename_i cd cc hcd hcc
          have hv := wits_valid ⟨ht.1.1, ht.2.1⟩ hw
          exact .fn w hv
            (sub_sound' _ _ _ _ rfl cd ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst hv.inst ⟨hs.1.1, hs.2.1⟩) hcd)
            (subA_sound _ _ _ cc (ATy.Fine.subst hv.inst ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩ hcc)
        · cases h
    · cases h
  termination_by m
  decreasing_by
    · exact hm ▸ dec_typ _ _
    · exact hm ▸ dec_typ' _ _
    · exact hm ▸ dec_str _ _
    · exact hm ▸ dec_dom ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _ _ _
    · exact hm ▸ dec_cod ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _ _ _
  theorem subR_sound : ∀ (Γ : KCtx) (r r' : Row) (e : Tm), (r.WK Γ ∧ r.WF Γ) → (r'.WK Γ ∧ r'.WF Γ) →
      subR Γ r r' = some e → SubR Γ r r'
    | _, _, .nil, _, _, _, _ => .nil
    | Γ, r, .cons l t rest, _, hr, hr', h => by
        rw [subR] at h
        split at h
        · cases h
        · rename_i p s hac
          split at h
          · rename_i c e' hc he'
            exact .cons hac
              (sub_sound' Γ s t _ rfl c ⟨Row.access_wk hr.1 hac, Row.access_wf hr.2 hac⟩ ⟨hr'.1.1, hr'.2.1⟩ hc)
              (subR_sound Γ r rest e' hr ⟨hr'.1.2, hr'.2.2⟩ he')
          · cases h
    | _, r, .tail (.var j), _, _, _, h => by
        rw [subR] at h
        split at h
        · rename_i p j' hac
          split at h
          · rename_i hj; subst hj; exact .rest (Row.restAccess_rest hac)
          · cases h
        · cases h
    | Γ, r, .tail (.nest r'), _, hr, hr', h => by
        rw [subR] at h
        obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp h
        exact .nest (subR_sound Γ r r' e' hr hr' he')
  termination_by _ r r' => add3 r.w3 r'.w3
  decreasing_by
    · exact dec_field ‹_ = some (_, _)› _ _
    · exact dec_rest _ _ _ _
    · exact dec_nest _ _
  theorem subA_sound : ∀ (Γ : KCtx) (x y : ATy) (e : Tm), x.Fine Γ → y.Fine Γ → subA Γ x y = some e → SubA Γ x y
    | Γ, .ex ks s, .ex ks' s', _, hx, hy, h => by
        rw [subA] at h
        split at h
        · cases h
        · rename_i w hw
          split at h
          · rename_i c hc
            have hv := wits_valid (s := s) hx hw
            exact .ex w hv (sub_sound' _ _ _ _ rfl c hx (STy.Fine.subst hv.inst (s := s') hy) hc)
          · cases h
  termination_by _ x y => add3 x.w3 y.w3
  decreasing_by exact dec_ex ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _
end

theorem sub_sound {Γ : KCtx} {s t : STy} {e : Tm} (hs : s.Fine Γ) (ht : t.Fine Γ)
    (h : sub Γ s t = some e) : Sub Γ s t := sub_sound' Γ s t _ rfl e hs ht h

/-! ## Programs -/

mutual
  theorem elabT_sound : ∀ (C : Ctx) (T : Ty) (x : ATy), C.Fine → elabT C T = some x → ElabT C T x
    | C, .path e, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i he; exact .path (elabE_sound C e _ _ hC he) h
        · cases h
    | C, .int, x, hC, h => by simp only [elabT] at h; cases h; exact .int
    | C, .bool, x, hC, h => by simp only [elabT] at h; cases h; exact .bool
    | C, .type, x, hC, h => by simp only [elabT] at h; cases h; exact .type
    | C, .rcd Ds, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨⟨ks, r⟩, hD, h⟩ := h
        cases h; exact .rcd (elabDs_sound C [] .nil Ds ks r hC ⟨trivial, Row.nil_wf _⟩ hD)
    | C, .open_ Ds L, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          split at h
          · cases h
          · rename_i hr
            cases h; exact .open_ (elabDs_sound C [] .nil Ds ks r hC ⟨trivial, Row.nil_wf _⟩ hD) (by simpa using hr)
        · cases h
    | C, .openAs Ds e L, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          split at h
          · cases h
          · rename_i hr
            split at h
            · rename_i ks' s t he
              split at h
              · rename_i r' hu
                split at h
                · rename_i hl
                  cases h
                  refine .openAs (elabDs_sound C [] .nil Ds ks r hC ⟨trivial, Row.nil_wf _⟩ hD) (by simpa using hr)
                    (elabE_sound _ e _ _ ((hC.bind ks).push none (s := .str r) ⟨elabDs_wk C [] .nil Ds ks r hC.wk trivial hD,
                      elabDs_wf C [] .nil Ds ks r hC trivial (Row.nil_wf _) hD⟩) he) hu (fun j hj => ?_)
                  rw [hj] at hl; exact hl
                · cases h
              · cases h
            · cases h
        · cases h
    | C, .fn y T₁ T₂, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          obtain ⟨z, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .fn (elabT_sound C T₁ _ hC h₁)
            (elabT_sound _ T₂ _ ((hC.bind ks).push (some y) (elabT_fine hC h₁)) h₂)
        · cases h
    | C, .eqTy T, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact .eqTy (elabT_sound C T y hC hT)
    | C, .eqAnn e T, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks' s' t ks s he hT
          split at h
          · rename_i s₁ hu
            split at h
            · rename_i w hw
              obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              have fe := elabE_fine hC he
              have hs : s₁.Fine C.kinds := ⟨STy.unshift_wk ks' fe.1 hu, STy.unshift_wf ks' fe.2 hu⟩
              have hv : w.Valid ([] ++ C.kinds) ks := wits_valid hs hw
              have fT : s.Fine (ks ++ C.kinds) := elabT_fine hC hT
              exact .eqAnn w (elabE_sound C e _ _ hC he) hu (elabT_sound C T _ hC hT) hv
                (sub_sound hs (fT.subst hv.inst) hc)
            · cases h
          · cases h
        · cases h
  theorem elabDs_sound : ∀ (C : Ctx) (ks : List Kind) (r : Row) (Ds : Decs) (ks' : List Kind) (r' : Row),
      C.Fine → (STy.str r).Fine (ks ++ C.kinds) → elabDs C ks r Ds = some (ks', r') → ElabDs C ks r Ds ks' r'
    | C, ks, r, .nil, ks', r', hC, hr, h => by simp only [elabDs] at h; cases h; exact .nil
    | C, ks, r, .field l T Ds, ks', r', hC, hr, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k s hT
          split at h
          · rename_i r₁ hs
            have hC' := (hC.bind ks).push none (s := .str r) hr
            have hw := elabT_fine hC' hT
            have hs' := hs
            rw [List.append_assoc] at hs'
            have hr₁ : (STy.str r₁).Fine (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]
              exact ⟨seqRow_wk (r₂ := .cons l s .nil) (Row.wk_shift k hr.1) ⟨hw.1, trivial⟩ hs',
                seqRow_wf (hr.2.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hr.2.2)
                  (Row.one_pre _ l s) ⟨hw.2, trivial⟩ hs'⟩
            exact .field (elabT_sound _ T _ hC' hT) hs (elabDs_sound C _ _ Ds ks' r' hC hr₁ h)
          · cases h
        · cases h
    | C, ks, r, .incl T Ds, ks', r', hC, hr, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k r₂ hT
          split at h
          · rename_i r₁ hs
            have hC' := (hC.bind ks).push none (s := .str r) hr
            have hw : (STy.str r₂).Fine (k ++ (ks ++ C.kinds)) := elabT_fine hC' hT
            have hs' := hs
            rw [List.append_assoc] at hs'
            have hr₁ : (STy.str r₁).Fine (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]
              exact ⟨seqRow_wk (Row.wk_shift k hr.1) hw.1 hs',
                seqRow_wf (hr.2.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hr.2.2) hw.2.1.pre
                  hw.2.2 hs'⟩
            exact .incl (elabT_sound _ T _ hC' hT) hs (elabDs_sound C _ _ Ds ks' r' hC hr₁ h)
          · cases h
        · cases h
  theorem elabE_sound : ∀ (C : Ctx) (E : Exp) (x : ATy) (e : Tm), C.Fine → elabE C E = some (x, e) →
      ElabE C E x
    | C, .var y, x, e, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, h⟩ := h
        cases h; exact .var ⟨t, hf⟩
    | C, .lit k, x, e, hC, h => by simp only [elabE] at h; cases h; exact .lit
    | C, .true, x, e, hC, h => by simp only [elabE] at h; cases h; exact .true
    | C, .false, x, e, hC, h => by simp only [elabE] at h; cases h; exact .false
    | C, .ite z e₁ e₂ T, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hz hT h₁ h₂
          split at h
          · rename_i hc₁ hc₂
            cases h
            have hC' : (C.push none (.str .nil)).Fine := hC.push none (s := .str .nil) ⟨trivial, Row.nil_wf _⟩
            have f₁ := elabE_fine hC' h₁
            have f₂ := elabE_fine hC' h₂
            exact .ite ⟨_, hz⟩ (elabT_sound C T _ hC hT) (elabE_sound _ e₁ _ _ hC' h₁)
              (elabE_sound _ e₂ _ _ hC' h₂)
              (subA_sound _ _ _ _ f₁ (elabT_fine hC hT) hc₁)
              (subA_sound _ _ _ _ f₂ (elabT_fine hC hT) hc₂)
          · cases h
        · cases h
    | C, .ty T, x, e, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, h⟩ := h
        cases h; exact .ty (elabT_sound C T y hC hT)
    | C, .rcd Bs, x, e, hC, h => .rcd (elabBs_sound C Bs x e hC (by simpa [elabE] using h))
    | C, .dot E l, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i he
          split at h
          · rename_i hac; cases h; exact .dot (elabE_sound C E _ _ hC he) hac
          · cases h
        · cases h
    | C, .fn y T E, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hT
          obtain ⟨⟨z, t⟩, he, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          exact .fn (elabT_sound C T _ hC hT)
            (elabE_sound _ E _ _ ((hC.bind _).push (some y) (elabT_fine hC hT)) he)
        · cases h
    | C, .app f y, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            cases h
            have hv : w.Valid ([] ++ C.kinds) _ := wits_valid (find_fine hC hx) hw
            have hF := find_fine hC hf
            exact .app w ⟨_, hf⟩ ⟨_, hx⟩ hv
              (sub_sound (find_fine hC hx) (STy.Fine.subst hv.inst ⟨hF.1.1, hF.2.1⟩) hc)
          · cases h
        · cases h
    | C, .seal y T, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
          cases h; exact .seal ⟨_, hy⟩ (elabT_sound C T _ hC hT)
            (subA_sound _ (.ex [] _) _ _ (find_fine hC hy) (elabT_fine hC hT) hc)
        · cases h
  theorem elabBs_sound : ∀ (C : Ctx) (Bs : Binds) (x : ATy) (e : Tm), C.Fine →
      elabBs C Bs = some (x, e) → ElabBs C Bs x
    | C, .nil, x, e, hC, h => by simp only [elabBs] at h; cases h; exact .nil
    | C, .field l E Bs, x, e, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i he
          unfold seqBs at h
          split at h
          · rename_i hl
            dsimp only at h
            split at h
            · rename_i hs
              split at h
              · cases h; exact .field (elabE_sound C E _ _ hC he)
                  (elabBs_sound _ Bs _ _ ((hC.bind _).push _ (elabE_fine hC he)) hl) hs
              · cases h
            · cases h
          · cases h
        · cases h
    | C, .incl E Bs, x, e, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i he
          unfold seqBs at h
          split at h
          · rename_i hl
            dsimp only at h
            split at h
            · rename_i hs
              split at h
              · cases h; exact .incl (elabE_sound C E _ _ hC he)
                  (elabBs_sound _ Bs _ _ ((hC.bind _).push _ (elabE_fine hC he)) hl) hs
              · cases h
            · cases h
          · cases h
        · cases h
end

/-- **Accepted programs follow the rules.** -/
theorem elab_sound {E : Exp} {x : ATy} {e : Tm} (h : elabE {} E = some (x, e)) : ElabE {} E x :=
  elabE_sound {} E x e (fun _ h => by cases h) h

end OneML
