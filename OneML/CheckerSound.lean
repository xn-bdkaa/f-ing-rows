import OneML.Rules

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
      (h : sub Γ s t = some e) : Sub Γ s t := by
    unfold sub at h
    split at h
    · split at h
      · rename_i e; subst e; exact .var
      · cases h
    · exact .int
    · exact .bool
    · rename_i x y
      split at h
      · rename_i h₁ h₂; exact .typ (subA_sound Γ x y _ h₁) (subA_sound Γ y x _ h₂)
      · cases h
    · rename_i r r'
      obtain ⟨b, hb, -⟩ := Option.map_eq_some_iff.mp h
      exact .str (subR_sound Γ r r' b hb)
    · rename_i ks s₀ x ks' s' x'
      split at h
      · cases h
      · rename_i w hw
        split at h
        · rename_i cd cc hcd hcc
          exact .fn w (wits_ok hw) (sub_sound' _ _ _ _ rfl cd hcd) (subA_sound _ _ _ cc hcc)
        · cases h
    · cases h
  termination_by m
  decreasing_by
    · exact hm ▸ dec_typ _ _
    · exact hm ▸ dec_typ' _ _
    · exact hm ▸ dec_str _ _
    · exact hm ▸ dec_dom ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _ _ _
    · exact hm ▸ dec_cod ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _ _ _
  theorem subR_sound : ∀ (Γ : KCtx) (r r' : Row) (e : Tm), subR Γ r r' = some e → SubR Γ r r'
    | _, _, .nil, _, _ => .nil
    | Γ, r, .cons l t rest, _, h => by
        rw [subR] at h
        split at h
        · cases h
        · rename_i p s hac
          split at h
          · rename_i c e' hc he'
            exact .cons hac (sub_sound' Γ s t _ rfl c hc) (subR_sound Γ r rest e' he')
          · cases h
    | _, r, .tail (.var j), _, h => by
        rw [subR] at h
        split at h
        · rename_i p j' hac
          split at h
          · rename_i hj; subst hj; exact .rest (Row.restAccess_rest hac)
          · cases h
        · cases h
    | Γ, r, .tail (.nest r'), _, h => by
        rw [subR] at h
        obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp h
        exact .nest (subR_sound Γ r r' e' he')
  termination_by _ r r' => add3 r.w3 r'.w3
  decreasing_by
    · exact dec_field ‹_ = some (_, _)› _ _
    · exact dec_rest _ _ _ _
    · exact dec_nest _ _
  theorem subA_sound : ∀ (Γ : KCtx) (x y : ATy) (e : Tm), subA Γ x y = some e → SubA Γ x y
    | Γ, .ex ks s, .ex ks' s', _, h => by
        rw [subA] at h
        split at h
        · cases h
        · rename_i w hw
          split at h
          · rename_i c hc; exact .ex w (wits_ok hw) (sub_sound' _ _ _ _ rfl c hc)
          · cases h
  termination_by _ x y => add3 x.w3 y.w3
  decreasing_by exact dec_ex ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _
end

theorem sub_sound {Γ : KCtx} {s t : STy} {e : Tm} (h : sub Γ s t = some e) : Sub Γ s t :=
  sub_sound' Γ s t _ rfl e h

/-! ## Programs -/

mutual
  theorem elabT_sound : ∀ (C : Ctx) (T : Ty) (x : ATy), elabT C T = some x → ElabT C T x
    | C, .path e, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i he; exact .path (elabE_sound C e _ _ he) h
        · cases h
    | C, .int, x, h => by simp only [elabT] at h; cases h; exact .int
    | C, .bool, x, h => by simp only [elabT] at h; cases h; exact .bool
    | C, .type, x, h => by simp only [elabT] at h; cases h; exact .type
    | C, .rcd Ds, x, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨⟨ks, r⟩, hD, h⟩ := h
        cases h; exact .rcd (elabDs_sound C [] .nil Ds ks r hD)
    | C, .open_ Ds L, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          split at h
          · cases h
          · rename_i hr
            cases h; exact .open_ (elabDs_sound C [] .nil Ds ks r hD) (by simpa using hr)
        · cases h
    | C, .openAs Ds e L, x, h => by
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
                  refine .openAs (elabDs_sound C [] .nil Ds ks r hD) (by simpa using hr)
                    (elabE_sound _ e _ _ he) hu (fun j hj => ?_)
                  rw [hj] at hl; exact hl
                · cases h
              · cases h
            · cases h
        · cases h
    | C, .fn y T₁ T₂, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          obtain ⟨z, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .fn (elabT_sound C T₁ _ h₁) (elabT_sound _ T₂ _ h₂)
        · cases h
    | C, .eq e, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s t he
          obtain ⟨s', hu, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .eq (elabE_sound C e _ _ he) hu
        · cases h
  theorem elabDs_sound : ∀ (C : Ctx) (ks : List Kind) (r : Row) (Ds : Decs) (ks' : List Kind) (r' : Row),
      elabDs C ks r Ds = some (ks', r') → ElabDs C ks r Ds ks' r'
    | C, ks, r, .nil, ks', r', h => by simp only [elabDs] at h; cases h; exact .nil
    | C, ks, r, .field l T Ds, ks', r', h => by
        simp only [elabDs] at h
        split at h
        · rename_i hT
          split at h
          · rename_i hs; exact .field (elabT_sound _ T _ hT) hs (elabDs_sound C _ _ Ds ks' r' h)
          · cases h
        · cases h
    | C, ks, r, .incl T Ds, ks', r', h => by
        simp only [elabDs] at h
        split at h
        · rename_i hT
          split at h
          · rename_i hs; exact .incl (elabT_sound _ T _ hT) hs (elabDs_sound C _ _ Ds ks' r' h)
          · cases h
        · cases h
  theorem elabE_sound : ∀ (C : Ctx) (E : Exp) (x : ATy) (e : Tm), elabE C E = some (x, e) → ElabE C E x
    | C, .var y, x, e, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, h⟩ := h
        cases h; exact .var ⟨t, hf⟩
    | C, .lit k, x, e, h => by simp only [elabE] at h; cases h; exact .lit
    | C, .true, x, e, h => by simp only [elabE] at h; cases h; exact .true
    | C, .false, x, e, h => by simp only [elabE] at h; cases h; exact .false
    | C, .ite z e₁ e₂ T, x, e, h => by
        simp only [elabE] at h
        split at h
        · rename_i hz hT h₁ h₂
          split at h
          · rename_i hc₁ hc₂
            cases h
            exact .ite ⟨_, hz⟩ (elabT_sound C T _ hT) (elabE_sound _ e₁ _ _ h₁) (elabE_sound _ e₂ _ _ h₂)
              (subA_sound _ _ _ _ hc₁) (subA_sound _ _ _ _ hc₂)
          · cases h
        · cases h
    | C, .ty T, x, e, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, h⟩ := h
        cases h; exact .ty (elabT_sound C T y hT)
    | C, .rcd Bs, x, e, h => .rcd (elabBs_sound C Bs x e (by simpa [elabE] using h))
    | C, .dot E l, x, e, h => by
        simp only [elabE] at h
        split at h
        · rename_i he
          split at h
          · rename_i hac; cases h; exact .dot (elabE_sound C E _ _ he) hac
          · cases h
        · cases h
    | C, .fn y T E, x, e, h => by
        simp only [elabE] at h
        split at h
        · rename_i hT
          obtain ⟨⟨z, t⟩, he, h⟩ := Option.map_eq_some_iff.mp h
          cases h; exact .fn (elabT_sound C T _ hT) (elabE_sound _ E _ _ he)
        · cases h
    | C, .app f y, x, e, h => by
        simp only [elabE] at h
        split at h
        · rename_i hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            cases h; exact .app w ⟨_, hf⟩ ⟨_, hx⟩ (wits_ok hw) (sub_sound hc)
          · cases h
        · cases h
    | C, .seal y T, x, e, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
          cases h; exact .seal ⟨_, hy⟩ (elabT_sound C T _ hT) (subA_sound _ _ _ _ hc)
        · cases h
  theorem elabBs_sound : ∀ (C : Ctx) (Bs : Binds) (x : ATy) (e : Tm), elabBs C Bs = some (x, e) →
      ElabBs C Bs x
    | C, .nil, x, e, h => by simp only [elabBs] at h; cases h; exact .nil
    | C, .field l E Bs, x, e, h => by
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
              · cases h; exact .field (elabE_sound C E _ _ he) (elabBs_sound _ Bs _ _ hl) hs
              · cases h
            · cases h
          · cases h
        · cases h
    | C, .incl E Bs, x, e, h => by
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
              · cases h; exact .incl (elabE_sound C E _ _ he) (elabBs_sound _ Bs _ _ hl) hs
              · cases h
            · cases h
          · cases h
        · cases h
end

end OneML
