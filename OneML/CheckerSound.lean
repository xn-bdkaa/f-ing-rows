import OneML.Rules
import OneML.CoerceTyped

/-!
# OneML: what the checker accepts, the rules allow (theorem 3 of `docs/1ml.md`)

`sub_sound` for subtyping and `elabE_sound` for programs. No assumption about the types is needed: the checker
verifies each choice itself.
-/

namespace OneML

open Fw (Tm)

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
  theorem sub_sound (Γ : KCtx) (s t : STy) (e : Tm) (h : sub Γ s t = some e) : Sub Γ s t := by
    match s, t with
    | .var i as, .var j bs =>
      rw [sub] at h
      split at h
      · rename_i e; obtain ⟨rfl, rfl⟩ := e; exact .var
      · cases h
    | .mu n b as, .mu m c bs =>
      rw [sub] at h
      split at h
      · rename_i e; obtain ⟨rfl, rfl, rfl⟩ := e; exact .mu
      · cases h
    | .int, .int => exact .int
    | .bool, .bool => exact .bool
    | .typ x, .typ y =>
      rw [sub] at h
      split at h
      · rename_i h₁ h₂; exact .typ (subA_sound Γ x y _ h₁) (subA_sound Γ y x _ h₂)
      · cases h
    | .str r, .str r' =>
      rw [sub] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .str (subR_sound Γ r r' b hb)
    | .sum r, .sum r' =>
      rw [sub] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .sum (subV_sound Γ r r' b hb)
    | .fn ks s₀ x, .fn ks' s' x' =>
      rw [sub] at h
      split at h
      · cases h
      · rename_i w hw
        dsimp only at h
        split at h
        · rename_i hlt
          split at h
          · rename_i cd cc hcd hcc
            exact .fn w (choose_ok hw) (sub_sound _ _ _ cd hcd) (subA_sound _ _ _ cc hcc)
          · cases h
        · cases h
    | .pfn ks s₀ x, .pfn ks' s' x' =>
      rw [sub] at h
      split at h
      · cases h
      · rename_i w hw
        dsimp only at h
        split at h
        · rename_i hlt
          split at h
          · rename_i cd cc hcd hcc
            exact .pfn w (choose_ok hw) (sub_sound _ _ _ cd hcd) (sub_sound _ _ _ cc hcc)
          · cases h
        · cases h
    | .pfn ks s₀ x, .fn ks' s' x' =>
      rw [sub] at h
      split at h
      · cases h
      · rename_i w hw
        dsimp only at h
        split at h
        · rename_i hlt
          split at h
          · rename_i cd cc hcd hcc
            exact .pfnFn w (choose_ok hw) (sub_sound _ _ _ cd hcd) (subA_sound _ (.ex [] _) _ cc hcc)
          · cases h
        · cases h
    | .var _ _, .int | .var _ _, .bool | .var _ _, .typ _ | .var _ _, .str _ | .var _ _, .fn _ _ _ | .var _ _, .pfn _ _ _
    | .int, .var _ _ | .int, .bool | .int, .typ _ | .int, .str _ | .int, .fn _ _ _ | .int, .pfn _ _ _
    | .bool, .var _ _ | .bool, .int | .bool, .typ _ | .bool, .str _ | .bool, .fn _ _ _ | .bool, .pfn _ _ _
    | .typ _, .var _ _ | .typ _, .int | .typ _, .bool | .typ _, .str _ | .typ _, .fn _ _ _ | .typ _, .pfn _ _ _
    | .str _, .var _ _ | .str _, .int | .str _, .bool | .str _, .typ _ | .str _, .fn _ _ _ | .str _, .pfn _ _ _
    | .fn _ _ _, .var _ _ | .fn _ _ _, .int | .fn _ _ _, .bool | .fn _ _ _, .typ _ | .fn _ _ _, .str _ | .fn _ _ _, .pfn _ _ _
    | .pfn _ _ _, .var _ _ | .pfn _ _ _, .int | .pfn _ _ _, .bool | .pfn _ _ _, .typ _ | .pfn _ _ _, .str _
    | .var _ _, .mu _ _ _ | .mu _ _ _, .var _ _
    | .int, .mu _ _ _ | .mu _ _ _, .int
    | .bool, .mu _ _ _ | .mu _ _ _, .bool
    | .typ _, .mu _ _ _ | .mu _ _ _, .typ _
    | .str _, .mu _ _ _ | .mu _ _ _, .str _
    | .fn _ _ _, .mu _ _ _ | .mu _ _ _, .fn _ _ _
    | .pfn _ _ _, .mu _ _ _ | .mu _ _ _, .pfn _ _ _
    | .var _ _, .sum _ | .sum _, .var _ _
    | .int, .sum _ | .sum _, .int
    | .bool, .sum _ | .sum _, .bool
    | .typ _, .sum _ | .sum _, .typ _
    | .str _, .sum _ | .sum _, .str _
    | .fn _ _ _, .sum _ | .sum _, .fn _ _ _
    | .pfn _ _ _, .sum _ | .sum _, .pfn _ _ _
    | .mu _ _ _, .sum _ | .sum _, .mu _ _ _ => simp [sub] at h
  termination_by add3 s.w3 t.w3
  decreasing_by
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, ATy.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, ATy.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, STy.wt]; omega)
    · exact (And.left ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.right ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.left ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.right ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.left ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.right ‹Lt3 _ _ ∧ Lt3 _ _›).lex
  theorem subR_sound (Γ : KCtx) (r r' : Row) (e : Tm) (h : subR Γ r r' = some e) : SubR Γ r r' := by
    match r' with
    | .nil => exact .nil
    | .cons l t rest =>
        rw [subR] at h
        split at h
        · cases h
        · rename_i p s hac
          split at h
          · rename_i c e' hc he'
            exact .cons hac (sub_sound Γ s t c hc) (subR_sound Γ r rest e' he')
          · cases h
    | .tail (.var j) =>
        rw [subR] at h
        split at h
        · rename_i p j' hac
          split at h
          · rename_i hj; subst hj; exact .rest (Row.restAccess_rest hac)
          · cases h
        · cases h
    | .tail (.nest r') =>
        rw [subR] at h
        obtain ⟨e', he', -⟩ := Option.map_eq_some_iff.mp h
        exact .nest (subR_sound Γ r r' e' he')
  termination_by add3 r.w3 r'.w3
  decreasing_by
    · have h1 := Row.access_size (b := rowOne) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h2 := Row.access_size (b := fun _ => 1) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h3 := Row.access_size (b := fun _ => 0) (u := 1) ‹Row.access _ _ = some (_, _)›
      exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt, Tail.wt]; omega)
  theorem subV_sound (Γ : KCtx) (r r' : Row) (e : Tm) (h : subV Γ r r' = some e) : SubV Γ r r' := by
    match r with
    | .nil => exact .nil
    | .cons l s rest =>
        rw [subV] at h
        split at h
        · cases h
        · rename_i p t hac
          split at h
          · rename_i c e' he₁ he₂
            exact .cons hac (sub_sound Γ s t c he₁) (subV_sound Γ rest r' e' he₂)
          · cases h
    | .tail _ => rw [subV] at h; cases h
  termination_by add3 r.w3 r'.w3
  decreasing_by
    · have h1 := Row.access_size (b := rowOne) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h2 := Row.access_size (b := fun _ => 1) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h3 := Row.access_size (b := fun _ => 0) (u := 1) ‹Row.access _ _ = some (_, _)›
      exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt]; omega)
  theorem subA_sound (Γ : KCtx) (x y : ATy) (e : Tm) (h : subA Γ x y = some e) : SubA Γ x y := by
    match x, y with
    | .ex ks s, .ex ks' s' =>
        rw [subA] at h
        rcases orElse_some h with h | h
        · split at h
          · cases h
          · rename_i w hw
            dsimp only at h
            split at h
            · obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp h
              exact .ex w (choose_ok hw) (sub_sound _ _ _ c hc)
            · cases h
        · split at h
          · rename_i he
            dsimp only at h
            split at h
            · obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.mp h
              exact .ex _ he.2.2 (sub_sound _ _ _ c hc)
            · cases h
          · cases h
  termination_by add3 x.w3 y.w3
  decreasing_by all_goals exact (‹Lt3 _ _› : Lt3 _ _).lex
end

/-! ## Programs -/

mutual
  theorem elabT_sound : ∀ (C : Ctx) (T : Ty) (x : ATy), elabT C T = some x → ElabT C T x
    | C, .path e, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i he; cases h; exact .path (elabE_sound C e _ he)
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
            · rename_i r' t he
              split at h
              · rename_i hl
                cases h
                refine .openAs (elabDs_sound C [] .nil Ds ks r hD) (by simpa using hr)
                  (elabE_sound _ e _ he) (fun j hj => ?_)
                rw [hj] at hl; exact hl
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
    | C, .pfn y T₁ T₂, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          split at h
          · rename_i ks₂ t h₂
            split at h
            · cases h
            · rename_i hrow
              cases h; exact .pfn (elabT_sound C T₁ _ h₁) (elabT_sound _ T₂ _ h₂) (by simpa using hrow)
          · cases h
        · cases h
    | C, .eqTy T, x, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact .eqTy (elabT_sound C T y hT)
    | C, .eqAnn e T, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i s₁ t ks s he hT
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .eqAnn w (elabE_sound C e _ he) (elabT_sound C T _ hT) (choose_ok hw) (sub_sound _ _ _ _ hc)
          · cases h
        · cases h
    | C, .sum Ds, x, h => by
        simp only [elabT] at h
        split at h
        · rename_i r hD
          split at h
          · rename_i hc; cases h; exact .sum (elabDs_sound C [] .nil Ds [] r hD) hc
          · cases h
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
  theorem elabE_sound : ∀ (C : Ctx) (E : Exp) (x : Res), elabE C E = some x → ElabE C E x.pure x.ty
    | C, .var y, x, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, rfl⟩ := h; exact .var ⟨t, hf⟩
    | C, .lit k, x, h => by simp only [elabE] at h; cases h; exact .lit
    | C, .true, x, h => by simp only [elabE] at h; cases h; exact .true
    | C, .false, x, h => by simp only [elabE] at h; cases h; exact .false
    | C, .ite z e₁ e₂ T, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hz hT h₁ h₂
          split at h
          · rename_i hc₁ hc₂
            cases h
            exact .ite ⟨_, hz⟩ (elabT_sound C T _ hT) (elabE_sound _ e₁ _ h₁) (elabE_sound _ e₂ _ h₂)
              (subA_sound _ _ _ _ hc₁) (subA_sound _ _ _ _ hc₂)
          · cases h
        · cases h
    | C, .ty T, x, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h; exact .ty (elabT_sound C T y hT)
    | C, .rcd Bs, x, h => .rcd (elabBs_sound C Bs x (by simpa [elabE] using h))
    | C, .dot E l, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i he
          split at h
          · rename_i hac; cases h; exact .dot (elabE_sound C E _ he) hac
          · cases h
        · cases h
    | C, .fn y T E, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hT
          split at h
          · rename_i he; cases h; exact .pfn (elabT_sound C T _ hT) (elabE_sound _ E _ he)
          · rename_i η z t hne he
            cases h
            refine .fn (elabT_sound C T _ hT) (elabE_sound _ E _ he) ?_
            cases η with
            | false => rfl
            | true =>
              obtain ⟨ks, s⟩ := z
              cases ks with
              | nil => exact (hne s rfl rfl).elim
              | cons => rfl
          · cases h
        · cases h
    | C, .app f y, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .app w ⟨_, hf⟩ ⟨_, hx⟩ (choose_ok hw) (sub_sound _ _ _ _ hc)
          · cases h
        · rename_i hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .appP w ⟨_, hf⟩ ⟨_, hx⟩ (choose_ok hw) (sub_sound _ _ _ _ hc)
          · cases h
        · cases h
    | C, .seal y T, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .seal ⟨_, hy⟩ (elabT_sound C T _ hT) (subA_sound _ (.ex [] _) _ _ hc)
        · cases h
    | C, .rec_ t ps T, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hT
          split at h
          · rename_i hok; cases h; exact .rec_ (elabT_sound _ T _ hT) hok
          · cases h
        · cases h
    | C, .roll y T, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .roll ⟨_, hy⟩ (elabT_sound C T _ hT) (sub_sound _ _ _ _ hc)
        · cases h
    | C, .unroll y, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy; cases h; exact .unroll ⟨_, hy⟩
        · cases h
    | C, .inj l y T, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          split at h
          · rename_i hac
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact .inj ⟨_, hy⟩ (elabT_sound C T _ hT) hac (sub_sound _ _ _ _ hc)
          · cases h
        · cases h
    | C, .case_ y k T, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hk hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact .case_ ⟨_, hy⟩ ⟨_, hk⟩ (elabT_sound C T _ hT) (sub_sound _ _ _ _ hc)
        · cases h
    | C, .fix f y T U E, x, h => by
        simp only [elabE] at h
        split at h
        · rename_i hT
          split at h
          · rename_i hU
            split at h
            · rename_i he
              obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              exact .fix (elabT_sound C T _ hT) (elabT_sound _ U _ hU) (elabE_sound _ E _ he) (subA_sound _ _ _ _ hc)
            · cases h
          · cases h
        · cases h
  theorem elabBs_sound : ∀ (C : Ctx) (Bs : Binds) (x : Res), elabBs C Bs = some x → ElabBs C Bs x.pure x.ty
    | C, .nil, x, h => by simp only [elabBs] at h; cases h; exact .nil
    | C, .field l E Bs, x, h => by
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
              · cases h; exact .field (elabE_sound C E _ he) (elabBs_sound _ Bs _ hl) hs
              · cases h
            · cases h
          · cases h
        · cases h
    | C, .incl E Bs, x, h => by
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
              · cases h; exact .incl (elabE_sound C E _ he) (elabBs_sound _ Bs _ hl) hs
              · cases h
            · cases h
          · cases h
        · cases h
end

/-- **Accepted programs follow the rules.** -/
theorem elab_sound {E : Exp} {x : Res} (h : elabE {} E = some x) : ElabE {} E x.pure x.ty :=
  elabE_sound {} E x h

end OneML
