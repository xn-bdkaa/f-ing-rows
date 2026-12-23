import RowModules.Decl2

/-!
# The elaborator is sound for the rules (M1.3, step 2)

If the elaborator returns `Ξ`, the declarative rules with the spec's subtyping give `Ξ`:
`elabM2 C M = some (Ξ, e) → DeclM specRel C M Ξ` (`elabM2_decl`). With completeness for the
rules with exact subtyping (step 4) this is a sandwich, with the same signature on both sides:

    DeclM exactRel C M Ξ  ⇒  elabM2 C M = some (Ξ, _)  ⇒  DeclM specRel C M Ξ

The gap between the two is D8's: nested functor subtyping that needs non-exact row witnesses.

Ingredients: the checks' soundness (`wkB`, `witWKB`, `witFitsB`, `exactRowsB`, `appDetB`,
`rootsAllB`), matching (`matchApp_sound`), coercions imply subtyping (`coeA2_asub`), and the
elaborator's finishing of module operations agrees with the spec's operations (`finishM_close`,
`ASig2.overrideWith_eq`).
-/

namespace RowModules

/-! ## The checks -/

theorem witWKB_ty {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : witWKB Γ ks ts rs = true) {i : Nat} (hi : i < ks.length) (hk : ks[i] = .ty) :
    (ts i).WK Γ := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, hk] at this
  exact Ty.wkB_sound _ this

theorem exactRowsB_sound {s₂ s : Sig2} {ks : List Kind2} {rs : Nat → Tail2}
    (h : exactRowsB s₂ s ks rs = true) {i : Nat} (hi : i < ks.length) {L : List Label}
    (hk : ks[i] = .row L) : rowWit s₂ s i = some (rs i) := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, hk] at this
  split at this
  · rename_i w hw
    have e := of_decide_eq_true this
    simp only [Sig2.str.injEq, Row2.tail.injEq] at e
    rw [hw, e]
  · cases this

/-- **Coercions exist only between subtypes.** -/
theorem coeA2_asub {sv : Solver} {f : Nat} {Γ : Ctx2} {x y : ASig2} {c : Tm}
    (h : coeA2 sv f Γ x y = some c) : ASub2 Γ x y := by
  obtain ⟨ks, s⟩ := x; obtain ⟨ks', s'⟩ := y
  cases f with
  | zero => simp [coeA2] at h
  | succ f =>
    simp only [coeA2] at h
    split at h
    · cases h
    · rename_i ts rs hp
      have hok := pickEx_ok hp
      simp only [exOk, Bool.and_eq_true] at hok
      obtain ⟨n, hn⟩ := subA_sound sv f _ _ _ hok.2
      exact ⟨n + 1, .ex ts rs (witFitsB_sound hok.1.1) hn⟩

/-! ## Module operations -/

/-- `finishM` returns what `close` returns. -/
theorem finishM_close {kt : Bool} {C : Cx} {ks : List Kind2} {s : Sig2} {e e' : Tm} {y : ASig2}
    (h : finishM kt C (.ex ks s) e = some (y, e')) : ASig2.close ks s kt = some y := by
  simp only [finishM] at h
  split at h
  · rename_i ks' s' hc
    split at h
    · rename_i heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [hc, h.1]
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [hc, h.1]
      · cases h
  · cases h

/-- `overrideWith k` is the raw override, finished by `k`. -/
theorem ASig2.overrideWith_eq (k : List Kind2 → Sig2 → Option ASig2) (Γ : Ctx2) (x y : ASig2) :
    ASig2.overrideWith k Γ x y =
      (ASig2.overrideWith (fun ks s => some (.ex ks s)) Γ x y).bind fun
        | .ex ks s => k ks s := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.overrideWith, Option.bind_none] <;>
    split <;> (try split) <;> simp

/-! ## The theorem -/

mutual
  theorem elabM2_decl : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm),
      elabM2 C M = some (x, e) → DeclM specRel C M x
    | C, .path p, x, e, h => by
        simp only [elabM2] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .path hr
    | C, .struct Bs, x, e, h => by
        simp only [elabM2] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        exact .struct (elabBs2_decl _ _ _ _ _ _ _ hb) (finishM_close h)
    | C, .fct rows X S M, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s hS
          obtain ⟨⟨x₀, e₀⟩, hM, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · rename_i hr
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact .fct hS (elabM2_decl _ _ _ _ hM) (Sig2.rootsAllB_sound hr)
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts rs hm
            split at h
            · rename_i hchk
              simp only [Bool.and_eq_true] at hchk
              obtain ⟨⟨⟨⟨⟨hs₂, hs⟩, hx⟩, hw⟩, hd⟩, hex⟩ := hchk
              obtain ⟨c, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              obtain ⟨hfit, hsub⟩ := matchApp_sound hm
              refine .app ts rs hr₁ hr₂ (Sig2.wkB_sound _ hs₂) (Sig2.wkB_sound _ hs)
                (ASig2.wkB_sound _ hx) trivial ⟨fun i hi => ?_, hsub⟩ (appDetB_iff.mp hd)
              split
              · rename_i hk; exact witWKB_ty hw hi hk
              · rename_i L hk; exact ⟨exactRowsB_sound hex hi hk, hfit i hi L hk⟩
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i x₀ e₀ y hM hS
          split at h
          · obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact .seal (elabM2_decl _ _ _ _ hM) hS (coeA2_asub hc)
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hext
            split at h
            · obtain ⟨body, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact .ext (elabM2_decl _ _ _ _ h₁) (elabM2_decl _ _ _ _ h₂) hext
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hov
            split at h
            · obtain ⟨body, _, h⟩ := Option.bind_eq_some_iff.mp h
              refine .over (elabM2_decl _ _ _ _ h₁) (elabM2_decl _ _ _ _ h₂) ?_
              rw [ASig2.override, ASig2.overrideWith_eq, hov]
              exact finishM_close h
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · rename_i s' t s'' hs' _
            split at h
            · refine .remove (elabM2_decl _ _ _ _ hM) ?_
              simp only [ASig2.remove, hs', Option.bind_some]
              exact finishM_close h
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks r e₀ hM
          obtain ⟨⟨⟨ks', s'⟩, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          exact .with_ (elabM2_decl _ _ _ _ hM) (elabBs2_decl _ _ _ _ _ _ _ hb) (finishM_close h)
        · cases h
  theorem elabB2_decl : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm),
      elabB2 C B = some (x, e) → DeclB specRel C B x
    | C, .val l E, x, e, h => by
        simp only [elabB2] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .val hE
    | C, .typ l T, x, e, h => by
        simp only [elabB2] at h
        obtain ⟨τ, hT, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .typ hT
    | C, .module l M, x, e, h => by
        simp only [elabB2] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .module (elabM2_decl _ _ _ _ hM) (by simpa using ha)
        · cases h
    | C, .sig l S, x, e, h => by
        simp only [elabB2] at h
        obtain ⟨y, hS, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .sig hS
    | C, .include M, x, e, h => by
        simp only [elabB2] at h
        exact .include (elabM2_decl _ _ _ _ h)
    | C, .row l S, x, e, h => by
        simp only [elabB2] at h
        split at h
        · rename_i r hS
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .row hS
        · cases h
  theorem elabBs2_decl : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e : Tm) (Bs : Binds2)
      (x : ASig2) (e' : Tm), elabBs2 C ks cur e Bs = some (x, e') → DeclBs specRel C ks cur Bs x
    | C, ks, cur, e, .nil, x, e', h => by
        simp only [elabBs2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .nil
    | C, ks, cur, e, .cons B Bs, x, e', h => by
        simp only [elabBs2] at h
        split at h
        · rename_i kb rB eB hB
          split at h
          · rename_i R hR
            split at h
            · rename_i body _
              exact .cons (elabB2_decl _ _ _ _ hB) hR (elabBs2_decl _ _ _ _ _ _ _ h)
            · cases h
          · cases h
        · cases h
end

end RowModules
