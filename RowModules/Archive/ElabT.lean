import RowModules.CoeT
import RowModules.ElabSound2

/-!
# The level-checked elaborator with fuel, and its soundness (2026-12-19)

`elabMT lvl` is `elabM2` with level-checked matching and coercions, on fuel.

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules

/-! ## The elaborator, with levels -/

mutual
  def elabMT (lvl : List Kind2 → Nat) (C : Cx) : ModE2 → Option (ASig2 × Tm)
    | .path p => (C.env.resolve p).map fun (t, s) => (.ex [] s, .pack [] t s.tr)
    | .struct Bs =>
        -- shadowing may leave binders unused or unrooted: finish as module operations do
        (elabBsT lvl C [] .nil (.pack [] .rnil .rnil) Bs).bind fun (x, e) => finishM true C x e
    | .fct rows X S M =>
        let C₁ := C.bind (rowKinds rows) (rows.map fun r => some r.1)
        match elabS2 C₁ S with
        | some (.ex ks s) =>
            let C₂ := (C₁.bind ks (anon ks.length)).push { name := some X, sig := s }
            (elabMT lvl C₂ M).bind fun (x, e) =>
              let ks' := ks ++ rowKinds rows
              if s.rootsAllB ks' then
                some (.ex [] (.fct ks' s x),
                  .pack [] (.tlam ks'.length (.lam s.tr e)) (Sig2.fct ks' s x).tr)
              else none
        | none => none
    | .app P₁ P₂ =>
        match C.env.resolve P₁, C.env.resolve P₂ with
        | some (t₁, .fct ks s x), some (t₂, s₂) =>
            match matchAppT lvl genSolver C.fuel C.kinds s₂ ks s with
            | some (ts, rs) =>
                let σ := Subst2.inst ks.length 0 ts rs
                if s₂.wkB C.kinds && s.wkB (ks ++ C.kinds) && x.wkB (ks ++ C.kinds) &&
                    witWKB C.kinds ks ts rs && appDetB ks s x &&
                    exactRowsB s₂ s ks rs then
                  (coe2T lvl genSolver C.fuel C.kinds s₂ (s.subst σ)).map fun c =>
                    (x.subst σ, .app (.tapp t₁ (Subst2.witTys ks ts rs)) (.app c t₂))
                else none
            | none => none
        | _, _ => none
    | .seal M S =>
        match elabMT lvl C M, elabS2 C S with
        | some (x, e), some y =>
            if x.wkB C.kinds && y.wkB C.kinds then
              (coeA2T lvl genSolver C.fuel C.kinds x y).map fun c => (y, .app c e)
            else none
        | _, _ => none
    | .ext M₁ M₂ =>
        match elabMT lvl C M₁, elabMT lvl C M₂ with
        | some (.ex ks₁ (.str r₁), e₁), some (.ex ks₂ (.str r₂), e₂) =>
            match ASig2.ext C.kinds (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) with
            | some (.ex ks (.str R)) =>
                if ks.length = ks₁.length + ks₂.length then
                  (Tm.buildR [] [(.var 1, ASig2.left ks₂.length r₁),
                      (.var 0, ASig2.right ks₁.length ks₂.length r₂)] R).map fun body =>
                    (.ex ks (.str R),
                     repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body R.tr)
                else none
            | _ => none
        | _, _ => none
    | .over M₁ M₂ =>
        match elabMT lvl C M₁, elabMT lvl C M₂ with
        | some (.ex ks₁ (.str r₁), e₁), some (.ex ks₂ (.str r₂), e₂) =>
            match ASig2.overrideWith (fun ks s => some (.ex ks s)) C.kinds (.ex ks₁ (.str r₁))
                (.ex ks₂ (.str r₂)) with
            | some (.ex ks (.str R)) =>
                if ks.length = ks₁.length + ks₂.length then
                  (Tm.buildR [] [(.var 1, ASig2.left ks₂.length r₁),
                      (.var 0, ASig2.right ks₁.length ks₂.length r₂)] R).bind fun body =>
                    finishM false C (.ex ks (.str R))
                      (repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body R.tr)
                else none
            | _ => none
        | _, _ => none
    | .remove M p =>
        match elabMT lvl C M with
        | some (.ex ks s, e) =>
            match s.removePath p, Tm.removePath2 p s (.var 0) with
            | some s', some (t, s'') =>
                if s'' = s' then finishM false C (.ex ks s') (repack1 ks.length e t s'.tr) else none
            | _, _ => none
        | none => none
    | .with_ M Bs =>
        match elabMT lvl C M with
        | some (.ex ks (.str r), e) => (elabBsT lvl C ks r e Bs).bind fun (x, e') => finishM true C x e'
        | _ => none
  def elabBT (lvl : List Kind2 → Nat) (C : Cx) : BindE2 → Option (ASig2 × Tm)
    | .val l E => (elabE2 C.env E).map fun (τ, t) =>
        (.ex [] (closedRec [(l, .val τ)]), .pack [] (.rcons l t .rnil) (closedRec [(l, .val τ)]).tr)
    | .typ l T => (elabTy2 C.env T).map fun τ =>
        (.ex [] (closedRec [(l, .typ τ)]),
         .pack [] (.rcons l (.lam τ.toF .rnil) .rnil) (closedRec [(l, .typ τ)]).tr)
    | .module l M =>
        match elabMT lvl C M with
        | some (.ex ks s, e) =>
            if s.atomic then none else some (.ex ks (closedRec [(l, s)]),
              repack1 ks.length e (.rcons l (.var 0) .rnil) (closedRec [(l, s)]).tr)
        | none => none
    | .sig l S => (elabS2 C S).map fun x =>
        (.ex [] (closedRec [(l, .sig x)]),
         .pack [] (.rcons l (.lam x.tr .rnil) .rnil) (closedRec [(l, .sig x)]).tr)
    | .include M => elabMT lvl C M
    | .row l S => match elabS2 C S with
        | some (.ex [] (.str r)) =>
            some (.ex [] (closedRec [(l, .rcomp r)]),
              .pack [] (.rcons l (.lam r.tr .rnil) .rnil) (closedRec [(l, .rcomp r)]).tr)
        | _ => none
  /-- Bindings after a structure `e : ∃ks.{cur}`; later bindings shadow earlier ones. -/
  def elabBsT (lvl : List Kind2 → Nat) (C : Cx) (ks : List Kind2) (cur : Row2) (e : Tm) : Binds2 → Option (ASig2 × Tm)
    | .nil => some (.ex ks (.str cur), e)
    | .cons B Bs =>
        match elabBT lvl ((C.bind ks (anon ks.length)).push { name := none, sig := .str cur }) B with
        | some (.ex kb (.str rB), eB) =>
            let curS := cur.rename (· + kb.length)
            match seqRow (kb ++ ks ++ C.kinds) true curS rB with
            | some R =>
                match Tm.buildR [] [(.var 0, rB), (.var 1, curS)] R with
                | some body => elabBsT lvl C (kb ++ ks) R (repack2 ks.length kb.length e eB body R.tr) Bs
                | none => none
            | none => none
        | _ => none
end




section
variable (lvl : List Kind2 → Nat)

mutual
  theorem elabMT_sound : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm),
      elabMT lvl C M = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, .path p, x, e, h => by
        simp only [elabMT, Option.map_eq_some_iff] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [ASig2.tr] using infer_pack0 (Env2.resolve_typed hr)
    | C, .struct Bs, x, e, h => by
        simp only [elabMT] at h
        obtain ⟨⟨x₀, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        exact finishM_sound h (elabBsT_sound C [] .nil _ Bs x₀ e₀ (infer_pack0 rfl) hb)
    | C, .fct rows X S M, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks s _
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨x₀, e₀⟩, hm, h⟩ := h
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have he := elabMT_sound _ M x₀ e₀ hm
            simp only [Cx.push, Env2.tr_cons, Cx.bind_tr, FCtx.shift_shift] at he
            have hb := Tm.infer_tlam (n := (ks ++ rowKinds rows).length)
              (Γ := C.env.tr) (Tm.infer_lam (by
                rw [List.length_append, Nat.add_comm]; exact he))
            simpa [ASig2.tr, Sig2.tr] using infer_pack0 hb
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ hr₁ hr₂
          split at h
          · rename_i ts rs hm
            split at h
            · rename_i hwk
              simp only [Bool.and_eq_true] at hwk
              obtain ⟨⟨⟨⟨⟨hs₂, hs⟩, hx⟩, hw⟩, -⟩, -⟩ := hwk
              obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hk := Subst2.inst_kok (ks' := []) (Γ := C.kinds) (by simpa using hw)
              have hsk := Sig2.wkB_sound _ hs
              have hxk := ASig2.wkB_sound _ hx
              have h₁ := Env2.resolve_typed hr₁
              have h₂ := Env2.resolve_typed hr₂
              have hcd := coe2T_typed lvl genSolver C.fuel C.kinds s₂ _ c C.env.tr
                (Sig2.wkB_sound _ hs₂) (by simpa using Sig2.WK_substK hk s hsk) hc
              have ht := Tm.infer_tapp (ts := Subst2.witTys ks ts rs) (e := t₁)
                (B := FTy.arr s.tr x₀.tr) h₁ (Subst2.witTys_length ks ts rs)
              have e₁ := Subst2.tapp_inst_tr ks C.kinds 0 ts rs (FTy.arr s.tr x₀.tr)
              rw [FTy.subst_shift0_lift] at e₁
              rw [e₁] at ht
              simp only [FTy.fsubst] at ht
              rw [← Sig2.tr_subst _ s hsk, ← ASig2.tr_subst _ x₀ hxk] at ht
              exact Tm.infer_app ht (Tm.infer_app hcd h₂)
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i x₀ e₀ y hm hs
          split at h
          · rename_i hwk
            simp only [Bool.and_eq_true] at hwk
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact Tm.infer_app (coeA2T_typed lvl genSolver C.fuel C.kinds x₀ _ c C.env.tr
              (ASig2.wkB_sound _ hwk.1) (ASig2.wkB_sound _ hwk.2) hc) (elabMT_sound C M x₀ e₀ hm)
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ hm₁ hm₂
          split at h
          · rename_i ks R _
            split at h
            · rename_i hl
              obtain ⟨body, hb, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact infer_combine (by simpa [ASig2.tr, Sig2.tr] using elabMT_sound C M₁ _ e₁ hm₁)
                (by simpa [ASig2.tr, Sig2.tr] using elabMT_sound C M₂ _ e₂ hm₂) hl hb
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ hm₁ hm₂
          split at h
          · rename_i ks R _
            split at h
            · rename_i hl
              obtain ⟨body, hb, h⟩ := Option.bind_eq_some_iff.mp h
              exact finishM_sound h (infer_combine
                (by simpa [ASig2.tr, Sig2.tr] using elabMT_sound C M₁ _ e₁ hm₁)
                (by simpa [ASig2.tr, Sig2.tr] using elabMT_sound C M₂ _ e₂ hm₂) hl hb)
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks s e₀ hm
          split at h
          · rename_i s' t s'' _ hrp
            split at h
            · rename_i hc
              subst hc
              have he := elabMT_sound C M _ e₀ hm
              simp only [ASig2.tr] at he
              exact finishM_sound h (by
                simp only [ASig2.tr]
                exact infer_repack1 he (Tm.removePath2_typed p s _ t _ rfl hrp))
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks r e₀ hm
          obtain ⟨⟨x₁, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          exact finishM_sound h (elabBsT_sound C ks r e₀ Bs x₁ e₁ (elabMT_sound C M _ e₀ hm) hb)
        · cases h
  theorem elabBT_sound : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm),
      elabBT lvl C B = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, .val l X, x, e, h => by
        simp only [elabBT, Option.map_eq_some_iff] at h
        obtain ⟨⟨τ, t⟩, ht, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := elabE2_typed _ X τ t ht
        simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
          List.foldr_nil, Sig2.tr]
        exact infer_pack0 (Tm.infer_rcons this rfl)
    | C, .typ l T, x, e, h => by
        simp only [elabBT, Option.map_eq_some_iff] at h
        obtain ⟨τ, _, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
          List.foldr_nil, Sig2.tr]
        exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
    | C, .module l M, x, e, h => by
        simp only [elabBT] at h
        split at h
        · rename_i ks s e₀ hm
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have he := elabMT_sound C M _ e₀ hm
          simp only [ASig2.tr] at he
          simp only [ASig2.tr, closedRec_tr, FTy.recOf, List.foldr_cons, List.foldr_nil]
          exact infer_repack1 he (Tm.infer_rcons rfl rfl)
        · cases h
    | C, .sig l S, x, e, h => by
        simp only [elabBT, Option.map_eq_some_iff] at h
        obtain ⟨y, _, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
          List.foldr_nil, Sig2.tr]
        exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
    | C, .include M, x, e, h => by
        simp only [elabBT] at h
        exact elabMT_sound C M x e h
    | C, .row l S, x, e, h => by
        simp only [elabBT] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [ASig2.tr, List.length_nil, closedRec_tr, FTy.recOf, List.foldr_cons,
            List.foldr_nil, Sig2.tr]
          exact infer_pack0 (Tm.infer_rcons (Tm.infer_lam rfl) rfl)
        · cases h
  theorem elabBsT_sound : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e₀ : Tm)
      (Bs : Binds2) (x : ASig2) (e : Tm),
      Tm.infer C.env.tr e₀ = some (ASig2.ex ks (.str cur)).tr →
      elabBsT lvl C ks cur e₀ Bs = some (x, e) → Tm.infer C.env.tr e = some x.tr
    | C, ks, cur, e₀, .nil, x, e, h₀, h => by
        simp only [elabBsT, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact h₀
    | C, ks, cur, e₀, .cons B Bs, x, e, h₀, h => by
        simp only [elabBsT] at h
        split at h
        · rename_i kb rB eB hb
          split at h
          · rename_i R _
            split at h
            · rename_i body hbody
              have hB := elabBT_sound _ B _ eB hb
              simp only [Cx.push, Env2.tr_cons, Cx.bind_tr, ASig2.tr, Sig2.tr] at hB
              simp only [ASig2.tr, Sig2.tr] at h₀
              have hbt := Tm.infer_buildR
                (G := rB.tr :: FCtx.shift kb.length (cur.tr :: FCtx.shift ks.length C.env.tr))
                (ovr := []) (by
                  intro p hp
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
                  rcases hp with rfl | rfl
                  · rfl
                  · have := ASig2.left_tr kb.length cur
                    simp only [ASig2.left] at this
                    simp [Tm.infer, FCtx.shift, this]) (by simp) R body hbody
              have he' := infer_repack2 h₀ hB hbt
              refine elabBsT_sound C (kb ++ ks) R _ Bs x e ?_ h
              simp only [ASig2.tr, Sig2.tr, List.length_append]
              rw [Nat.add_comm]; exact he'
            · cases h
          · cases h
        · cases h

end

mutual
  theorem elabMT_decl : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm),
      elabMT lvl C M = some (x, e) → DeclM specRel C M x
    | C, .path p, x, e, h => by
        simp only [elabMT] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .path hr
    | C, .struct Bs, x, e, h => by
        simp only [elabMT] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        exact .struct (elabBsT_decl _ _ _ _ _ _ _ hb) (finishM_close h)
    | C, .fct rows X S M, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks s hS
          obtain ⟨⟨x₀, e₀⟩, hM, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · rename_i hr
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact .fct hS (elabMT_decl _ _ _ _ hM) (Sig2.rootsAllB_sound hr)
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, h => by
        simp only [elabMT] at h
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
              obtain ⟨hfit, hsub⟩ := matchAppT_sound hm
              refine .app ts rs hr₁ hr₂ (Sig2.wkB_sound _ hs₂) (Sig2.wkB_sound _ hs)
                (ASig2.wkB_sound _ hx) trivial ⟨fun i hi => ?_, hsub⟩ (appDetB_iff.mp hd)
              split
              · rename_i hk; exact witWKB_ty hw hi hk
              · rename_i L hk; exact ⟨exactRowsB_sound hex hi hk, (hfit i hi L hk).1⟩
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i x₀ e₀ y hM hS
          split at h
          · obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact .seal (elabMT_decl _ _ _ _ hM) hS (coeA2T_asub hc)
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hext
            split at h
            · obtain ⟨body, _, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              exact .ext (elabMT_decl _ _ _ _ h₁) (elabMT_decl _ _ _ _ h₂) hext
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          split at h
          · rename_i ks R hov
            split at h
            · obtain ⟨body, _, h⟩ := Option.bind_eq_some_iff.mp h
              refine .over (elabMT_decl _ _ _ _ h₁) (elabMT_decl _ _ _ _ h₂) ?_
              rw [ASig2.override, ASig2.overrideWith_eq, hov]
              exact finishM_close h
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · rename_i s' t s'' hs' _
            split at h
            · refine .remove (elabMT_decl _ _ _ _ hM) ?_
              simp only [ASig2.remove, hs', Option.bind_some]
              exact finishM_close h
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, h => by
        simp only [elabMT] at h
        split at h
        · rename_i ks r e₀ hM
          obtain ⟨⟨⟨ks', s'⟩, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          exact .with_ (elabMT_decl _ _ _ _ hM) (elabBsT_decl _ _ _ _ _ _ _ hb) (finishM_close h)
        · cases h
  theorem elabBT_decl : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm),
      elabBT lvl C B = some (x, e) → DeclB specRel C B x
    | C, .val l E, x, e, h => by
        simp only [elabBT] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .val hE
    | C, .typ l T, x, e, h => by
        simp only [elabBT] at h
        obtain ⟨τ, hT, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .typ hT
    | C, .module l M, x, e, h => by
        simp only [elabBT] at h
        split at h
        · rename_i ks s e₀ hM
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .module (elabMT_decl _ _ _ _ hM) (by simpa using ha)
        · cases h
    | C, .sig l S, x, e, h => by
        simp only [elabBT] at h
        obtain ⟨y, hS, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .sig hS
    | C, .include M, x, e, h => by
        simp only [elabBT] at h
        exact .include (elabMT_decl _ _ _ _ h)
    | C, .row l S, x, e, h => by
        simp only [elabBT] at h
        split at h
        · rename_i r hS
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact .row hS
        · cases h
  theorem elabBsT_decl : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e : Tm) (Bs : Binds2)
      (x : ASig2) (e' : Tm), elabBsT lvl C ks cur e Bs = some (x, e') → DeclBs specRel C ks cur Bs x
    | C, ks, cur, e, .nil, x, e', h => by
        simp only [elabBsT, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact .nil
    | C, ks, cur, e, .cons B Bs, x, e', h => by
        simp only [elabBsT] at h
        split at h
        · rename_i kb rB eB hB
          split at h
          · rename_i R hR
            split at h
            · rename_i body _
              exact .cons (elabBT_decl _ _ _ _ hB) hR (elabBsT_decl _ _ _ _ _ _ _ h)
            · cases h
          · cases h
        · cases h
end

end

end RowModules
