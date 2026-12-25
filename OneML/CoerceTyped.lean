import OneML.Kinding

/-! # OneML: the checker's coercions are well-typed (`sub_typed`, `subA_typed`) -/

namespace OneML

open RowModules (Label FTy Tm)
open RowModules.FCtx (shift)

/-! ## The choices are well-kinded -/

theorem orElse_some {α} {a b : Option α} {x : α} (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact .inr (by simpa using h)
  | some y => exact .inl (by simpa using h)

theorem Row.leftover_wk {Γ : KCtx} {r : Row} (r' : Row) (L : List Label) (h : r.WK Γ) :
    (r.leftover r' L).WK Γ := by
  have ⟨hf, ht⟩ := (Row.wk_iff Γ r).mp h
  have key : (Row.ofFlat (r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1))
      r.rest).WK Γ := Row.ofFlat_wk (fun f hm => hf f (List.mem_filter.mp hm).1) ht
  unfold Row.leftover
  dsimp only
  split
  · rename_i j _ hj; exact ht j hj
  · exact key

mutual
  theorem STy.findTy_wk {Γ : KCtx} {i : Nat} : ∀ (s' s : STy) {a : STy},
      s.WK Γ → STy.findTy i s s' = some a → a.WK Γ
    | .typ (.ex ks t), s, a, hs, h => by
        unfold STy.findTy at h
        split at h
        · split at h
          · split at h
            · cases h; exact hs
            · cases h
          · cases h
        · rename_i heq; cases heq
        · cases h
    | .str r', s, a, hs, h => by
        cases s with
        | str r => exact Row.findTy_wk r' r hs (by simpa [STy.findTy] using h)
        | _ => simp [STy.findTy] at h
    | .var _, s, _, _, h => by cases s <;> simp [STy.findTy] at h
    | .int, s, _, _, h => by cases s <;> simp [STy.findTy] at h
    | .bool, s, _, _, h => by cases s <;> simp [STy.findTy] at h
    | .fn _ _ _, s, _, _, h => by cases s <;> simp [STy.findTy] at h
  theorem Row.findTy_wk {Γ : KCtx} {i : Nat} : ∀ (r' r : Row) {a : STy},
      r.WK Γ → Row.findTy i r r' = some a → a.WK Γ
    | .nil, _, _, _, h => by simp [Row.findTy] at h
    | .cons l s' rest, r, a, hr, h => by
        simp only [Row.findTy] at h
        rcases orElse_some h with h | h
        · split at h
          · rename_i p s hac; exact STy.findTy_wk s' s (Row.access_wk hr hac) h
          · cases h
        · exact Row.findTy_wk rest r hr h
    | .tail t, r, _, hr, h => Tail.findTy_wk t r hr (by simpa [Row.findTy] using h)
  theorem Tail.findTy_wk {Γ : KCtx} {i : Nat} : ∀ (t : Tail) (r : Row) {a : STy},
      r.WK Γ → Tail.findTy i r t = some a → a.WK Γ
    | .var _, _, _, _, h => by simp [Tail.findTy] at h
    | .nest r', r, _, hr, h => Row.findTy_wk r' r hr (by simpa [Tail.findTy] using h)
end

mutual
  theorem STy.findRow_wk {Γ : KCtx} {i : Nat} {L : List Label} : ∀ (s' s : STy) {a : Tail},
      s.WK Γ → STy.findRow i L s s' = some a → a.WK Γ
    | .str r', s, a, hs, h => by
        cases s with
        | str r =>
          simp only [STy.findRow] at h
          split at h
          · cases h; exact Row.leftover_wk r' L hs
          · exact Row.findRow_wk r' r hs h
        | _ => simp [STy.findRow] at h
    | .typ _, s, _, _, h => by cases s <;> simp [STy.findRow] at h
    | .var _, s, _, _, h => by cases s <;> simp [STy.findRow] at h
    | .int, s, _, _, h => by cases s <;> simp [STy.findRow] at h
    | .bool, s, _, _, h => by cases s <;> simp [STy.findRow] at h
    | .fn _ _ _, s, _, _, h => by cases s <;> simp [STy.findRow] at h
  theorem Row.findRow_wk {Γ : KCtx} {i : Nat} {L : List Label} : ∀ (r' r : Row) {a : Tail},
      r.WK Γ → Row.findRow i L r r' = some a → a.WK Γ
    | .nil, _, _, _, h => by simp [Row.findRow] at h
    | .cons l s' rest, r, a, hr, h => by
        simp only [Row.findRow] at h
        rcases orElse_some h with h | h
        · split at h
          · rename_i p s hac; exact STy.findRow_wk s' s (Row.access_wk hr hac) h
          · cases h
        · exact Row.findRow_wk rest r hr h
    | .tail t, r, _, hr, h => Tail.findRow_wk t r hr (by simpa [Row.findRow] using h)
  theorem Tail.findRow_wk {Γ : KCtx} {i : Nat} {L : List Label} : ∀ (t : Tail) (r : Row) {a : Tail},
      r.WK Γ → Tail.findRow i L r t = some a → a.WK Γ
    | .var _, _, _, _, h => by simp [Tail.findRow] at h
    | .nest r', r, _, hr, h => Row.findRow_wk r' r hr (by simpa [Tail.findRow] using h)
end

theorem wits_wk {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (hs : s.WK Γ)
    (h : wits Γ ks s s' = some w) : w.WK Γ := by
  simp only [wits] at h
  split at h
  · cases h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · show STy.WK Γ (match ks[i]? with | some .ty => (STy.findTy i s s').getD .int | _ => .int)
      split
      · cases hf : STy.findTy i s s' with
        | none => trivial
        | some a => exact STy.findTy_wk s' s hs hf
      · trivial
    · show Tail.WK Γ (match ks[i]? with
        | some (.row L) => (STy.findRow i L s s').getD (.nest .nil) | _ => .nest .nil)
      split
      · rename_i L _
        cases hf : STy.findRow i L s s' with
        | none => trivial
        | some a => exact STy.findRow_wk s' s hs hf
      · trivial
  · cases h

/-! ## Access paths -/

/-- The type at the end of a path of projections. -/
def lookups : FTy → List Label → Option FTy
  | A, [] => some A
  | A, l :: p => (A.lookup l).bind (lookups · p)

theorem infer_projs {G : List FTy} : ∀ (p : List Label) {e : Tm} {R A : FTy},
    Tm.infer G e = some R → lookups R p = some A → Tm.infer G (projs e p) = some A
  | [], e, R, A, he, h => by simp only [lookups, Option.some.injEq] at h; subst h; exact he
  | l :: p, e, R, A, he, h => by
      simp only [lookups, Option.bind_eq_some_iff] at h
      obtain ⟨B, hB, h⟩ := h
      exact infer_projs p (Tm.infer_proj he hB) h

mutual
  /-- A path starts with the label itself, or enters a rest. -/
  theorem Row.access_shape {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → ∃ q p', p = q :: p' ∧ (q = l ∨ q = restLabel)
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · split at h
          · cases h; exact ⟨_, _, rfl, .inl rfl⟩
          · exact Row.access_shape h
    | .tail t, _, _, h => Tail.access_shape (t := t) (by simpa [Row.access] using h)
  theorem Tail.access_shape {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → ∃ q p', p = q :: p' ∧ (q = l ∨ q = restLabel)
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, -, h⟩ := h
        cases h; exact ⟨_, _, rfl, .inr rfl⟩
end

mutual
  theorem Row.access_tr {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → lookups r.tr p = some s.tr
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · rename_i hk
          split at h
          · rename_i e; cases h; simp [Row.tr, lookups, FTy.lookup, e]
          · rename_i hl
            have ih := Row.access_tr h
            obtain ⟨q, p', rfl, hq⟩ := Row.access_shape h
            have hq : q ≠ k := by
              rcases hq with rfl | rfl
              · exact hl
              · exact fun e => hk e.symm
            simp only [Row.tr, lookups, FTy.lookup, hq, ite_false] at ih ⊢
            exact ih
    | .tail t, _, _, h => by
        have := Tail.access_tr (t := t) (by simpa [Row.access] using h)
        exact this
  theorem Tail.access_tr {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → lookups (.rcons restLabel t.tr .rnil) p = some s.tr
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        simpa [Tail.tr, lookups, FTy.lookup] using Row.access_tr hq
end

mutual
  theorem Row.restAccess_shape : ∀ {r : Row} {p : List Label} {j : Nat},
      r.restAccess = some (p, j) → ∃ p', p = restLabel :: p'
    | .nil, _, _, h => by simp [Row.restAccess] at h
    | .cons k s r, _, _, h => by
        simp only [Row.restAccess] at h
        split at h
        · cases h
        · exact Row.restAccess_shape h
    | .tail t, _, _, h => Tail.restAccess_shape (t := t) (by simpa [Row.restAccess] using h)
  theorem Tail.restAccess_shape : ∀ {t : Tail} {p : List Label} {j : Nat},
      t.restAccess = some (p, j) → ∃ p', p = restLabel :: p'
    | .var _, _, _, h => by simp only [Tail.restAccess] at h; cases h; exact ⟨_, rfl⟩
    | .nest r, _, _, h => by
        simp only [Tail.restAccess, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, -, h⟩ := h
        cases h; exact ⟨_, rfl⟩
end

mutual
  theorem Row.restAccess_tr : ∀ {r : Row} {p : List Label} {j : Nat},
      r.restAccess = some (p, j) → lookups r.tr p = some (.var j)
    | .nil, _, _, h => by simp [Row.restAccess] at h
    | .cons k s r, _, _, h => by
        simp only [Row.restAccess] at h
        split at h
        · cases h
        · rename_i hk
          have ih := Row.restAccess_tr h
          obtain ⟨p', rfl⟩ := Row.restAccess_shape h
          simp only [Row.tr, lookups, FTy.lookup, show restLabel ≠ k from fun e => hk e.symm,
            ite_false] at ih ⊢
          exact ih
    | .tail t, _, _, h => by
        have := Tail.restAccess_tr (t := t) (by simpa [Row.restAccess] using h)
        exact this
  theorem Tail.restAccess_tr : ∀ {t : Tail} {p : List Label} {j : Nat},
      t.restAccess = some (p, j) → lookups (.rcons restLabel t.tr .rnil) p = some (.var j)
    | .var _, _, _, h => by
        simp only [Tail.restAccess] at h; cases h; simp [Tail.tr, lookups, FTy.lookup]
    | .nest r, _, _, h => by
        simp only [Tail.restAccess, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        simpa [Tail.tr, lookups, FTy.lookup] using Row.restAccess_tr hq
end

/-! ## Coercions -/

mutual
  /-- `m` names the measure, so that it follows `s` and `t` through the case analysis. -/
  theorem sub_typed' (Γ : KCtx) (s t : STy) (m : Nat × Nat × Nat) (hm : add3 s.w3 t.w3 = m) (e : Tm)
      (G : List FTy) (hs : s.WK Γ) (ht : t.WK Γ) (h : sub Γ s t = some e) : Tm.infer G e = some (.arr s.tr t.tr) := by
    unfold sub at h
    split at h
    · split at h
      · rename_i e; cases h; subst e; rfl
      · cases h
    · cases h; rfl
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h
    · rename_i r r'
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Tm.infer_lam (subR_typed Γ r r' b G hs ht hb)
    · rename_i ks s₀ x ks' s' x'
      split at h
      · cases h
      · rename_i w hw
        split at h
        · rename_i cd cc hcd hcc
          cases h
          have hσ := (wits_wk ht.1 hw).inst ks ks'
          have h1 := sub_typed' _ _ _ _ rfl cd (s'.tr :: shift ks'.length
            ((STy.fn ks s₀ x).tr :: G)) ht.1 (STy.wk_subst s₀ hσ hs.1) hcd
          have h2 := subA_typed _ _ _ cc (s'.tr :: shift ks'.length
            ((STy.fn ks s₀ x).tr :: G)) (ATy.wk_subst x hσ hs.2) ht.2 hcc
          rw [STy.tr_subst _ s₀ hs.1] at h1
          rw [ATy.tr_subst _ x hs.2] at h2
          have hv := Tm.infer_tapp (ts := w.trs ks) (n := ks.length)
            (B := (FTy.arr s₀.tr x.tr).subst ((RowModules.Subst.shiftBy ks'.length).lift ks.length))
            (e := .var 1) (Γ := s'.tr :: shift ks'.length ((STy.fn ks s₀ x).tr :: G)) rfl
            (w.trs_length ks)
          rw [inst_tr w ks Γ] at hv
          simp only [FTy.fsubst] at hv
          exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam
            (Tm.infer_app h2 (Tm.infer_app hv (Tm.infer_app h1 rfl)))))
        · cases h
    · cases h
  termination_by m
  decreasing_by
    · exact hm ▸ dec_str _ _
    · exact hm ▸ dec_dom ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _ _ _
    · exact hm ▸ dec_cod ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _ _ _
  theorem subR_typed : ∀ (Γ : KCtx) (r r' : Row) (e : Tm) (G : List FTy),
      r.WK Γ → r'.WK Γ → subR Γ r r' = some e → Tm.infer (r.tr :: G) e = some r'.tr
    | _, _, .nil, _, _, _, _, h => by rw [subR] at h; cases h; rfl
    | Γ, r, .cons l t rest, e, G, hr, hr', h => by
        rw [subR] at h
        split at h
        · cases h
        · rename_i p s hac
          split at h
          · rename_i c e' hc he'
            cases h
            exact Tm.infer_rcons (Tm.infer_app
                (sub_typed' Γ s t _ rfl c _ (Row.access_wk hr hac) hr'.1 hc)
                (infer_projs p (e := .var 0) (R := r.tr) rfl (Row.access_tr hac)))
              (subR_typed Γ r rest e' G hr hr'.2 he')
          · cases h
    | _, r, .tail (.var j), e, G, _, _, h => by
        rw [subR] at h
        split at h
        · rename_i p j' hac
          split at h
          · rename_i hj; cases h; subst hj
            exact Tm.infer_rcons
              (infer_projs p (e := .var 0) (R := r.tr) rfl (Row.restAccess_tr hac)) rfl
          · cases h
        · cases h
    | Γ, r, .tail (.nest r'), e, G, hr, hr', h => by
        rw [subR] at h
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
        exact Tm.infer_rcons (subR_typed Γ r r' e' G hr hr' he') rfl
  termination_by _ r r' => add3 r.w3 r'.w3
  decreasing_by
    · exact dec_field ‹_ = some (_, _)› _ _
    · exact dec_rest _ _ _ _
    · exact dec_nest _ _
  theorem subA_typed : ∀ (Γ : KCtx) (x y : ATy) (e : Tm) (G : List FTy),
      x.WK Γ → y.WK Γ → subA Γ x y = some e → Tm.infer G e = some (.arr x.tr y.tr)
    | Γ, .ex ks s, .ex ks' s', e, G, hx, hy, h => by
        rw [subA] at h
        split at h
        · cases h
        · rename_i w hw
          split at h
          · rename_i c hc
            cases h
            have hσ := (wits_wk hx hw).inst ks' ks
            have h1 := sub_typed' _ _ _ _ rfl c (s.tr :: shift ks.length ((ATy.ex ks s).tr :: G)) hx
              (STy.wk_subst s' hσ hy) hc
            rw [STy.tr_subst _ s' hy] at h1
            have hp := Tm.infer_pack (ts := w.trs ks')
              (B := s'.tr.subst ((RowModules.Subst.shiftBy ks.length).lift ks'.length))
              (Tm.infer_app h1 (rfl : Tm.infer _ (.var 0) = some s.tr))
              (by rw [Wits.trs_length, inst_tr w ks' Γ])
            rw [Wits.trs_length] at hp
            exact Tm.infer_lam (Tm.infer_unpack (C := (ATy.ex ks' s').tr) (B := s.tr) rfl hp)
          · cases h
  termination_by _ x y => add3 x.w3 y.w3
  decreasing_by exact dec_ex ((wits_tame ‹wits _ _ _ _ = some _›).fills _) _ _ _
end

theorem sub_typed (Γ : KCtx) (s t : STy) (e : Tm) (G : List FTy) (hs : s.WK Γ) (ht : t.WK Γ)
    (h : sub Γ s t = some e) : Tm.infer G e = some (.arr s.tr t.tr) :=
  sub_typed' Γ s t _ rfl e G hs ht h

end OneML
