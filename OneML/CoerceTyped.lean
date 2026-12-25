import OneML.Kinding

/-! # OneML: the checker's coercions are well-typed (`sub_typed`, `subA_typed`)

The choices need no argument of their own: the checker verifies every one before using it (`choose_ok`). -/

namespace OneML

open Fw (FTy FTys Tm)
open Fw.FCtx (shift)

theorem orElse_some {α} {a b : Option α} {x : α} (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact .inr (by simpa using h)
  | some y => exact .inl (by simpa using h)

theorem Wits.ofList_append_lt {cs ds : List Choice} {i : Nat} (h : i < cs.length) :
    (Wits.ofList (cs ++ ds)).ty i = (Wits.ofList cs).ty i ∧ (Wits.ofList (cs ++ ds)).row i = (Wits.ofList cs).row i := by
  simp only [Wits.ofList, List.getElem?_append_left h, and_self]

theorem Wits.ofList_append_eq (cs : List Choice) (c : Choice) :
    (Wits.ofList (cs ++ [c])).ty cs.length = c.con ∧ (Wits.ofList (cs ++ [c])).row cs.length = c.row := by
  simp [Wits.ofList]

theorem okAt_append {Γ : KCtx} {cs : List Choice} {c : Choice} {ks : List Kind} {m : Nat} (hl : cs.length = m)
    (h : ∀ i, i < m → ∃ k, ks[i]? = some k ∧ (Wits.ofList cs).okAt Γ i k = true)
    (hc : ∃ k, ks[m]? = some k ∧ (match k with | .ty n => c.con.okAt Γ n | .row L => c.row.okAt Γ L) = true) :
    (cs ++ [c]).length = m + 1 ∧
      ∀ i, i < m + 1 → ∃ k, ks[i]? = some k ∧ (Wits.ofList (cs ++ [c])).okAt Γ i k = true := by
  refine ⟨by simp [hl], fun i hi => ?_⟩
  by_cases hlt : i < m
  · obtain ⟨k, hk, ho⟩ := h i hlt
    refine ⟨k, hk, ?_⟩
    have e := Wits.ofList_append_lt (ds := [c]) (hl ▸ hlt : i < cs.length)
    cases k <;> simp only [Wits.okAt, e] <;> exact ho
  · obtain rfl : i = m := by omega
    obtain ⟨k, hk, ho⟩ := hc
    refine ⟨k, hk, ?_⟩
    subst hl
    have e := Wits.ofList_append_eq cs c
    cases k <;> simp only [Wits.okAt, e] <;> exact ho

/-- The choices found are valid. -/
theorem witsAt_ok {Γ : KCtx} {ks : List Kind} {s : STy} : ∀ (m : Nat) (b : W3) (s' : STy) (cs : List Choice),
    witsAt b Γ ks s m s' = some cs → cs.length = m ∧
      ∀ i, i < m → ∃ k, ks[i]? = some k ∧ (Wits.ofList cs).okAt Γ i k = true
  | 0, b, s', cs, h => by
      rw [witsAt] at h; cases h; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, b, s', cs, h => by
      rw [witsAt] at h
      dsimp only at h
      split at h
      · rename_i n hk
        split at h
        · split at h
          · rename_i ho
            split at h
            · obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
              have ih := witsAt_ok m _ _ _ h'
              exact okAt_append ih.1 ih.2 ⟨_, hk, ho⟩
            · cases h
          · cases h
        · cases h
      · rename_i L hk
        split at h
        · split at h
          · rename_i ho
            split at h
            · obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
              have ih := witsAt_ok m _ _ _ h'
              exact okAt_append ih.1 ih.2 ⟨_, hk, ho⟩
            · cases h
          · cases h
        · cases h
      · cases h

theorem ofList_ok {b : W3} {Γ : KCtx} {ks : List Kind} {s s' : STy} {cs : List Choice}
    (h : witsAt b Γ ks s ks.length s' = some cs) : (Wits.ofList cs).ok Γ ks = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  obtain ⟨k, hk, ho⟩ := (witsAt_ok _ _ _ _ h).2 i (List.mem_range.mp hi)
  simp only [hk]; exact ho

theorem choose_ok {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (h : choose Γ ks s s' = some w) :
    w.ok Γ ks = true := by
  obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ofList_ok hc

theorem choose_wk {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (h : choose Γ ks s s' = some w) :
    w.WK Γ ks := Wits.wk_of_ok (choose_ok h)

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
      r.restAccess = some (p, j) → lookups r.tr p = some (.var j .nil)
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
      t.restAccess = some (p, j) → lookups (.rcons restLabel t.tr .rnil) p = some (.var j .nil)
    | .var _, _, _, h => by
        simp only [Tail.restAccess] at h; cases h; simp [Tail.tr, lookups, FTy.lookup]
    | .nest r, _, _, h => by
        simp only [Tail.restAccess, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        simpa [Tail.tr, lookups, FTy.lookup] using Row.restAccess_tr hq
end

/-! ## Coercions -/

theorem pack0_tr (A : FTy) : A.subst (Fw.FSub.inst 0 []) = A := by
  rw [FTy.subst_ext (τ := fun i => .ren i) (fun i => by simp [Fw.FSub.inst])]; exact FTy.subst_id A

/-- The body shared by the three function cases: call `f`, of the smaller type, on the converted argument. -/
theorem call_typed {G : List FTy} {Γ : KCtx} {ks ks' : List Kind} {w : Wits} {s₀ s' : STy} {B : FTy} {cd : Tm}
    {F : FTy} (hF : F = .all ks.length (.arr s₀.tr B)) (hw : w.WK (ks' ++ Γ) ks) (hs : s₀.WK (ks ++ Γ))
    (h1 : Tm.infer (s'.tr :: shift ks'.length (F :: G)) cd =
      some (.arr s'.tr (s₀.subst (w.inst ks.length ks'.length)).tr)) :
    Tm.infer (s'.tr :: shift ks'.length (F :: G)) (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0))) =
      some ((B.rename (Fw.liftR ks.length (· + ks'.length))).subst (Fw.FSub.inst ks.length (w.trs ks))) := by
  subst hF
  have hv := Tm.infer_tapp (ts := w.trs ks) (n := ks.length)
    (B := (FTy.arr s₀.tr B).rename (Fw.liftR ks.length (· + ks'.length)))
    (e := .var 1) (Γ := s'.tr :: shift ks'.length (.all ks.length (.arr s₀.tr B) :: G)) rfl (w.trs_length ks)
  simp only [FTy.rename, FTy.subst] at hv
  rw [STy.inst_tr hw hs] at hv
  exact Tm.infer_app hv (Tm.infer_app h1 rfl)

theorem packA_typed {Γ : KCtx} {G : List FTy} {ks ks' : List Kind} {s s' : STy} {w : Wits} {c : Tm}
    (hσ : w.WK (ks ++ Γ) ks') (hy : s'.WK (ks' ++ Γ))
    (h : Tm.infer (s.tr :: shift ks.length ((ATy.ex ks s).tr :: G)) c =
      some (.arr s.tr (s'.subst (w.inst ks'.length ks.length)).tr)) :
    Tm.infer G (packA ks s ks' s' w c) = some (.arr (ATy.ex ks s).tr (ATy.ex ks' s').tr) := by
  have hp := Tm.infer_pack (ts := w.trs ks')
    (B := s'.tr.rename (Fw.liftR ks'.length (· + ks.length)))
    (Tm.infer_app h (rfl : Tm.infer _ (.var 0) = some s.tr))
    (by rw [Wits.trs_length]; exact (STy.inst_tr hσ hy).symm)
  rw [Wits.trs_length] at hp
  exact Tm.infer_lam (Tm.infer_unpack (C := (ATy.ex ks' s').tr) (B := s.tr) rfl hp)

mutual
  theorem sub_typed (Γ : KCtx) (s t : STy) (e : Tm) (G : List FTy) (hs : s.WK Γ) (ht : t.WK Γ)
      (h : sub Γ s t = some e) : Tm.infer G e = some (.arr s.tr t.tr) := by
    match s, t with
    | .var i as, .var j bs =>
      rw [sub] at h
      split at h
      · rename_i e; cases h; obtain ⟨rfl, rfl⟩ := e; rfl
      · cases h
    | .mu n b as, .mu m c bs =>
      rw [sub] at h
      split at h
      · rename_i e; cases h; obtain ⟨rfl, rfl, rfl⟩ := e; rfl
      · cases h
    | .int, .int => rw [sub] at h; cases h; rfl
    | .bool, .bool => rw [sub] at h; cases h; rfl
    | .typ x, .typ y =>
      rw [sub] at h
      split at h
      · cases h; rfl
      · cases h
    | .str r, .str r' =>
      rw [sub] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Tm.infer_lam (subR_typed Γ r r' b G hs ht hb)
    | .sum r, .sum r' =>
      rw [sub] at h
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Tm.infer_lam (Tm.infer_case (r := r.tr) rfl (subV_typed Γ r r' b _ hs.1 ht.1 hs.2 ht.2 hb) (Row.closed_tr hs.1))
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
            cases h
            have hσ := choose_wk hw
            have h1 := sub_typed _ _ _ cd (s'.tr :: shift ks'.length ((STy.fn ks s₀ x).tr :: G)) ht.1
              (STy.wk_subst s₀ (hσ.inst ks') hs.1) hcd
            have h2 := subA_typed _ _ _ cc (s'.tr :: shift ks'.length ((STy.fn ks s₀ x).tr :: G))
              (ATy.wk_subst x (hσ.inst ks') hs.2) ht.2 hcc
            have hc := call_typed (F := (STy.fn ks s₀ x).tr) rfl hσ hs.1 h1
            rw [ATy.inst_tr hσ hs.2] at hc
            exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam (Tm.infer_app h2 hc)))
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
            cases h
            have hσ := choose_wk hw
            have h1 := sub_typed _ _ _ cd (s'.tr :: shift ks'.length ((STy.pfn ks s₀ x).tr :: G)) ht.1
              (STy.wk_subst s₀ (hσ.inst ks') hs.1) hcd
            have h2 := sub_typed _ _ _ cc (s'.tr :: shift ks'.length ((STy.pfn ks s₀ x).tr :: G))
              (STy.wk_subst x (hσ.inst ks') hs.2) ht.2 hcc
            have hc := call_typed (F := (STy.pfn ks s₀ x).tr) rfl hσ hs.1 h1
            rw [STy.inst_tr hσ hs.2] at hc
            exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam (Tm.infer_app h2 hc)))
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
            cases h
            have hσ := choose_wk hw
            have h1 := sub_typed _ _ _ cd (s'.tr :: shift ks'.length ((STy.pfn ks s₀ x).tr :: G)) ht.1
              (STy.wk_subst s₀ (hσ.inst ks') hs.1) hcd
            have h2 := subA_typed _ (.ex [] _) _ cc (s'.tr :: shift ks'.length ((STy.pfn ks s₀ x).tr :: G))
              (STy.wk_subst x (hσ.inst ks') hs.2) ht.2 hcc
            have hc := call_typed (F := (STy.pfn ks s₀ x).tr) rfl hσ hs.1 h1
            rw [STy.inst_tr hσ hs.2] at hc
            exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam (Tm.infer_app h2
              (Tm.infer_pack (ts := []) hc (pack0_tr _).symm))))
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
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, STy.wt]; omega)
    · exact (And.left ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.right ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.left ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.right ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.left ‹Lt3 _ _ ∧ Lt3 _ _›).lex
    · exact (And.right ‹Lt3 _ _ ∧ Lt3 _ _›).lex
  theorem subR_typed (Γ : KCtx) (r r' : Row) (e : Tm) (G : List FTy) (hr : r.WK Γ) (hr' : r'.WK Γ)
      (h : subR Γ r r' = some e) : Tm.infer (r.tr :: G) e = some r'.tr := by
    match r' with
    | .nil => rw [subR] at h; cases h; rfl
    | .cons l t rest =>
        rw [subR] at h
        split at h
        · cases h
        · rename_i p s hac
          split at h
          · rename_i c e' hc he'
            cases h
            exact Tm.infer_rcons (Tm.infer_app (sub_typed Γ s t c _ (Row.access_wk hr hac) hr'.1 hc)
                (infer_projs p (e := .var 0) (R := r.tr) rfl (Row.access_tr hac)))
              (subR_typed Γ r rest e' G hr hr'.2 he')
          · cases h
    | .tail (.var j) =>
        rw [subR] at h
        split at h
        · rename_i p j' hac
          split at h
          · rename_i hj; cases h; subst hj
            exact Tm.infer_rcons
              (infer_projs p (e := .var 0) (R := r.tr) rfl (Row.restAccess_tr hac)) rfl
          · cases h
        · cases h
    | .tail (.nest r') =>
        rw [subR] at h
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
        exact Tm.infer_rcons (subR_typed Γ r r' e' G hr hr' he') rfl
  termination_by add3 r.w3 r'.w3
  decreasing_by
    · have h1 := Row.access_size (b := rowOne) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h2 := Row.access_size (b := fun _ => 1) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h3 := Row.access_size (b := fun _ => 0) (u := 1) ‹Row.access _ _ = some (_, _)›
      exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt, Tail.wt]; omega)
  theorem subV_typed (Γ : KCtx) (r r' : Row) (e : Tm) (G : List FTy) (hc : r.closed = true) (hc' : r'.closed = true)
      (hr : r.WK Γ) (hr' : r'.WK Γ) (h : subV Γ r r' = some e) :
      Tm.infer G e = some (r.tr.handlers (STy.sum r').tr) := by
    match r with
    | .nil => rw [subV] at h; cases h; rfl
    | .cons l s rest =>
        rw [subV] at h
        split at h
        · cases h
        · rename_i p t hac
          split at h
          · rename_i c e' he₁ he₂
            cases h
            have hp := Row.access_closed hc' hac
            have hl := Row.access_tr hac
            rw [hp] at hl
            have hl : r'.tr.lookup l = some t.tr := by
              cases h₀ : r'.tr.lookup l <;> simp [lookups, h₀] at hl ⊢; exact hl
            exact Tm.infer_rcons (Tm.infer_tlam (Tm.infer_lam (Tm.infer_inj
              (Tm.infer_app (sub_typed Γ s t c _ hr.1 (Row.access_wk hr' hac) he₁) rfl) hl (Row.closed_tr hc'))))
              (subV_typed Γ rest r' e' G hc hc' hr.2 hr' he₂)
          · cases h
    | .tail _ => cases hc
  termination_by add3 r.w3 r'.w3
  decreasing_by
    · have h1 := Row.access_size (b := rowOne) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h2 := Row.access_size (b := fun _ => 1) (u := 0) ‹Row.access _ _ = some (_, _)›
      have h3 := Row.access_size (b := fun _ => 0) (u := 1) ‹Row.access _ _ = some (_, _)›
      exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt]; omega)
  theorem subA_typed (Γ : KCtx) (x y : ATy) (e : Tm) (G : List FTy) (hx : x.WK Γ) (hy : y.WK Γ)
      (h : subA Γ x y = some e) : Tm.infer G e = some (.arr x.tr y.tr) := by
    match x, y with
    | .ex ks s, .ex ks' s' =>
        rw [subA] at h
        rcases orElse_some h with h | h
        · split at h
          · cases h
          · rename_i w hw
            dsimp only at h
            split at h
            · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              have hσ := choose_wk hw
              exact packA_typed hσ hy (sub_typed _ _ _ c _ hx (STy.wk_subst s' (hσ.inst ks) hy) hc)
            · cases h
        · split at h
          · rename_i he
            dsimp only at h
            split at h
            · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              have hσ := Wits.wk_of_ok he.2.2
              exact packA_typed hσ hy (sub_typed _ _ _ c _ hx (STy.wk_subst s' (hσ.inst ks) hy) hc)
            · cases h
          · cases h
  termination_by add3 x.w3 y.w3
  decreasing_by all_goals exact (‹Lt3 _ _› : Lt3 _ _).lex
end

end OneML
