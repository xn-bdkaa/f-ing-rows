import OneML.Source
import OneML.CoerceTyped
import RowModules.TargetSafety

/-!
# OneML: elaborated programs are well-typed (theorem 1 of `docs/1ml.md`)

    elabE C E = some (Ξ, e)   ⟹   Ξ is well-kinded  and  ⟦C⟧ ⊢ e : ⟦Ξ⟧

for every context whose types are well-kinded (`elabE_typed`). With System F's type safety, a program
that is accepted never gets stuck (`Exp.safe`).
-/

namespace OneML

open RowModules (Label FTy Tm FSubst Steps Value Step)
open RowModules.FCtx (shift)

/-! ## Contexts -/

def Ctx.tr (C : Ctx) : List FTy := C.env.map (·.sig.tr)

def Ctx.WK (C : Ctx) : Prop := ∀ e ∈ C.env, e.sig.WK C.kinds

theorem Ctx.bind_tr (C : Ctx) (ks : List Kind) : (C.bind ks).tr = shift ks.length C.tr := by
  simp [Ctx.tr, Ctx.bind, shift, STy.tr_shift]

theorem Ctx.WK.bind {C : Ctx} (h : C.WK) (ks : List Kind) : (C.bind ks).WK := by
  intro e he
  simp only [Ctx.bind, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact STy.wk_shift ks (h e' he')

theorem Ctx.WK.push {C : Ctx} (h : C.WK) (x : Option String) {s : STy} (hs : s.WK C.kinds) :
    (C.push x s).WK := by
  intro e he
  simp only [Ctx.push, List.mem_cons] at he
  rcases he with rfl | he
  · exact hs
  · exact h e he

theorem findVar_typed (x : String) (Γ : KCtx) : ∀ (E : List Entry) (k : Nat) (s : STy) (t : Tm)
    (Δ : List FTy), Δ.length = k → (∀ e ∈ E, e.sig.WK Γ) → findVar x E k = some (s, t) →
      s.WK Γ ∧ Tm.infer (Δ ++ E.map (·.sig.tr)) t = some s.tr
  | [], _, _, _, _, _, _, h => by simp [findVar] at h
  | e :: E, k, s, t, Δ, hk, hE, h => by
      have he := hE e (List.mem_cons_self ..)
      have hrec : findVar x E (k + 1) = some (s, t) →
          s.WK Γ ∧ Tm.infer (Δ ++ (e :: E).map (·.sig.tr)) t = some s.tr := by
        intro h'
        have := findVar_typed x Γ E (k + 1) s t (Δ ++ [e.sig.tr]) (by simp [hk])
          (fun e' h => hE e' (List.mem_cons_of_mem _ h)) h'
        simpa using this
      have hv : Tm.infer (Δ ++ (e :: E).map (·.sig.tr)) (.var k) = some e.sig.tr := by
        simp only [Tm.infer]; rw [List.getElem?_append_right (by omega)]; simp [hk]
      simp only [findVar] at h
      split at h
      · split at h
        · cases h; exact ⟨he, hv⟩
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i p c hac
            cases h
            rw [hr] at hv he
            exact ⟨Row.access_wk he hac, infer_projs p hv (Row.access_tr hac)⟩
          · exact hrec h
        · exact hrec h

theorem find_typed {C : Ctx} {x : String} {s : STy} {t : Tm} (hC : C.WK)
    (h : findVar x C.env 0 = some (s, t)) : s.WK C.kinds ∧ Tm.infer C.tr t = some s.tr := by
  simpa [Ctx.tr] using findVar_typed x C.kinds C.env 0 s t [] rfl hC h

/-! ## Helpers -/

theorem STy.unshift_wk {Γ : KCtx} (ks : List Kind) {s s' : STy} (hs : s.WK (ks ++ Γ))
    (h : s.unshift ks.length = some s') : s'.WK Γ := by
  simp only [STy.unshift] at h
  split at h
  · rename_i e; cases h; rw [← e] at hs
    exact STy.wk_of_rename _ (fun i k hi => by rwa [getElem?_append_add] at hi) hs
  · cases h

theorem ATy.unshift_wk {Γ : KCtx} (ks : List Kind) {s s' : ATy} (hs : s.WK (ks ++ Γ))
    (h : s.unshift ks.length = some s') : s'.WK Γ := by
  simp only [ATy.unshift] at h
  split at h
  · rename_i e; cases h; rw [← e] at hs
    exact ATy.wk_of_rename _ (fun i k hi => by rwa [getElem?_append_add] at hi) hs
  · cases h

theorem packVars_typed {G : List FTy} {n : Nat} {e : Tm} {s : STy} (h : Tm.infer G e = some s.tr) :
    Tm.infer G (packVars n e s) = some ((FTy.ex n s.tr).shift n) := by
  have := Tm.infer_pack (ts := (List.range n).map FTy.var)
    (B := s.tr.subst ((RowModules.Subst.shiftBy n).lift n)) h (by
      rw [FTy.subst_fsubst]
      conv => lhs; rw [← FTy.fsubst_var s.tr]
      apply FTy.fsubst_ext; intro i
      simp only [List.length_map, List.length_range]
      by_cases hi : i < n
      · simp [RowModules.Subst.lift, hi, RowModules.Ty.toF, FTy.fsubst, FSubst.inst, FSubst.ofList,
          List.getD_eq_getElem?_getD]
      · have e : ((RowModules.Subst.shiftBy n).lift n i).toF = .var (i + n) := by
          simp only [RowModules.Subst.lift, hi, RowModules.Subst.shiftBy, RowModules.Ty.shift,
            RowModules.Ty.rename, RowModules.Ty.toF, ite_false]
          congr 1; omega
        rw [e]
        simp only [FTy.fsubst, FSubst.inst, show ¬ (i + n < n) by omega, ite_false, Nat.add_sub_cancel])
  simpa [packVars, FTy.shift, FTy.subst] using this

theorem shift_zero (A : FTy) : A.shift 0 = A := by
  rw [shift_eq_fsubst]; exact FTy.fsubst_var A

theorem pack0_typed {G : List FTy} {e : Tm} {s : STy} (h : Tm.infer G e = some s.tr) :
    Tm.infer G (packVars 0 e s) = some (ATy.ex [] s).tr := by
  rw [packVars_typed h, shift_zero]; rfl

theorem shift_shift (a b : Nat) (A : FTy) : (A.shift a).shift b = A.shift (a + b) := by
  simp only [shift_eq_fsubst, FTy.fsubst_comp]
  exact FTy.fsubst_ext (fun i => by simp [FTy.fsubst, Nat.add_assoc]) A

theorem seqRow_wk {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h₁ : r₁.WK Γ) (h₂ : r₂.WK Γ)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.WK Γ := by
  obtain ⟨f₁, t₁⟩ := (Row.wk_iff Γ r₁).mp h₁
  obtain ⟨f₂, t₂⟩ := (Row.wk_iff Γ r₂).mp h₂
  have hf : ∀ f ∈ r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields, f.2.WK Γ := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact f₁ f (List.mem_filter.mp hf).1
    · exact f₂ f hf
  simp only [seqRow] at h
  split at h
  · split at h
    · cases h; exact Row.ofFlat_wk hf (fun j hj => by cases hj)
    · rename_i j e₁ _
      split at h
      · cases h; exact Row.ofFlat_wk hf (fun i hi => by cases hi; exact t₁ j e₁)
      · cases h
    · rename_i j _ e₂
      split at h
      · cases h; exact Row.ofFlat_wk hf (fun i hi => by cases hi; exact t₂ j e₂)
      · cases h
    · cases h
  · cases h

theorem buildRow_typed {G : List FTy} {srcs : List (Tm × Row)}
    (hs : ∀ p ∈ srcs, Tm.infer G p.1 = some p.2.tr) : ∀ (r : Row) (e : Tm),
      buildRow srcs r = some e → Tm.infer G e = some r.tr
  | .nil, e, h => by simp only [buildRow] at h; cases h; rfl
  | .cons l s rest, e, h => by
      simp only [buildRow] at h
      split at h
      · rename_i e₁ e₂ h₁ h₂
        cases h
        refine Tm.infer_rcons ?_ (buildRow_typed hs rest e₂ h₂)
        obtain ⟨⟨y, r⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some h₁
        dsimp only at hf
        split at hf
        · rename_i p s' hac
          split at hf
          · rename_i hc; cases hf; subst hc
            exact infer_projs p (hs _ hm) (Row.access_tr hac)
          · cases hf
        · cases hf
      · cases h
  | .tail (.var j), e, h => by
      simp only [buildRow] at h
      obtain ⟨⟨y, r⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at hf
      split at hf
      · rename_i p j' hac
        split at hf
        · rename_i hj; cases hf; subst hj
          exact Tm.infer_rcons (infer_projs p (hs _ hm) (Row.restAccess_tr hac)) rfl
        · cases hf
      · cases hf
  | .tail (.nest _), _, h => by simp [buildRow] at h

/-! ## The theorem -/

/-- What is proved of an elaborated expression. -/
def Good (C : Ctx) (x : ATy) (e : Tm) : Prop := x.WK C.kinds ∧ Tm.infer C.tr e = some x.tr

theorem ret_good {C : Ctx} {s : STy} {e : Tm} (hs : s.WK C.kinds) (he : Tm.infer C.tr e = some s.tr) :
    Good C (ret s e).1 (ret s e).2 := ⟨hs, pack0_typed he⟩

theorem seqBs_good {C : Ctx} {ks : List Kind} {r : Row} {mk : Tm → Tm} {t : Tm} {S : STy}
    {name : Option String} {later : Option (ATy × Tm)} {x : ATy} {e : Tm}
    (ht : Tm.infer C.tr t = some (ATy.ex ks S).tr) (hr : r.WK (ks ++ C.kinds))
    (hmk : ∀ n G e, Tm.infer G e = some (S.tr.shift n) →
      Tm.infer G (mk e) = some (r.rename (· + n)).tr)
    (hl : ∀ y t₂, later = some (y, t₂) → Good ((C.bind ks).push name S) y t₂)
    (h : seqBs C ks r mk t later = some (x, e)) : Good C x e := by
  unfold seqBs at h
  split at h
  · rename_i ks₂ r₂ t₂
    dsimp only at h
    split at h
    · rename_i r' hsr
      split at h
      · rename_i b hb
        cases h
        obtain ⟨hw₂, ht₂⟩ := hl _ _ rfl
        have hw₂ : r₂.WK (ks₂ ++ (ks ++ C.kinds)) := hw₂
        have hr₁ : (r.rename (· + ks₂.length)).WK (ks₂ ++ (ks ++ C.kinds)) := Row.wk_shift ks₂ hr
        rw [List.append_assoc] at hsr
        have hw' := seqRow_wk hr₁ hw₂ hsr
        refine ⟨by simpa [ATy.WK, STy.WK, List.append_assoc] using hw', ?_⟩
        have hG : ((C.bind ks).push name S).tr = S.tr :: shift ks.length C.tr := by
          rw [← Ctx.bind_tr]; rfl
        rw [hG] at ht₂
        have hb' := buildRow_typed
          (G := r₂.tr :: shift ks₂.length (S.tr :: shift ks.length C.tr)) (by
            intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · rfl
            · exact hmk _ _ _ rfl) r' b hb
        have hp := packVars_typed (n := ks₂.length + ks.length) (s := .str r') hb'
        have hC : (ATy.ex (ks₂ ++ ks) (.str r')).tr.shift (ks₂.length + ks.length) =
            ((ATy.ex (ks₂ ++ ks) (.str r')).tr.shift ks.length).shift ks₂.length := by
          rw [shift_shift, Nat.add_comm]
        have hn : (ATy.ex (ks₂ ++ ks) (.str r')).tr = .ex (ks₂.length + ks.length) (STy.str r').tr := by
          simp [ATy.tr]
        rw [← hn, hC] at hp
        exact Tm.infer_unpack ht (Tm.infer_unpack ht₂ hp)
      · cases h
    · cases h
  · cases h

mutual
  theorem elabT_wk : ∀ (C : Ctx) (T : Ty) (x : ATy), C.WK → elabT C T = some x → x.WK C.kinds
    | C, .path e, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks y t he
          exact ATy.unshift_wk ks (elabE_typed C e _ _ hC he).1 h
        · cases h
    | C, .int, x, _, h => by simp only [elabT] at h; cases h; trivial
    | C, .bool, x, _, h => by simp only [elabT] at h; cases h; trivial
    | C, .type, x, _, h => by simp only [elabT] at h; cases h; rfl
    | C, .rcd Ds, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨⟨ks, r⟩, hD, h⟩ := h
        cases h
        exact elabDs_wk C [] .nil Ds ks r hC trivial hD
    | C, .open_ Ds L, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          split at h
          · cases h
          · cases h
            have hr := elabDs_wk C [] .nil Ds ks r hC trivial hD
            have hr' : (r.rename (· + 1)).WK (.row (r.labels ++ L) :: (ks ++ C.kinds)) :=
              Row.wk_shift [Kind.row (r.labels ++ L)] hr
            exact Row.ofFlat_wk ((Row.wk_iff _ _).mp hr').1
              (fun j hj => by cases hj; exact ⟨_, rfl⟩)
        · cases h
    | C, .openAs Ds e L, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          have hr := elabDs_wk C [] .nil Ds ks r hC trivial hD
          split at h
          · cases h
          · split at h
            · rename_i ks' s t he
              split at h
              · rename_i r' hu
                split at h
                · cases h
                  have hs := (elabE_typed _ e _ _ ((hC.bind ks).push none (s := .str r) hr) he).1
                  have hr' : (STy.str r').WK (ks ++ C.kinds) := STy.unshift_wk ks' hs hu
                  obtain ⟨f₁, -⟩ := (Row.wk_iff _ r).mp hr
                  obtain ⟨f₂, t₂⟩ := (Row.wk_iff _ r').mp hr'
                  refine Row.ofFlat_wk (fun f hf => ?_) t₂
                  rcases List.mem_append.mp hf with hf | hf
                  · exact f₁ f hf
                  · exact f₂ f (List.mem_filter.mp hf).1
                · cases h
              · cases h
            · cases h
        · cases h
    | C, .fn y T₁ T₂, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          obtain ⟨z, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
          have hs := elabT_wk C T₁ _ hC h₁
          exact ⟨hs, elabT_wk _ T₂ _ ((hC.bind ks).push (some y) hs) h₂⟩
        · cases h
    | C, .eqTy T, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact elabT_wk C T y hC hT
    | C, .eqAnn e T, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks' s' t ks s he hT
          split at h
          · rename_i s₁ hu
            split at h
            · rename_i w hw
              obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              have hs := STy.unshift_wk ks' (elabE_typed C e _ _ hC he).1 hu
              exact STy.wk_subst s ((wits_wk hs hw).inst ks []) (elabT_wk C T _ hC hT)
            · cases h
          · cases h
        · cases h
  theorem elabDs_wk : ∀ (C : Ctx) (ks : List Kind) (r : Row) (Ds : Decs) (ks' : List Kind) (r' : Row),
      C.WK → r.WK (ks ++ C.kinds) → elabDs C ks r Ds = some (ks', r') → r'.WK (ks' ++ C.kinds)
    | C, ks, r, .nil, ks', r', _, hr, h => by simp only [elabDs] at h; cases h; exact hr
    | C, ks, r, .field l T Ds, ks', r', hC, hr, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k s hT
          split at h
          · rename_i r₁ hs
            have hw := elabT_wk _ T _ ((hC.bind ks).push none (s := .str r) hr) hT
            have hr₁ : r₁.WK (k ++ ks ++ C.kinds) := seqRow_wk
              (by rw [List.append_assoc]; exact Row.wk_shift k hr)
              (by rw [List.append_assoc]; exact ⟨hw, trivial⟩) hs
            exact elabDs_wk C (k ++ ks) r₁ Ds ks' r' hC hr₁ h
          · cases h
        · cases h
    | C, ks, r, .incl T Ds, ks', r', hC, hr, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k r₂ hT
          split at h
          · rename_i r₁ hs
            have hw := elabT_wk _ T _ ((hC.bind ks).push none (s := .str r) hr) hT
            have hr₁ : r₁.WK (k ++ ks ++ C.kinds) := seqRow_wk
              (by rw [List.append_assoc]; exact Row.wk_shift k hr)
              (by rw [List.append_assoc]; exact hw) hs
            exact elabDs_wk C (k ++ ks) r₁ Ds ks' r' hC hr₁ h
          · cases h
        · cases h
  theorem elabE_typed : ∀ (C : Ctx) (E : Exp) (x : ATy) (e : Tm), C.WK → elabE C E = some (x, e) →
      Good C x e
    | C, .var y, x, e, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, h⟩ := h
        cases h
        exact ret_good (find_typed hC hf).1 (find_typed hC hf).2
    | C, .lit k, x, e, _, h => by
        simp only [elabE] at h; cases h; exact ret_good (s := .int) trivial rfl
    | C, .true, x, e, _, h => by
        simp only [elabE] at h; cases h; exact ret_good (s := .bool) trivial rfl
    | C, .false, x, e, _, h => by
        simp only [elabE] at h; cases h; exact ret_good (s := .bool) trivial rfl
    | C, .ite z e₁ e₂ T, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i c y y₁ t₁ y₂ t₂ hz hT h₁ h₂
          split at h
          · rename_i c₁ c₂ hc₁ hc₂
            cases h
            have hy := elabT_wk C T _ hC hT
            have hC' : (C.push none (.str .nil)).WK := hC.push none (s := .str .nil) trivial
            obtain ⟨w₁, i₁⟩ := elabE_typed _ e₁ _ _ hC' h₁
            obtain ⟨w₂, i₂⟩ := elabE_typed _ e₂ _ _ hC' h₂
            have hb : ∀ {c' t' y'}, y'.WK C.kinds → subA C.kinds y' x = some c' →
                Tm.infer (C.push none (.str .nil)).tr t' = some y'.tr →
                Tm.infer C.tr (.lam .rnil (.app c' t')) = some (.arr .rnil x.tr) :=
              fun hw hc ht => Tm.infer_lam (Tm.infer_app (subA_typed _ _ _ _ _ hw hy hc) ht)
            have hv := Tm.infer_tapp (ts := [FTy.arr .rnil x.tr]) (find_typed hC hz).2 rfl
            exact ⟨hy, Tm.infer_app (Tm.infer_app (Tm.infer_app hv (hb w₁ hc₁ i₁)) (hb w₂ hc₂ i₂)) rfl⟩
          · cases h
        · cases h
    | C, .ty T, x, e, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, h⟩ := h
        cases h
        exact ret_good (s := .typ y) (elabT_wk C T y hC hT) rfl
    | C, .rcd Bs, x, e, hC, h => elabBs_typed C Bs x e hC (by simpa [elabE] using h)
    | C, .dot E l, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks r t he
          split at h
          · rename_i p s hac
            cases h
            obtain ⟨hw, ht⟩ := elabE_typed C E _ _ hC he
            refine ⟨Row.access_wk (r := r) hw hac, ?_⟩
            exact Tm.infer_unpack (C := (ATy.ex ks s).tr) (B := r.tr) ht
              (packVars_typed (infer_projs p (e := .var 0) (R := r.tr) rfl (Row.access_tr hac)))
          · cases h
        · cases h
    | C, .fn y T E, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          obtain ⟨⟨z, t⟩, he, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          have hs := elabT_wk C T _ hC hT
          obtain ⟨hw, ht⟩ := elabE_typed _ E _ _ ((hC.bind ks).push (some y) hs) he
          have hG : ((C.bind ks).push (some y) s).tr = s.tr :: shift ks.length C.tr := by
            rw [← Ctx.bind_tr]; rfl
          rw [hG] at ht
          exact ret_good (s := .fn ks s z) ⟨hs, hw⟩ (Tm.infer_tlam (Tm.infer_lam ht))
        · cases h
    | C, .app f y, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            cases h
            obtain ⟨wf, tyf⟩ := find_typed hC hf
            obtain ⟨wx, tyx⟩ := find_typed hC hx
            have hσ : (w.inst ks.length 0).WK (ks ++ C.kinds) C.kinds := (wits_wk wx hw).inst ks []
            have h1 := sub_typed _ _ _ _ C.tr wx (STy.wk_subst s hσ wf.1) hc
            rw [STy.tr_subst _ s wf.1] at h1
            have hv := Tm.infer_tapp (ts := w.trs ks) tyf (w.trs_length ks)
            have e0 : ∀ A : FTy, A = A.subst ((RowModules.Subst.shiftBy 0).lift ks.length) := by
              intro A
              conv => lhs; rw [← FTy.subst_var A]
              apply FTy.subst_ext; intro i
              simp only [RowModules.Subst.lift, RowModules.Subst.shiftBy]
              split
              · rfl
              · simp [RowModules.Ty.shift, RowModules.Ty.rename]; omega
            rw [e0 (.arr s.tr z.tr), inst_tr w ks C.kinds] at hv
            simp only [FTy.fsubst] at hv
            refine ⟨ATy.wk_subst z hσ wf.2, ?_⟩
            rw [ATy.tr_subst _ z wf.2]
            exact Tm.infer_app hv (Tm.infer_app h1 tyx)
          · cases h
        · cases h
    | C, .seal y T, x, e, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i s t z hy hT
          obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
          cases h
          obtain ⟨wy, tyy⟩ := find_typed hC hy
          have hz := elabT_wk C T _ hC hT
          exact ⟨hz, Tm.infer_app (subA_typed _ (.ex [] s) _ _ _ wy hz hc) (pack0_typed tyy)⟩
        · cases h
  theorem elabBs_typed : ∀ (C : Ctx) (Bs : Binds) (x : ATy) (e : Tm), C.WK →
      elabBs C Bs = some (x, e) → Good C x e
    | C, .nil, x, e, _, h => by
        simp only [elabBs] at h; cases h; exact ret_good (s := .str .nil) trivial rfl
    | C, .field l E Bs, x, e, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i ks s t he
          obtain ⟨hw, ht⟩ := elabE_typed C E _ _ hC he
          refine seqBs_good (S := s) (r := .cons l s .nil) (name := some l) ht ⟨hw, trivial⟩ (fun n G e' h' => ?_)
            (fun y t₂ h₂ => elabBs_typed _ Bs y t₂ ((hC.bind ks).push (some l) hw) h₂) h
          have := Tm.infer_rcons (l := l) h' (rfl : Tm.infer G .rnil = some .rnil)
          simpa [Row.rename, Row.tr, STy.tr_shift] using this
        · cases h
    | C, .incl E Bs, x, e, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i ks r t he
          obtain ⟨hw, ht⟩ := elabE_typed C E _ _ hC he
          refine seqBs_good (S := .str r) (name := none) ht hw (fun n G e' h' => ?_)
            (fun y t₂ h₂ => elabBs_typed _ Bs y t₂ ((hC.bind ks).push none hw) h₂) h
          simpa [STy.tr, Row.tr_shift] using h'
        · cases h
end

/-- **Elaborated programs are well-typed.** -/
theorem elab_typed {E : Exp} {x : ATy} {e : Tm} (h : elabE {} E = some (x, e)) :
    Tm.infer [] e = some x.tr :=
  (elabE_typed {} E x e (fun _ h => by cases h) h).2

/-- **Type safety**: whatever an accepted program reduces to is a value or can take a step, and still
has the program's type. -/
theorem Exp.safe {E : Exp} {x : ATy} {e e' : Tm} (h : elabE {} E = some (x, e)) (hs : Steps e e') :
    Tm.infer [] e' = some x.tr ∧ (Value e' ∨ ∃ e'', Step e' e'') :=
  RowModules.type_safety (elab_typed h) hs

end OneML
