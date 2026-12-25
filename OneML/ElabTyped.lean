import OneML.Source
import OneML.CoerceTyped

/-!
# OneML: elaborated programs are well-typed (theorem 1 of `docs/1ml.md`)

    elabE C E = some ⟨η, Ξ, e⟩   ⟹   Ξ is well-kinded  and  ⟦C⟧ ⊢ e : ⟦Ξ⟧

for every context whose types are well-kinded (`elabE_typed`). With the target's type safety, a program
that is accepted never gets stuck (`Exp.safe`).
-/

namespace OneML

open Fw (FTy FTys Tm Steps Value Step)
open Fw.FCtx (shift)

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

theorem packVars_typed {G : List FTy} {Γ : KCtx} {ks : List Kind} {e : Tm} {s : STy} (hs : s.WK (ks ++ Γ))
    (h : Tm.infer G e = some s.tr) : Tm.infer G (packVars ks e s) = some ((ATy.ex ks s).tr.shift ks.length) := by
  have := Tm.infer_pack (ts := varCons ks) (B := s.tr.rename (Fw.liftR ks.length (· + ks.length))) h
    (by rw [varCons_length]; exact (STy.vars_tr hs).symm)
  rw [varCons_length] at this
  exact this

theorem pack0_typed {G : List FTy} {Γ : KCtx} {e : Tm} {s : STy} (hs : s.WK Γ) (h : Tm.infer G e = some s.tr) :
    Tm.infer G (packVars [] e s) = some (ATy.ex [] s).tr := by
  rw [packVars_typed (ks := []) hs h]; exact congrArg some (FTy.shift_zero _)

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

theorem mem_params {ks : List Kind} {i : Nat} (h : i ∈ params ks) : ks[i]? = some (.ty 0) := by
  simpa using (List.mem_filter.mp h).2

/-- The kinds outside the hidden types are kept. -/
theorem liftSub_up {Γ : KCtx} {ks ks₂ ks' : List Kind} (hlen : ks'.length = ks₂.length) (i : Nat) (k : Kind)
    (hm : ¬ i < ks₂.length) (hi : (ks₂ ++ (ks ++ Γ))[i]? = some k) :
    (ks ++ (ks' ++ Γ))[if i < ks₂.length + ks.length then i - ks₂.length else i]? = some k := by
  rw [List.getElem?_append_right (by omega)] at hi
  by_cases hk : i < ks₂.length + ks.length
  · rw [ite_eq_left hk, List.getElem?_append_left (by omega)]
    rwa [List.getElem?_append_left (by omega)] at hi
  · rw [ite_eq_right hk, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    rw [List.getElem?_append_right (by omega)] at hi
    rw [← hi]; congr 1; omega

theorem liftSub_wk {Γ : KCtx} {ks ks₂ : List Kind} (t : STy) (hr : ks₂.any Kind.isRow = false) :
    (liftSub ks ks₂).WK (ks₂ ++ (ks ++ Γ)) (ks ++ ((liftPure ks ks₂ t).1 ++ Γ)) := by
  have hlen : ((liftPure ks ks₂ t).1).length = ks₂.length := by simp [liftPure]
  have up := liftSub_up (Γ := Γ) (ks := ks) hlen
  constructor
  · intro i n hi
    by_cases hm : i < ks₂.length
    · rw [List.getElem?_append_left hm] at hi
      simp only [liftSub, arityAt, hm, ite_true, hi]
      refine ⟨rfl, varArgs_small _, show STy.WK (tyKinds n ++ _) (.var _ (varArgs _)) from
        ⟨?_, varArgs_small _, varArgs_wk ?_⟩⟩
      · rw [varArgs_length, List.length_append, List.length_map, List.length_range,
          tyKinds_ge _ (by omega), List.getElem?_append_right (by omega),
          List.getElem?_append_left (by rw [hlen]; omega)]
        simp only [liftPure, List.getElem?_map, show i + ks.length + n - n - ks.length = i by omega, hi,
          Option.map_some]
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
          have hp := mem_params hp
          rw [tyKinds_ge _ (by omega), Nat.add_sub_cancel,
            List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]
          exact hp
        · exact tyKinds_lt _ (List.mem_range.mp hj)
    · have := up i _ hm hi
      simp only [liftSub, hm, ite_false]
      split
      · rename_i hk; rwa [ite_eq_left hk] at this
      · rename_i hk; rwa [ite_eq_right hk] at this
  · intro i L hi
    by_cases hm : i < ks₂.length
    · rw [List.getElem?_append_left hm] at hi
      have := List.any_eq_false.mp hr _ (List.mem_of_getElem? hi)
      exact absurd rfl this
    · have := up i _ hm hi
      simp only [liftSub, hm, ite_false]
      split
      · rename_i hk; rw [ite_eq_left hk] at this; exact ⟨L, this⟩
      · rename_i hk; rw [ite_eq_right hk] at this; exact ⟨L, this⟩

/-- Moving hidden types out of a pure function keeps its result well-kinded. -/
theorem liftPure_wk {Γ : KCtx} {ks ks₂ : List Kind} {t : STy} (hr : ks₂.any Kind.isRow = false)
    (h : t.WK (ks₂ ++ (ks ++ Γ))) : (liftPure ks ks₂ t).2.WK (ks ++ ((liftPure ks ks₂ t).1 ++ Γ)) :=
  STy.wk_subst t (liftSub_wk t hr) h

/-! ## Recursive types -/

theorem muK_param {n i : Nat} (h : i < n) (Γ : KCtx) : (muK n ++ Γ)[i]? = some (.ty 0) := by
  simp only [muK]
  rw [List.append_assoc, List.getElem?_append_left (by simpa using h)]; simp [h]

theorem muK_self (n : Nat) (Γ : KCtx) : (muK n ++ Γ)[n]? = some (.ty n) := by
  simp only [muK]
  rw [List.append_assoc, List.getElem?_append_right (by simp)]; simp

theorem curryArgs_length (n : Nat) : (curryArgs n).length = n := by simp [curryArgs, varArgs_length]

theorem curryArgs_wk (n : Nat) (Γ : KCtx) : (curryArgs n).WK (tyKinds n ++ Γ) :=
  varArgs_wk fun i hi => tyKinds_lt _ (by simpa using hi)

theorem curry_wk {Γ : KCtx} : ∀ (n : Nat) {s : STy}, s.WK (tyKinds n ++ Γ) → (curry n s).WK Γ
  | 0, _, h => h
  | n + 1, s, h => curry_wk n (s := .pfn [.ty 0] (tyVal 0) s) ⟨show (STy.var 0 .nil).WK _ from ⟨rfl, rfl, trivial⟩, h⟩

theorem recSelf_wk (n : Nat) (Γ : KCtx) : (recSelf n).WK (muK n ++ Γ) := by
  refine curry_wk n ⟨?_, varArgs_small _, curryArgs_wk n _⟩
  show (tyKinds n ++ (muK n ++ Γ))[n + n]? = some (.ty (curryArgs n).length)
  rw [tyKinds_ge _ (by omega), Nat.add_sub_cancel, muK_self, curryArgs_length]

theorem recBody_wk {Γ : KCtx} {n : Nat} {b : STy} (hm : b.small = true) (hb : b.WK (muK n ++ Γ)) :
    (recBody n b).WK (tyKinds n ++ Γ) := by
  refine ⟨⟨(STy.small_rename _ _).trans hm, ?_⟩, curryArgs_length n, varArgs_small _, curryArgs_wk n _⟩
  have := STy.wk_rename b (liftR_kinds (muK n) (shift_kinds (tyKinds n) Γ)) hb
  rwa [tyKinds_length] at this

theorem recOk_iff {Γ : KCtx} {n : Nat} {b : STy} : recOk Γ n b = true ↔
    b.small = true ∧ b.canon = b ∧ b.fine (muK n ++ Γ) = true := by
  simp only [recOk, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem recTy_wk {Γ : KCtx} {n : Nat} {b : STy} (h : recOk Γ n b = true) : (recTy n b).WK Γ := by
  obtain ⟨hm, -, hf⟩ := recOk_iff.mp h
  exact curry_wk n (recBody_wk hm (STy.wk_of_fine b hf))

theorem curry_typed : ∀ (n : Nat) {e : Tm} {s : STy}, (∀ G, Tm.infer G e = some s.tr) →
    ∀ G, Tm.infer G (curryTm n e) = some (curry n s).tr
  | 0, _, _, h => h
  | n + 1, _, s, h => curry_typed n (s := .pfn [.ty 0] (tyVal 0) s) fun _ => Tm.infer_tlam (Tm.infer_lam (h _))

theorem Ctx.params_kinds : ∀ (C : Ctx) (i : Nat) (ps : List String), (C.params i ps).kinds = C.kinds
  | _, _, [] => rfl
  | C, i, p :: ps => Ctx.params_kinds (C.push (some p) (tyVal i)) (i + 1) ps

/-- What holds of the parameters, and of the context without them, holds of the whole context. -/
theorem Ctx.params_all {P : STy → Prop} : ∀ {C : Ctx} (i : Nat) (ps : List String), (∀ e ∈ C.env, P e.sig) →
    (∀ j, i ≤ j → j < i + ps.length → P (tyVal j)) → ∀ e ∈ (C.params i ps).env, P e.sig
  | _, _, [], h, _ => h
  | C, i, p :: ps, h, hp => by
      refine Ctx.params_all (C := C.push (some p) (tyVal i)) (i + 1) ps (fun e he => ?_) (fun j h₁ h₂ =>
        hp j (by omega) (by simp only [List.length_cons]; omega))
      simp only [Ctx.push, List.mem_cons] at he
      rcases he with rfl | he
      · exact hp i (Nat.le_refl _) (by simp)
      · exact h e he

theorem Ctx.recCtx_kinds (C : Ctx) (t : String) (ps : List String) :
    (C.recCtx t ps).kinds = muK ps.length ++ C.kinds := Ctx.params_kinds _ _ _

theorem Ctx.recCtx_all {P : STy → Prop} {C : Ctx} {t : String} {ps : List String}
    (h : ∀ e ∈ (C.bind (muK ps.length)).env, P e.sig) (hs : P (recSelf ps.length))
    (hp : ∀ j, j < ps.length → P (tyVal j)) : ∀ e ∈ (C.recCtx t ps).env, P e.sig := by
  refine Ctx.params_all 0 ps (fun e he => ?_) (fun j _ hj => hp j (by omega))
  simp only [Ctx.push, List.mem_cons] at he
  rcases he with rfl | he
  · exact hs
  · exact h e he

theorem tyVal_wk {n i : Nat} (h : i < n) (Γ : KCtx) : (tyVal i).WK (muK n ++ Γ) := ⟨muK_param h Γ, rfl, trivial⟩

theorem Ctx.WK.recCtx {C : Ctx} (h : C.WK) (t : String) (ps : List String) : (C.recCtx t ps).WK := by
  unfold Ctx.WK; rw [Ctx.recCtx_kinds]
  exact Ctx.recCtx_all (h.bind (muK ps.length)) (recSelf_wk _ _) fun j hj => tyVal_wk hj _

theorem muW_wk {Γ : KCtx} {n : Nat} {b : STy} {as : STys} (h : (STy.mu n b as).WK Γ) : (muW n b as).WK Γ (muK n) := by
  obtain ⟨⟨hm, hb⟩, hl, hs, ha⟩ := h
  intro i k hi
  by_cases hlt : i < n
  · have := muK_param hlt []
    rw [List.append_nil, hi] at this; cases this
    simp only [muW, hlt, ite_true]
    exact ⟨trivial, STys.get_small i hs, STys.get_wk i ha⟩
  · have hle := (List.getElem?_eq_some_iff.mp hi).1
    rw [muK_length] at hle
    obtain rfl : i = n := by omega
    have := muK_self i []
    rw [List.append_nil, hi] at this; cases this
    simp only [muW, Nat.lt_irrefl, ite_false]
    refine ⟨trivial, by simp only [STy.small, STy.small_rename, hm, varArgs_small, Bool.and_self],
      ⟨(STy.small_rename _ _).trans hm, ?_⟩, by simp [varArgs_length], varArgs_small _,
      varArgs_wk fun j hj => tyKinds_lt _ (List.mem_range.mp hj)⟩
    have := STy.wk_rename b (liftR_kinds (muK i) (shift_kinds (tyKinds i) Γ)) hb
    rwa [tyKinds_length] at this

theorem unfold_wk {Γ : KCtx} {n : Nat} {b : STy} {as : STys} (h : (STy.mu n b as).WK Γ) : (STy.unfold n b as).WK Γ :=
  STy.wk_subst b ((muW_wk h).inst (Γ := Γ) []) h.1.2

theorem unfold_small {Γ : KCtx} {n : Nat} {b : STy} {as : STys} (h : (STy.mu n b as).WK Γ) :
    (STy.unfold n b as).small = true := STy.small_subst b ((muW_wk h).inst (Γ := Γ) []) h.1.2 h.1.1

theorem varArgs_tr_vars : ∀ (n k : Nat), (varArgs (List.range' k n)).tr = FTys.vars k n
  | 0, _ => rfl
  | n + 1, k => by
      rw [List.range'_succ]
      show FTys.cons (.var k .nil) (varArgs (List.range' (k + 1) n)).tr = _
      rw [varArgs_tr_vars n (k + 1)]; rfl

theorem muW_trs (n : Nat) (b : STy) (as : STys) : (muW n b as).trs (muK n) = Fw.muCons n b.tr as.tr := by
  simp only [Wits.trs, Fw.muCons, muK_length, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have hlt := List.mem_range.mp hi
    have := muK_param hlt []
    rw [List.append_nil] at this
    simp only [this, muW, hlt, ite_true, Con.tr, STys.tr_get]
  · have := muK_self n []
    rw [List.append_nil] at this
    simp only [this, muW, Nat.lt_irrefl, ite_false, Con.tr, STy.tr, STy.tr_rename, Fw.muCon, muK_length,
      List.range_eq_range', varArgs_tr_vars]
    rfl

theorem unfold_tr {Γ : KCtx} {n : Nat} {b : STy} {as : STys} (h : (STy.mu n b as).WK Γ) :
    (STy.unfold n b as).tr = .unfold n b.tr as.tr := by
  have := STy.inst_tr (ks' := []) (Γ := Γ) (muW_wk h) h.1.2
  rw [muW_trs, muK_length] at this
  rw [show b.tr.rename (Fw.liftR (n + 1) (· + ([] : List Kind).length)) = b.tr from
    (FTy.rename_ext (g := id) (fun i => by simp only [Fw.liftR, List.length_nil, id]; split <;> omega) _).trans
      (FTy.rename_id _)] at this
  rw [STy.unfold, FTy.unfold, this, muK_length]; rfl

/-! ## Sums -/

theorem handlers_wk {Γ : KCtx} {y : ATy} (hy : y.WK Γ) : ∀ {r : Row}, r.WK Γ → (r.handlers y).WK Γ
  | .nil, _ => trivial
  | .cons _ _ r, h => ⟨⟨h.1, hy⟩, handlers_wk hy (r := r) h.2⟩
  | .tail _, _ => trivial

theorem handlers_tr (y : ATy) : ∀ {r : Row}, r.closed = true → (r.handlers y).tr = r.tr.handlers y.tr
  | .nil, _ => rfl
  | .cons l s r, h => by
      simp only [Row.handlers, Row.tr, FTy.handlers, STy.tr, List.length_nil, handlers_tr y (r := r) h]
  | .tail _, h => by cases h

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
def Good (C : Ctx) (r : Res) : Prop := r.ty.WK C.kinds ∧ Tm.infer C.tr r.tm = some r.ty.tr

theorem ret_good {C : Ctx} {s : STy} {e : Tm} (hs : s.WK C.kinds) (he : Tm.infer C.tr e = some s.tr) :
    Good C (ret s e) := ⟨hs, pack0_typed hs he⟩

theorem seqBs_good {C : Ctx} {η : Bool} {ks : List Kind} {r : Row} {mk : Tm → Tm} {t : Tm} {S : STy}
    {name : Option String} {later : Option Res} {x : Res}
    (ht : Tm.infer C.tr t = some (ATy.ex ks S).tr) (hr : r.WK (ks ++ C.kinds))
    (hmk : ∀ n G e, Tm.infer G e = some (S.tr.shift n) →
      Tm.infer G (mk e) = some (r.rename (· + n)).tr)
    (hl : ∀ y, later = some y → Good ((C.bind ks).push name S) y)
    (h : seqBs C η ks r mk t later = some x) : Good C x := by
  unfold seqBs at h
  split at h
  · rename_i η₂ ks₂ r₂ t₂
    dsimp only at h
    split at h
    · rename_i r' hsr
      split at h
      · rename_i b hb
        cases h
        obtain ⟨hw₂, ht₂⟩ := hl _ rfl
        have hw₂ : r₂.WK (ks₂ ++ (ks ++ C.kinds)) := hw₂
        have hr₁ : (r.rename (· + ks₂.length)).WK (ks₂ ++ (ks ++ C.kinds)) := Row.wk_shift ks₂ hr
        rw [List.append_assoc] at hsr
        have hw' := seqRow_wk hr₁ hw₂ hsr
        have hw : (STy.str r').WK ((ks₂ ++ ks) ++ C.kinds) := by rw [List.append_assoc]; exact hw'
        refine ⟨hw, ?_⟩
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
        have hp := packVars_typed hw hb'
        rw [List.length_append, Nat.add_comm, ← FTy.shift_shift] at hp
        exact Tm.infer_unpack ht (Tm.infer_unpack ht₂ hp)
      · cases h
    · cases h
  · cases h

mutual
  theorem elabT_wk : ∀ (C : Ctx) (T : Ty) (x : ATy), C.WK → elabT C T = some x → x.WK C.kinds
    | C, .path e, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i y t he; cases h
          exact (elabE_typed C e _ hC he).1
        · cases h
    | C, .int, x, _, h => by simp only [elabT] at h; cases h; trivial
    | C, .bool, x, _, h => by simp only [elabT] at h; cases h; trivial
    | C, .type, x, _, h => by simp only [elabT] at h; cases h; exact ⟨rfl, rfl, trivial⟩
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
            · rename_i r' t he
              split at h
              · cases h
                have hr' : (STy.str r').WK (ks ++ C.kinds) :=
                  (elabE_typed _ e _ ((hC.bind ks).push none (s := .str r) hr) he).1
                obtain ⟨f₁, -⟩ := (Row.wk_iff _ r).mp hr
                obtain ⟨f₂, t₂⟩ := (Row.wk_iff _ r').mp hr'
                refine Row.ofFlat_wk (fun f hf => ?_) t₂
                rcases List.mem_append.mp hf with hf | hf
                · exact f₁ f hf
                · exact f₂ f (List.mem_filter.mp hf).1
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
    | C, .pfn y T₁ T₂, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          split at h
          · rename_i ks₂ t h₂
            split at h
            · cases h
            · rename_i hrow
              cases h
              have hs := elabT_wk C T₁ _ hC h₁
              have ht := elabT_wk _ T₂ _ ((hC.bind ks).push (some y) hs) h₂
              have hlen : ((liftPure ks ks₂ t).1).length = ks₂.length := by simp [liftPure]
              refine ⟨?_, liftPure_wk (by simpa using hrow) ht⟩
              have := STy.wk_rename s (liftR_kinds ks (shift_kinds (liftPure ks ks₂ t).1 C.kinds)) hs
              rwa [hlen] at this
          · cases h
        · cases h
    | C, .eqTy T, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact elabT_wk C T y hC hT
    | C, .eqAnn e T, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i s₁ t ks s he hT
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact STy.wk_subst s ((choose_wk hw).inst (Γ := C.kinds) []) (elabT_wk C T _ hC hT)
          · cases h
        · cases h
    | C, .sum Ds, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i r hD
          split at h
          · rename_i hc; cases h; exact ⟨hc, elabDs_wk C [] .nil Ds [] r hC trivial hD⟩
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
  theorem elabE_typed : ∀ (C : Ctx) (E : Exp) (x : Res), C.WK → elabE C E = some x → Good C x
    | C, .var y, x, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, rfl⟩ := h
        exact ret_good (find_typed hC hf).1 (find_typed hC hf).2
    | C, .lit k, x, _, h => by
        simp only [elabE] at h; cases h; exact ret_good (s := .int) trivial rfl
    | C, .true, x, _, h => by
        simp only [elabE] at h; cases h; exact ret_good (s := .bool) trivial rfl
    | C, .false, x, _, h => by
        simp only [elabE] at h; cases h; exact ret_good (s := .bool) trivial rfl
    | C, .ite z e₁ e₂ T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i c y r₁ r₂ hz hT h₁ h₂
          split at h
          · rename_i c₁ c₂ hc₁ hc₂
            cases h
            have hy := elabT_wk C T _ hC hT
            have hC' : (C.push none (.str .nil)).WK := hC.push none (s := .str .nil) trivial
            obtain ⟨w₁, i₁⟩ := elabE_typed _ e₁ _ hC' h₁
            obtain ⟨w₂, i₂⟩ := elabE_typed _ e₂ _ hC' h₂
            have hb : ∀ {c' t' y'}, y'.WK C.kinds → subA C.kinds y' y = some c' →
                Tm.infer (C.push none (.str .nil)).tr t' = some y'.tr →
                Tm.infer C.tr (.lam .rnil (.app c' t')) = some (.arr .rnil y.tr) :=
              fun hw hc ht => Tm.infer_lam (Tm.infer_app (subA_typed _ _ _ _ _ hw hy hc) ht)
            have hv := Tm.infer_tapp (ts := [⟨0, FTy.arr .rnil y.tr⟩]) (find_typed hC hz).2 rfl
            have hv : Tm.infer C.tr (.tapp c [⟨0, .arr .rnil y.tr⟩]) =
                some (.arr (.arr .rnil y.tr) (.arr (.arr .rnil y.tr) (.arr .rnil y.tr))) := by
              rw [hv]
              simp [FTy.subst, Fw.FSub.inst, FTy.gs_argG_zero]
            exact ⟨hy, Tm.infer_app (Tm.infer_app (Tm.infer_app hv (hb w₁ hc₁ i₁)) (hb w₂ hc₂ i₂)) rfl⟩
          · cases h
        · cases h
    | C, .ty T, x, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact ret_good (s := .typ y) (elabT_wk C T y hC hT) rfl
    | C, .rcd Bs, x, hC, h => elabBs_typed C Bs x hC (by simpa [elabE] using h)
    | C, .dot E l, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i η ks r t he
          split at h
          · rename_i p s hac
            cases h
            obtain ⟨hw, ht⟩ := elabE_typed C E _ hC he
            have hs := Row.access_wk (r := r) hw hac
            refine ⟨hs, ?_⟩
            exact Tm.infer_unpack (C := (ATy.ex ks s).tr) (B := r.tr) ht
              (packVars_typed hs (infer_projs p (e := .var 0) (R := r.tr) rfl (Row.access_tr hac)))
          · cases h
        · cases h
    | C, .fn y T E, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          have hs := elabT_wk C T _ hC hT
          have hC' := (hC.bind ks).push (some y) hs
          have hG : ((C.bind ks).push (some y) s).tr = s.tr :: shift ks.length C.tr := by
            rw [← Ctx.bind_tr]; rfl
          split at h
          · rename_i s' t he
            cases h
            obtain ⟨hw, ht⟩ := elabE_typed _ E _ hC' he
            rw [hG] at ht
            refine ret_good (s := .pfn ks s s') ⟨hs, hw⟩ (Tm.infer_tlam (Tm.infer_lam ?_))
            exact Tm.infer_unpack (n := 0) (B := s'.tr) ht (by rw [FTy.shift_zero]; rfl)
          · rename_i z t _ he
            cases h
            obtain ⟨hw, ht⟩ := elabE_typed _ E _ hC' he
            rw [hG] at ht
            exact ret_good (s := .fn ks s z) ⟨hs, hw⟩ (Tm.infer_tlam (Tm.infer_lam ht))
          · cases h
        · cases h
    | C, .app f y, x, hC, h => by
        simp only [elabE] at h
        have key : ∀ {ks : List Kind} {s s' : STy} {B : FTy} {tf tx c : Tm} {w : Wits},
            s.WK (ks ++ C.kinds) → s'.WK C.kinds → w.WK C.kinds ks →
            Tm.infer C.tr tf = some (.all ks.length (.arr s.tr B)) → Tm.infer C.tr tx = some s'.tr →
            sub C.kinds s' (s.subst (w.inst ks.length 0)) = some c →
            Tm.infer C.tr (.app (.tapp tf (w.trs ks)) (.app c tx)) =
              some ((B.rename (Fw.liftR ks.length (· + 0))).subst (Fw.FSub.inst ks.length (w.trs ks))) := by
          intro ks s s' B tf tx c w hs hs' hw hf hx hc
          have h1 := sub_typed _ _ _ _ C.tr hs' (STy.wk_subst s (hw.inst (Γ := C.kinds) []) hs) hc
          have hf' : Tm.infer C.tr tf =
              some (.all ks.length ((FTy.arr s.tr B).rename (Fw.liftR ks.length (· + 0)))) := by
            rw [hf]; exact congrArg some (FTy.shift_zero _).symm
          have hv := Tm.infer_tapp hf' (w.trs_length ks)
          simp only [FTy.rename, FTy.subst] at hv
          rw [show (s.tr.rename (Fw.liftR ks.length (· + 0))).subst _ = _ from
            STy.inst_tr (ks' := []) (Γ := C.kinds) hw hs] at hv
          exact Tm.infer_app hv (Tm.infer_app h1 hx)
        split at h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨wf, tyf⟩ := find_typed hC hf
            obtain ⟨wx, tyx⟩ := find_typed hC hx
            have hσ := choose_wk hw
            refine ⟨ATy.wk_subst z (hσ.inst (Γ := C.kinds) []) wf.2, ?_⟩
            exact (key wf.1 wx hσ tyf tyx hc).trans (congrArg some (ATy.inst_tr (ks' := []) hσ wf.2))
          · cases h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨wf, tyf⟩ := find_typed hC hf
            obtain ⟨wx, tyx⟩ := find_typed hC hx
            have hσ := choose_wk hw
            refine ret_good (STy.wk_subst z (hσ.inst (Γ := C.kinds) []) wf.2) ?_
            exact (key wf.1 wx hσ tyf tyx hc).trans (congrArg some (STy.inst_tr (ks' := []) hσ wf.2))
          · cases h
        · cases h
    | C, .seal y T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i s t z hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨wy, tyy⟩ := find_typed hC hy
          have hz := elabT_wk C T _ hC hT
          exact ⟨hz, Tm.infer_app (subA_typed _ (.ex [] s) _ _ _ wy hz hc) (pack0_typed wy tyy)⟩
        · cases h
    | C, .rec_ t ps T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · split at h
          · rename_i hok
            cases h
            exact ret_good (recTy_wk hok) (curry_typed _ (s := .typ (.ex [] (recBody _ _))) (fun _ => rfl) _)
          · cases h
        · cases h
    | C, .roll y T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i s t n b as hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨wy, tyy⟩ := find_typed hC hy
          have hz : (STy.mu n b as).WK C.kinds := elabT_wk C T _ hC hT
          refine ret_good hz (Tm.infer_roll ?_)
          rw [← unfold_tr hz]
          exact Tm.infer_app (sub_typed _ _ _ _ _ wy (unfold_wk hz) hc) tyy
        · cases h
    | C, .unroll y, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i n b as t hy
          cases h
          obtain ⟨wy, tyy⟩ := find_typed hC hy
          refine ret_good (unfold_wk wy) ?_
          rw [unfold_tr wy]; exact Tm.infer_unroll tyy
        · cases h
    | C, .inj l y T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i s t r hy hT
          split at h
          · rename_i p s' hac
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨wy, tyy⟩ := find_typed hC hy
            have hz : (STy.sum r).WK C.kinds := elabT_wk C T _ hC hT
            have hl := Row.access_tr hac
            rw [Row.access_closed hz.1 hac] at hl
            have hl : r.tr.lookup l = some s'.tr := by
              cases h₀ : r.tr.lookup l <;> simp [lookups, h₀] at hl ⊢; exact hl
            exact ret_good hz (Tm.infer_inj (Tm.infer_app (sub_typed _ _ _ _ _ wy (Row.access_wk hz.2 hac) hc) tyy) hl
              (Row.closed_tr hz.1))
          · cases h
        · cases h
    | C, .case_ y k T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i r tx s th z hy hk hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨wy, tyy⟩ := find_typed hC hy
          obtain ⟨wk, tyk⟩ := find_typed hC hk
          have hz := elabT_wk C T _ hC hT
          refine ⟨hz, Tm.infer_case (r := r.tr) tyy ?_ (Row.closed_tr wy.1)⟩
          rw [← handlers_tr z wy.1]
          exact Tm.infer_app (sub_typed _ s (.str _) _ _ wk (handlers_wk hz wy.2) hc) tyk
        · cases h
    | C, .fix f y T U E, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          have hs := elabT_wk C T _ hC hT
          split at h
          · rename_i z hU
            have hz : z.WK (ks ++ C.kinds) := elabT_wk _ U _ ((hC.bind ks).push (some y) hs) hU
            have hS : (STy.fn ks s z).WK C.kinds := ⟨hs, hz⟩
            split at h
            · rename_i r he
              obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨hw, ht⟩ := elabE_typed _ E _ (((hC.push (some f) hS).bind ks).push (some y) hs) he
              have hG : (((C.push (some f) (.fn ks s z)).bind ks).push (some y) s).tr =
                  s.tr :: shift ks.length ((STy.fn ks s z).tr :: C.tr) := by
                rw [show (STy.fn ks s z).tr :: C.tr = (C.push (some f) (.fn ks s z)).tr from rfl, ← Ctx.bind_tr]; rfl
              rw [hG] at ht
              exact ret_good hS (Tm.infer_fix (Tm.infer_tlam (Tm.infer_lam
                (Tm.infer_app (subA_typed _ _ _ _ _ hw hz hc) ht))))
            · cases h
          · cases h
        · cases h
  theorem elabBs_typed : ∀ (C : Ctx) (Bs : Binds) (x : Res), C.WK → elabBs C Bs = some x → Good C x
    | C, .nil, x, _, h => by
        simp only [elabBs] at h; cases h; exact ret_good (s := .str .nil) trivial rfl
    | C, .field l E Bs, x, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i η ks s t he
          obtain ⟨hw, ht⟩ := elabE_typed C E _ hC he
          refine seqBs_good (S := s) (r := .cons l s .nil) (name := some l) ht ⟨hw, trivial⟩ (fun n G e' h' => ?_)
            (fun y h₂ => elabBs_typed _ Bs y ((hC.bind ks).push (some l) hw) h₂) h
          have := Tm.infer_rcons (l := l) h' (rfl : Tm.infer G .rnil = some .rnil)
          simpa [Row.rename, Row.tr, STy.tr_shift] using this
        · cases h
    | C, .incl E Bs, x, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i η ks r t he
          obtain ⟨hw, ht⟩ := elabE_typed C E _ hC he
          refine seqBs_good (S := .str r) (name := none) ht hw (fun n G e' h' => ?_)
            (fun y h₂ => elabBs_typed _ Bs y ((hC.bind ks).push none hw) h₂) h
          simpa [STy.tr, Row.tr_shift] using h'
        · cases h
end

/-- **Elaborated programs are well-typed.** -/
theorem elab_typed {E : Exp} {x : Res} (h : elabE {} E = some x) : Tm.infer [] x.tm = some x.ty.tr :=
  (elabE_typed {} E x (fun _ h => by cases h) h).2

/-- **Type safety**: whatever an accepted program reduces to is a value or can take a step, and still
has the program's type. -/
theorem Exp.safe {E : Exp} {x : Res} {e' : Tm} (h : elabE {} E = some x) (hs : Steps x.tm e') :
    Tm.infer [] e' = some x.ty.tr ∧ (Value e' ∨ ∃ e'', Step e' e'') :=
  Fw.type_safety (elab_typed h) hs

end OneML
