import OneML.Stable

/-!
# OneML: elaboration gives well-formed types

`elabE_wf`; with `elabE_typed` (kinds), every type the elaborator produces is `Fine`. So the theorems about
well-formed types apply to all types of a program.
-/

namespace OneML

open Fw (Tm)

theorem Row.access_wf {Γ : KCtx} {l : Label} {r : Row} {p : List Label} {s : STy} (hr : r.WF Γ)
    (h : r.access l = some (p, s)) : s.WF Γ := (Row.wf_iff Γ r).mp hr _ (Row.access_mem h)

theorem nodup_filter_labels {fs : List (Label × STy)} (p : Label × STy → Bool)
    (h : (fs.map Prod.fst).Nodup) : ((fs.filter p).map Prod.fst).Nodup :=
  (List.Sublist.map _ List.filter_sublist).nodup h

theorem mem_filter_labels {fs : List (Label × STy)} {p : Label × STy → Bool} {l : Label}
    (h : l ∈ (fs.filter p).map Prod.fst) : l ∈ fs.map Prod.fst := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (List.mem_filter.mp hf).1

def Ctx.Fine (C : Ctx) : Prop := ∀ e ∈ C.env, e.sig.Fine C.kinds

theorem Ctx.Fine.wk {C : Ctx} (h : C.Fine) : C.WK := fun e he => (h e he).1

theorem Ctx.Fine.bind {C : Ctx} (h : C.Fine) (ks : List Kind) : (C.bind ks).Fine := by
  intro e he
  simp only [Ctx.bind, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact (h e' he').shift ks

theorem Ctx.Fine.push {C : Ctx} (h : C.Fine) (x : Option String) {s : STy} (hs : s.Fine C.kinds) :
    (C.push x s).Fine := by
  intro e he
  simp only [Ctx.push, List.mem_cons] at he
  rcases he with rfl | he
  · exact hs
  · exact h e he

theorem find_wf (x : String) (Γ : KCtx) : ∀ (E : List Entry) (k : Nat) (s : STy) (t : Tm),
    (∀ e ∈ E, e.sig.WF Γ) → findVar x E k = some (s, t) → s.WF Γ
  | [], _, _, _, _, h => by simp [findVar] at h
  | e :: E, k, s, t, hE, h => by
      have he := hE e (List.mem_cons_self ..)
      have hrec := find_wf x Γ E (k + 1) s t fun e' h => hE e' (List.mem_cons_of_mem _ h)
      simp only [findVar] at h
      split at h
      · split at h
        · cases h; exact he
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i p c hac
            cases h; rw [hr] at he; exact Row.access_wf he.2 hac
          · exact hrec h
        · exact hrec h

theorem find_fine {C : Ctx} {x : String} {s : STy} {t : Tm} (hC : C.Fine)
    (h : findVar x C.env 0 = some (s, t)) : s.Fine C.kinds :=
  ⟨(find_typed hC.wk h).1, find_wf x C.kinds C.env 0 s t (fun e he => (hC e he).2) h⟩

/-- Labels distinct, and a rest that contains none of them; `•` is not excluded. -/
def Row.Pre (Γ : KCtx) (r : Row) : Prop := r.labels.Nodup ∧ ∀ j, r.rest = some j → Γ.Lacks j r.labels

theorem Row.Ok.pre {Γ : KCtx} {r : Row} (h : r.Ok Γ) : r.Pre Γ := ⟨h.1, h.2.2⟩

theorem Row.one_pre (Γ : KCtx) (l : Label) (s : STy) : (Row.cons l s .nil).Pre Γ :=
  ⟨by simp [Row.labels, Row.fields], fun j hj => by simp [Row.rest] at hj⟩

theorem Row.Pre.shift {Γ : KCtx} (ks : List Kind) {r : Row} (h : r.Pre Γ) :
    (r.rename (· + ks.length)).Pre (ks ++ Γ) := by
  refine ⟨by rw [Row.rename_labels]; exact h.1, fun j hj => ?_⟩
  rw [Row.rename_rest, Option.map_eq_some_iff] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  rw [Row.rename_labels]; exact (h.2 i hi).rename (shift_kinds ks Γ)

theorem KCtx.Lacks.append {Γ : KCtx} {j : Nat} {L M N : List Label} (h₁ : Γ.Lacks j L) (h₂ : Γ.Lacks j M)
    (h : ∀ l ∈ N, l ∈ L ∨ l ∈ M) : Γ.Lacks j N := by
  obtain ⟨K, hK, hk⟩ := h₁; obtain ⟨K', hK', hk'⟩ := h₂
  rw [hK] at hK'; cases hK'
  exact ⟨K, hK, fun l hl => (h l hl).elim (hk l) (hk' l)⟩

/-- `{r₁; r₂}` is well-formed when both sides are. -/
theorem seqRow_wf {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (p₁ : r₁.Pre Γ) (w₁ : r₁.WF Γ) (p₂ : r₂.Pre Γ)
    (w₂ : r₂.WF Γ) (h : seqRow Γ ovr r₁ r₂ = some r) : (STy.str r).WF Γ := by
  have hf : ∀ f ∈ r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields, f.2.WF Γ := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (Row.wf_iff Γ r₁).mp w₁ f (List.mem_filter.mp hf).1
    · exact (Row.wf_iff Γ r₂).mp w₂ f hf
  have hn : ((r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nodup_filter_labels _ p₁.1, p₂.1, fun a ha b hb hab => ?_⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
    have := (List.mem_filter.mp hf).2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this (hab ▸ hb)
  have hm : ∀ l ∈ (r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields).map Prod.fst,
      l ∈ r₁.labels ∨ l ∈ r₂.labels := by
    intro l hl
    rw [List.map_append, List.mem_append] at hl
    exact hl.elim (fun h => .inl (mem_filter_labels h)) .inr
  simp only [seqRow] at h
  split at h
  · rename_i hc
    have hb : restLabel ∉ (r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields).map Prod.fst := by
      intro hl
      have := hm _ hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        List.mem_append] at hc
      exact hc.2 this
    have mk : ∀ t, (∀ j, t = some j → Γ.Lacks j
        ((r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields).map Prod.fst)) →
        (STy.str (.ofFlat (r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields) t)).WF Γ :=
      fun t ht => ⟨⟨by rw [Row.ofFlat_labels]; exact hn, by rw [Row.ofFlat_labels]; exact hb,
        by rw [Row.ofFlat_labels, Row.ofFlat_rest]; exact ht⟩, Row.ofFlat_wf hf⟩
    split at h
    · cases h; exact mk none (fun j hj => by cases hj)
    · rename_i j e₁ _
      split at h
      · rename_i hl
        cases h
        exact mk (some j) (fun i hi => by cases hi; exact (p₁.2 j e₁).append (KCtx.lacksB_iff.mp hl) hm)
      · cases h
    · rename_i j _ e₂
      split at h
      · rename_i hl
        cases h
        refine mk (some j) (fun i hi => by
          cases hi
          refine (KCtx.lacksB_iff.mp hl).append (p₂.2 j e₂) (fun l hl => ?_)
          rw [List.map_append, List.mem_append] at hl; exact hl)
      · cases h
    · cases h
  · cases h

theorem Row.nil_wf (Γ : KCtx) : (STy.str .nil).WF Γ :=
  ⟨⟨by simp [Row.labels, Row.fields], by simp [Row.labels, Row.fields], fun j hj => by simp [Row.rest] at hj⟩,
    trivial⟩

theorem seqBs_wf {C : Ctx} {η : Bool} {ks : List Kind} {r : Row} {mk : Tm → Tm} {t : Tm} {later : Option Res}
    {x : Res} (p : r.Pre (ks ++ C.kinds)) (w : r.WF (ks ++ C.kinds))
    (hl : ∀ y, later = some y → y.ty.WF (ks ++ C.kinds)) (h : seqBs C η ks r mk t later = some x) :
    x.ty.WF C.kinds := by
  unfold seqBs at h
  split at h
  · rename_i η₂ ks₂ r₂ t₂
    dsimp only at h
    split at h
    · rename_i r' hsr
      split at h
      · cases h
        have hw₂ : (STy.str r₂).WF (ks₂ ++ (ks ++ C.kinds)) := hl _ rfl
        rw [List.append_assoc] at hsr
        have := seqRow_wf (p.shift ks₂) (Row.wf_rename r (shift_kinds ks₂ _) w) hw₂.1.pre hw₂.2 hsr
        show (STy.str r').WF ((ks₂ ++ ks) ++ C.kinds)
        rw [List.append_assoc]; exact this
      · cases h
    · cases h
  · cases h

/-- Moving hidden types out of a pure function keeps its result well-formed. -/
theorem liftSub_valid {Γ : KCtx} {ks ks₂ : List Kind} (t : STy) (hr : ks₂.any Kind.isRow = false) :
    (liftSub ks ks₂).Valid (ks₂ ++ (ks ++ Γ)) (ks ++ ((liftPure ks ks₂ t).1 ++ Γ)) where
  wk := liftSub_wk t hr
  con i n c _ hc := by
    simp only [liftSub] at hc
    split at hc
    · cases hc
      refine ⟨?_, varArgs_canon _, varArgs_wf _ _⟩
      simp only [STy.canon, varArgs_canon]
    · split at hc <;> cases hc
  row i L hi := by
    by_cases hm : i < ks₂.length
    · rw [List.getElem?_append_left hm] at hi
      exact absurd rfl (List.any_eq_false.mp hr _ (List.mem_of_getElem? hi))
    · have := liftSub_up (ks' := (liftPure ks ks₂ t).1) (by simp [liftPure]) i _ hm hi
      simp only [liftSub, hm, ite_false]
      split
      · rename_i hk; rw [ite_eq_left hk] at this; exact Tail.var_fits this
      · rename_i hk; rw [ite_eq_right hk] at this; exact Tail.var_fits this

/-! ## Recursive types -/

theorem curry_wf {Γ : KCtx} : ∀ (n : Nat) {s : STy}, s.WF (tyKinds n ++ Γ) → (curry n s).WF Γ
  | 0, _, h => h
  | n + 1, s, h => curry_wf n ⟨⟨rfl, trivial⟩, h⟩

theorem recSelf_wf (n : Nat) (Γ : KCtx) : (recSelf n).WF Γ :=
  curry_wf n (s := .typ (.ex [] _)) ⟨varArgs_canon _, varArgs_wf _ _⟩

theorem recTy_wf {Γ : KCtx} {n : Nat} {b : STy} (h : recOk Γ n b = true) : (recTy n b).WF Γ := by
  obtain ⟨hm, hc, hf⟩ := recOk_iff.mp h
  have := STy.wf_rename b (liftR_kinds (muK n) (shift_kinds (tyKinds n) Γ)) ((STy.fine_iff b).mp hf).2
  rw [tyKinds_length] at this
  exact curry_wf n (s := .typ (.ex [] _)) ⟨by rw [STy.canon_rename, hc], this, varArgs_canon _, varArgs_wf _ _⟩

theorem Ctx.Fine.recCtx {C : Ctx} (h : C.Fine) (t : String) (ps : List String) : (C.recCtx t ps).Fine := by
  unfold Ctx.Fine; rw [Ctx.recCtx_kinds]
  exact Ctx.recCtx_all (P := STy.Fine _) (h.bind (muK ps.length)) ⟨recSelf_wk _ _, recSelf_wf _ _⟩
    fun j hj => ⟨tyVal_wk hj _, rfl, trivial⟩

theorem muW_valid {Γ : KCtx} {n : Nat} {b : STy} {as : STys} (h : (STy.mu n b as).Fine Γ) :
    (muW n b as).Valid Γ (muK n) := by
  intro i k hi
  have hk := muW_wk h.1 i k hi
  obtain ⟨hcb, hwb, hca, hwa⟩ := h.2
  by_cases hlt : i < n
  · have := muK_param hlt []
    rw [List.append_nil, hi] at this; cases this
    obtain ⟨c, w⟩ := STys.get_wf i hca hwa
    refine ⟨hk.1, hk.2, ?_⟩
    simp only [muW, hlt, ite_true]
    exact ⟨c, w⟩
  · have hle := (List.getElem?_eq_some_iff.mp hi).1
    rw [muK_length] at hle
    obtain rfl : i = n := by omega
    have := muK_self i []
    rw [List.append_nil, hi] at this; cases this
    refine ⟨hk.1, hk.2, ?_⟩
    have := STy.wf_rename b (liftR_kinds (muK i) (shift_kinds (tyKinds i) Γ)) hwb
    rw [tyKinds_length] at this
    simp only [muW, Nat.lt_irrefl, ite_false]
    exact ⟨by simp only [STy.canon, STy.canon_rename, hcb, varArgs_canon],
      by rw [STy.canon_rename, hcb], this, varArgs_canon _, varArgs_wf _ _⟩

theorem unfold_fine {Γ : KCtx} {n : Nat} {b : STy} {as : STys} (h : (STy.mu n b as).Fine Γ) :
    (STy.unfold n b as).Fine Γ := STy.Fine.subst ((muW_valid h).inst (Γ := Γ) []) ⟨h.1.1.2, h.2.2.1⟩

/-! ## Sums -/

theorem handlers_labels (y : ATy) : ∀ {r : Row}, r.closed = true → (r.handlers y).labels = r.labels
  | .nil, _ => rfl
  | .cons l s r, h => by
      have := handlers_labels y (r := r) h
      simp only [Row.labels] at this
      simp only [Row.handlers, Row.labels, Row.fields, List.map_cons, this]
  | .tail _, h => by cases h

theorem handlers_rest (y : ATy) : ∀ (r : Row), (r.handlers y).rest = none
  | .nil => rfl
  | .cons _ _ r => handlers_rest y r
  | .tail _ => rfl

theorem handlers_wf' {Γ : KCtx} {y : ATy} (hy : y.WF Γ) : ∀ {r : Row}, r.WF Γ → (r.handlers y).WF Γ
  | .nil, _ => trivial
  | .cons _ _ r, h => ⟨⟨h.1, hy⟩, handlers_wf' hy (r := r) h.2⟩
  | .tail _, _ => trivial

theorem handlers_fine {Γ : KCtx} {y : ATy} {r : Row} (hy : y.Fine Γ) (h : (STy.sum r).Fine Γ) :
    (STy.str (r.handlers y)).Fine Γ := by
  refine ⟨handlers_wk hy.1 h.1.2, ⟨?_, ?_, fun j hj => ?_⟩, handlers_wf' hy.2 h.2.2⟩
  · rw [handlers_labels y h.1.1]; exact h.2.1.1
  · rw [handlers_labels y h.1.1]; exact h.2.1.2.1
  · rw [handlers_rest] at hj; cases hj

mutual
  theorem elabT_wf : ∀ (C : Ctx) (T : Ty) (x : ATy), C.Fine → elabT C T = some x → x.WF C.kinds
    | C, .path e, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i he; cases h; exact elabE_wf C e _ hC he
        · cases h
    | C, .int, x, _, h => by simp only [elabT] at h; cases h; trivial
    | C, .bool, x, _, h => by simp only [elabT] at h; cases h; trivial
    | C, .type, x, _, h => by simp only [elabT] at h; cases h; exact ⟨rfl, trivial⟩
    | C, .rcd Ds, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨⟨ks, r⟩, hD, h⟩ := h
        cases h; exact elabDs_wf C [] .nil Ds ks r hC trivial (Row.nil_wf _) hD
    | C, .open_ Ds L, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          split at h
          · cases h
          · cases h
            have hr := elabDs_wf C [] .nil Ds ks r hC trivial (Row.nil_wf _) hD
            have hr' : (r.rename (· + 1)).WF (.row (r.labels ++ L) :: (ks ++ C.kinds)) :=
              Row.wf_rename r (shift_kinds [Kind.row (r.labels ++ L)] _) hr.2
            have e : (Row.ofFlat (r.rename (· + 1)).fields (some 0)).labels = r.labels := by
              rw [Row.ofFlat_labels]; exact Row.rename_labels _ r
            refine ⟨⟨by rw [e]; exact hr.1.1, by rw [e]; exact hr.1.2.1, fun j hj => ?_⟩,
              Row.ofFlat_wf ((Row.wf_iff _ _).mp hr')⟩
            rw [Row.ofFlat_rest] at hj; cases hj
            exact ⟨r.labels ++ L, rfl, fun l hl => List.mem_append_left _ (e ▸ hl)⟩
        · cases h
    | C, .openAs Ds e L, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks r hD
          have hk := elabDs_wk C [] .nil Ds ks r hC.wk trivial hD
          have hr := elabDs_wf C [] .nil Ds ks r hC trivial (Row.nil_wf _) hD
          split at h
          · cases h
          · split at h
            · rename_i r' t he
              · split at h
                · rename_i hl
                  cases h
                  have hr' : (STy.str r').WF (ks ++ C.kinds) :=
                    elabE_wf _ e _ ((hC.bind ks).push none (s := .str r) ⟨hk, hr⟩) he
                  have hm : ∀ l ∈ (r.fields ++ r'.fields.filter fun f =>
                      !(r.labels ++ L).contains f.1).map Prod.fst, l ∈ r.labels ∨ l ∈ r'.labels := by
                    intro l hl
                    rw [List.map_append, List.mem_append] at hl
                    exact hl.elim .inl (fun h => .inr (mem_filter_labels h))
                  refine ⟨⟨?_, ?_, fun j hj => ?_⟩, Row.ofFlat_wf fun f hf => ?_⟩
                  · rw [Row.ofFlat_labels, List.map_append, List.nodup_append]
                    refine ⟨hr.1.1, nodup_filter_labels _ hr'.1.1, fun a ha b hb hab => ?_⟩
                    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
                    have := (List.mem_filter.mp hf).2
                    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
                    exact this (List.mem_append_left _ (hab ▸ ha))
                  · rw [Row.ofFlat_labels]; exact fun h => (hm _ h).elim hr.1.2.1 hr'.1.2.1
                  · rw [Row.ofFlat_rest] at hj
                    rw [hj] at hl
                    rw [Row.ofFlat_labels]
                    exact (KCtx.lacksB_iff.mp hl).append (hr'.1.2.2 j hj)
                      (fun l h => (hm l h).imp (List.mem_append_left _) id)
                  · rcases List.mem_append.mp hf with hf | hf
                    · exact (Row.wf_iff _ r).mp hr.2 f hf
                    · exact (Row.wf_iff _ r').mp hr'.2 f (List.mem_filter.mp hf).1
                · cases h
            · cases h
        · cases h
    | C, .fn y T₁ T₂, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          obtain ⟨z, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
          have hs := elabT_wf C T₁ _ hC h₁
          exact ⟨hs, elabT_wf _ T₂ _ ((hC.bind ks).push (some y) ⟨elabT_wk C T₁ _ hC.wk h₁, hs⟩) h₂⟩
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
              have hs := elabT_wf C T₁ _ hC h₁
              have hC' := (hC.bind ks).push (some y) ⟨elabT_wk C T₁ _ hC.wk h₁, hs⟩
              have hlen : ((liftPure ks ks₂ t).1).length = ks₂.length := by simp [liftPure]
              refine ⟨?_, STy.wf_subst t (liftSub_valid t (by simpa using hrow)) (elabT_wk _ T₂ _ hC'.wk h₂)
                (elabT_wf _ T₂ _ hC' h₂)⟩
              have := STy.wf_rename s (liftR_kinds ks (shift_kinds (liftPure ks ks₂ t).1 C.kinds)) hs
              rwa [hlen] at this
          · cases h
        · cases h
    | C, .eqTy T, x, hC, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact elabT_wf C T y hC hT
    | C, .eqAnn e T, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i s₁ t ks s he hT
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            have hv := Wits.ok_iff.mp (choose_ok hw)
            exact STy.wf_subst s (hv.inst (Γ := C.kinds) []) (elabT_wk C T _ hC.wk hT) (elabT_wf C T _ hC hT)
          · cases h
        · cases h
    | C, .sum Ds, x, hC, h => by
        simp only [elabT] at h
        split at h
        · rename_i r hD
          split at h
          · cases h; exact elabDs_wf C [] .nil Ds [] r hC trivial (Row.nil_wf _) hD
          · cases h
        · cases h
  theorem elabDs_wf : ∀ (C : Ctx) (ks : List Kind) (r : Row) (Ds : Decs) (ks' : List Kind) (r' : Row),
      C.Fine → r.WK (ks ++ C.kinds) → (STy.str r).WF (ks ++ C.kinds) → elabDs C ks r Ds = some (ks', r') →
        (STy.str r').WF (ks' ++ C.kinds)
    | C, ks, r, .nil, ks', r', _, _, hr, h => by simp only [elabDs] at h; cases h; exact hr
    | C, ks, r, .field l T Ds, ks', r', hC, hk, hr, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k s hT
          split at h
          · rename_i r₁ hs
            have hC' := (hC.bind ks).push none (s := .str r) ⟨hk, hr⟩
            have hw := elabT_wk _ T _ hC'.wk hT
            have hw' := elabT_wf _ T _ hC' hT
            rw [List.append_assoc] at hs
            have k₁ : r₁.WK (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]; exact seqRow_wk (r₂ := .cons l s .nil) (Row.wk_shift k hk) ⟨hw, trivial⟩ hs
            have w₁ : (STy.str r₁).WF (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]
              exact seqRow_wf (hr.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hr.2)
                (Row.one_pre _ l s) ⟨hw', trivial⟩ hs
            exact elabDs_wf C (k ++ ks) r₁ Ds ks' r' hC k₁ w₁ h
          · cases h
        · cases h
    | C, ks, r, .incl T Ds, ks', r', hC, hk, hr, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k r₂ hT
          split at h
          · rename_i r₁ hs
            have hC' := (hC.bind ks).push none (s := .str r) ⟨hk, hr⟩
            have hw := elabT_wk _ T _ hC'.wk hT
            have hw' : (STy.str r₂).WF (k ++ (ks ++ C.kinds)) := elabT_wf _ T _ hC' hT
            rw [List.append_assoc] at hs
            have k₁ : r₁.WK (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]; exact seqRow_wk (Row.wk_shift k hk) hw hs
            have w₁ : (STy.str r₁).WF (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]
              exact seqRow_wf (hr.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hr.2) hw'.1.pre hw'.2 hs
            exact elabDs_wf C (k ++ ks) r₁ Ds ks' r' hC k₁ w₁ h
          · cases h
        · cases h
  theorem elabE_wf : ∀ (C : Ctx) (E : Exp) (x : Res), C.Fine → elabE C E = some x → x.ty.WF C.kinds
    | C, .var y, x, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, rfl⟩ := h
        exact (find_fine hC hf).2
    | C, .lit k, x, _, h => by simp only [elabE] at h; cases h; trivial
    | C, .true, x, _, h => by simp only [elabE] at h; cases h; trivial
    | C, .false, x, _, h => by simp only [elabE] at h; cases h; trivial
    | C, .ite z e₁ e₂ T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hz hT h₁ h₂
          split at h
          · cases h; exact elabT_wf C T _ hC hT
          · cases h
        · cases h
    | C, .ty T, x, hC, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h; exact elabT_wf C T y hC hT
    | C, .rcd Bs, x, hC, h => elabBs_wf C Bs x hC (by simpa [elabE] using h)
    | C, .dot E l, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i he
          split at h
          · rename_i p s hac; cases h; exact Row.access_wf (elabE_wf C E _ hC he).2 hac
          · cases h
        · cases h
    | C, .fn y T E, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          have hs := elabT_wf C T _ hC hT
          have hC' := (hC.bind ks).push (some y) ⟨elabT_wk C T _ hC.wk hT, hs⟩
          split at h
          · rename_i he; cases h; exact ⟨hs, elabE_wf _ E _ hC' he⟩
          · rename_i he; cases h; exact ⟨hs, elabE_wf _ E _ hC' he⟩
          · cases h
        · cases h
    | C, .app f y, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            have hF := find_fine hC hf
            exact ATy.wf_subst z ((Wits.ok_iff.mp (choose_ok hw)).inst (Γ := C.kinds) []) hF.1.2 hF.2.2
          · cases h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            have hF := find_fine hC hf
            exact STy.wf_subst z ((Wits.ok_iff.mp (choose_ok hw)).inst (Γ := C.kinds) []) hF.1.2 hF.2.2
          · cases h
        · cases h
    | C, .seal y T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact elabT_wf C T _ hC hT
        · cases h
    | C, .rec_ t ps T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · split at h
          · rename_i hok; cases h; exact recTy_wf hok
          · cases h
        · cases h
    | C, .roll y T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact elabT_wf C T _ hC hT
        · cases h
    | C, .unroll y, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy; cases h; exact (unfold_fine (find_fine hC hy)).2
        · cases h
    | C, .inj l y T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          split at h
          · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact elabT_wf C T _ hC hT
          · cases h
        · cases h
    | C, .case_ y k T, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hk hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact elabT_wf C T _ hC hT
        · cases h
    | C, .fix f y T U E, x, hC, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          have hs := elabT_wf C T _ hC hT
          have ks' := elabT_wk C T _ hC.wk hT
          split at h
          · rename_i z hU
            split at h
            · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨hs, elabT_wf _ U _ ((hC.bind ks).push (some y) ⟨ks', hs⟩) hU⟩
            · cases h
          · cases h
        · cases h
  theorem elabBs_wf : ∀ (C : Ctx) (Bs : Binds) (x : Res), C.Fine → elabBs C Bs = some x → x.ty.WF C.kinds
    | C, .nil, x, _, h => by simp only [elabBs] at h; cases h; exact Row.nil_wf _
    | C, .field l E Bs, x, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i η ks s t he
          have hk := (elabE_typed C E _ hC.wk he).1
          have hw := elabE_wf C E _ hC he
          exact seqBs_wf (Row.one_pre _ l s) ⟨hw, trivial⟩
            (fun y h₂ => elabBs_wf _ Bs y ((hC.bind ks).push (some l) ⟨hk, hw⟩) h₂) h
        · cases h
    | C, .incl E Bs, x, hC, h => by
        simp only [elabBs] at h
        split at h
        · rename_i η ks r t he
          have hk := (elabE_typed C E _ hC.wk he).1
          have hw : (STy.str r).WF (ks ++ C.kinds) := elabE_wf C E _ hC he
          exact seqBs_wf hw.1.pre hw.2
            (fun y h₂ => elabBs_wf _ Bs y ((hC.bind ks).push none ⟨hk, hw⟩) h₂) h
        · cases h
end

theorem elabT_fine {C : Ctx} {T : Ty} {x : ATy} (hC : C.Fine) (h : elabT C T = some x) : x.Fine C.kinds :=
  ⟨elabT_wk C T x hC.wk h, elabT_wf C T x hC h⟩
theorem elabE_fine {C : Ctx} {E : Exp} {x : Res} (hC : C.Fine) (h : elabE C E = some x) : x.ty.Fine C.kinds :=
  ⟨(elabE_typed C E x hC.wk h).1, elabE_wf C E x hC h⟩

end OneML
