import OneML.RestFree

/-!
# OneML: without rests, the elaborator accepts exactly what the rules allow

`elabE_iff`: for a program without rests (`Exp.Plain`), the elaborator gives it a type and a purity if and only if the
rules do, and the same ones.
-/

namespace OneML

open Fw (Tm)

/-! ## The programs -/

mutual
  def Ty.Plain : Ty → Prop
    | .path e => e.Plain
    | .int | .bool | .type => True
    | .rcd Ds => Ds.Plain
    | .open_ _ _ | .openAs _ _ _ => False
    | .fn _ T U => T.Plain ∧ U.Plain
    | .pfn _ T U => T.Plain ∧ U.Plain
    | .eqTy T => T.Plain
    | .eqAnn e T => e.Plain ∧ T.Plain
    | .sum Ds => Ds.Plain
  def Decs.Plain : Decs → Prop
    | .nil => True
    | .field _ T Ds => T.Plain ∧ Ds.Plain
    | .incl T Ds => T.Plain ∧ Ds.Plain
  def Exp.Plain : Exp → Prop
    | .var _ | .lit _ | .true | .false | .app _ _ => True
    | .ite _ e₁ e₂ T => e₁.Plain ∧ e₂.Plain ∧ T.Plain
    | .ty T => T.Plain
    | .rcd Bs => Bs.Plain
    | .dot e _ => e.Plain
    | .fn _ T e => T.Plain ∧ e.Plain
    | .seal _ T => T.Plain
    | .rec_ _ _ T => T.Plain
    | .roll _ T => T.Plain
    | .unroll _ => True
    | .inj _ _ T => T.Plain
    | .case_ _ _ T => T.Plain
    | .fix _ _ T U e => T.Plain ∧ U.Plain ∧ e.Plain
  def Binds.Plain : Binds → Prop
    | .nil => True
    | .field _ e Bs => e.Plain ∧ Bs.Plain
    | .incl e Bs => e.Plain ∧ Bs.Plain
end

/-! ## Contexts -/

/-- Types in a context: well-formed, without rests. -/
def Ctx.Good (C : Ctx) : Prop := ∀ e ∈ C.env, e.sig.Fine C.kinds ∧ e.sig.Given

theorem Ctx.Good.fine {C : Ctx} (h : C.Good) : C.Fine := fun e he => (h e he).1
theorem Ctx.Good.decl {C : Ctx} (h : C.Good) : C.Decl := fun e he => (h e he).2.decl

theorem Ctx.Good.bind {C : Ctx} (h : C.Good) (ks : List Kind) : (C.bind ks).Good := by
  intro e he
  simp only [Ctx.bind, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact ⟨(h e' he').1.shift ks, (h e' he').2.rename _⟩

theorem Ctx.Good.push {C : Ctx} (h : C.Good) (x : Option String) {s : STy} (hs : s.Fine C.kinds)
    (hg : s.Given) : (C.push x s).Good := by
  intro e he
  simp only [Ctx.push, List.mem_cons] at he
  rcases he with rfl | he
  · exact ⟨hs, hg⟩
  · exact h e he

theorem find_given {x : String} {s : STy} : ∀ (E : List Entry) (k : Nat) (t : Tm), (∀ e ∈ E, e.sig.Given) →
    findVar x E k = some (s, t) → s.Given
  | [], _, _, _, h => by simp [findVar] at h
  | e :: E, k, t, hE, h => by
      have he := hE e (List.mem_cons_self ..)
      have hrec := find_given (x := x) (s := s) E (k + 1) t fun e' h => hE e' (List.mem_cons_of_mem _ h)
      simp only [findVar] at h
      split at h
      · split at h
        · cases h; exact he
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i p c hac
            cases h; rw [hr] at he
            exact Row.Given.look (r := r) (l := x) he (by simp [Row.look, hac])
          · exact hrec h
        · exact hrec h

theorem find_good {C : Ctx} {x : String} {s : STy} (hC : C.Good) (h : C.Has x s) : s.Fine C.kinds ∧ s.Given :=
  h.elim fun _ h => ⟨find_fine hC.fine h, find_given C.env 0 _ (fun e he => (hC e he).2) h⟩

/-! ## Sequences of fields -/

theorem seqRow_inv {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h : seqRow Γ ovr r₁ r₂ = some r) :
    restLabel ∉ r₁.labels ∧ restLabel ∉ r₂.labels ∧
      r.fields = r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields ∧
      (ovr = false → ∀ l ∈ r₁.labels, l ∉ r₂.labels) := by
  simp only [seqRow] at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    have hb : restLabel ∉ r₁.labels ++ r₂.labels := by simpa using hc.2
    rw [List.mem_append, not_or] at hb
    refine ⟨hb.1, hb.2, ?_, fun ho l hl => ?_⟩
    · split at h
      · cases h; exact Row.ofFlat_fields _ _
      · split at h
        · cases h; exact Row.ofFlat_fields _ _
        · cases h
      · split at h
        · cases h; exact Row.ofFlat_fields _ _
        · cases h
      · cases h
    · have hc := hc.1
      simp only [ho, Bool.false_or, decide_eq_true_eq] at hc
      rw [List.length_filter_eq_length_iff] at hc
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
      simpa using hc f hf
  · cases h

theorem Row.Pre.ok {Γ : KCtx} {r : Row} (h : r.Pre Γ) (hn : restLabel ∉ r.labels) : r.Ok Γ := ⟨h.1, hn, h.2⟩

/-- A field of `{r₁; r₂}` is `r₂`'s if it has one, else `r₁`'s. -/
theorem seqRow_look' {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (p₁ : r₁.Pre Γ) (w₁ : r₁.WF Γ) (p₂ : r₂.Pre Γ)
    (w₂ : r₂.WF Γ) (h : seqRow Γ ovr r₁ r₂ = some r) (l : Label) :
    r.look l = match r₂.look l with | some c => some c | none => r₁.look l := by
  obtain ⟨n₁, n₂, hf, -⟩ := seqRow_inv h
  have o₁ := p₁.ok n₁
  have o₂ := p₂.ok n₂
  have o := (seqRow_wf p₁ w₁ p₂ w₂ h).1
  cases h₂ : r₂.look l with
  | some c => exact o.look (by rw [hf]; exact List.mem_append_right _ (Row.look_mem h₂))
  | none =>
    dsimp only
    have hn := o₂.look_none.mp h₂
    cases h₁ : r₁.look l with
    | some c =>
      refine o.look ?_
      rw [hf]
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨Row.look_mem h₁, by simpa using hn⟩)
    | none =>
      rw [o.look_none]
      intro hl
      obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hl
      rw [hf, List.mem_append, List.mem_filter] at hm
      rcases hm with hm | hm
      · exact o₁.look_none.mp h₁ (List.mem_map_of_mem hm.1)
      · exact hn (List.mem_map_of_mem hm)

theorem seqRow_rest {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (e₁ : r₁.rest = none) (e₂ : r₂.rest = none)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.rest = none := by
  simp only [seqRow, e₁, e₂] at h
  split at h
  · cases h; exact Row.ofFlat_rest _ _
  · cases h

theorem seqRow_some {Γ : KCtx} {ovr : Bool} {r₁ r₂ : Row} (e₁ : r₁.rest = none) (e₂ : r₂.rest = none)
    (n₁ : restLabel ∉ r₁.labels) (n₂ : restLabel ∉ r₂.labels)
    (h : ovr = false → ∀ l ∈ r₁.labels, l ∉ r₂.labels) : ∃ r, seqRow Γ ovr r₁ r₂ = some r := by
  simp only [seqRow, e₁, e₂]
  refine ⟨_, ite_eq_left ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨?_, by simp [n₁, n₂]⟩
  cases ovr with
  | true => rfl
  | false =>
    simp only [Bool.false_or, decide_eq_true_eq]
    rw [List.length_filter_eq_length_iff]
    intro f hf
    simpa using h rfl f.1 (List.mem_map_of_mem hf)

/-- The record of a sequence can be built from its two parts. -/
theorem buildRow_some {srcs : List (Tm × Row)} : ∀ (r : Row), r.rest = none →
    (∀ f ∈ r.fields, ∃ src ∈ srcs, src.2.look f.1 = some f.2) → (∀ t, r ≠ .tail t) →
      (∃ fs, r = Row.ofFlat fs none) → ∃ e, buildRow srcs r = some e
  | .nil, _, _, _, _ => ⟨_, rfl⟩
  | .tail t, _, _, h, _ => absurd rfl (h t)
  | .cons l s r, hr, h, _, ⟨fs, hfs⟩ => by
      obtain ⟨gs, rfl⟩ : ∃ gs, r = Row.ofFlat gs none := by
        cases fs with
        | nil => cases hfs
        | cons f fs => obtain ⟨k, u⟩ := f; simp only [Row.ofFlat, Row.cons.injEq] at hfs; exact ⟨fs, hfs.2.2⟩
      have hne : ∀ t, Row.ofFlat gs none ≠ .tail t := by
        intro t; cases gs with
        | nil => simp [Row.ofFlat]
        | cons f fs => obtain ⟨k, u⟩ := f; simp [Row.ofFlat]
      obtain ⟨e', he'⟩ := buildRow_some (srcs := srcs) (Row.ofFlat gs none) hr
        (fun f hf => h f (List.mem_cons_of_mem _ hf)) hne ⟨gs, rfl⟩
      obtain ⟨src, hm, hl⟩ := h (l, s) (List.mem_cons_self ..)
      obtain ⟨p, hp⟩ := Row.look_some hl
      apply Option.isSome_iff_exists.mp
      simp only [buildRow]
      have : (srcs.findSome? fun (e, r) => match r.access l with
          | some (p, s') => if s' = s then some (projs e p) else none
          | none => none).isSome := by
        rw [List.findSome?_isSome_iff]
        refine ⟨src, hm, ?_⟩
        dsimp only at hp ⊢
        rw [hp]; simp
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp this
      split
      · rfl
      · rename_i hn; exact (hn _ _ he he').elim

theorem seqRow_flat {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (e₁ : r₁.rest = none) (e₂ : r₂.rest = none)
    (h : seqRow Γ ovr r₁ r₂ = some r) : ∃ fs, r = Row.ofFlat fs none := by
  simp only [seqRow, e₁, e₂] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem seqBs_some {C : Ctx} {η η₂ : Bool} {ks ks₂ : List Kind} {r r₂ r' : Row} {mk : Tm → Tm} {t t₂ : Tm}
    (p : r.Pre (ks ++ C.kinds)) (w : r.WF (ks ++ C.kinds)) (e : r.rest = none)
    (h₂ : (STy.str r₂).WF (ks₂ ++ (ks ++ C.kinds))) (e₂ : r₂.rest = none)
    (h : seqRow (ks₂ ++ ks ++ C.kinds) true (r.rename (· + ks₂.length)) r₂ = some r') :
    ∃ b, seqBs C η ks r mk t (some ⟨η₂, .ex ks₂ (.str r₂), t₂⟩) = some ⟨η && η₂, .ex (ks₂ ++ ks) (.str r'), b⟩ := by
  have e' : (r.rename (· + ks₂.length)).rest = none := by rw [Row.rename_rest, e]; rfl
  have hl := h
  rw [List.append_assoc] at hl
  have look := seqRow_look' (p.shift ks₂) (Row.wf_rename r (shift_kinds ks₂ _) w) h₂.1.pre h₂.2 hl
  have ok := (seqRow_wf (p.shift ks₂) (Row.wf_rename r (shift_kinds ks₂ _) w) h₂.1.pre h₂.2 hl).1
  obtain ⟨fs, hfs⟩ := seqRow_flat e' e₂ h
  obtain ⟨b, hb⟩ := buildRow_some (srcs := [(.var 0, r₂), (mk (.var 1), r.rename (· + ks₂.length))]) r'
    (seqRow_rest e' e₂ h) (fun f hf => by
      have := ok.look hf
      rw [look] at this
      cases hc : r₂.look f.1 with
      | some c => rw [hc] at this; exact ⟨_, List.mem_cons_self .., by rw [hc]; exact this⟩
      | none => rw [hc] at this; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), this⟩)
    (fun t ht => by
      subst hfs; cases fs with
      | nil => cases ht
      | cons f fs => obtain ⟨k, u⟩ := f; cases ht) ⟨fs, hfs⟩
  exact ⟨_, by simp only [seqBs, h, hb]; rfl⟩

theorem seqRow_expl {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h₁ : r₁.Expl) (h₂ : r₂.Expl)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.Expl := by
  obtain ⟨-, -, hf, -⟩ := seqRow_inv h
  refine (Row.expl_iff r).mpr ⟨fun f hm => ?_,
    seqRow_rest ((Row.expl_iff r₁).mp h₁).2 ((Row.expl_iff r₂).mp h₂).2 h⟩
  rw [hf, List.mem_append, List.mem_filter] at hm
  exact hm.elim (fun h => ((Row.expl_iff r₁).mp h₁).1 f h.1) (((Row.expl_iff r₂).mp h₂).1 f)

theorem seqRow_given {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h₁ : r₁.Given) (h₂ : r₂.Given)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.Given := by
  obtain ⟨-, -, hf, -⟩ := seqRow_inv h
  refine (Row.given_iff r).mpr ⟨fun f hm => ?_,
    seqRow_rest ((Row.given_iff r₁).mp h₁).2 ((Row.given_iff r₂).mp h₂).2 h⟩
  rw [hf, List.mem_append, List.mem_filter] at hm
  exact hm.elim (fun h => ((Row.given_iff r₁).mp h₁).1 f h.1) (((Row.given_iff r₂).mp h₂).1 f)

/-! ## Checks -/

theorem under_nil (ks : List Kind) (s : STy) : s.under ks [] = s := by
  rw [STy.under]
  refine (STy.rename_ext (g := id) (fun i => ?_) s).trans (STy.rename_id s)
  simp only [liftR, List.length_nil, id]; split <;> omega

/-- Application, and `(= E : T)`: the checker makes the choices of the rule. -/
theorem app_some {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (hw : w.ok Γ ks = true)
    (h : Sub Γ s' (s.subst (w.inst ks.length 0))) (hk : AllTy ks) (hd : Declared ks s) (hs : s.Expl) (hs' : s'.Given)
    (fs : s.Fine (ks ++ Γ)) (fs' : s'.Fine Γ) : ∃ w' c, choose Γ ks s' s = some w' ∧
      sub Γ s' (s.subst (w'.inst ks.length 0)) = some c ∧
      (w'.inst ks.length 0).Same (ks ++ Γ) (w.inst ks.length 0) := by
  have hv := Wits.ok_iff.mp hw
  have v := hv.inst (Γ := Γ) []
  have hx := h.exact hs' (hs.subst v.wk fs.1) fs' (STy.Fine.subst v fs)
  obtain ⟨w', hw', same⟩ := SubX.choose (ks' := []) hv (exact_restFree hk hd) hx fs' fs
  rw [under_nil] at hw'
  obtain ⟨c, hc⟩ := hx.complete fs' (STy.Fine.subst v fs)
  have same : (w'.inst ks.length 0).Same (ks ++ Γ) (w.inst ks.length 0) := same
  refine ⟨w', c, hw', ?_, same⟩
  rw [STy.subst_same s same fs.1]; exact hc

/-! ## Completeness -/

theorem curry_expl : ∀ (n : Nat) {s : STy}, s.Expl → (curry n s).Expl
  | 0, _, h => h
  | n + 1, s, h => curry_expl n (s := .pfn [.ty 0] (tyVal 0) s)
      ⟨fun k hk => by cases List.mem_singleton.mp hk; rfl, tyVal_declared, ⟨.nil, .nil _, trivial⟩, h⟩

theorem recTy_expl (n : Nat) (b : STy) : (recTy n b).Expl :=
  curry_expl n (s := .typ (.ex [] (recBody n b))) ⟨.nil, .nil _, trivial⟩

theorem Ctx.Good.recCtx {C : Ctx} (h : C.Good) (t : String) (ps : List String) : (C.recCtx t ps).Good := by
  have hg : ∀ e ∈ (C.recCtx t ps).env, e.sig.Given := Ctx.recCtx_all (P := STy.Given)
    (fun e he => (h.bind (muK ps.length) e he).2) (curry_expl ps.length
      (s := .typ (.ex [] (.var (ps.length + ps.length) (curryArgs ps.length)))) ⟨.nil, .nil _, trivial⟩).given
    fun _ _ => ⟨.nil, .nil _, trivial⟩
  exact fun e he => ⟨h.fine.recCtx t ps e he, hg e he⟩

theorem handlers_look {y : ATy} {l : Label} {c : STy} : ∀ {r : Row}, (r.handlers y).look l = some c →
    ∃ s, r.look l = some s ∧ c = .fn [] s y
  | .nil, h => by simp [Row.handlers, Row.look, Row.access] at h
  | .cons k s r, h => by
      simp only [Row.handlers, Row.look, Row.access] at h ⊢
      split at h
      · cases h
      · rename_i hk
        simp only [hk, ite_false]
        split at h
        · rename_i hl; cases h; simp only [hl, ite_true]; exact ⟨s, rfl, rfl⟩
        · rename_i hl; simp only [hl, ite_false]; exact handlers_look (r := r) h
  | .tail _, h => by simp [Row.handlers, Row.look, Row.access] at h

/-- A handler for one alternative. What it takes comes from the type of an expression, so it need not be explicit. -/
theorem handler_exact {Γ : KCtx} {c s : STy} {y : ATy} (h : Sub Γ c (.fn [] s y)) (hc : c.Given) (hs : s.Given)
    (hy : y.Expl) (fc : c.Fine Γ) (fs : s.Fine Γ) (fy : y.Fine Γ) : SubX Γ c (.fn [] s y) := by
  cases h with
  | fn w hw h₁ h₂ =>
    have hv := Wits.ok_iff.mp hw
    exact .fn w hv (exact_restFree hc.1 hc.2.1)
      (h₁.exact hs (STy.Expl.subst hc.2.2.1 (hv.inst _).wk fc.1.1) fs
        (STy.Fine.subst (hv.inst _) ⟨fc.1.1, fc.2.1⟩))
      (h₂.exact (ATy.Given.subst hc.2.2.2 (hv.inst _).wk fc.1.2) hy (ATy.Fine.subst (hv.inst _) ⟨fc.1.2, fc.2.2⟩) fy)
  | pfnFn w hw h₁ h₂ =>
    have hv := Wits.ok_iff.mp hw
    have f₂ := STy.Fine.subst (hv.inst _) ⟨fc.1.2, fc.2.2⟩
    exact .pfnFn w hv (exact_restFree hc.1 hc.2.1)
      (h₁.exact hs (STy.Expl.subst hc.2.2.1 (hv.inst _).wk fc.1.1) fs
        (STy.Fine.subst (hv.inst _) ⟨fc.1.1, fc.2.1⟩))
      (h₂.exact ⟨.nil, STy.Given.subst hc.2.2.2 (hv.inst _).wk fc.1.2⟩ hy f₂ fy)

theorem case_exact {Γ : KCtx} {s : STy} {r : Row} {y : ATy} (h : Sub Γ s (.str (r.handlers y))) (gs : s.Given)
    (gr : (STy.sum r).Given) (gy : y.Expl) (fs : s.Fine Γ) (fr : (STy.str (r.handlers y)).Fine Γ) :
    SubX Γ s (.str (r.handlers y)) := by
  have gr : r.Given := gr
  cases h with
  | @str _ q _ h =>
    refine .str (fun l c' hc => (h.look hc).elim fun c h => by rw [h.1]; rfl) (fun l c c' hc hc' => ?_)
      (fun j hj => by rw [handlers_rest] at hj; cases hj)
    obtain ⟨d, hd, hs⟩ := h.look hc'
    rw [hc] at hd; cases hd
    have f' := Row.look_fine fr hc'
    obtain ⟨t, ht, rfl⟩ := handlers_look hc'
    exact handler_exact hs (Row.Given.look (r := q) gs hc) (Row.Given.look gr ht) gy (Row.look_fine fs hc)
      ⟨f'.1.1, f'.2.1⟩ ⟨f'.1.2, f'.2.2⟩

theorem handlers_expl {y : ATy} (hy : y.Expl) : ∀ {r : Row}, r.Expl → (r.handlers y).Expl
  | .nil, _ => trivial
  | .cons _ _ r, h => ⟨⟨.nil, .nil _, h.1, hy⟩, handlers_expl hy (r := r) h.2⟩
  | .tail _, _ => trivial

theorem liftPure_allTy {ks ks₂ : List Kind} {t : STy} (h : AllTy ks₂) : AllTy (liftPure ks ks₂ t).1 := by
  intro k hk
  simp only [liftPure, List.mem_map] at hk
  obtain ⟨k', hk', rfl⟩ := hk
  have := h _ hk'
  cases k' with
  | ty => rfl
  | row => cases this

theorem AllTy.any {ks : List Kind} (h : AllTy ks) : ks.any Kind.isRow = false :=
  List.any_eq_false.mpr fun k hk => by rw [h k hk]; simp

mutual
  theorem elabT_complete : ∀ {C : Ctx} {T : Ty} {x : ATy}, ElabT C T x → T.Plain → C.Good →
      elabT C T = some x ∧ x.Expl
    | _, _, _, .int, _, _ => ⟨by simp only [elabT], .nil, .nil _, trivial⟩
    | _, _, _, .bool, _, _ => ⟨by simp only [elabT], .nil, .nil _, trivial⟩
    | C, _, _, .type, _, hC => by
        have h : elabT C .type = some (.ex [.ty 0] (.typ (.ex [] (.var 0 .nil)))) := by simp only [elabT]
        have := elabT_sig C .type _ hC.fine hC.decl h
        exact ⟨h, fun k hk => by cases List.mem_singleton.mp hk; rfl, this.1, .nil, .nil _, trivial⟩
    | C, _, _, .path he, hp, hC => by
        obtain ⟨⟨t, h⟩, g⟩ := elabE_complete he hp hC
        exact ⟨by simp only [elabT, h], g.2⟩
    | C, _, _, .rcd (Ds := Ds) (ks := ks) (r := r) hD, hp, hC => by
        obtain ⟨h, hk, e⟩ := elabDs_complete hD hp hC ⟨trivial, Row.nil_wf _⟩ (.nil _) .nil trivial
        have h' : elabT C (.rcd Ds) = some (.ex ks (.str r)) := by simp only [elabT, h, Option.map_some]
        exact ⟨h', hk, (elabT_sig C _ _ hC.fine hC.decl h').1, e⟩
    | _, _, _, .open_ _ _, hp, _ => hp.elim
    | _, _, _, .openAs _ _ _ _, hp, _ => hp.elim
    | C, _, _, .fn (x := x) (ks := ks) (s := s) h₁ h₂, hp, hC => by
        obtain ⟨k₁, e₁⟩ := elabT_complete h₁ hp.1 hC
        have hC' := (hC.bind ks).push (some x) (elabT_fine hC.fine k₁) e₁.2.2.given
        obtain ⟨k₂, e₂⟩ := elabT_complete h₂ hp.2 hC'
        exact ⟨by simp only [elabT, k₁, k₂, Option.map_some], .nil, .nil _, e₁.1, e₁.2.1, e₁.2.2, e₂⟩
    | C, _, _, .pfn (x := x) (ks := ks) (s := s) (ks₂ := ks₂) (t := t) h₁ h₂ hr, hp, hC => by
        obtain ⟨k₁, e₁⟩ := elabT_complete h₁ hp.1 hC
        have hC' := (hC.bind ks).push (some x) (elabT_fine hC.fine k₁) e₁.2.2.given
        obtain ⟨k₂, e₂⟩ := elabT_complete h₂ hp.2 hC'
        have kt : t.WK (ks₂ ++ (ks ++ C.kinds)) := (elabT_fine hC'.fine k₂).1
        exact ⟨by simp only [elabT, k₁, k₂, hr, Bool.false_eq_true, ite_false], liftPure_allTy e₂.1,
          liftPure_declared hr e₂.2.1 kt, e₁.1, e₁.2.1.rename _, e₁.2.2.rename _, e₂.2.2.subst (liftSub_wk t hr) kt⟩
    | C, _, _, .eqTy h, hp, hC => by
        obtain ⟨k, e⟩ := elabT_complete h hp hC
        exact ⟨by simp only [elabT, k, Option.map_some], .nil, .nil _, e⟩
    | C, _, _, .eqAnn (s₁ := s₁) (ks := ks) (s := s) w he hT hw hs, hp, hC => by
        obtain ⟨⟨t, ke⟩, ge⟩ := elabE_complete he hp.1 hC
        obtain ⟨kT, eT⟩ := elabT_complete hT hp.2 hC
        have fT : s.Fine (ks ++ C.kinds) := elabT_fine hC.fine kT
        obtain ⟨w', c, hw', hc, same⟩ := app_some hw hs eT.1 eT.2.1 eT.2.2 ge.2 fT (elabE_fine hC.fine ke)
        refine ⟨?_, .nil, .nil _, eT.2.2.subst ((Wits.ok_iff.mp hw).inst (Γ := C.kinds) []).wk fT.1⟩
        simp only [elabT, ke, kT, hw', hc, Option.map_some]
        rw [STy.subst_same s same fT.1]
    | C, _, _, .sum (Ds := Ds) (r := r) hD hc, hp, hC => by
        obtain ⟨h, -, e⟩ := elabDs_complete hD hp hC ⟨trivial, Row.nil_wf _⟩ (.nil _) .nil trivial
        exact ⟨by simp only [elabT, h, hc, ite_true], .nil, .nil _, e⟩
  theorem elabDs_complete : ∀ {C : Ctx} {ks : List Kind} {r : Row} {Ds : Decs} {ks' : List Kind} {r' : Row},
      ElabDs C ks r Ds ks' r' → Ds.Plain → C.Good → (STy.str r).Fine (ks ++ C.kinds) → Declared ks (.str r) →
      AllTy ks → r.Expl → elabDs C ks r Ds = some (ks', r') ∧ AllTy ks' ∧ r'.Expl
    | _, _, _, _, _, _, .nil, _, _, _, _, hk, he => ⟨by simp only [elabDs], hk, he⟩
    | C, ks, r, _, _, _, .field (l := l) (T := T) (k := k) (s := s) (r₁ := q) hT hs hD, hp, hC, hr, ho, hk, he => by
        have hC' := (hC.bind ks).push none hr (STy.Expl.given (s := .str r) he)
        obtain ⟨kT, eT⟩ := elabT_complete hT hp.1 hC'
        have h₁ : elabDs C ks r (.field l T .nil) = some (k ++ ks, q) := by simp only [elabDs, kT, hs]
        have fq := elabDs_wk C ks r _ _ _ hC.fine.wk hr.1 h₁
        have wq := elabDs_wf C ks r _ _ _ hC.fine hr.1 hr.2 h₁
        have dq := elabDs_sig C ks r _ _ _ hC.fine hC.decl hr ho he.decl h₁
        obtain ⟨kD, a, e⟩ := elabDs_complete hD hp.2 hC ⟨fq, wq⟩ dq.1 (eT.1.append hk)
          (seqRow_expl (he.rename _) (r₂ := .cons l s .nil) ⟨eT.2.2, trivial⟩ hs)
        exact ⟨by simp only [elabDs, kT, hs, kD], a, e⟩
    | C, ks, r, _, _, _, .incl (T := T) (k := k) (r₂ := d) (r₁ := q) hT hs hD, hp, hC, hr, ho, hk, he => by
        have hC' := (hC.bind ks).push none hr (STy.Expl.given (s := .str r) he)
        obtain ⟨kT, eT⟩ := elabT_complete hT hp.1 hC'
        have h₁ : elabDs C ks r (.incl T .nil) = some (k ++ ks, q) := by simp only [elabDs, kT, hs]
        have fq := elabDs_wk C ks r _ _ _ hC.fine.wk hr.1 h₁
        have wq := elabDs_wf C ks r _ _ _ hC.fine hr.1 hr.2 h₁
        have dq := elabDs_sig C ks r _ _ _ hC.fine hC.decl hr ho he.decl h₁
        obtain ⟨kD, a, e⟩ := elabDs_complete hD hp.2 hC ⟨fq, wq⟩ dq.1 (eT.1.append hk)
          (seqRow_expl (he.rename _) (r₂ := d) eT.2.2 hs)
        exact ⟨by simp only [elabDs, kT, hs, kD], a, e⟩
  theorem elabE_complete : ∀ {C : Ctx} {E : Exp} {η : Bool} {x : ATy}, ElabE C E η x → E.Plain → C.Good →
      (∃ t, elabE C E = some ⟨η, x, t⟩) ∧ x.Given
    | _, _, _, _, .var h, _, hC => ⟨h.elim fun t h => ⟨_, by simp only [elabE, h, Option.map_some]; rfl⟩,
        .nil, (find_good hC h).2⟩
    | _, _, _, _, .lit, _, _ => ⟨⟨_, by simp only [elabE]; rfl⟩, .nil, trivial⟩
    | _, _, _, _, .true, _, _ => ⟨⟨_, by simp only [elabE]; rfl⟩, .nil, trivial⟩
    | _, _, _, _, .false, _, _ => ⟨⟨_, by simp only [elabE]; rfl⟩, .nil, trivial⟩
    | C, _, _, _, .ite (y := y) (y₁ := y₁) (y₂ := y₂) h hT h₁ h₂ s₁ s₂, hp, hC => by
        have hC' : (C.push none (.str .nil)).Good := hC.push none ⟨trivial, Row.nil_wf _⟩ trivial
        obtain ⟨kT, eT⟩ := elabT_complete hT hp.2.2 hC
        obtain ⟨⟨t₁, k₁⟩, g₁⟩ := elabE_complete h₁ hp.1 hC'
        obtain ⟨⟨t₂, k₂⟩, g₂⟩ := elabE_complete h₂ hp.2.1 hC'
        obtain ⟨tc, hc⟩ := h
        have fT := elabT_fine hC.fine kT
        obtain ⟨c₁, hc₁⟩ := (subA_iff_restFree (elabE_fine hC'.fine k₁) fT g₁ eT).mpr s₁
        obtain ⟨c₂, hc₂⟩ := (subA_iff_restFree (elabE_fine hC'.fine k₂) fT g₂ eT).mpr s₂
        have hc₁ : subA C.kinds y₁ y = some c₁ := hc₁
        have hc₂ : subA C.kinds y₂ y = some c₂ := hc₂
        exact ⟨⟨_, by simp only [elabE, hc, kT, k₁, k₂, hc₁, hc₂]; rfl⟩, eT.given⟩
    | _, _, _, _, .ty h, hp, hC => by
        obtain ⟨k, e⟩ := elabT_complete h hp hC
        exact ⟨⟨_, by simp only [elabE, k, Option.map_some]; rfl⟩, .nil, e⟩
    | _, _, _, _, .rcd h, hp, hC => by
        obtain ⟨⟨t, k⟩, g⟩ := elabBs_complete h hp hC
        exact ⟨⟨t, by simp only [elabE, k]⟩, g⟩
    | _, _, _, _, .dot (l := l) h ha, hp, hC => by
        obtain ⟨⟨t, k⟩, g⟩ := elabE_complete h hp hC
        exact ⟨⟨_, by simp only [elabE, k, ha]; rfl⟩, g.1, Row.Given.look (l := l) g.2 (by simp [Row.look, ha])⟩
    | C, _, _, _, .pfn (x := x) (ks := ks) (s := s) (s' := s') h h', hp, hC => by
        obtain ⟨k, e⟩ := elabT_complete h hp.1 hC
        have hC' := (hC.bind ks).push (some x) (elabT_fine hC.fine k) e.2.2.given
        obtain ⟨⟨t, k'⟩, g⟩ := elabE_complete h' hp.2 hC'
        exact ⟨⟨_, by simp only [elabE, k, k']; rfl⟩, .nil, e.1, e.2.1, e.2.2, g.2⟩
    | C, _, _, _, .fn (x := x) (ks := ks) (s := s) (η := η) (y := y) h h' hη, hp, hC => by
        obtain ⟨k, e⟩ := elabT_complete h hp.1 hC
        have hC' := (hC.bind ks).push (some x) (elabT_fine hC.fine k) e.2.2.given
        obtain ⟨⟨t, k'⟩, g⟩ := elabE_complete h' hp.2 hC'
        refine ⟨⟨packVars [] (.tlam ks.length (.lam s.tr t)) (.fn ks s y), ?_⟩, .nil, e.1, e.2.1, e.2.2, g⟩
        simp only [elabE, k, k']
        obtain ⟨ky, sy⟩ := y
        cases η <;> cases ky <;> first | rfl | (simp [ATy.eff] at hη)
    | C, _, _, _, .app (ks := ks) (s := s) (y := y) w hf hx hw hs, _, hC => by
        obtain ⟨ff, gf⟩ := find_good hC hf
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨w', c, hw', hc, same⟩ := app_some hw hs gf.1 gf.2.1 gf.2.2.1 gx ⟨ff.1.1, ff.2.1⟩ fx
        obtain ⟨tf, hf⟩ := hf
        obtain ⟨tx, hx⟩ := hx
        refine ⟨⟨.app (.tapp tf (w'.trs ks)) (.app c tx), ?_⟩, ATy.Given.subst (x := y) gf.2.2.2 ((Wits.ok_iff.mp hw).inst (Γ := C.kinds) []).wk ff.1.2⟩
        simp only [elabE, hf, hx, hw', hc, Option.map_some]
        rw [ATy.subst_same y same ff.1.2]
    | C, _, _, _, .appP (ks := ks) (s := s) (t := y) w hf hx hw hs, _, hC => by
        obtain ⟨ff, gf⟩ := find_good hC hf
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨w', c, hw', hc, same⟩ := app_some hw hs gf.1 gf.2.1 gf.2.2.1 gx ⟨ff.1.1, ff.2.1⟩ fx
        obtain ⟨tf, hf⟩ := hf
        obtain ⟨tx, hx⟩ := hx
        refine ⟨⟨packVars [] (.app (.tapp tf (w'.trs ks)) (.app c tx)) (y.subst (w.inst ks.length 0)), ?_⟩, .nil,
          STy.Given.subst (s := y) gf.2.2.2 ((Wits.ok_iff.mp hw).inst (Γ := C.kinds) []).wk ff.1.2⟩
        simp only [elabE, hf, hx, hw', hc, Option.map_some]
        rw [STy.subst_same y same ff.1.2]; rfl
    | C, _, _, _, .seal hx hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨kT, eT⟩ := elabT_complete hT hp hC
        obtain ⟨c, hc⟩ := (subA_iff_restFree (x := .ex [] _) fx (elabT_fine hC.fine kT) ⟨.nil, gx⟩ eT).mpr hs
        obtain ⟨tx, hx⟩ := hx
        exact ⟨⟨_, by simp only [elabE, hx, kT, hc, Option.map_some]; rfl⟩, eT.given⟩
    | C, _, _, _, .rec_ (t := t) (ps := ps) hT hok, hp, hC => by
        obtain ⟨k, -⟩ := elabT_complete hT hp (hC.recCtx t ps)
        exact ⟨⟨_, by simp only [elabE, k, hok, ite_true]; rfl⟩, .nil, (recTy_expl _ _).given⟩
    | C, _, _, _, .roll hx hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨kT, eT⟩ := elabT_complete hT hp hC
        have fT : (STy.mu _ _ _).Fine C.kinds := elabT_fine hC.fine kT
        obtain ⟨c, hc⟩ := (sub_iff_restFree fx (unfold_fine fT) gx (STy.expl_of_small _ (unfold_small fT.1))).mpr hs
        obtain ⟨tx, hx⟩ := hx
        exact ⟨⟨_, by simp only [elabE, hx, kT, hc, Option.map_some]; rfl⟩, .nil, trivial⟩
    | C, _, _, _, .unroll hx, _, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨tx, hx⟩ := hx
        exact ⟨⟨_, by simp only [elabE, hx]; rfl⟩, .nil, (STy.expl_of_small _ (unfold_small fx.1)).given⟩
    | C, _, _, _, .inj (l := l) (r := r) (s' := s') hx hT hac hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨kT, eT⟩ := elabT_complete hT hp hC
        have fT : (STy.sum r).Fine C.kinds := elabT_fine hC.fine kT
        have hl : r.look l = some s' := by simp only [Row.look, hac]; rfl
        obtain ⟨c, hc⟩ := (sub_iff_restFree fx (Row.look_fineV fT hl) gx (Row.Expl.look (r := r) eT.2.2 hl)).mpr hs
        obtain ⟨tx, hx⟩ := hx
        exact ⟨⟨_, by simp only [elabE, hx, kT, hac, hc, Option.map_some]; rfl⟩, eT.given⟩
    | C, _, _, _, .case_ (r := r) (y := y) hx hh hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨fh, gh⟩ := find_good hC hh
        obtain ⟨kT, eT⟩ := elabT_complete hT hp hC
        have fT := elabT_fine hC.fine kT
        obtain ⟨c, hc⟩ := (sub_complete fh (handlers_fine fT fx)
          (case_exact hs gh gx eT fh (handlers_fine fT fx)))
        obtain ⟨tx, hx⟩ := hx
        obtain ⟨th, hh⟩ := hh
        exact ⟨⟨_, by simp only [elabE, hx, hh, kT, hc, Option.map_some]; rfl⟩, eT.given⟩
    | C, _, _, _, .fix (f := f) (x := x) (ks := ks) (s := s) (y := y) hT hU he hs, hp, hC => by
        obtain ⟨kT, eT⟩ := elabT_complete hT hp.1 hC
        have fT := elabT_fine hC.fine kT
        have hC₁ := (hC.bind ks).push (some x) fT eT.2.2.given
        obtain ⟨kU, eU⟩ := elabT_complete hU hp.2.1 hC₁
        have fU := elabT_fine hC₁.fine kU
        have gS : (STy.fn ks s y).Given := ⟨eT.1, eT.2.1, eT.2.2, eU.given⟩
        have hC₂ := ((hC.push (some f) (s := .fn ks s y) ⟨⟨fT.1, fU.1⟩, fT.2, fU.2⟩ gS).bind ks).push (some x) fT
          eT.2.2.given
        obtain ⟨⟨t, k⟩, g⟩ := elabE_complete he hp.2.2 hC₂
        obtain ⟨c, hc⟩ := (subA_iff_restFree (elabE_fine hC₂.fine k) fU g eU).mpr hs
        have hc : subA (ks ++ C.kinds) _ _ = some c := hc
        exact ⟨⟨_, by simp only [elabE, kT, kU, k, hc, Option.map_some]; rfl⟩, .nil, gS⟩
  theorem elabBs_complete : ∀ {C : Ctx} {Bs : Binds} {η : Bool} {x : ATy}, ElabBs C Bs η x → Bs.Plain → C.Good →
      (∃ t, elabBs C Bs = some ⟨η, x, t⟩) ∧ x.Given
    | _, _, _, _, .nil, _, _ => ⟨⟨_, by simp only [elabBs]; rfl⟩, .nil, trivial⟩
    | C, _, _, _, .field (l := l) (ks := ks) (s := s) h h' hs, hp, hC => by
        obtain ⟨⟨t, k⟩, g⟩ := elabE_complete h hp.1 hC
        have f := elabE_fine hC.fine k
        have hC' := (hC.bind ks).push (some l) f g.2
        obtain ⟨⟨t', k'⟩, g'⟩ := elabBs_complete h' hp.2 hC'
        have w' := elabBs_wf _ _ _ hC'.fine k'
        obtain ⟨b, hb⟩ := seqBs_some (C := C) (mk := (.rcons l · .rnil)) (t := t) (t₂ := t')
          (Row.one_pre _ l s) ⟨f.2, trivial⟩ rfl w' ((Row.given_iff _).mp g'.2).2 hs
        exact ⟨⟨b, by simp only [elabBs, k, k']; exact hb⟩, g'.1.append g.1,
          seqRow_given (r₁ := .cons l _ .nil) ⟨g.2.rename _, trivial⟩ g'.2 hs⟩
    | C, _, _, _, .incl (ks := ks) (r := r) h h' hs, hp, hC => by
        obtain ⟨⟨t, k⟩, g⟩ := elabE_complete h hp.1 hC
        have f : (STy.str r).Fine (ks ++ C.kinds) := elabE_fine hC.fine k
        have hC' := (hC.bind ks).push none f g.2
        obtain ⟨⟨t', k'⟩, g'⟩ := elabBs_complete h' hp.2 hC'
        have w' := elabBs_wf _ _ _ hC'.fine k'
        obtain ⟨b, hb⟩ := seqBs_some (C := C) (mk := id) (t := t) (t₂ := t')
          f.2.1.pre f.2.2 ((Row.given_iff r).mp g.2).2 w' ((Row.given_iff _).mp g'.2).2 hs
        exact ⟨⟨b, by simp only [elabBs, k, k']; exact hb⟩, g'.1.append g.1,
          seqRow_given (Row.Given.rename (r := r) _ g.2) g'.2 hs⟩
end

/-- **Without rests, the elaborator accepts exactly what the rules allow**, with the same type and purity. -/
theorem elabE_iff {E : Exp} {η : Bool} {x : ATy} (hp : E.Plain) :
    (∃ t, elabE {} E = some ⟨η, x, t⟩) ↔ ElabE {} E η x :=
  ⟨fun ⟨_, h⟩ => elab_sound h, fun h => (elabE_complete h hp (fun _ h => by cases h)).1⟩

end OneML
