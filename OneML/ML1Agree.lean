import OneML.ML1

/-!
# OneML: without rests, it is 1ML (theorem 5 of `docs/1ml.md`)

* `ml_accepted`: whatever 1ML's rules accept, our elaborator accepts, with the same type up to the order of
  fields (without pure functions; see `ML1.lean`).
* `accepted_ml`: conversely, for `Simple` programs, where expressions used as types are paths, records and
  the like. Elsewhere we are more liberal: 1ML wants such an expression to be pure, we only want that it
  leaves no abstract type behind.
-/

namespace OneML

open RowModules (Label Tm)
open ML (Eff eff Pick fill)

/-! ## Contexts matter only for what is found in them -/

/-- `C'` knows everything `C` does. -/
structure Ctx.Le (C C' : Ctx) : Prop where
  kinds : C.kinds = C'.kinds
  has : ∀ x s, C.Has x s → C'.Has x s

theorem findVar_shift (f : STy → STy) (hf : ∀ s, (∃ r r', s = .str r ∧ f s = .str r' ∧
      ∀ x, r'.access x = (r.access x).map fun a => (a.1, f a.2)) ∨ (∀ r, s ≠ .str r) ∧ ∀ r, f s ≠ .str r)
    (x : String) : ∀ (E : List Entry) (k : Nat),
      findVar x (E.map fun e => { e with sig := f e.sig }) k = (findVar x E k).map fun a => (f a.1, a.2)
  | [], _ => rfl
  | e :: E, k => by
      have ih := findVar_shift f hf x E (k + 1)
      simp only [List.map_cons, findVar]
      split
      · split
        · rfl
        · exact ih
      · rcases hf e.sig with ⟨r, r', h, h', ha⟩ | ⟨h, h'⟩
        · rw [h', h]
          dsimp only
          rw [ha x]
          cases r.access x with
          | none => exact ih
          | some a => rfl
        · cases h₁ : f e.sig <;> first
            | exact (h' _ h₁).elim
            | (cases h₂ : e.sig <;> first
                | exact (h _ h₂).elim
                | exact ih)

theorem Ctx.has_bind {C : Ctx} {ks : List Kind} {x : String} {s : STy} :
    (C.bind ks).Has x s ↔ ∃ s₀, C.Has x s₀ ∧ s₀.rename (· + ks.length) = s := by
  have := findVar_shift (·.rename (· + ks.length)) (fun s => by
    cases s with
    | str r => exact .inl ⟨r, _, rfl, rfl, fun x => Row.access_rename _ x r⟩
    | _ => exact .inr ⟨by simp, by simp [STy.rename]⟩) x C.env 0
  unfold Ctx.Has Ctx.bind
  rw [this]
  constructor
  · rintro ⟨e, h⟩
    rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨s₀, e₀⟩, h₀, h⟩ := h
    cases h; exact ⟨s₀, ⟨e₀, h₀⟩, rfl⟩
  · rintro ⟨s₀, ⟨e, h⟩, rfl⟩
    exact ⟨e, by rw [h]; rfl⟩

theorem findVar_any (x : String) : ∀ (E : List Entry) (k k' : Nat) {s : STy} {t : Tm},
    findVar x E k = some (s, t) → ∃ t', findVar x E k' = some (s, t')
  | [], _, _, _, _, h => by simp [findVar] at h
  | e :: E, k, k', s, t, h => by
      simp only [findVar] at h ⊢
      split at h
      · split at h
        · rename_i hy; cases h; simp only [hy, ite_true]; exact ⟨_, rfl⟩
        · rename_i hy; simp only [hy, ite_false]; exact findVar_any x E _ _ h
      · split at h
        · split at h
          · cases h; exact ⟨_, rfl⟩
          · exact findVar_any x E _ _ h
        · exact findVar_any x E _ _ h

theorem Ctx.has_push_some {C : Ctx} {y x : String} {s₀ s : STy} :
    (C.push (some y) s₀).Has x s ↔ (y = x ∧ s₀ = s) ∨ (y ≠ x ∧ C.Has x s) := by
  unfold Ctx.Has Ctx.push
  simp only [findVar]
  by_cases h : y = x
  · simp only [h, ite_true, ne_eq, not_true_eq_false, false_and, or_false, true_and]
    exact ⟨fun ⟨e, h⟩ => by cases h; rfl, fun h => ⟨_, by rw [h]⟩⟩
  · simp only [h, ite_false, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    exact ⟨fun ⟨e, h⟩ => findVar_any x _ _ _ h, fun ⟨e, h⟩ => findVar_any x _ _ _ h⟩

theorem Ctx.has_push_str {C : Ctx} {x : String} {r : Row} {s : STy} :
    (C.push none (.str r)).Has x s ↔ r.look x = some s ∨ (r.look x = none ∧ C.Has x s) := by
  unfold Ctx.Has Ctx.push
  simp only [findVar, Row.look]
  cases h : r.access x with
  | some a =>
    obtain ⟨p, c⟩ := a
    simp only [Option.map_some, Option.some.injEq, reduceCtorEq, false_and, or_false]
    exact ⟨fun ⟨e, h⟩ => by cases h; rfl, fun h => ⟨_, by rw [h]⟩⟩
  | none =>
    simp only [Option.map_none, reduceCtorEq, true_and, false_or]
    exact ⟨fun ⟨e, h⟩ => findVar_any x _ _ _ h, fun ⟨e, h⟩ => findVar_any x _ _ _ h⟩

theorem Ctx.Le.bind {C C' : Ctx} (h : C.Le C') (ks : List Kind) : (C.bind ks).Le (C'.bind ks) where
  kinds := congrArg (ks ++ ·) h.kinds
  has x s hs := by
    obtain ⟨s₀, h₀, e⟩ := Ctx.has_bind.mp hs
    exact Ctx.has_bind.mpr ⟨s₀, h.has _ _ h₀, e⟩

theorem Ctx.Le.push {C C' : Ctx} (h : C.Le C') (y : String) (s : STy) :
    (C.push (some y) s).Le (C'.push (some y) s) where
  kinds := h.kinds
  has _ _ ht := Ctx.has_push_some.mpr ((Ctx.has_push_some.mp ht).imp id fun g => ⟨g.1, h.has _ _ g.2⟩)

theorem Ctx.Le.pushR {C C' : Ctx} (h : C.Le C') (r : Row) :
    (C.push none (.str r)).Le (C'.push none (.str r)) where
  kinds := h.kinds
  has _ _ ht := Ctx.has_push_str.mpr ((Ctx.has_push_str.mp ht).imp id fun g => ⟨g.1, h.has _ _ g.2⟩)

mutual
  theorem ElabT.weaken : ∀ {C C' : Ctx} {T : Ty} {x : ATy}, ElabT C T x → C.Le C' → ElabT C' T x
    | _, _, _, _, .path h hu, hc => .path (h.weaken hc) hu
    | _, _, _, _, .int, _ => .int
    | _, _, _, _, .bool, _ => .bool
    | _, _, _, _, .type, _ => .type
    | _, _, _, _, .rcd h, hc => .rcd (h.weaken hc)
    | _, _, _, _, .open_ h hr, hc => .open_ (h.weaken hc) hr
    | _, _, _, _, .openAs h hr he hu hl, hc =>
        .openAs (h.weaken hc) hr (he.weaken ((hc.bind _).pushR _)) hu (hc.kinds ▸ hl)
    | _, _, _, _, .fn h h', hc => .fn (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, .eqTy h, hc => .eqTy (h.weaken hc)
    | _, _, _, _, .eqAnn w h hu h' hw hs, hc =>
        .eqAnn w (h.weaken hc) hu (h'.weaken hc) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
  theorem ElabDs.weaken : ∀ {C C' : Ctx} {ks : List Kind} {r : Row} {Ds : Decs} {ks' : List Kind} {r' : Row},
      ElabDs C ks r Ds ks' r' → C.Le C' → ElabDs C' ks r Ds ks' r'
    | _, _, _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, _, _, _, .field h hs h', hc =>
        .field (h.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hs) (h'.weaken hc)
    | _, _, _, _, _, _, _, .incl h hs h', hc =>
        .incl (h.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hs) (h'.weaken hc)
  theorem ElabE.weaken : ∀ {C C' : Ctx} {E : Exp} {x : ATy}, ElabE C E x → C.Le C' → ElabE C' E x
    | _, _, _, _, .var h, hc => .var (hc.has _ _ h)
    | _, _, _, _, .lit, _ => .lit
    | _, _, _, _, .true, _ => .true
    | _, _, _, _, .false, _ => .false
    | _, _, _, _, .ite h hT h₁ h₂ s₁ s₂, hc => .ite (hc.has _ _ h) (hT.weaken hc) (h₁.weaken (hc.pushR _))
        (h₂.weaken (hc.pushR _)) (hc.kinds ▸ s₁) (hc.kinds ▸ s₂)
    | _, _, _, _, .ty h, hc => .ty (h.weaken hc)
    | _, _, _, _, .rcd h, hc => .rcd (h.weaken hc)
    | _, _, _, _, .dot h ha, hc => .dot (h.weaken hc) ha
    | _, _, _, _, .fn h h', hc => .fn (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, .app w hf hx hw hs, hc =>
        .app w (hc.has _ _ hf) (hc.has _ _ hx) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
    | _, _, _, _, .seal hx hT hs, hc => .seal (hc.has _ _ hx) (hT.weaken hc) (hc.kinds ▸ hs)
  theorem ElabBs.weaken : ∀ {C C' : Ctx} {Bs : Binds} {x : ATy}, ElabBs C Bs x → C.Le C' → ElabBs C' Bs x
    | _, _, _, _, .nil, _ => .nil
    | _, _, _, _, .field h h' hs, hc =>
        .field (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) (hc.kinds ▸ hs)
    | _, _, _, _, .incl h h' hs, hc =>
        .incl (h.weaken hc) (h'.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hs)
end

mutual
  theorem ML.T.weaken : ∀ {C C' : Ctx} {T : Ty} {x : ATy}, ML.T C T x → C.Le C' → ML.T C' T x
    | _, _, _, _, .path h, hc => .path (h.weaken hc)
    | _, _, _, _, .type, _ => .type
    | _, _, _, _, .bool, _ => .bool
    | _, _, _, _, .int, _ => .int
    | _, _, _, _, .str h, hc => .str (h.weaken hc)
    | _, _, _, _, .fun_ h h', hc => .fun_ (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, .singT h, hc => .singT (h.weaken hc)
    | _, _, _, _, .singA δ h h' hw hs, hc => .singA δ (h.weaken hc) (h'.weaken hc) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
  theorem ML.D.weaken : ∀ {C C' : Ctx} {Ds : Decs} {ks : List Kind} {r : Row}, ML.D C Ds ks r → C.Le C' →
      ML.D C' Ds ks r
    | _, _, _, _, _, .empty, _ => .empty
    | _, _, _, _, _, .var hl h h' hd, hc => .var hl (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) hd
    | _, _, _, _, _, .incl h h' hd, hc => .incl (h.weaken hc) (h'.weaken ((hc.bind _).pushR _)) hd
  theorem ML.E.weaken : ∀ {C C' : Ctx} {e : Exp} {η : Eff} {x : ATy}, ML.E C e η x → C.Le C' → ML.E C' e η x
    | _, _, _, _, _, .var h, hc => .var (hc.has _ _ h)
    | _, _, _, _, _, .type h, hc => .type (h.weaken hc)
    | _, _, _, _, _, .true, _ => .true
    | _, _, _, _, _, .false, _ => .false
    | _, _, _, _, _, .lit, _ => .lit
    | _, _, _, _, _, .if_ h h₁ h₂ hT s₁ s₂, hc => .if_ (hc.has _ _ h) (h₁.weaken (hc.pushR _))
        (h₂.weaken (hc.pushR _)) (hT.weaken hc) (hc.kinds ▸ s₁) (hc.kinds ▸ s₂)
    | _, _, _, _, _, .str h, hc => .str (h.weaken hc)
    | _, _, _, _, _, .dot h ha, hc => .dot (h.weaken hc) ha
    | _, _, _, _, _, .fun_ h h', hc => .fun_ (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, _, .app δ hf hx hw hs, hc =>
        .app δ (hc.has _ _ hf) (hc.has _ _ hx) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
    | _, _, _, _, _, .seal hx hT hs, hc => .seal (hc.has _ _ hx) (hT.weaken hc) (hc.kinds ▸ hs)
  theorem ML.B.weaken : ∀ {C C' : Ctx} {Bs : Binds} {η : Eff} {x : ATy}, ML.B C Bs η x → C.Le C' →
      ML.B C' Bs η x
    | _, _, _, _, _, .empty, _ => .empty
    | _, _, _, _, _, .var hl h h', hc => .var hl (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, _, .incl h h', hc => .incl (h.weaken hc) (h'.weaken ((hc.bind _).pushR _))
end

/-! ## Subtyping -/

theorem Pick.valid {Γ : KCtx} {ks : List Kind} {δ : Nat → STy} (h : Pick Γ ks δ) :
    Wits.Valid ⟨δ, fun _ => .nest .nil⟩ Γ ks where
  ty i hi := h.small i (List.getElem?_eq_some_iff.mp hi).1
  row i L hi := by cases h.types _ (List.mem_of_getElem? hi)

mutual
  theorem ML.S.sub : ∀ {Γ : KCtx} {s t : STy}, ML.S Γ s t → s.Fine Γ → t.Fine Γ → Sub Γ s t
    | _, _, _, .path, _, _ => .var
    | _, _, _, .bool, _, _ => .bool
    | _, _, _, .int, _, _ => .int
    | _, _, _, .type h h', hs, ht => .typ (h.sub hs ht) (h'.sub ht hs)
    | _, _, _, .str hr h₁ h₂, hs, ht => .str (.of_look _ (fun f hf => by
        have hl := ht.2.1.look hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
        exact ⟨c, hc, (h₂ _ _ _ hc hl).sub (Row.look_fine hs hc) (Row.look_fine ht hl)⟩)
        (fun j hj => by rw [hr] at hj; cases hj))
    | _, _, _, .fun_ δ hδ h h', hs, ht => .fn _ (Pick.valid hδ)
        (h.sub ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst (Pick.valid hδ).inst ⟨hs.1.1, hs.2.1⟩))
        (h'.sub (ATy.Fine.subst (Pick.valid hδ).inst ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩)
  theorem ML.SA.sub : ∀ {Γ : KCtx} {x y : ATy}, ML.SA Γ x y → x.Fine Γ → y.Fine Γ → SubA Γ x y
    | _, _, _, .abs _ hδ h, hx, hy =>
        .ex _ (Pick.valid hδ) (h.sub hx (STy.Fine.subst (Pick.valid hδ).inst hy))
end

theorem Valid.pick {Γ : KCtx} {ks : List Kind} {w : Wits} (h : w.Valid Γ ks) (hk : ∀ k ∈ ks, k = .ty) :
    Pick Γ ks w.ty where
  types := hk
  small i hi := by
    have : ks[i]? = some .ty := by
      rw [List.getElem?_eq_getElem hi]; exact congrArg some (hk _ (List.getElem_mem hi))
    exact h.ty i this

/-- For type variables only the type part of a choice is read. -/
theorem fill_valid {Γ : KCtx} {ks ks' : List Kind} {w : Wits} (h : w.Valid (ks' ++ Γ) ks)
    (hk : ∀ k ∈ ks, k = .ty) : (fill w.ty ks.length ks'.length).Valid (ks ++ Γ) (ks' ++ Γ) :=
  (Pick.valid (Valid.pick h hk)).inst

mutual
  theorem Row.subst_free (σ τ : Subst) (h : ∀ i, σ.ty i = τ.ty i) : ∀ r : Row, r.Given →
      (∀ f ∈ r.fields, f.2.subst σ = f.2.subst τ) → r.subst σ = r.subst τ
    | .nil, _, _ => rfl
    | .cons l s r, hr, hf => by
        simp only [Row.subst, hf (l, s) (List.mem_cons_self ..),
          Row.subst_free σ τ h r hr.2 fun f hm => hf f (List.mem_cons_of_mem _ hm)]
    | .tail t, hr, hf => by simp only [Row.subst, Tail.subst_free σ τ h t hr hf]
  theorem Tail.subst_free (σ τ : Subst) (h : ∀ i, σ.ty i = τ.ty i) : ∀ t : Tail, t.Given →
      (∀ f ∈ t.fields, f.2.subst σ = f.2.subst τ) → t.subst σ = t.subst τ
    | .var _, hr, _ => hr.elim
    | .nest r, hr, hf => by simp only [Tail.subst, Row.subst_free σ τ h r hr hf]
end

theorem lift_ty {σ τ : Subst} (h : ∀ i, σ.ty i = τ.ty i) (n : Nat) : ∀ i, (σ.lift n).ty i = (τ.lift n).ty i :=
  fun i => by simp only [Subst.lift, h]

mutual
  /-- Types without rests do not read what stands for a rest. -/
  theorem STy.subst_ty : ∀ {σ τ : Subst} (s : STy), s.Given → (∀ i, σ.ty i = τ.ty i) → s.subst σ = s.subst τ
    | _, _, .var i, _, h => h i
    | _, _, .int, _, _ => rfl
    | _, _, .bool, _, _ => rfl
    | _, _, .typ x, hs, h => by simp only [STy.subst, ATy.subst_ty x (ATy.Expl.given hs) h]
    | σ, τ, .str r, hs, h => by
        simp only [STy.subst]
        rw [Row.subst_free σ τ h r hs fun f hf => by
          have := (Row.given_iff r).mp hs |>.1 f hf
          have hw := Row.fields_wt hf
          exact STy.subst_ty f.2 this h]
    | _, _, .fn ks s x, hs, h => by
        simp only [STy.subst, STy.subst_ty s hs.2.1.given (lift_ty h _), ATy.subst_ty x hs.2.2 (lift_ty h _)]
  termination_by _ _ s => s.wt (fun _ => 0) 1
  decreasing_by all_goals simp only [STy.wt]; omega
  theorem ATy.subst_ty : ∀ {σ τ : Subst} (x : ATy), x.Given → (∀ i, σ.ty i = τ.ty i) → x.subst σ = x.subst τ
    | _, _, .ex ks s, hs, h => by simp only [ATy.subst, STy.subst_ty s hs.2 (lift_ty h _)]
  termination_by _ _ x => x.wt (fun _ => 0) 1
  decreasing_by simp only [ATy.wt]; omega
  theorem Row.fields_wt : ∀ {r : Row} {f : Label × STy}, f ∈ r.fields → f.2.wt (fun _ => 0) 1 < r.wt (fun _ => 0) 1
    | .nil, _, h => by simp [Row.fields] at h
    | .cons l s r, f, h => by
        simp only [Row.fields, List.mem_cons] at h
        simp only [Row.wt]
        rcases h with rfl | h
        · dsimp only; omega
        · have := Row.fields_wt h; omega
    | .tail t, f, h => by have := Tail.fields_wt (t := t) h; simp only [Row.wt]; omega
  termination_by r => r.wt (fun _ => 0) 1
  decreasing_by all_goals simp only [Row.wt]; omega
  theorem Tail.fields_wt : ∀ {t : Tail} {f : Label × STy}, f ∈ t.fields → f.2.wt (fun _ => 0) 1 < t.wt (fun _ => 0) 1
    | .var _, _, h => by simp [Tail.fields] at h
    | .nest r, f, h => by have := Row.fields_wt (r := r) h; simp only [Tail.wt]; omega
  termination_by t => t.wt (fun _ => 0) 1
  decreasing_by simp only [Tail.wt]; omega
end

theorem STy.fill_eq (w : Wits) (n m : Nat) {s : STy} (hs : s.Given) :
    s.subst (fill w.ty n m) = s.subst (w.inst n m) := STy.subst_ty s hs fun _ => rfl
theorem ATy.fill_eq (w : Wits) (n m : Nat) {x : ATy} (hs : x.Given) :
    x.subst (fill w.ty n m) = x.subst (w.inst n m) := ATy.subst_ty x hs fun _ => rfl

mutual
  theorem SubX.ml : ∀ {Γ : KCtx} {s t : STy}, SubX Γ s t → s.Given → t.Expl → s.Fine Γ → t.Fine Γ → ML.S Γ s t
    | _, _, _, .var, _, _, _, _ => .path
    | _, _, _, .int, _, _, _, _ => .int
    | _, _, _, .bool, _, _, _, _ => .bool
    | _, _, _, .typ h h', hs, ht, fs, ft =>
        .type (h.ml (ATy.Expl.given hs) ht fs ft) (h'.ml (ATy.Expl.given ht) hs ft fs)
    | _, _, _, .str h₁ h₂ _, hs, ht, fs, ft => .str ((Row.expl_iff _).mp ht).2 h₁ (fun l c c' hc hc' =>
        (h₂ l c c' hc hc').ml (Row.Given.look hs hc) (Row.Expl.look ht hc') (Row.look_fine fs hc)
          (Row.look_fine ft hc'))
    | _, _, _, .fn w hw _ h h', hs, ht, fs, ft =>
        .fun_ w.ty (Valid.pick hw hs.1.1)
          (by rw [STy.fill_eq w _ _ hs.2.1.given]
              exact h.ml ht.2.1.given (STy.Expl.subst hs.2.1 hw.inst fs.1.1) ⟨ft.1.1, ft.2.1⟩
                (STy.Fine.subst hw.inst ⟨fs.1.1, fs.2.1⟩))
          (by rw [ATy.fill_eq w _ _ hs.2.2]
              exact h'.ml (ATy.Given.subst hs.2.2 hw.inst fs.1.2) ht.2.2
                (ATy.Fine.subst hw.inst ⟨fs.1.2, fs.2.2⟩) ⟨ft.1.2, ft.2.2⟩)
  theorem SubXA.ml : ∀ {Γ : KCtx} {x y : ATy}, SubXA Γ x y → x.Given → y.Expl → x.Fine Γ → y.Fine Γ →
      ML.SA Γ x y
    | _, _, _, .ex w hw _ h, hx, hy, fx, fy =>
        .abs w.ty (Valid.pick hw hy.1.1) (by
          rw [STy.fill_eq w _ _ hy.2.given]
          exact h.ml hx.2 (STy.Expl.subst hy.2 hw.inst fy.1) fx (STy.Fine.subst hw.inst fy))
end

/-! ## Rows -/

theorem Row.rename_fields (f : Nat → Nat) (r : Row) :
    (r.rename f).fields = r.fields.map fun g => (g.1, g.2.rename f) := by
  rw [Row.rename_eq, Row.subst_fields]
  have : restFields (Subst.ren f) r.rest = [] := by cases r.rest <;> rfl
  rw [this, List.append_nil]
  exact List.map_congr_left fun g _ => by rw [STy.rename_eq]

theorem app_labels (a b : Row) (l : Label) : l ∈ (ML.Row.app a b).labels ↔ l ∈ a.labels ∨ l ∈ b.labels := by
  rw [ML.Row.app, Row.ofFlat_labels, List.map_append, List.mem_append]; rfl

theorem seqRow_app {Γ : KCtx} {a b : Row} (ha : a.rest = none) (hb : b.rest = none) (na : restLabel ∉ a.labels)
    (nb : restLabel ∉ b.labels) (hd : ∀ l ∈ a.labels, l ∉ b.labels) :
    seqRow Γ false a b = some (ML.Row.app a b) := by
  have hf : a.fields.filter (fun f => !b.labels.contains f.1) = a.fields := by
    rw [List.filter_eq_self]
    intro f hm; simpa using hd f.1 (List.mem_map_of_mem hm)
  simp only [seqRow, ha, hb, hf, ML.Row.app]
  exact ite_eq_left (by simp [na, nb])

theorem seqRow_minus {Γ : KCtx} {a b : Row} (ha : a.rest = none) (hb : b.rest = none) (na : restLabel ∉ a.labels)
    (nb : restLabel ∉ b.labels) : seqRow Γ true a b = some (ML.Row.app (ML.Row.minus a b) b) := by
  simp only [seqRow, ha, hb, ML.Row.app, ML.Row.minus, Row.ofFlat_fields]
  exact ite_eq_left (by simp [na, nb])

theorem one_look {l x : Label} {s : STy} (hl : l ≠ restLabel) :
    (Row.cons l s .nil).look x = if x = l then some s else none := by
  simp only [Row.look, Row.access, hl, ite_false]; split <;> rfl

theorem rename_zero (s : STy) : s.rename (· + 0) = s := by
  rw [STy.rename_eq]; exact (STy.subst_ext _ ⟨fun _ => rfl, fun _ => rfl⟩).trans (STy.subst_id s)
theorem ATy.rename_zero (x : ATy) : x.rename (· + 0) = x := by
  rw [ATy.rename_eq]; exact (ATy.subst_ext _ ⟨fun _ => rfl, fun _ => rfl⟩).trans (ATy.subst_id x)

theorem STy.unshift_zero (s : STy) : s.unshift 0 = some s := by
  simp only [STy.unshift]
  have : s.rename (· - 0) = s := OneML.rename_zero s
  rw [this, ite_eq_left (OneML.rename_zero s)]
theorem ATy.unshift_zero (x : ATy) : x.unshift 0 = some x := by
  simp only [ATy.unshift]
  have : x.rename (· - 0) = x := ATy.rename_zero x
  rw [this, ite_eq_left (ATy.rename_zero x)]

/-! ## Two ways of keeping track of declarations

1ML adds the declared names one by one; our elaborator keeps the record declared so far. -/

/-- The same things are found in both. -/
structure Ctx.Same (C C' : Ctx) : Prop where
  kinds : C.kinds = C'.kinds
  has : ∀ x s, C.Has x s ↔ C'.Has x s

theorem Ctx.Same.le {C C' : Ctx} (h : C.Same C') : C.Le C' := ⟨h.kinds, fun x s => (h.has x s).mp⟩
theorem Ctx.Same.ge {C C' : Ctx} (h : C.Same C') : C'.Le C := ⟨h.kinds.symm, fun x s => (h.has x s).mpr⟩

/-- The context after `∃ks. {r}` has been declared. -/
abbrev Ctx.after (C : Ctx) (ks : List Kind) (r : Row) : Ctx := (C.bind ks).push none (.str r)

theorem Ctx.has_bind_append {C : Ctx} {k ks : List Kind} {x : String} {t : STy} :
    (C.bind (k ++ ks)).Has x t ↔ ∃ t₀, (C.bind ks).Has x t₀ ∧ t₀.rename (· + k.length) = t := by
  simp only [Ctx.has_bind]
  constructor
  · rintro ⟨t₀, h, rfl⟩
    refine ⟨_, ⟨t₀, h, rfl⟩, ?_⟩
    rw [STy.rename_rename]; congr 1; funext i; simp only [List.length_append]; omega
  · rintro ⟨_, ⟨t₀, h, rfl⟩, rfl⟩
    refine ⟨t₀, h, ?_⟩
    rw [STy.rename_rename]; congr 1; funext i; simp only [List.length_append]; omega

/-- One more declaration, kept either way. -/
theorem same_step {A C : Ctx} {k ks : List Kind} {r q : Row} {A' : Ctx} (hA : A.Same (C.after ks r))
    (hk : A'.kinds = k ++ A.kinds) (d : Row)
    (hA' : ∀ x t, A'.Has x t ↔ d.look x = some t ∨ (d.look x = none ∧ (A.bind k).Has x t))
    (hq : ∀ x, q.look x = match d.look x with
      | some c => some c | none => (r.rename (· + k.length)).look x) : A'.Same (C.after (k ++ ks) q) where
  kinds := by
    rw [hk, hA.kinds]; exact (List.append_assoc ..).symm
  has x t := by
    rw [hA', Ctx.has_push_str, hq]
    cases d.look x with
    | some c => simp
    | none =>
      simp only [reduceCtorEq, true_and, false_or]
      rw [Ctx.has_bind, Row.look_rename, Ctx.has_bind_append]
      simp only [hA.has, Ctx.has_push_str]
      constructor
      · rintro ⟨t₀, h | ⟨h, h'⟩, rfl⟩
        · exact .inl (by rw [h]; rfl)
        · exact .inr ⟨by rw [h]; rfl, t₀, h', rfl⟩
      · rintro (h | ⟨h, t₀, h', rfl⟩)
        · rw [Option.map_eq_some_iff] at h
          obtain ⟨t₀, h, rfl⟩ := h; exact ⟨t₀, .inl h, rfl⟩
        · exact ⟨t₀, .inr ⟨Option.map_eq_none_iff.mp h, h'⟩, rfl⟩

theorem has_push_one {C : Ctx} {l : Label} {s : STy} (hl : l ≠ restLabel) (x : String) (t : STy) :
    (C.push (some l) s).Has x t ↔ (Row.cons l s .nil).look x = some t ∨
      ((Row.cons l s .nil).look x = none ∧ C.Has x t) := by
  rw [Ctx.has_push_some, one_look hl]
  by_cases h : x = l
  · subst h; simp
  · simp [h, show l ≠ x from fun e => h e.symm]

/-- The start: nothing declared. -/
theorem same_start (C : Ctx) : C.Same (C.after [] .nil) where
  kinds := rfl
  has x s := by
    rw [Ctx.has_push_str, Ctx.has_bind]
    simp only [Row.look, Row.access, Option.map_none, reduceCtorEq, true_and, false_or, List.length_nil,
      OneML.rename_zero, exists_eq_right]

/-- A row written flat. -/
def Row.Flat (r : Row) : Prop := r = Row.ofFlat r.fields none

theorem app_flat (a b : Row) : (ML.Row.app a b).Flat := by
  simp only [Row.Flat, ML.Row.app, Row.ofFlat_fields]

theorem app_congr {a b c d : Row} (h : a.fields ++ b.fields = c.fields ++ d.fields) :
    ML.Row.app a b = ML.Row.app c d := by simp only [ML.Row.app, h]

theorem app_fields (a b : Row) : (ML.Row.app a b).fields = a.fields ++ b.fields := Row.ofFlat_fields _ _

theorem rename_fields_add (r : Row) (a b : Nat) :
    ((r.rename (· + a)).rename (· + b)).fields = (r.rename (· + (b + a))).fields := by
  simp only [Row.rename_fields, List.map_map, Function.comp_def, STy.rename_rename]
  refine List.map_congr_left fun g _ => ?_
  congr 2; funext i; omega

/-! ## 1ML's derivations are ours -/

/-- What is known of the record declared so far. -/
structure Declared (C : Ctx) (ks : List Kind) (r : Row) : Prop where
  fine : (STy.str r).Fine (ks ++ C.kinds)
  roots : Roots ks (.str r)
  expl : r.Expl

theorem Declared.start (C : Ctx) : Declared C [] .nil := ⟨Row.nil_fine _, ⟨by simp, by simp⟩, trivial⟩

theorem Declared.good {C : Ctx} {ks : List Kind} {r : Row} (hC : C.Good) (h : Declared C ks r) :
    (C.after ks r).Good := (hC.bind ks).push none h.fine (STy.Expl.given (s := .str r) h.expl)

theorem Declared.step {C : Ctx} {ks ks' : List Kind} {r r' : Row} {Ds : Decs} (hC : C.Good) (h : Declared C ks r)
    (d : ElabDs C ks r Ds ks' r') (hp : Ds.Plain) : Declared C ks' r' :=
  have := (elabDs_complete d hp hC h.fine h.roots h.expl).1
  ⟨this.1, this.2.1, this.2.2⟩

theorem expl_rest {r : Row} (h : r.Expl) : r.rest = none := ((Row.expl_iff r).mp h).2
theorem given_rest {r : Row} (h : r.Given) : r.rest = none := ((Row.given_iff r).mp h).2

theorem shift_rest {r : Row} (n : Nat) (h : r.rest = none) : (r.rename (· + n)).rest = none := by
  rw [Row.rename_rest, h]; rfl

/-- The next record, and its lookup. -/
theorem step_look {Γ : KCtx} {ks k : List Kind} {r d : Row} (hr : (STy.str r).Fine (ks ++ Γ))
    (hd : (STy.str d).Fine (k ++ (ks ++ Γ)))
    (h : seqRow (k ++ (ks ++ Γ)) false (r.rename (· + k.length)) d = some (ML.Row.app (r.rename (· + k.length)) d))
    (x : Label) : (ML.Row.app (r.rename (· + k.length)) d).look x = match d.look x with
      | some c => some c | none => (r.rename (· + k.length)).look x :=
  seqRow_look (hr.2.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hr.2.2) hd.2.1.pre hd.2.2 h x

theorem one_fine {Γ : KCtx} {l : Label} {s : STy} (hl : l ≠ restLabel) (h : s.Fine Γ) :
    (STy.str (.cons l s .nil)).Fine Γ :=
  ⟨⟨h.1, trivial⟩, (Row.one_pre Γ l s).ok (by simpa [Row.labels, Row.fields] using fun e => hl e.symm),
    h.2, trivial⟩

mutual
  theorem ML.T.elab : ∀ {C : Ctx} {T : Ty} {x : ATy}, ML.T C T x → T.Plain → C.Good → ElabT C T x
    | _, _, _, .path h, hp, hC => .path (h.elab hp hC) (ATy.unshift_zero _)
    | _, _, _, .type, _, _ => .type
    | _, _, _, .bool, _, _ => .bool
    | _, _, _, .int, _, _ => .int
    | C, _, _, .str (Ds := Ds) (ks := ks) (r := r) h, hp, hC => by
        have := ML.D.elab h hp hC (C := C) (ks := []) (r := .nil) hC (same_start C) (.start C) rfl (by simp [Row.labels, Row.fields])
        rw [List.append_nil] at this
        have e : ML.Row.app (Row.nil.rename (· + ks.length)) r = r := by
          simp only [ML.Row.app, Row.rename, Row.fields, List.nil_append]; exact (ML.D.flat h).symm
        rw [e] at this; exact .rcd this
    | C, _, _, .fun_ h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := (elabT_complete d hp.1 hC).1
        exact .fn d (h'.elab hp.2 ((hC.bind _).push _ g.1 g.2.2.given))
    | _, _, _, .singT h, hp, hC => .eqTy (h.elab hp hC)
    | C, _, _, .singA (ks := ks) δ h h' hδ hs, hp, hC => by
        have d := h.elab hp.1 hC
        have d' := h'.elab hp.2 hC
        have v : (fill δ ks.length 0).Valid (ks ++ C.kinds) C.kinds := Wits.Valid.inst (ks' := []) (Pick.valid hδ)
        exact .eqAnn _ d (STy.unshift_zero _) d' (Pick.valid hδ)
          (hs.sub (elabE_complete d hp.1 hC).1.1 (STy.Fine.subst v (elabT_complete d' hp.2 hC).1.1))
  theorem ML.D.flat : ∀ {C : Ctx} {Ds : Decs} {ks : List Kind} {r : Row}, ML.D C Ds ks r → r.Flat
    | _, _, _, _, .empty => rfl
    | _, _, _, _, .var .. => app_flat _ _
    | _, _, _, _, .incl .. => app_flat _ _
  theorem ML.D.elab : ∀ {A : Ctx} {Ds : Decs} {k₂ : List Kind} {r₂ : Row}, ML.D A Ds k₂ r₂ → Ds.Plain → A.Good →
      ∀ {C : Ctx} {ks : List Kind} {r : Row}, C.Good → A.Same (C.after ks r) → Declared C ks r → r.Flat →
        (∀ l ∈ r.labels, l ∉ r₂.labels) →
        ElabDs C ks r Ds (k₂ ++ ks) (ML.Row.app (r.rename (· + k₂.length)) r₂)
    | _, _, _, _, .empty, _, _, C, ks, r, _, _, _, hf, _ => by
        have : ML.Row.app (r.rename (· + ([] : List Kind).length)) .nil = r := by
          simp only [ML.Row.app, Row.rename_fields, List.length_nil, OneML.rename_zero, Row.fields,
            List.append_nil, List.map_id']
          exact hf.symm
        rw [this]; exact .nil
    | A, _, _, _, .var (l := l) (Ds := Ds) (k := k) (s := s) (k' := k') (r := r') hl hT hD hn, hp, hA, C, ks, r,
        hC, hs, hd, hf, dj => by
        have eT := hT.elab hp.1 hA
        have g := (elabT_complete eT hp.1 hA).1
        have gs : s.Fine (k ++ (ks ++ C.kinds)) := by have := g.1; rw [hs.kinds] at this; exact this
        have fd := one_fine hl gs
        have hlr : l ∉ r.labels := fun h => dj l h ((app_labels _ _ l).mpr (.inl (by simp [Row.labels, Row.fields])))
        have sq := seqRow_app (Γ := k ++ (ks ++ C.kinds)) (a := r.rename (· + k.length)) (b := .cons l s .nil)
          (shift_rest _ (expl_rest hd.expl)) rfl (by rw [Row.rename_labels]; exact hd.fine.2.1.2.1) fd.2.1.2.1
          (by rw [Row.rename_labels]; intro m hm; simp only [Row.labels, Row.fields, List.map_cons, List.map_nil,
                List.mem_singleton]; exact fun e => hlr (e ▸ hm))
        have look := step_look hd.fine fd sq
        have sq' := sq
        rw [← List.append_assoc] at sq'
        have eT' := eT.weaken hs.le
        have hd' := hd.step hC (.field eT' sq' .nil) ⟨hp.1, trivial⟩
        have hs' : ((A.bind k).push (some l) s).Same (C.after (k ++ ks) _) :=
          same_step hs rfl _ (has_push_one hl) look
        have := ML.D.elab hD hp.2 ((hA.bind k).push _ g.1 g.2.2.given) hC hs' hd' (app_flat _ _) (by
          intro m hm h
          rw [app_labels] at hm
          rcases hm with hm | hm
          · rw [Row.rename_labels] at hm
            exact dj m hm ((app_labels _ _ m).mpr (.inr h))
          · simp only [Row.labels, Row.fields, List.map_cons, List.map_nil, List.mem_singleton] at hm
            exact hn (hm ▸ h))
        rw [← List.append_assoc] at this
        refine .field eT' sq' ?_
        refine cast (congrArg (ElabDs C (k ++ ks) _ Ds (k' ++ k ++ ks)) ?_) this
        · refine app_congr ?_
          rw [app_fields, Row.rename_fields, app_fields, List.map_append, ← Row.rename_fields, rename_fields_add]
          simp only [Row.fields, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
            List.nil_append, List.length_append]
    | A, _, _, _, .incl (Ds := Ds) (k := k) (q := q) (k' := k') (r := r') hT hD hn, hp, hA, C, ks, r,
        hC, hs, hd, hf, dj => by
        have eT := hT.elab hp.1 hA
        have g := (elabT_complete eT hp.1 hA).1
        have fd : (STy.str q).Fine (k ++ (ks ++ C.kinds)) := by have := g.1; rw [hs.kinds] at this; exact this
        have sq := seqRow_app (Γ := k ++ (ks ++ C.kinds)) (a := r.rename (· + k.length)) (b := q)
          (shift_rest _ (expl_rest hd.expl)) (expl_rest g.2.2) (by rw [Row.rename_labels]; exact hd.fine.2.1.2.1)
          fd.2.1.2.1 (by
            rw [Row.rename_labels]; intro m hm h
            exact dj m hm ((app_labels _ _ m).mpr (.inl (by rw [Row.rename_labels]; exact h))))
        have look := step_look hd.fine fd sq
        have sq' := sq
        rw [← List.append_assoc] at sq'
        have eT' := eT.weaken hs.le
        have hd' := hd.step hC (.incl eT' sq' .nil) ⟨hp.1, trivial⟩
        have hs' : ((A.bind k).push none (.str q)).Same (C.after (k ++ ks) _) :=
          same_step hs rfl _ (fun _ _ => Ctx.has_push_str) look
        have := ML.D.elab hD hp.2 ((hA.bind k).push _ g.1 g.2.2.given) hC hs' hd' (app_flat _ _) (by
          intro m hm h
          rw [app_labels] at hm
          rcases hm with hm | hm
          · rw [Row.rename_labels] at hm
            exact dj m hm ((app_labels _ _ m).mpr (.inr h))
          · exact hn m hm h)
        rw [← List.append_assoc] at this
        refine .incl eT' sq' ?_
        refine cast (congrArg (ElabDs C (k ++ ks) _ Ds (k' ++ k ++ ks)) ?_) this
        · refine app_congr ?_
          rw [app_fields, Row.rename_fields, app_fields, List.map_append, ← Row.rename_fields, rename_fields_add]
          simp only [Row.rename_fields, List.append_assoc, List.length_append]
  theorem ML.E.elab : ∀ {C : Ctx} {e : Exp} {η : Eff} {x : ATy}, ML.E C e η x → e.Plain → C.Good → ElabE C e x
    | _, _, _, _, .var h, _, _ => .var h
    | _, _, _, _, .type h, hp, hC => .ty (h.elab hp hC)
    | _, _, _, _, .true, _, _ => .true
    | _, _, _, _, .false, _, _ => .false
    | _, _, _, _, .lit, _, _ => .lit
    | C, _, _, _, .if_ h h₁ h₂ hT s₁ s₂, hp, hC => by
        have hC' : (C.push none (.str .nil)).Good := hC.push none (Row.nil_fine _) trivial
        have d₁ := h₁.elab hp.1 hC'
        have d₂ := h₂.elab hp.2.1 hC'
        have dT := hT.elab hp.2.2 hC
        have f := (elabT_complete dT hp.2.2 hC).1.1
        exact .ite h dT d₁ d₂ (s₁.sub (elabE_complete d₁ hp.1 hC').1.1 f) (s₂.sub (elabE_complete d₂ hp.2.1 hC').1.1 f)
    | _, _, _, _, .str h, hp, hC => .rcd (h.elab hp hC)
    | _, _, _, _, .dot h hl, hp, hC => (Row.look_some hl).elim fun _ ha => .dot (h.elab hp hC) ha
    | _, _, _, _, .fun_ h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := (elabT_complete d hp.1 hC).1
        exact .fn d (h'.elab hp.2 ((hC.bind _).push _ g.1 g.2.2.given))
    | C, _, _, _, .app (ks := ks) (s := s) (y := y) δ hf hx hδ hs, _, hC => by
        have ff := (find_good hC hf)
        have v : (fill δ ks.length 0).Valid (ks ++ C.kinds) C.kinds := Wits.Valid.inst (ks' := []) (Pick.valid hδ)
        exact .app _ hf hx (Pick.valid hδ) (hs.sub (find_good hC hx).1
          (STy.Fine.subst v ⟨ff.1.1.1, ff.1.2.1⟩))
    | _, _, _, _, .seal hx hT hs, hp, hC => by
        have dT := hT.elab hp hC
        exact .seal hx dT (hs.sub (find_good hC hx).1 (elabT_complete dT hp hC).1.1)
  theorem ML.B.elab : ∀ {C : Ctx} {Bs : Binds} {η : Eff} {x : ATy}, ML.B C Bs η x → Bs.Plain → C.Good → ElabBs C Bs x
    | _, _, _, _, .empty, _, _ => .nil
    | C, _, _, _, .var (l := l) (k := k) (s := s) (k' := k') (r := r) hl h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := (elabE_complete d hp.1 hC).1
        have hC' := (hC.bind k).push (some l) g.1 g.2.2
        have d' := h'.elab hp.2 hC'
        have g' := (elabBs_complete d' hp.2 hC').1
        refine .field d d' ?_
        refine seqRow_minus rfl (given_rest g'.2.2) ?_ g'.1.2.1.2.1
        simpa [Row.rename, Row.labels, Row.fields] using fun e => hl e.symm
    | C, _, _, _, .incl (k := k) (q := q) (k' := k') (r := r) h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := (elabE_complete d hp.1 hC).1
        have hC' := (hC.bind k).push none g.1 g.2.2
        have d' := h'.elab hp.2 hC'
        have g' := (elabBs_complete d' hp.2 hC').1
        exact .incl d d' (seqRow_minus (shift_rest _ (given_rest g.2.2)) (given_rest g'.2.2)
          (by rw [Row.rename_labels]; exact g.1.2.1.2.1) g'.1.2.1.2.1)
end

/-- **Whatever 1ML accepts, we accept**, with the same type up to the order of fields. -/
theorem ml_accepted {e : Exp} {η : Eff} {x : ATy} (h : ML.E {} e η x) (hp : e.Plain) :
    ∃ x' t, elabE {} e = some (x', t) ∧ EqvA x x' := by
  have hC : Ctx.Good {} := fun _ h => by cases h
  exact (elabE_complete (h.elab hp hC) hp hC).2 [] .nil (fun _ h => by cases h)

/-! ## Our derivations are 1ML's, for simple programs -/

mutual
  /-- Expressions whose value is there without computing: pure in 1ML, and they make no abstract types. -/
  def Exp.Static : Exp → Prop
    | .var _ | .lit _ | .true | .false | .ty _ | .fn _ _ _ => True
    | .dot e _ => e.Static
    | .rcd Bs => Bs.Static
    | .ite _ _ _ _ | .app _ _ | .seal _ _ => False
  def Binds.Static : Binds → Prop
    | .nil => True
    | .field _ e Bs => e.Static ∧ Bs.Static
    | .incl e Bs => e.Static ∧ Bs.Static
end

mutual
  /-- No rests, and expressions used in types are `Static`. -/
  def Ty.Simple : Ty → Prop
    | .path e => e.Static ∧ e.Simple
    | .int | .bool | .type => True
    | .rcd Ds => Ds.Simple
    | .open_ _ _ | .openAs _ _ _ => False
    | .fn _ T U => T.Simple ∧ U.Simple
    | .eqTy T => T.Simple
    | .eqAnn e T => e.Static ∧ e.Simple ∧ T.Simple
  def Decs.Simple : Decs → Prop
    | .nil => True
    | .field _ T Ds => T.Simple ∧ Ds.Simple
    | .incl T Ds => T.Simple ∧ Ds.Simple
  def Exp.Simple : Exp → Prop
    | .var _ | .lit _ | .true | .false | .app _ _ => True
    | .ite _ e₁ e₂ T => e₁.Simple ∧ e₂.Simple ∧ T.Simple
    | .ty T => T.Simple
    | .rcd Bs => Bs.Simple
    | .dot e _ => e.Simple
    | .fn _ T e => T.Simple ∧ e.Simple
    | .seal _ T => T.Simple
  def Binds.Simple : Binds → Prop
    | .nil => True
    | .field _ e Bs => e.Simple ∧ Bs.Simple
    | .incl e Bs => e.Simple ∧ Bs.Simple
end

mutual
  theorem Ty.Simple.plain : ∀ {T : Ty}, T.Simple → T.Plain
    | .path e, h => Exp.Simple.plain (e := e) h.2
    | .int, _ | .bool, _ | .type, _ => trivial
    | .rcd Ds, h => Decs.Simple.plain (Ds := Ds) h
    | .open_ _ _, h | .openAs _ _ _, h => h.elim
    | .fn _ T U, h => ⟨Ty.Simple.plain (T := T) h.1, Ty.Simple.plain (T := U) h.2⟩
    | .eqTy T, h => Ty.Simple.plain (T := T) h
    | .eqAnn e T, h => ⟨Exp.Simple.plain (e := e) h.2.1, Ty.Simple.plain (T := T) h.2.2⟩
  theorem Decs.Simple.plain : ∀ {Ds : Decs}, Ds.Simple → Ds.Plain
    | .nil, _ => trivial
    | .field _ T Ds, h => ⟨Ty.Simple.plain (T := T) h.1, Decs.Simple.plain (Ds := Ds) h.2⟩
    | .incl T Ds, h => ⟨Ty.Simple.plain (T := T) h.1, Decs.Simple.plain (Ds := Ds) h.2⟩
  theorem Exp.Simple.plain : ∀ {e : Exp}, e.Simple → e.Plain
    | .var _, _ | .lit _, _ | .true, _ | .false, _ | .app _ _, _ => trivial
    | .ite _ e₁ e₂ T, h => ⟨Exp.Simple.plain (e := e₁) h.1, Exp.Simple.plain (e := e₂) h.2.1,
        Ty.Simple.plain (T := T) h.2.2⟩
    | .ty T, h => Ty.Simple.plain (T := T) h
    | .rcd Bs, h => Binds.Simple.plain (Bs := Bs) h
    | .dot e _, h => Exp.Simple.plain (e := e) h
    | .fn _ T e, h => ⟨Ty.Simple.plain (T := T) h.1, Exp.Simple.plain (e := e) h.2⟩
    | .seal _ T, h => Ty.Simple.plain (T := T) h
  theorem Binds.Simple.plain : ∀ {Bs : Binds}, Bs.Simple → Bs.Plain
    | .nil, _ => trivial
    | .field _ e Bs, h => ⟨Exp.Simple.plain (e := e) h.1, Binds.Simple.plain (Bs := Bs) h.2⟩
    | .incl e Bs, h => ⟨Exp.Simple.plain (e := e) h.1, Binds.Simple.plain (Bs := Bs) h.2⟩
end

mutual
  /-- Static expressions are pure and make no abstract types. -/
  theorem ML.E.static : ∀ {C : Ctx} {e : Exp} {η : Eff} {x : ATy}, ML.E C e η x → e.Static →
      η = .P ∧ ∃ s, x = .ex [] s
    | _, _, _, _, .var _, _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .type _, _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .true, _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .false, _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .lit, _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .if_ .., h => h.elim
    | _, _, _, _, .str h, hs => h.static hs
    | _, _, _, _, .dot h _, hs => by
        obtain ⟨rfl, s, e⟩ := h.static hs
        cases e; exact ⟨rfl, _, rfl⟩
    | _, _, _, _, .fun_ .., _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .app .., h => h.elim
    | _, _, _, _, .seal .., h => h.elim
  theorem ML.B.static : ∀ {C : Ctx} {Bs : Binds} {η : Eff} {x : ATy}, ML.B C Bs η x → Bs.Static →
      η = .P ∧ ∃ s, x = .ex [] s
    | _, _, _, _, .empty, _ => ⟨rfl, _, rfl⟩
    | _, _, _, _, .var _ h h', hs => by
        obtain ⟨rfl, s, e⟩ := h.static hs.1
        obtain ⟨rfl, s', e'⟩ := h'.static hs.2
        cases e; cases e'; exact ⟨rfl, _, rfl⟩
    | _, _, _, _, .incl h h', hs => by
        obtain ⟨rfl, s, e⟩ := h.static hs.1
        obtain ⟨rfl, s', e'⟩ := h'.static hs.2
        cases e; cases e'; exact ⟨rfl, _, rfl⟩
end

theorem Ctx.Same.refl (C : Ctx) : C.Same C := ⟨rfl, fun _ _ => Iff.rfl⟩
theorem Ctx.Same.symm {C C' : Ctx} (h : C.Same C') : C'.Same C := ⟨h.kinds.symm, fun x s => (h.has x s).symm⟩

theorem seqRow_false_eq {Γ : KCtx} {a b r : Row} (ha : a.rest = none) (hb : b.rest = none)
    (h : seqRow Γ false a b = some r) : r = ML.Row.app a b := by
  obtain ⟨na, nb, -, hd⟩ := seqRow_inv h
  rw [seqRow_app ha hb na nb (hd rfl)] at h; exact (Option.some.inj h).symm

theorem seqRow_true_eq {Γ : KCtx} {a b r : Row} (ha : a.rest = none) (hb : b.rest = none)
    (h : seqRow Γ true a b = some r) : r = ML.Row.app (ML.Row.minus a b) b := by
  obtain ⟨na, nb, -, -⟩ := seqRow_inv h
  rw [seqRow_minus ha hb na nb] at h; exact (Option.some.inj h).symm

mutual
  theorem ElabT.ml : ∀ {C : Ctx} {T : Ty} {x : ATy}, ElabT C T x → T.Simple → C.Good → ML.T C T x
    | _, _, _, .path h hu, hp, hC => by
        obtain ⟨η, h'⟩ := h.ml hp.2 hC
        obtain ⟨rfl, s, e⟩ := h'.static hp.1
        cases e
        rw [List.length_nil, ATy.unshift_zero] at hu; cases hu
        exact .path h'
    | _, _, _, .int, _, _ => .int
    | _, _, _, .bool, _, _ => .bool
    | _, _, _, .type, _, _ => .type
    | C, _, _, .rcd h, hp, hC => by
        obtain ⟨k₂, r₂, hk, hr, hD, -⟩ := ElabDs.ml h hp hC (same_start C) (.start C)
        rw [List.append_nil] at hk; subst hk
        have e : ∀ n, ML.Row.app (Row.nil.rename (· + n)) r₂ = r₂ := fun n => by
          simp only [ML.Row.app, Row.rename, Row.fields, List.nil_append]; exact (ML.D.flat hD).symm
        rcases hr with ⟨-, hr⟩ | ⟨rfl, rfl, hr⟩
        · rw [e] at hr; subst hr; exact .str hD
        · subst hr; exact .str hD
    | _, _, _, .open_ _ _, hp, _ => hp.elim
    | _, _, _, .openAs _ _ _ _ _, hp, _ => hp.elim
    | C, _, _, .fn h h', hp, hC => by
        have g := (elabT_complete h hp.1.plain hC).1
        exact .fun_ (h.ml hp.1 hC) (h'.ml hp.2 ((hC.bind _).push _ g.1 g.2.2.given))
    | _, _, _, .eqTy h, hp, hC => .singT (h.ml hp hC)
    | C, _, _, .eqAnn (ks := ks) (s := s) w he hu hT hw hs, hp, hC => by
        have gT := (elabT_complete hT hp.2.2.plain hC).1
        have ge := (elabE_complete he hp.2.1.plain hC).1
        obtain ⟨η, d⟩ := he.ml hp.2.1 hC
        obtain ⟨rfl, s', e⟩ := d.static hp.1
        cases e
        rw [List.length_nil, STy.unshift_zero] at hu; cases hu
        have fT : s.Fine (ks ++ C.kinds) := gT.1
        have v : (w.inst ks.length 0).Valid (ks ++ C.kinds) C.kinds := Wits.Valid.inst (ks' := []) hw
        have es := gT.2.2.subst v fT.1
        have hs' := (hs.exact ge.2.2 es ge.1 (fT.subst v)).ml ge.2.2 es ge.1 (fT.subst v)
        rw [← STy.fill_eq w _ _ gT.2.2.given] at hs' ⊢
        exact .singA w.ty d (hT.ml hp.2.2 hC) (Valid.pick hw gT.2.1.1) hs'
  /-- The result is the record so far followed by the new declarations; with no declaration it is the record. -/
  theorem ElabDs.ml : ∀ {C : Ctx} {ks : List Kind} {r : Row} {Ds : Decs} {ks' : List Kind} {r' : Row},
      ElabDs C ks r Ds ks' r' → Ds.Simple → C.Good → ∀ {A : Ctx}, A.Same (C.after ks r) → Declared C ks r →
        ∃ k₂ r₂, ks' = k₂ ++ ks ∧
          ((Ds ≠ .nil ∧ r' = ML.Row.app (r.rename (· + k₂.length)) r₂) ∨ (k₂ = [] ∧ r₂ = .nil ∧ r' = r)) ∧
          ML.D A Ds k₂ r₂ ∧ ∀ l ∈ r.labels, l ∉ r₂.labels
    | _, _, _, _, _, _, .nil, _, _, _, _, _ => ⟨[], .nil, rfl, .inr ⟨rfl, rfl, rfl⟩, .empty,
        fun _ _ => by simp [Row.labels, Row.fields]⟩
    | C, ks, r, _, _, _, .field (l := l) (Ds := Ds) (k := k) (s := s) (r₁ := q) hT hq hD, hp, hC, A, hs, hd => by
        have hG := hd.good hC
        have g := (elabT_complete hT hp.1.plain hG).1
        have hd' := hd.step hC (.field hT hq .nil) ⟨hp.1.plain, trivial⟩
        have rs := shift_rest k.length (expl_rest hd.expl)
        obtain ⟨-, nl, -, dj⟩ := seqRow_inv hq
        have hl : l ≠ restLabel := by
          simpa [Row.labels, Row.fields, eq_comm] using nl
        have hlr : l ∉ r.labels := by
          intro h
          exact dj rfl l (by rw [Row.rename_labels]; exact h) (by simp [Row.labels, Row.fields])
        have hq' := seqRow_false_eq rs rfl hq
        subst hq'
        rw [List.append_assoc] at hq
        have look := step_look hd.fine (one_fine hl g.1) hq
        have hs' : ((A.bind k).push (some l) s).Same (C.after (k ++ ks) _) :=
          same_step hs rfl _ (has_push_one hl) look
        obtain ⟨k₂, r₂, e, e', h', dj'⟩ := ElabDs.ml hD hp.2 hC hs' hd'
        have hlr₂ : l ∉ r₂.labels := dj' l ((app_labels _ _ l).mpr (.inr (by simp [Row.labels, Row.fields])))
        refine ⟨k₂ ++ k, _, by rw [e, List.append_assoc], .inl ⟨by simp, ?_⟩,
          .var hl ((hT.ml hp.1 hG).weaken hs.ge) h' hlr₂, fun m hm h => ?_⟩
        · have key : ML.Row.app ((ML.Row.app (r.rename (· + k.length)) (.cons l s .nil)).rename (· + k₂.length)) r₂ =
              ML.Row.app (r.rename (· + (k₂ ++ k).length))
                (ML.Row.app (.cons l (s.rename (· + k₂.length)) .nil) r₂) := by
            refine app_congr ?_
            rw [app_fields, Row.rename_fields, app_fields, List.map_append, ← Row.rename_fields, rename_fields_add]
            simp only [Row.fields, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
              List.nil_append, List.length_append]
          rw [← key]
          rcases e' with ⟨-, e'⟩ | ⟨rfl, rfl, e'⟩
          · exact e'
          · rw [e']
            simp only [ML.Row.app, Row.rename_fields, List.length_nil, OneML.rename_zero, Row.fields,
              List.append_nil, Row.ofFlat_fields, List.map_id']
        · rw [app_labels] at h
          rcases h with h | h
          · simp only [Row.labels, Row.fields, List.map_cons, List.map_nil, List.mem_singleton] at h
            exact hlr (h ▸ hm)
          · exact dj' m ((app_labels _ _ m).mpr (.inl (by rw [Row.rename_labels]; exact hm))) h
    | C, ks, r, _, _, _, .incl (Ds := Ds) (k := k) (r₂ := d) (r₁ := q) hT hq hD, hp, hC, A, hs, hd => by
        have hG := hd.good hC
        have g := (elabT_complete hT hp.1.plain hG).1
        have hd' := hd.step hC (.incl hT hq .nil) ⟨hp.1.plain, trivial⟩
        have rs := shift_rest k.length (expl_rest hd.expl)
        obtain ⟨-, -, -, dj⟩ := seqRow_inv hq
        have hq' := seqRow_false_eq rs (expl_rest g.2.2) hq
        subst hq'
        rw [List.append_assoc] at hq
        have look := step_look hd.fine (d := d) g.1 hq
        have hs' : ((A.bind k).push none (.str d)).Same (C.after (k ++ ks) _) :=
          same_step hs rfl _ (fun _ _ => Ctx.has_push_str) look
        obtain ⟨k₂, r₂, e, e', h', dj'⟩ := ElabDs.ml hD hp.2 hC hs' hd'
        refine ⟨k₂ ++ k, _, by rw [e, List.append_assoc], .inl ⟨by simp, ?_⟩,
          .incl ((hT.ml hp.1 hG).weaken hs.ge) h' (fun m hm => dj' m ((app_labels _ _ m).mpr (.inr hm))),
          fun m hm h => ?_⟩
        · have key : ML.Row.app ((ML.Row.app (r.rename (· + k.length)) d).rename (· + k₂.length)) r₂ =
              ML.Row.app (r.rename (· + (k₂ ++ k).length)) (ML.Row.app (d.rename (· + k₂.length)) r₂) := by
            refine app_congr ?_
            rw [app_fields, Row.rename_fields, app_fields, List.map_append, ← Row.rename_fields, rename_fields_add]
            simp only [Row.rename_fields, List.append_assoc, List.length_append]
          rw [← key]
          rcases e' with ⟨-, e'⟩ | ⟨rfl, rfl, e'⟩
          · exact e'
          · rw [e']
            simp only [ML.Row.app, Row.rename_fields, List.length_nil, OneML.rename_zero, Row.fields,
              List.append_nil, Row.ofFlat_fields, List.map_id']
        · rw [app_labels] at h
          rcases h with h | h
          · rw [Row.rename_labels] at h
            exact dj rfl m (by rw [Row.rename_labels]; exact hm) h
          · exact dj' m ((app_labels _ _ m).mpr (.inl (by rw [Row.rename_labels]; exact hm))) h
  theorem ElabE.ml : ∀ {C : Ctx} {e : Exp} {x : ATy}, ElabE C e x → e.Simple → C.Good → ∃ η, ML.E C e η x
    | _, _, _, .var h, _, _ => ⟨_, .var h⟩
    | _, _, _, .lit, _, _ => ⟨_, .lit⟩
    | _, _, _, .true, _, _ => ⟨_, .true⟩
    | _, _, _, .false, _, _ => ⟨_, .false⟩
    | C, _, _, .ite h hT h₁ h₂ s₁ s₂, hp, hC => by
        have hC' : (C.push none (.str .nil)).Good := hC.push none (Row.nil_fine _) trivial
        have gT := (elabT_complete hT hp.2.2.plain hC).1
        have g₁ := (elabE_complete h₁ hp.1.plain hC').1
        have g₂ := (elabE_complete h₂ hp.2.1.plain hC').1
        obtain ⟨η₁, d₁⟩ := h₁.ml hp.1 hC'
        obtain ⟨η₂, d₂⟩ := h₂.ml hp.2.1 hC'
        exact ⟨_, .if_ h d₁ d₂ (hT.ml hp.2.2 hC) ((s₁.exact g₁.2 gT.2 g₁.1 gT.1).ml g₁.2 gT.2 g₁.1 gT.1)
          ((s₂.exact g₂.2 gT.2 g₂.1 gT.1).ml g₂.2 gT.2 g₂.1 gT.1)⟩
    | _, _, _, .ty h, hp, hC => ⟨_, .type (h.ml hp hC)⟩
    | _, _, _, .rcd h, hp, hC => (h.ml hp hC).imp fun _ d => .str d
    | _, _, _, .dot h ha, hp, hC => (h.ml hp hC).imp fun _ d => .dot d (by simp [Row.look, ha])
    | C, _, _, .fn h h', hp, hC => by
        have g := (elabT_complete h hp.1.plain hC).1
        obtain ⟨η, d⟩ := h'.ml hp.2 ((hC.bind _).push _ g.1 g.2.2.given)
        exact ⟨_, .fun_ (h.ml hp.1 hC) d⟩
    | C, _, _, .app (ks := ks) (s := s) (y := y) w hf hx hw hs, _, hC => by
        obtain ⟨ff, gf⟩ := find_good hC hf
        obtain ⟨fx, gx⟩ := find_good hC hx
        have v : (w.inst ks.length 0).Valid (ks ++ C.kinds) C.kinds := Wits.Valid.inst (ks' := []) hw
        have fs : s.Fine (ks ++ C.kinds) := ⟨ff.1.1, ff.2.1⟩
        have es := gf.2.1.subst v fs.1
        have hs' := (hs.exact gx es fx (fs.subst v)).ml gx es fx (fs.subst v)
        rw [← STy.fill_eq w _ _ gf.2.1.given] at hs'
        rw [← ATy.fill_eq w _ _ gf.2.2]
        exact ⟨_, .app w.ty hf hx (Valid.pick hw gf.1.1) hs'⟩
    | C, _, _, .seal hx hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        have gT := (elabT_complete hT hp.plain hC).1
        have gx' : (ATy.ex [] _).Given := ⟨by simp, gx⟩
        exact ⟨_, .seal hx (hT.ml hp hC) ((hs.exact gx' gT.2 fx gT.1).ml gx' gT.2 fx gT.1)⟩
  theorem ElabBs.ml : ∀ {C : Ctx} {Bs : Binds} {x : ATy}, ElabBs C Bs x → Bs.Simple → C.Good →
      ∃ η, ML.B C Bs η x
    | _, _, _, .nil, _, _ => ⟨_, .empty⟩
    | C, _, _, .field (l := l) h h' hs, hp, hC => by
        have g := (elabE_complete h hp.1.plain hC).1
        have hC' := (hC.bind _).push (some l) g.1 g.2.2
        have g' := (elabBs_complete h' hp.2.plain hC').1
        obtain ⟨η, d⟩ := h.ml hp.1 hC
        obtain ⟨η', d'⟩ := h'.ml hp.2 hC'
        have hl : l ≠ restLabel := by
          have := (seqRow_inv hs).1
          rw [Row.rename_labels] at this
          simpa [Row.labels, Row.fields, eq_comm] using this
        have e := seqRow_true_eq rfl (given_rest g'.2.2) hs
        subst e
        exact ⟨_, .var hl d d'⟩
    | C, _, _, .incl h h' hs, hp, hC => by
        have g := (elabE_complete h hp.1.plain hC).1
        have hC' := (hC.bind _).push none g.1 g.2.2
        have g' := (elabBs_complete h' hp.2.plain hC').1
        obtain ⟨η, d⟩ := h.ml hp.1 hC
        obtain ⟨η', d'⟩ := h'.ml hp.2 hC'
        have e := seqRow_true_eq (shift_rest _ (given_rest g.2.2)) (given_rest g'.2.2) hs
        subst e
        exact ⟨_, .incl d d'⟩
end

/-- **What we accept of the simple programs, 1ML accepts**, with the same type. -/
theorem accepted_ml {e : Exp} {x : ATy} {t : Tm} (h : elabE {} e = some (x, t)) (hp : e.Simple) :
    ∃ η, ML.E {} e η x := (elab_sound h).ml hp (fun _ h => by cases h)

/-- **On simple programs we accept exactly what 1ML does.** -/
theorem agrees_ml {e : Exp} (hp : e.Simple) :
    (∃ x t, elabE {} e = some (x, t)) ↔ ∃ η x, ML.E {} e η x :=
  ⟨fun ⟨x, _, h⟩ => (accepted_ml h hp).imp fun _ d => ⟨x, d⟩,
    fun ⟨_, _, h⟩ => (ml_accepted h hp.plain).imp fun _ ⟨t, h, _⟩ => ⟨t, h⟩⟩

end OneML
