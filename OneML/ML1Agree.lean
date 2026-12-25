import OneML.ML1

/-!
# OneML: without rests, it is 1ML (theorem 5 of `docs/1ml.md`)

* `ml_accepted`: whatever 1ML's rules accept, our elaborator accepts, with the same type and purity.
* `agrees_ml`: for every program without rests, we accept it if and only if 1ML does, with the same type and purity,
  when 1ML's pure functors may also hide types while taking constructors (`Any` in `ML1.lean`; each hidden type then
  depends on the plain types among the parameters).
-/

namespace OneML

open Fw (Tm)
open ML (Pick fill)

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

theorem Ctx.Le.params : ∀ {C C' : Ctx} (_ : C.Le C') (i : Nat) (ps : List String), (C.params i ps).Le (C'.params i ps)
  | _, _, h, _, [] => h
  | _, _, h, i, p :: ps => (h.push p (tyVal i)).params (i + 1) ps

theorem Ctx.Le.recCtx {C C' : Ctx} (h : C.Le C') (t : String) (ps : List String) :
    (C.recCtx t ps).Le (C'.recCtx t ps) := ((h.bind _).push _ _).params 0 ps

mutual
  theorem ElabT.weaken : ∀ {C C' : Ctx} {T : Ty} {x : ATy}, ElabT C T x → C.Le C' → ElabT C' T x
    | _, _, _, _, .path h, hc => .path (h.weaken hc)
    | _, _, _, _, .int, _ => .int
    | _, _, _, _, .bool, _ => .bool
    | _, _, _, _, .type, _ => .type
    | _, _, _, _, .rcd h, hc => .rcd (h.weaken hc)
    | _, _, _, _, .open_ h hr, hc => .open_ (h.weaken hc) hr
    | _, _, _, _, .openAs h hr he hl, hc =>
        .openAs (h.weaken hc) hr (he.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hl)
    | _, _, _, _, .fn h h', hc => .fn (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, .pfn h h' hr, hc => .pfn (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) hr
    | _, _, _, _, .eqTy h, hc => .eqTy (h.weaken hc)
    | _, _, _, _, .sum h hr, hc => .sum (h.weaken hc) hr
    | _, _, _, _, .eqAnn w h h' hw hs, hc =>
        .eqAnn w (h.weaken hc) (h'.weaken hc) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
  theorem ElabDs.weaken : ∀ {C C' : Ctx} {ks : List Kind} {r : Row} {Ds : Decs} {ks' : List Kind} {r' : Row},
      ElabDs C ks r Ds ks' r' → C.Le C' → ElabDs C' ks r Ds ks' r'
    | _, _, _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, _, _, _, .field h hs h', hc =>
        .field (h.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hs) (h'.weaken hc)
    | _, _, _, _, _, _, _, .incl h hs h', hc =>
        .incl (h.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hs) (h'.weaken hc)
  theorem ElabE.weaken : ∀ {C C' : Ctx} {E : Exp} {η : Bool} {x : ATy}, ElabE C E η x → C.Le C' → ElabE C' E η x
    | _, _, _, _, _, .var h, hc => .var (hc.has _ _ h)
    | _, _, _, _, _, .lit, _ => .lit
    | _, _, _, _, _, .true, _ => .true
    | _, _, _, _, _, .false, _ => .false
    | _, _, _, _, _, .ite h hT h₁ h₂ s₁ s₂, hc => .ite (hc.has _ _ h) (hT.weaken hc) (h₁.weaken (hc.pushR _))
        (h₂.weaken (hc.pushR _)) (hc.kinds ▸ s₁) (hc.kinds ▸ s₂)
    | _, _, _, _, _, .ty h, hc => .ty (h.weaken hc)
    | _, _, _, _, _, .rcd h, hc => .rcd (h.weaken hc)
    | _, _, _, _, _, .dot h ha, hc => .dot (h.weaken hc) ha
    | _, _, _, _, _, .pfn h h', hc => .pfn (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, _, .fn h h' hη, hc => .fn (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) hη
    | _, _, _, _, _, .app w hf hx hw hs, hc =>
        .app w (hc.has _ _ hf) (hc.has _ _ hx) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
    | _, _, _, _, _, .appP w hf hx hw hs, hc =>
        .appP w (hc.has _ _ hf) (hc.has _ _ hx) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
    | _, _, _, _, _, .seal hx hT hs, hc => .seal (hc.has _ _ hx) (hT.weaken hc) (hc.kinds ▸ hs)
    | _, _, _, _, _, .rec_ hT hok, hc => .rec_ (hT.weaken (hc.recCtx _ _)) (hc.kinds ▸ hok)
    | _, _, _, _, _, .roll hx hT hs, hc => .roll (hc.has _ _ hx) (hT.weaken hc) (hc.kinds ▸ hs)
    | _, _, _, _, _, .unroll hx, hc => .unroll (hc.has _ _ hx)
    | _, _, _, _, _, .inj hx hT ha hs, hc => .inj (hc.has _ _ hx) (hT.weaken hc) ha (hc.kinds ▸ hs)
    | _, _, _, _, _, .case_ hx hh hT hs, hc => .case_ (hc.has _ _ hx) (hc.has _ _ hh) (hT.weaken hc) (hc.kinds ▸ hs)
    | _, _, _, _, _, .fix hT hU he hs, hc => .fix (hT.weaken hc) (hU.weaken ((hc.bind _).push _ _))
        (he.weaken (((hc.push _ _).bind _).push _ _)) (hc.kinds ▸ hs)
  theorem ElabBs.weaken : ∀ {C C' : Ctx} {Bs : Binds} {η : Bool} {x : ATy}, ElabBs C Bs η x → C.Le C' →
      ElabBs C' Bs η x
    | _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, _, .field h h' hs, hc =>
        .field (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) (hc.kinds ▸ hs)
    | _, _, _, _, _, .incl h h' hs, hc =>
        .incl (h.weaken hc) (h'.weaken ((hc.bind _).pushR _)) (hc.kinds ▸ hs)
end

section
variable {A : List Kind → List Kind → Prop}

mutual
  theorem ML.T.weaken : ∀ {C C' : Ctx} {T : Ty} {x : ATy}, ML.T A C T x → C.Le C' → ML.T A C' T x
    | _, _, _, _, .path h, hc => .path (h.weaken hc)
    | _, _, _, _, .type, _ => .type
    | _, _, _, _, .bool, _ => .bool
    | _, _, _, _, .int, _ => .int
    | _, _, _, _, .str h, hc => .str (h.weaken hc)
    | _, _, _, _, .fun_ h h', hc => .fun_ (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, .pfun h h' ha, hc => .pfun (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) ha
    | _, _, _, _, .singT h, hc => .singT (h.weaken hc)
    | _, _, _, _, .sum h hr, hc => .sum (h.weaken hc) hr
    | _, _, _, _, .singA δ h h' hw hs, hc => .singA δ (h.weaken hc) (h'.weaken hc) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
  theorem ML.D.weaken : ∀ {C C' : Ctx} {Ds : Decs} {ks : List Kind} {r : Row}, ML.D A C Ds ks r → C.Le C' →
      ML.D A C' Ds ks r
    | _, _, _, _, _, .empty, _ => .empty
    | _, _, _, _, _, .var hl h h' hd, hc => .var hl (h.weaken hc) (h'.weaken ((hc.bind _).push _ _)) hd
    | _, _, _, _, _, .incl h h' hd, hc => .incl (h.weaken hc) (h'.weaken ((hc.bind _).pushR _)) hd
  theorem ML.E.weaken : ∀ {C C' : Ctx} {e : Exp} {η : Bool} {x : ATy}, ML.E A C e η x → C.Le C' → ML.E A C' e η x
    | _, _, _, _, _, .var h, hc => .var (hc.has _ _ h)
    | _, _, _, _, _, .type h, hc => .type (h.weaken hc)
    | _, _, _, _, _, .true, _ => .true
    | _, _, _, _, _, .false, _ => .false
    | _, _, _, _, _, .lit, _ => .lit
    | _, _, _, _, _, .if_ h h₁ h₂ hT s₁ s₂, hc => .if_ (hc.has _ _ h) (h₁.weaken (hc.pushR _))
        (h₂.weaken (hc.pushR _)) (hT.weaken hc) (hc.kinds ▸ s₁) (hc.kinds ▸ s₂)
    | _, _, _, _, _, .str h, hc => .str (h.weaken hc)
    | _, _, _, _, _, .dot h ha, hc => .dot (h.weaken hc) ha
    | _, _, _, _, _, .funP h h', hc => .funP (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, _, .funI h h', hc => .funI (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, _, .appI δ hf hx hw hs, hc =>
        .appI δ (hc.has _ _ hf) (hc.has _ _ hx) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
    | _, _, _, _, _, .appP δ hf hx hw hs, hc =>
        .appP δ (hc.has _ _ hf) (hc.has _ _ hx) (hc.kinds ▸ hw) (hc.kinds ▸ hs)
    | _, _, _, _, _, .seal hx hT hs, hc => .seal (hc.has _ _ hx) (hT.weaken hc) (hc.kinds ▸ hs)
    | _, _, _, _, _, .rec_ hT hok, hc => .rec_ (hT.weaken (hc.recCtx _ _)) (hc.kinds ▸ hok)
    | _, _, _, _, _, .roll hx hT hs, hc => .roll (hc.has _ _ hx) (hT.weaken hc) (hc.kinds ▸ hs)
    | _, _, _, _, _, .unroll hx, hc => .unroll (hc.has _ _ hx)
    | _, _, _, _, _, .inj hx hT ha hs, hc => .inj (hc.has _ _ hx) (hT.weaken hc) ha (hc.kinds ▸ hs)
    | _, _, _, _, _, .case_ hx hh hT hs, hc => .case_ (hc.has _ _ hx) (hc.has _ _ hh) (hT.weaken hc) (hc.kinds ▸ hs)
    | _, _, _, _, _, .fix hT hU he hs, hc => .fix (hT.weaken hc) (hU.weaken ((hc.bind _).push _ _))
        (he.weaken (((hc.push _ _).bind _).push _ _)) (hc.kinds ▸ hs)
  theorem ML.B.weaken : ∀ {C C' : Ctx} {Bs : Binds} {η : Bool} {x : ATy}, ML.B A C Bs η x → C.Le C' →
      ML.B A C' Bs η x
    | _, _, _, _, _, .empty, _ => .empty
    | _, _, _, _, _, .var hl h h', hc => .var hl (h.weaken hc) (h'.weaken ((hc.bind _).push _ _))
    | _, _, _, _, _, .incl h h', hc => .incl (h.weaken hc) (h'.weaken ((hc.bind _).pushR _))
end
end

/-! ## Subtyping -/

theorem Pick.valid {Γ : KCtx} {ks : List Kind} {δ : Nat → Con} (h : Pick Γ ks δ) :
    Wits.Valid ⟨δ, fun _ => .nest .nil⟩ Γ ks := by
  intro i k hi
  cases k with
  | row L => exact (h.types.not_row hi).elim
  | ty n =>
    obtain ⟨ha, hm, hc, hf⟩ := h.small i n hi
    exact ⟨ha, ⟨hm, by rw [ha]; exact hf.1⟩, hc, by rw [ha]; exact hf.2⟩

theorem Valid.pick {Γ : KCtx} {ks : List Kind} {w : Wits} (h : w.Valid Γ ks) (hk : AllTy ks) : Pick Γ ks w.ty where
  types := hk
  small i n hi := by
    obtain ⟨ha, ⟨hm, hk⟩, hc, hw⟩ := h i _ hi
    rw [ha] at hk hw
    exact ⟨ha, hm, hc, hk, hw⟩

/-- For type variables only the type part of a choice is read. -/
theorem fill_same (w : Wits) {ks : List Kind} (hk : AllTy ks) (Γ : KCtx) (m : Nat) :
    (fill w.ty ks.length m).Same (ks ++ Γ) (w.inst ks.length m) := by
  refine ⟨fun i n _ f as _ => rfl, fun i L hi => ?_⟩
  by_cases hlt : i < ks.length
  · rw [List.getElem?_append_left hlt] at hi; exact (hk.not_row hi).elim
  · simp only [fill, Wits.inst, hlt, ite_false]

mutual
  theorem ML.S.sub : ∀ {Γ : KCtx} {s t : STy}, ML.S Γ s t → s.Fine Γ → t.Fine Γ → Sub Γ s t
    | _, _, _, .path, _, _ => .var
    | _, _, _, .rec_, _, _ => .mu
    | _, _, _, .bool, _, _ => .bool
    | _, _, _, .int, _, _ => .int
    | _, _, _, .type h h', hs, ht => .typ (h.sub hs ht) (h'.sub ht hs)
    | _, _, _, .str hr h₁ h₂, hs, ht => .str (.of_look _ (fun f hf => by
        have hl := ht.2.1.look hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
        exact ⟨c, hc, (h₂ _ _ _ hc hl).sub (Row.look_fine hs hc) (Row.look_fine ht hl)⟩)
        (fun j hj => by rw [hr] at hj; cases hj))
    | _, _, _, .sum h₁ h₂, hs, ht => .sum (.of_look _ hs.1.1 (fun f hf => by
        have hl := hs.2.1.look hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
        exact ⟨c, hc, (h₂ _ _ _ hl hc).sub (Row.look_fineV hs hl) (Row.look_fineV ht hc)⟩))
    | _, _, _, .funI δ hδ h h', hs, ht => .fn _ (Wits.ok_iff.mpr (Pick.valid hδ))
        (h.sub ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst ((Pick.valid hδ).inst _) ⟨hs.1.1, hs.2.1⟩))
        (h'.sub (ATy.Fine.subst ((Pick.valid hδ).inst _) ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩)
    | _, _, _, .funP δ hδ h h', hs, ht => .pfn _ (Wits.ok_iff.mpr (Pick.valid hδ))
        (h.sub ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst ((Pick.valid hδ).inst _) ⟨hs.1.1, hs.2.1⟩))
        (h'.sub (STy.Fine.subst ((Pick.valid hδ).inst _) ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩)
    | _, _, _, .funPI δ hδ h h', hs, ht => by
        have f₂ := STy.Fine.subst ((Pick.valid hδ).inst _) ⟨hs.1.2, hs.2.2⟩
        exact .pfnFn _ (Wits.ok_iff.mpr (Pick.valid hδ))
          (h.sub ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst ((Pick.valid hδ).inst _) ⟨hs.1.1, hs.2.1⟩))
          (h'.sub f₂ ⟨ht.1.2, ht.2.2⟩)
  theorem ML.SA.sub : ∀ {Γ : KCtx} {x y : ATy}, ML.SA Γ x y → x.Fine Γ → y.Fine Γ → SubA Γ x y
    | _, _, _, .abs _ hδ h, hx, hy =>
        .ex _ (Wits.ok_iff.mpr (Pick.valid hδ)) (h.sub hx (STy.Fine.subst ((Pick.valid hδ).inst _) hy))
end

mutual
  /-- Between types without rests, our subtyping is 1ML's. -/
  theorem Sub.ml : ∀ {Γ : KCtx} {s t : STy}, Sub Γ s t → s.Given → t.Expl → s.Fine Γ → t.Fine Γ → ML.S Γ s t
    | _, _, _, .var, _, _, _, _ => .path
    | _, _, _, .mu, _, _, _, _ => .rec_
    | _, _, _, .int, _, _, _, _ => .int
    | _, _, _, .bool, _, _, _, _ => .bool
    | _, _, _, .typ h h', hs, ht, fs, ft =>
        .type (h.ml (ATy.Expl.given hs) ht fs ft) (h'.ml (ATy.Expl.given ht) hs ft fs)
    | _, _, _, .str h, hs, ht, fs, ft => by
        have key := SubR.ml h hs ht fs ft.1 ft.2.2
        refine .str ((Row.expl_iff _).mp ht).2 (fun l c' hc => (key l c' hc).elim fun c h => by rw [h.1]; rfl)
          (fun l c c' hc hc' => ?_)
        obtain ⟨d, hd, hx⟩ := key l c' hc'
        rw [hc] at hd; cases hd; exact hx
    | _, _, _, .sum h, hs, ht, fs, ft => by
        have key := SubV.ml h hs ht fs.1.2 fs.2.2 ft
        refine .sum (fun l c hc => (key l c hc).elim fun c h => by rw [h.1]; rfl) (fun l c c' hc hc' => ?_)
        obtain ⟨d, hd, hx⟩ := key l c hc
        rw [hc'] at hd; cases hd; exact hx
    | Γ, _, _, .fn (ks := ks) (ks' := ks') w hw h h', hs, ht, fs, ft => by
        have hv := Wits.ok_iff.mp hw
        refine .funI w.ty (Valid.pick hv hs.1) ?_ ?_
        · rw [STy.subst_same _ (fill_same w hs.1 Γ _) fs.1.1]
          exact h.ml (STy.Expl.given ht.2.2.1) (STy.Expl.subst hs.2.2.1 (hv.inst _).wk fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst (hv.inst _) ⟨fs.1.1, fs.2.1⟩)
        · rw [ATy.subst_same _ (fill_same w hs.1 Γ _) fs.1.2]
          exact h'.ml (ATy.Given.subst hs.2.2.2 (hv.inst _).wk fs.1.2) ht.2.2.2
            (ATy.Fine.subst (hv.inst _) ⟨fs.1.2, fs.2.2⟩) ⟨ft.1.2, ft.2.2⟩
    | Γ, _, _, .pfn (ks := ks) (ks' := ks') w hw h h', hs, ht, fs, ft => by
        have hv := Wits.ok_iff.mp hw
        refine .funP w.ty (Valid.pick hv hs.1) ?_ ?_
        · rw [STy.subst_same _ (fill_same w hs.1 Γ _) fs.1.1]
          exact h.ml (STy.Expl.given ht.2.2.1) (STy.Expl.subst hs.2.2.1 (hv.inst _).wk fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst (hv.inst _) ⟨fs.1.1, fs.2.1⟩)
        · rw [STy.subst_same _ (fill_same w hs.1 Γ _) fs.1.2]
          exact h'.ml (STy.Given.subst hs.2.2.2 (hv.inst _).wk fs.1.2) ht.2.2.2
            (STy.Fine.subst (hv.inst _) ⟨fs.1.2, fs.2.2⟩) ⟨ft.1.2, ft.2.2⟩
    | Γ, _, _, .pfnFn (ks := ks) (ks' := ks') w hw h h', hs, ht, fs, ft => by
        have hv := Wits.ok_iff.mp hw
        have f₂ := STy.Fine.subst (hv.inst _) ⟨fs.1.2, fs.2.2⟩
        refine .funPI w.ty (Valid.pick hv hs.1) ?_ ?_
        · rw [STy.subst_same _ (fill_same w hs.1 Γ _) fs.1.1]
          exact h.ml (STy.Expl.given ht.2.2.1) (STy.Expl.subst hs.2.2.1 (hv.inst _).wk fs.1.1) ⟨ft.1.1, ft.2.1⟩
            (STy.Fine.subst (hv.inst _) ⟨fs.1.1, fs.2.1⟩)
        · rw [STy.subst_same _ (fill_same w hs.1 Γ _) fs.1.2]
          exact h'.ml ⟨.nil, STy.Given.subst hs.2.2.2 (hv.inst _).wk fs.1.2⟩ ht.2.2.2 f₂ ⟨ft.1.2, ft.2.2⟩
  theorem SubA.ml : ∀ {Γ : KCtx} {x y : ATy}, SubA Γ x y → x.Given → y.Expl → x.Fine Γ → y.Fine Γ → ML.SA Γ x y
    | Γ, _, _, .ex w hw h, hx, hy, fx, fy => by
        have hv := Wits.ok_iff.mp hw
        refine .abs w.ty (Valid.pick hv hy.1) ?_
        rw [STy.subst_same _ (fill_same w hy.1 Γ _) fy.1]
        exact h.ml hx.2 (STy.Expl.subst hy.2.2 (hv.inst _).wk fy.1) fx (STy.Fine.subst (hv.inst _) fy)
  theorem SubR.ml : ∀ {Γ : KCtx} {r r' : Row}, SubR Γ r r' → r.Given → r'.Expl → (STy.str r).Fine Γ →
      r'.WK Γ → r'.WF Γ → ∀ l c', r'.look l = some c' → ∃ c, r.look l = some c ∧ ML.S Γ c c'
    | _, _, _, .nil, _, _, _, _, _ => fun l c' h => by simp [Row.look, Row.access] at h
    | Γ, r, .cons k t r₂, .cons hac h h', hr, hr', fr, k', w' => by
        have ih := SubR.ml h' hr hr'.2 fr k'.2 w'.2
        have hl := show r.look k = _ by simp [Row.look, hac]; rfl
        have hx := h.ml (Row.Given.look hr hl) hr'.1 (Row.look_fine fr hl) ⟨k'.1, w'.1⟩
        intro l c' hc
        simp only [Row.look, Row.access] at hc
        split at hc
        · cases hc
        · split at hc
          · rename_i e; cases hc; subst e; exact ⟨_, hl, hx⟩
          · exact ih l c' hc
    | _, _, _, .rest _, _, hr', _, _, _ => hr'.elim
    | _, r, .tail (.nest r₂), .nest h, hr, hr', fr, k', w' => by
        have e : ∀ l, (Row.tail (.nest r₂)).look l = r₂.look l := fun l => by
          simp [Row.look, Row.access, Tail.access, Function.comp_def]
        have ih := SubR.ml h hr hr' fr k' w'
        exact fun l c' hc => ih l c' (e l ▸ hc)
  theorem SubV.ml : ∀ {Γ : KCtx} {r r' : Row}, SubV Γ r r' → r.Given → r'.Expl → r.WK Γ → r.WF Γ →
      (STy.sum r').Fine Γ → ∀ l c, r.look l = some c → ∃ c', r'.look l = some c' ∧ ML.S Γ c c'
    | _, _, _, .nil, _, _, _, _, _ => fun l c' h => by simp [Row.look, Row.access] at h
    | Γ, .cons k s r₂, r', .cons hac h h', hr, hr', kr, wr, fr' => by
        have ih := SubV.ml h' hr.2 hr' kr.2 wr.2 fr'
        have hl := show r'.look k = _ by simp [Row.look, hac]; rfl
        have hx := h.ml hr.1 (Row.Expl.look hr' hl) ⟨kr.1, wr.1⟩ (Row.look_fineV fr' hl)
        intro l c hc
        simp only [Row.look, Row.access] at hc
        split at hc
        · cases hc
        · split at hc
          · rename_i e; cases hc; subst e; exact ⟨_, hl, hx⟩
          · exact ih l c hc
end

/-- As `handler_exact`. -/
theorem handler_ml {Γ : KCtx} {c s : STy} {y : ATy} (h : Sub Γ c (.fn [] s y)) (hc : c.Given) (hs : s.Given)
    (hy : y.Expl) (fc : c.Fine Γ) (fs : s.Fine Γ) (fy : y.Fine Γ) : ML.S Γ c (.fn [] s y) := by
  cases h with
  | fn w hw h₁ h₂ =>
    have hv := Wits.ok_iff.mp hw
    refine .funI w.ty (Valid.pick hv hc.1) ?_ ?_
    · rw [STy.subst_same _ (fill_same w hc.1 Γ _) fc.1.1]
      exact h₁.ml hs (STy.Expl.subst hc.2.2.1 (hv.inst _).wk fc.1.1) fs (STy.Fine.subst (hv.inst _) ⟨fc.1.1, fc.2.1⟩)
    · rw [ATy.subst_same _ (fill_same w hc.1 Γ _) fc.1.2]
      exact h₂.ml (ATy.Given.subst hc.2.2.2 (hv.inst _).wk fc.1.2) hy (ATy.Fine.subst (hv.inst _) ⟨fc.1.2, fc.2.2⟩) fy
  | pfnFn w hw h₁ h₂ =>
    have hv := Wits.ok_iff.mp hw
    have f₂ := STy.Fine.subst (hv.inst _) ⟨fc.1.2, fc.2.2⟩
    refine .funPI w.ty (Valid.pick hv hc.1) ?_ ?_
    · rw [STy.subst_same _ (fill_same w hc.1 Γ _) fc.1.1]
      exact h₁.ml hs (STy.Expl.subst hc.2.2.1 (hv.inst _).wk fc.1.1) fs (STy.Fine.subst (hv.inst _) ⟨fc.1.1, fc.2.1⟩)
    · rw [STy.subst_same _ (fill_same w hc.1 Γ _) fc.1.2]
      exact h₂.ml ⟨.nil, STy.Given.subst hc.2.2.2 (hv.inst _).wk fc.1.2⟩ hy f₂ fy

theorem case_ml {Γ : KCtx} {s : STy} {r : Row} {y : ATy} (h : Sub Γ s (.str (r.handlers y))) (gs : s.Given)
    (gr : (STy.sum r).Given) (gy : y.Expl) (fs : s.Fine Γ) (fr : (STy.str (r.handlers y)).Fine Γ) :
    ML.S Γ s (.str (r.handlers y)) := by
  have gr : r.Given := gr
  cases h with
  | @str _ q _ h =>
    refine .str (handlers_rest y r) (fun l c' hc => (h.look hc).elim fun c h => by rw [h.1]; rfl)
      (fun l c c' hc hc' => ?_)
    obtain ⟨d, hd, hs⟩ := h.look hc'
    rw [hc] at hd; cases hd
    have f' := Row.look_fine fr hc'
    obtain ⟨t, ht, rfl⟩ := handlers_look hc'
    exact handler_ml hs (Row.Given.look (r := q) gs hc) (Row.Given.look gr ht) gy (Row.look_fine fs hc)
      ⟨f'.1.1, f'.2.1⟩ ⟨f'.1.2, f'.2.2⟩

/-! ## Rows -/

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

theorem rename_zero (s : STy) : s.rename (· + 0) = s := STy.rename_id s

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
      rename_zero, exists_eq_right]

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

/-- What is known of a type written in a program, and of the type of an expression. -/
theorem elabT_ok {C : Ctx} {T : Ty} {x : ATy} (h : ElabT C T x) (hp : T.Plain) (hC : C.Good) :
    x.Fine C.kinds ∧ x.Expl :=
  have k := elabT_complete h hp hC
  ⟨elabT_fine hC.fine k.1, k.2⟩
theorem elabE_ok {C : Ctx} {E : Exp} {η : Bool} {x : ATy} (h : ElabE C E η x) (hp : E.Plain) (hC : C.Good) :
    x.Fine C.kinds ∧ x.Given :=
  have k := elabE_complete h hp hC
  ⟨k.1.elim fun _ k => elabE_fine hC.fine k, k.2⟩
theorem elabBs_ok {C : Ctx} {Bs : Binds} {η : Bool} {x : ATy} (h : ElabBs C Bs η x) (hp : Bs.Plain) (hC : C.Good) :
    x.Fine C.kinds ∧ x.Given :=
  have k := elabBs_complete h hp hC
  ⟨k.1.elim fun _ k => ⟨(elabBs_typed _ _ _ hC.fine.wk k).1, elabBs_wf _ _ _ hC.fine k⟩, k.2⟩

/-- What is known of the record declared so far. -/
structure SoFar (C : Ctx) (ks : List Kind) (r : Row) : Prop where
  fine : (STy.str r).Fine (ks ++ C.kinds)
  roots : Declared ks (.str r)
  types : AllTy ks
  expl : r.Expl

theorem SoFar.start (C : Ctx) : SoFar C [] .nil := ⟨⟨trivial, Row.nil_wf _⟩, .nil _, .nil, trivial⟩

theorem SoFar.good {C : Ctx} {ks : List Kind} {r : Row} (hC : C.Good) (h : SoFar C ks r) :
    (C.after ks r).Good := (hC.bind ks).push none h.fine (STy.Expl.given (s := .str r) h.expl)

theorem SoFar.step {C : Ctx} {ks ks' : List Kind} {r r' : Row} {Ds : Decs} (hC : C.Good) (h : SoFar C ks r)
    (d : ElabDs C ks r Ds ks' r') (hp : Ds.Plain) : SoFar C ks' r' := by
  obtain ⟨k, a, e⟩ := elabDs_complete d hp hC h.fine h.roots h.types h.expl
  exact ⟨⟨elabDs_wk _ _ _ _ _ _ hC.fine.wk h.fine.1 k, elabDs_wf _ _ _ _ _ _ hC.fine h.fine.1 h.fine.2 k⟩,
    (elabDs_sig _ _ _ _ _ _ hC.fine hC.decl h.fine h.roots h.expl.decl k).1, a, e⟩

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
  seqRow_look' (hr.2.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hr.2.2) hd.2.1.pre hd.2.2 h x

theorem one_fine {Γ : KCtx} {l : Label} {s : STy} (hl : l ≠ restLabel) (h : s.Fine Γ) :
    (STy.str (.cons l s .nil)).Fine Γ :=
  ⟨⟨h.1, trivial⟩, (Row.one_pre Γ l s).ok (by simpa [Row.labels, Row.fields] using fun e => hl e.symm),
    h.2, trivial⟩

/-! ## 1ML's derivations are ours -/

section
variable {A : List Kind → List Kind → Prop}

mutual
  theorem ML.T.elab : ∀ {C : Ctx} {T : Ty} {x : ATy}, ML.T A C T x → T.Plain → C.Good → ElabT C T x
    | _, _, _, .path h, hp, hC => .path (h.elab hp hC)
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
        have g := elabT_ok d hp.1 hC
        exact .fn d (h'.elab hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given))
    | C, _, _, .pfun (x := x) h h' _, hp, hC => by
        have d := h.elab hp.1 hC
        have g := elabT_ok d hp.1 hC
        have hC' := (hC.bind _).push (some x) g.1 g.2.2.2.given
        have d' := h'.elab hp.2 hC'
        exact .pfn d d' (elabT_ok d' hp.2 hC').2.1.any
    | _, _, _, .singT h, hp, hC => .eqTy (h.elab hp hC)
    | C, _, _, .sum (Ds := Ds) (r := r) h hc, hp, hC => by
        have := ML.D.elab h hp hC (C := C) (ks := []) (r := .nil) hC (same_start C) (.start C) rfl (by simp [Row.labels, Row.fields])
        have e : ML.Row.app (Row.nil.rename (· + ([] : List Kind).length)) r = r := by
          simp only [ML.Row.app, Row.rename, Row.fields, List.nil_append]; exact (ML.D.flat h).symm
        rw [e] at this; exact .sum this hc
    | C, _, _, .singA (ks := ks) δ h h' hδ hs, hp, hC => by
        have d := h.elab hp.1 hC
        have d' := h'.elab hp.2 hC
        have v := (Pick.valid hδ).inst (Γ := C.kinds) []
        exact .eqAnn _ d d' (Wits.ok_iff.mpr (Pick.valid hδ))
          (hs.sub (elabE_ok d hp.1 hC).1 (STy.Fine.subst v (elabT_ok d' hp.2 hC).1))
  theorem ML.D.flat : ∀ {C : Ctx} {Ds : Decs} {ks : List Kind} {r : Row}, ML.D A C Ds ks r → r.Flat
    | _, _, _, _, .empty => rfl
    | _, _, _, _, .var .. => app_flat _ _
    | _, _, _, _, .incl .. => app_flat _ _
  theorem ML.D.elab : ∀ {K : Ctx} {Ds : Decs} {k₂ : List Kind} {r₂ : Row}, ML.D A K Ds k₂ r₂ → Ds.Plain → K.Good →
      ∀ {C : Ctx} {ks : List Kind} {r : Row}, C.Good → K.Same (C.after ks r) → SoFar C ks r → r.Flat →
        (∀ l ∈ r.labels, l ∉ r₂.labels) →
        ElabDs C ks r Ds (k₂ ++ ks) (ML.Row.app (r.rename (· + k₂.length)) r₂)
    | _, _, _, _, .empty, _, _, C, ks, r, _, _, _, hf, _ => by
        have : ML.Row.app (r.rename (· + ([] : List Kind).length)) .nil = r := by
          simp only [ML.Row.app, Row.rename_fields, List.length_nil, rename_zero, Row.fields,
            List.append_nil, List.map_id']
          exact hf.symm
        rw [this]; exact .nil
    | K, _, _, _, .var (l := l) (Ds := Ds) (k := k) (s := s) (k' := k') (r := r') hl hT hD hn, hp, hA, C, ks, r,
        hC, hs, hd, hf, dj => by
        have eT := hT.elab hp.1 hA
        have g := elabT_ok eT hp.1 hA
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
        have hs' : ((K.bind k).push (some l) s).Same (C.after (k ++ ks) _) :=
          same_step hs rfl _ (has_push_one hl) look
        have := ML.D.elab hD hp.2 ((hA.bind k).push _ g.1 g.2.2.2.given) hC hs' hd' (app_flat _ _) (by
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
    | K, _, _, _, .incl (Ds := Ds) (k := k) (q := q) (k' := k') (r := r') hT hD hn, hp, hA, C, ks, r,
        hC, hs, hd, hf, dj => by
        have eT := hT.elab hp.1 hA
        have g := elabT_ok eT hp.1 hA
        have fd : (STy.str q).Fine (k ++ (ks ++ C.kinds)) := by have := g.1; rw [hs.kinds] at this; exact this
        have sq := seqRow_app (Γ := k ++ (ks ++ C.kinds)) (a := r.rename (· + k.length)) (b := q)
          (shift_rest _ (expl_rest hd.expl)) (expl_rest g.2.2.2) (by rw [Row.rename_labels]; exact hd.fine.2.1.2.1)
          fd.2.1.2.1 (by
            rw [Row.rename_labels]; intro m hm h
            exact dj m hm ((app_labels _ _ m).mpr (.inl (by rw [Row.rename_labels]; exact h))))
        have look := step_look hd.fine fd sq
        have sq' := sq
        rw [← List.append_assoc] at sq'
        have eT' := eT.weaken hs.le
        have hd' := hd.step hC (.incl eT' sq' .nil) ⟨hp.1, trivial⟩
        have hs' : ((K.bind k).push none (.str q)).Same (C.after (k ++ ks) _) :=
          same_step hs rfl _ (fun _ _ => Ctx.has_push_str) look
        have := ML.D.elab hD hp.2 ((hA.bind k).push _ g.1 g.2.2.2.given) hC hs' hd' (app_flat _ _) (by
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
  theorem ML.E.elab : ∀ {C : Ctx} {e : Exp} {η : Bool} {x : ATy}, ML.E A C e η x → e.Plain → C.Good → ElabE C e η x
    | _, _, _, _, .var h, _, _ => .var h
    | _, _, _, _, .type h, hp, hC => .ty (h.elab hp hC)
    | _, _, _, _, .true, _, _ => .true
    | _, _, _, _, .false, _, _ => .false
    | _, _, _, _, .lit, _, _ => .lit
    | C, _, _, _, .if_ h h₁ h₂ hT s₁ s₂, hp, hC => by
        have hC' : (C.push none (.str .nil)).Good := hC.push none ⟨trivial, Row.nil_wf _⟩ trivial
        have d₁ := h₁.elab hp.1 hC'
        have d₂ := h₂.elab hp.2.1 hC'
        have dT := hT.elab hp.2.2 hC
        have f := (elabT_ok dT hp.2.2 hC).1
        exact .ite h dT d₁ d₂ (s₁.sub (elabE_ok d₁ hp.1 hC').1 f) (s₂.sub (elabE_ok d₂ hp.2.1 hC').1 f)
    | _, _, _, _, .str h, hp, hC => .rcd (h.elab hp hC)
    | _, _, _, _, .dot h hl, hp, hC => (Row.look_some hl).elim fun _ ha => .dot (h.elab hp hC) ha
    | _, _, _, _, .funP h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := elabT_ok d hp.1 hC
        exact .pfn d (h'.elab hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given))
    | _, _, _, _, .funI h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := elabT_ok d hp.1 hC
        exact .fn d (h'.elab hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given)) rfl
    | C, _, _, _, .appI (ks := ks) (s := s) (y := y) δ hf hx hδ hs, _, hC => by
        have ff := (find_good hC hf)
        have v := (Pick.valid hδ).inst (Γ := C.kinds) []
        exact .app _ hf hx (Wits.ok_iff.mpr (Pick.valid hδ)) (hs.sub (find_good hC hx).1
          (STy.Fine.subst v ⟨ff.1.1.1, ff.1.2.1⟩))
    | C, _, _, _, .appP (ks := ks) (s := s) δ hf hx hδ hs, _, hC => by
        have ff := (find_good hC hf)
        have v := (Pick.valid hδ).inst (Γ := C.kinds) []
        exact .appP _ hf hx (Wits.ok_iff.mpr (Pick.valid hδ)) (hs.sub (find_good hC hx).1
          (STy.Fine.subst v ⟨ff.1.1.1, ff.1.2.1⟩))
    | _, _, _, _, .seal hx hT hs, hp, hC => by
        have dT := hT.elab hp hC
        exact .seal hx dT (hs.sub (find_good hC hx).1 (elabT_ok dT hp hC).1)
    | _, _, _, _, .rec_ hT hok, hp, hC => .rec_ (hT.elab hp (hC.recCtx _ _)) hok
    | C, _, _, _, .roll hx hT hs, hp, hC => by
        have dT := hT.elab hp hC
        have fT : (STy.mu _ _ _).Fine C.kinds := (elabT_ok dT hp hC).1
        exact .roll hx dT (hs.sub (find_good hC hx).1 (unfold_fine fT))
    | _, _, _, _, .unroll hx, _, _ => .unroll hx
    | C, _, _, _, .inj (r := r) hx hT hl hs, hp, hC => by
        have dT := hT.elab hp hC
        have fT : (STy.sum r).Fine C.kinds := (elabT_ok dT hp hC).1
        obtain ⟨p, ha⟩ := Row.look_some hl
        exact .inj hx dT ha (hs.sub (find_good hC hx).1 (Row.look_fineV fT hl))
    | C, _, _, _, .case_ hx hh hT hs, hp, hC => by
        have dT := hT.elab hp hC
        exact .case_ hx hh dT (hs.sub (find_good hC hh).1 (handlers_fine (elabT_ok dT hp hC).1 (find_good hC hx).1))
    | C, _, _, _, .fix (f := f) (x := x) hT hU he hs, hp, hC => by
        have dT := hT.elab hp.1 hC
        have gT := elabT_ok dT hp.1 hC
        have hC₁ := (hC.bind _).push (some x) gT.1 gT.2.2.2.given
        have dU := hU.elab hp.2.1 hC₁
        have gU := elabT_ok dU hp.2.1 hC₁
        have hC₂ := ((hC.push (some f) (s := .fn _ _ _) ⟨⟨gT.1.1, gU.1.1⟩, gT.1.2, gU.1.2⟩
          ⟨gT.2.1, gT.2.2.1, gT.2.2.2, gU.2.given⟩).bind _).push (some x) gT.1 gT.2.2.2.given
        have de := he.elab hp.2.2 hC₂
        exact .fix dT dU de (hs.sub (elabE_ok de hp.2.2 hC₂).1 gU.1)
  theorem ML.B.elab : ∀ {C : Ctx} {Bs : Binds} {η : Bool} {x : ATy}, ML.B A C Bs η x → Bs.Plain → C.Good →
      ElabBs C Bs η x
    | _, _, _, _, .empty, _, _ => .nil
    | C, _, _, _, .var (l := l) (k := k) (s := s) (k' := k') (r := r) hl h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := elabE_ok d hp.1 hC
        have hC' := (hC.bind k).push (some l) g.1 g.2.2
        have d' := h'.elab hp.2 hC'
        have g' := elabBs_ok d' hp.2 hC'
        refine .field d d' ?_
        refine seqRow_minus rfl (given_rest g'.2.2) ?_ g'.1.2.1.2.1
        simpa [Row.rename, Row.labels, Row.fields] using fun e => hl e.symm
    | C, _, _, _, .incl (k := k) (q := q) (k' := k') (r := r) h h', hp, hC => by
        have d := h.elab hp.1 hC
        have g := elabE_ok d hp.1 hC
        have hC' := (hC.bind k).push none g.1 g.2.2
        have d' := h'.elab hp.2 hC'
        have g' := elabBs_ok d' hp.2 hC'
        exact .incl d d' (seqRow_minus (shift_rest _ (given_rest g.2.2)) (given_rest g'.2.2)
          (by rw [Row.rename_labels]; exact g.1.2.1.2.1) g'.1.2.1.2.1)
end
end

/-! ## Our derivations are 1ML's -/

mutual
  /-- Pure expressions make no abstract types (Proposition 4.1.2 of the paper). -/
  theorem ElabE.pure : ∀ {C : Ctx} {e : Exp} {η : Bool} {x : ATy}, ElabE C e η x → η = true → x.eff = true
    | _, _, _, _, .var _, _ => rfl
    | _, _, _, _, .lit, _ => rfl
    | _, _, _, _, .true, _ => rfl
    | _, _, _, _, .false, _ => rfl
    | _, _, _, _, .ite .., h => by simp only [Bool.and_eq_true] at h; exact h.2
    | _, _, _, _, .ty _, _ => rfl
    | _, _, _, _, .rcd h, e => h.pure e
    | _, _, _, _, .dot h _, e => h.pure e
    | _, _, _, _, .pfn .., _ => rfl
    | _, _, _, _, .fn .., _ => rfl
    | _, _, _, _, .app .., h => by cases h
    | _, _, _, _, .appP .., _ => rfl
    | _, _, _, _, .seal .., h => h
    | _, _, _, _, .rec_ .., _ => rfl
    | _, _, _, _, .roll .., _ => rfl
    | _, _, _, _, .unroll .., _ => rfl
    | _, _, _, _, .inj .., _ => rfl
    | _, _, _, _, .case_ .., h => by cases h
    | _, _, _, _, .fix .., _ => rfl
  theorem ElabBs.pure : ∀ {C : Ctx} {Bs : Binds} {η : Bool} {x : ATy}, ElabBs C Bs η x → η = true → x.eff = true
    | _, _, _, _, .nil, _ => rfl
    | _, _, _, _, .field h h' _, e => by
        simp only [Bool.and_eq_true] at e
        have a := h.pure e.1; have b := h'.pure e.2
        simp only [ATy.eff, List.isEmpty_iff] at a b ⊢; simp [a, b]
    | _, _, _, _, .incl h h' _, e => by
        simp only [Bool.and_eq_true] at e
        have a := h.pure e.1; have b := h'.pure e.2
        simp only [ATy.eff, List.isEmpty_iff] at a b ⊢; simp [a, b]
end

theorem seqRow_false_eq {Γ : KCtx} {a b r : Row} (ha : a.rest = none) (hb : b.rest = none)
    (h : seqRow Γ false a b = some r) : r = ML.Row.app a b := by
  obtain ⟨na, nb, -, hd⟩ := seqRow_inv h
  rw [seqRow_app ha hb na nb (hd rfl)] at h; exact (Option.some.inj h).symm

theorem seqRow_true_eq {Γ : KCtx} {a b r : Row} (ha : a.rest = none) (hb : b.rest = none)
    (h : seqRow Γ true a b = some r) : r = ML.Row.app (ML.Row.minus a b) b := by
  obtain ⟨na, nb, -, -⟩ := seqRow_inv h
  rw [seqRow_minus ha hb na nb] at h; exact (Option.some.inj h).symm

open ML (Any)

mutual
  theorem ElabT.ml : ∀ {C : Ctx} {T : Ty} {x : ATy}, ElabT C T x → T.Plain → C.Good → ML.T Any C T x
    | _, _, _, .path h, hp, hC => .path (h.ml hp hC)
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
    | _, _, _, .openAs _ _ _ _, hp, _ => hp.elim
    | C, _, _, .fn h h', hp, hC => by
        have g := elabT_ok h hp.1 hC
        exact .fun_ (h.ml hp.1 hC) (h'.ml hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given))
    | C, _, _, .pfn h h' _, hp, hC => by
        have g := elabT_ok h hp.1 hC
        exact .pfun (h.ml hp.1 hC) (h'.ml hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given)) trivial
    | _, _, _, .eqTy h, hp, hC => .singT (h.ml hp hC)
    | C, _, _, .sum h hc, hp, hC => by
        obtain ⟨k₂, r₂, hk, hr, hD, -⟩ := ElabDs.ml h hp hC (same_start C) (.start C)
        rw [List.append_nil] at hk; subst hk
        have e : ∀ n, ML.Row.app (Row.nil.rename (· + n)) r₂ = r₂ := fun n => by
          simp only [ML.Row.app, Row.rename, Row.fields, List.nil_append]; exact (ML.D.flat hD).symm
        rcases hr with ⟨-, hr⟩ | ⟨-, rfl, hr⟩
        · rw [e] at hr; subst hr; exact .sum hD hc
        · subst hr; exact .sum hD hc
    | C, _, _, .eqAnn (ks := ks) (s := s) w he hT hw hs, hp, hC => by
        have gT := elabT_ok hT hp.2 hC
        have ge := elabE_ok he hp.1 hC
        have hv := Wits.ok_iff.mp hw
        have v := hv.inst (Γ := C.kinds) []
        have hs' := hs.ml ge.2.2 (gT.2.2.2.subst v.wk gT.1.1) ge.1 (STy.Fine.subst v gT.1)
        rw [← STy.subst_same s (fill_same w gT.2.1 C.kinds 0) gT.1.1] at hs' ⊢
        exact .singA w.ty (he.ml hp.1 hC) (hT.ml hp.2 hC) (Valid.pick hv gT.2.1) hs'
  /-- The result is the record so far followed by the new declarations; with no declaration it is the record. -/
  theorem ElabDs.ml : ∀ {C : Ctx} {ks : List Kind} {r : Row} {Ds : Decs} {ks' : List Kind} {r' : Row},
      ElabDs C ks r Ds ks' r' → Ds.Plain → C.Good → ∀ {K : Ctx}, K.Same (C.after ks r) → SoFar C ks r →
        ∃ k₂ r₂, ks' = k₂ ++ ks ∧
          ((Ds ≠ .nil ∧ r' = ML.Row.app (r.rename (· + k₂.length)) r₂) ∨ (k₂ = [] ∧ r₂ = .nil ∧ r' = r)) ∧
          ML.D Any K Ds k₂ r₂ ∧ ∀ l ∈ r.labels, l ∉ r₂.labels
    | _, _, _, _, _, _, .nil, _, _, _, _, _ => ⟨[], .nil, rfl, .inr ⟨rfl, rfl, rfl⟩, .empty,
        fun _ _ => by simp [Row.labels, Row.fields]⟩
    | C, ks, r, _, _, _, .field (l := l) (Ds := Ds) (k := k) (s := s) (r₁ := q) hT hq hD, hp, hC, K, hs, hd => by
        have hG := hd.good hC
        have g := elabT_ok hT hp.1 hG
        have hd' := hd.step hC (.field hT hq .nil) ⟨hp.1, trivial⟩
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
        have hs' : ((K.bind k).push (some l) s).Same (C.after (k ++ ks) _) :=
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
            simp only [ML.Row.app, Row.rename_fields, List.length_nil, rename_zero, Row.fields,
              List.append_nil, Row.ofFlat_fields, List.map_id']
        · rw [app_labels] at h
          rcases h with h | h
          · simp only [Row.labels, Row.fields, List.map_cons, List.map_nil, List.mem_singleton] at h
            exact hlr (h ▸ hm)
          · exact dj' m ((app_labels _ _ m).mpr (.inl (by rw [Row.rename_labels]; exact hm))) h
    | C, ks, r, _, _, _, .incl (Ds := Ds) (k := k) (r₂ := d) (r₁ := q) hT hq hD, hp, hC, K, hs, hd => by
        have hG := hd.good hC
        have g := elabT_ok hT hp.1 hG
        have hd' := hd.step hC (.incl hT hq .nil) ⟨hp.1, trivial⟩
        have rs := shift_rest k.length (expl_rest hd.expl)
        obtain ⟨-, -, -, dj⟩ := seqRow_inv hq
        have hq' := seqRow_false_eq rs (expl_rest g.2.2.2) hq
        subst hq'
        rw [List.append_assoc] at hq
        have look := step_look hd.fine (d := d) g.1 hq
        have hs' : ((K.bind k).push none (.str d)).Same (C.after (k ++ ks) _) :=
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
            simp only [ML.Row.app, Row.rename_fields, List.length_nil, rename_zero, Row.fields,
              List.append_nil, Row.ofFlat_fields, List.map_id']
        · rw [app_labels] at h
          rcases h with h | h
          · rw [Row.rename_labels] at h
            exact dj rfl m (by rw [Row.rename_labels]; exact hm) h
          · exact dj' m ((app_labels _ _ m).mpr (.inl (by rw [Row.rename_labels]; exact hm))) h
  theorem ElabE.ml : ∀ {C : Ctx} {e : Exp} {η : Bool} {x : ATy}, ElabE C e η x → e.Plain → C.Good → ML.E Any C e η x
    | _, _, _, _, .var h, _, _ => .var h
    | _, _, _, _, .lit, _, _ => .lit
    | _, _, _, _, .true, _, _ => .true
    | _, _, _, _, .false, _, _ => .false
    | C, _, _, _, .ite h hT h₁ h₂ s₁ s₂, hp, hC => by
        have hC' : (C.push none (.str .nil)).Good := hC.push none ⟨trivial, Row.nil_wf _⟩ trivial
        have gT := elabT_ok hT hp.2.2 hC
        have g₁ := elabE_ok h₁ hp.1 hC'
        have g₂ := elabE_ok h₂ hp.2.1 hC'
        exact .if_ h (h₁.ml hp.1 hC') (h₂.ml hp.2.1 hC') (hT.ml hp.2.2 hC) (s₁.ml g₁.2 gT.2 g₁.1 gT.1)
          (s₂.ml g₂.2 gT.2 g₂.1 gT.1)
    | _, _, _, _, .ty h, hp, hC => .type (h.ml hp hC)
    | _, _, _, _, .rcd h, hp, hC => .str (h.ml hp hC)
    | _, _, _, _, .dot h ha, hp, hC => .dot (h.ml hp hC) (by simp [Row.look, ha])
    | C, _, _, _, .pfn h h', hp, hC => by
        have g := elabT_ok h hp.1 hC
        exact .funP (h.ml hp.1 hC) (h'.ml hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given))
    | C, _, _, _, .fn (η := η) h h' hη, hp, hC => by
        have g := elabT_ok h hp.1 hC
        have d := h'.ml hp.2 ((hC.bind _).push _ g.1 g.2.2.2.given)
        cases η with
        | true => rw [h'.pure rfl] at hη; cases hη
        | false => exact .funI (h.ml hp.1 hC) d
    | C, _, _, _, .app (ks := ks) (s := s) (y := y) w hf hx hw hs, _, hC => by
        obtain ⟨ff, gf⟩ := find_good hC hf
        obtain ⟨fx, gx⟩ := find_good hC hx
        have hv := Wits.ok_iff.mp hw
        have v := hv.inst (Γ := C.kinds) []
        have hs' := hs.ml gx (gf.2.2.1.subst v.wk ff.1.1) fx (STy.Fine.subst v ⟨ff.1.1, ff.2.1⟩)
        rw [← STy.subst_same s (fill_same w gf.1 C.kinds 0) ff.1.1] at hs'
        rw [← ATy.subst_same y (fill_same w gf.1 C.kinds 0) ff.1.2]
        exact .appI w.ty hf hx (Valid.pick hv gf.1) hs'
    | C, _, _, _, .appP (ks := ks) (s := s) (t := y) w hf hx hw hs, _, hC => by
        obtain ⟨ff, gf⟩ := find_good hC hf
        obtain ⟨fx, gx⟩ := find_good hC hx
        have hv := Wits.ok_iff.mp hw
        have v := hv.inst (Γ := C.kinds) []
        have hs' := hs.ml gx (gf.2.2.1.subst v.wk ff.1.1) fx (STy.Fine.subst v ⟨ff.1.1, ff.2.1⟩)
        rw [← STy.subst_same s (fill_same w gf.1 C.kinds 0) ff.1.1] at hs'
        rw [← STy.subst_same y (fill_same w gf.1 C.kinds 0) ff.1.2]
        exact .appP w.ty hf hx (Valid.pick hv gf.1) hs'
    | C, _, _, _, .seal hx hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        have gT := elabT_ok hT hp hC
        exact .seal hx (hT.ml hp hC) (hs.ml ⟨.nil, gx⟩ gT.2 fx gT.1)
    | _, _, _, _, .rec_ hT hok, hp, hC => .rec_ (hT.ml hp (hC.recCtx _ _)) hok
    | C, _, _, _, .roll hx hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        have fT : (STy.mu _ _ _).Fine C.kinds := (elabT_ok hT hp hC).1
        exact .roll hx (hT.ml hp hC) (hs.ml gx (STy.expl_of_small _ (unfold_small fT.1)) fx (unfold_fine fT))
    | _, _, _, _, .unroll hx, _, _ => .unroll hx
    | C, _, _, _, .inj (l := l) (r := r) (s' := s') hx hT ha hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        have gT := elabT_ok hT hp hC
        have hl : r.look l = some s' := by simp only [Row.look, ha]; rfl
        exact .inj hx (hT.ml hp hC) hl (hs.ml gx (Row.Expl.look (r := r) gT.2.2.2 hl) fx (Row.look_fineV gT.1 hl))
    | C, _, _, _, .case_ hx hh hT hs, hp, hC => by
        obtain ⟨fx, gx⟩ := find_good hC hx
        obtain ⟨fh, gh⟩ := find_good hC hh
        have gT := elabT_ok hT hp hC
        exact .case_ hx hh (hT.ml hp hC) (case_ml hs gh gx gT.2 fh (handlers_fine gT.1 fx))
    | C, _, _, _, .fix (f := f) (x := x) hT hU he hs, hp, hC => by
        have gT := elabT_ok hT hp.1 hC
        have hC₁ := (hC.bind _).push (some x) gT.1 gT.2.2.2.given
        have gU := elabT_ok hU hp.2.1 hC₁
        have hC₂ := ((hC.push (some f) (s := .fn _ _ _) ⟨⟨gT.1.1, gU.1.1⟩, gT.1.2, gU.1.2⟩
          ⟨gT.2.1, gT.2.2.1, gT.2.2.2, gU.2.given⟩).bind _).push (some x) gT.1 gT.2.2.2.given
        have ge := elabE_ok he hp.2.2 hC₂
        exact .fix (hT.ml hp.1 hC) (hU.ml hp.2.1 hC₁) (he.ml hp.2.2 hC₂) (hs.ml ge.2 gU.2 ge.1 gU.1)
  theorem ElabBs.ml : ∀ {C : Ctx} {Bs : Binds} {η : Bool} {x : ATy}, ElabBs C Bs η x → Bs.Plain → C.Good →
      ML.B Any C Bs η x
    | _, _, _, _, .nil, _, _ => .empty
    | C, _, _, _, .field (l := l) h h' hs, hp, hC => by
        have g := elabE_ok h hp.1 hC
        have hC' := (hC.bind _).push (some l) g.1 g.2.2
        have g' := elabBs_ok h' hp.2 hC'
        have hl : l ≠ restLabel := by
          have := (seqRow_inv hs).1
          rw [Row.rename_labels] at this
          simpa [Row.labels, Row.fields, eq_comm] using this
        have e := seqRow_true_eq rfl (given_rest g'.2.2) hs
        subst e
        exact .var hl (h.ml hp.1 hC) (h'.ml hp.2 hC')
    | C, _, _, _, .incl h h' hs, hp, hC => by
        have g := elabE_ok h hp.1 hC
        have hC' := (hC.bind _).push none g.1 g.2.2
        have g' := elabBs_ok h' hp.2 hC'
        have e := seqRow_true_eq (shift_rest _ (given_rest g.2.2)) (given_rest g'.2.2) hs
        subst e
        exact .incl (h.ml hp.1 hC) (h'.ml hp.2 hC')
end

/-! ## Agreement -/

/-- **Whatever 1ML accepts, we accept**, with the same type and purity. -/
theorem ml_accepted {A : List Kind → List Kind → Prop} {e : Exp} {η : Bool} {x : ATy} (h : ML.E A {} e η x)
    (hp : e.Plain) : ∃ t, elabE {} e = some ⟨η, x, t⟩ :=
  (elabE_iff hp).mpr (h.elab hp fun _ h => by cases h)

/-- **Without rests, we accept exactly what 1ML does**, with the same type and purity, once 1ML's pure functors may
hide types while taking constructors. -/
theorem agrees_ml {e : Exp} {η : Bool} {x : ATy} (hp : e.Plain) :
    (∃ t, elabE {} e = some ⟨η, x, t⟩) ↔ ML.E Any {} e η x :=
  ⟨fun h => ((elabE_iff hp).mp h).ml hp (fun _ h => by cases h), fun h => ml_accepted h hp⟩

end OneML
