import RowModules.Source2
import RowModules.Match2GenComplete

/-!
# The declarative module judgement (M1.3, step 1)

`C ⊢ M : Ξ`, written `DeclM C M Ξ`, with `DeclB` for one binding and `DeclBs` for a sequence of
bindings after a structure `∃ks.{cur}`. Design: `docs/m1-declarative.md` (user decisions
2026-12-17). The rules have the elaborator's shape (`elabM2`/`elabB2`/`elabBs2`) and differ only
where the elaborator chooses or checks something:

* **Application.** The type witnesses are existential, any well-kinded ones. The row witnesses
  are the exact remainder (D1, `WitsOk`). The argument is a subtype of the instantiated domain. The instantiation of the codomain must be *determined*
  (`AppDet`): every type parameter the codomain uses occurs in the domain in a `val` or `type`
  component reached through records (user decisions 2026-12-17: reject undetermined
  applications; decide this syntactically, as the elaborator's `appDetB`). Then all witnesses
  passing the premises give the same codomain (`AppWits.unique`).
* **Sealing** asks for subtyping instead of building a coercion.
* **The subtyping relation is a parameter** (`SubRel`). With `exactRel` (`SubXH`, exact row
  witnesses at every level) the rules are what the elaborator is complete for (M1.3 step 4);
  with `specRel` (the spec's `Sub2`) they are what it is sound for (`Decl2Sound.lean`, step 2).
  The difference is the D8 gap: nested functor subtyping that needs non-exact row witnesses,
  which the elaborator finds by the unverified bounds search.
* **Structures and `with`** collect the row binders that shadowing left unused and check that
  the remaining row binders are rooted (`ASig2.close … true`); unused type binders stay, as in
  F-ing (M1.4).
* **Module operations** use the spec's signature operations directly (`ASig2.ext`,
  `ASig2.override`, `ASig2.remove`), which collect unused binders; the elaborator's coercion to
  the collected signature (`finishM`) and its record terms (`Tm.buildR`) are not premises.
* **No terms, no fuel.** The judgement types modules; `elabM2_sound` covers the terms. The
  application rule keeps the elaborator's well-kindedness side conditions (as Prop).

Signatures, core types and expressions, and paths are elaborated by their functions (`elabS2`,
`elabTy2`, `elabE2`, `Env2.resolve`): they involve no choice (F-ing's signature elaboration is
likewise syntax-directed), so a relational copy would add nothing.

**Determinacy** (`DeclM.det`, for `exactRel`): a module has at most one signature.
-/

namespace RowModules

/-- The context for a functor's body: the row binders, the domain's binders, the parameter. -/
def Cx.fctBody (C : Cx) (rows : List (String × List Label)) (ks : List Kind2) (X : String)
    (s : Sig2) : Cx :=
  ((C.bind (rowKinds rows) (rows.map fun r => some r.1)).bind ks (anon ks.length)).push
    { name := some X, sig := s }

/-- The context for the next binding after `∃ks.{cur}`. -/
def Cx.seqCx (C : Cx) (ks : List Kind2) (cur : Row2) : Cx :=
  (C.bind ks (anon ks.length)).push { name := none, sig := .str cur }

/-- A subtyping relation for the rules, on signatures and on abstract signatures. -/
structure SubRel where
  sub : Ctx2 → Sig2 → Sig2 → Prop
  asub : Ctx2 → ASig2 → ASig2 → Prop
  /-- An extra side condition on the functor's signature at application (`True` unless a
  relation restricts the fragment, as the rooted one does). -/
  app : Ctx2 → Sig2 → Prop := fun _ _ => True

/-- Subtyping with exact row witnesses at every level (what the elaborator is complete for). -/
def exactRel : SubRel where
  sub Γ a b := ∃ n, SubXH Γ n a b
  asub Γ x y := ∃ n, ASubXH Γ n x y

/-- The spec's declarative subtyping (what the elaborator is sound for). -/
def specRel : SubRel where
  sub := Sub2
  asub := ASub2

/-- Witnesses for application: well-kinded types, exact remainders for rows (fitting their
constraints). Placeholders at the other kind are unconstrained. -/
def WitsOk (Γ : Ctx2) (s₂ : Sig2) (ks : List Kind2) (s : Sig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length), match ks[i] with
    | .ty => (ts i).WK Γ
    | .row L => rowWit s₂ s i = some (rs i) ∧ (rs i).Fits Γ L

/-- Witnesses for application, with the argument below the instantiated domain. -/
def AppWits (R : SubRel) (Γ : Ctx2) (s₂ : Sig2) (ks : List Kind2) (s : Sig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) : Prop :=
  WitsOk Γ s₂ ks s ts rs ∧ R.sub Γ s₂ (s.subst (Subst2.inst ks.length 0 ts rs))

/-- Every parameter among `ks` that the codomain uses is determined in the domain. -/
def AppDet (ks : List Kind2) (s : Sig2) (x : ASig2) : Prop :=
  ∀ i ∈ x.tyFv, i < ks.length → i ∈ s.detVars

theorem appDetB_iff {ks : List Kind2} {s : Sig2} {x : ASig2} :
    appDetB ks s x = true ↔ AppDet ks s x := by
  simp only [appDetB, AppDet, List.all_eq_true, decide_eq_true_eq]

/-! ### Determined positions fix the witnesses -/

theorem FSubXH.find {Δ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs : List (Label × Sig2)}, FSubXH Δ n r fs → ∀ {l c}, (l, c) ∈ fs →
      ∃ s₁, r.lookup l = some s₁ ∧ SubXH Δ n s₁ c
  | _, .nil, _, _, h => by simp at h
  | _, .cons hl hs g, _, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨_, hl, hs⟩
      · exact FSubXH.find g h

mutual
  /-- If a signature is below two instances of `s`, the instances agree on `s`'s determined
  variables. -/
  theorem Sig2.det_agree {Δ : Ctx2} {σ σ' : Subst2} :
      ∀ (s s₂ : Sig2) {n n' : Nat}, SubXH Δ n s₂ (s.subst σ) → SubXH Δ n' s₂ (s.subst σ') →
        ∀ i ∈ s.detVars, σ.ty i = σ'.ty i
    | .val t, s₂, _, _, h, h', i, hi => by
        simp only [Sig2.subst] at h h'
        have e₁ : s₂ = .val (t.subst σ.ty) := by cases h; rfl
        have e₂ : s₂ = .val (t.subst σ'.ty) := by cases h'; rfl
        exact Ty.subst_eq_agree t (Sig2.val.inj (e₁.symm.trans e₂)) i hi
    | .typ t, s₂, _, _, h, h', i, hi => by
        simp only [Sig2.subst] at h h'
        have e₁ : s₂ = .typ (t.subst σ.ty) := by cases h; rfl
        have e₂ : s₂ = .typ (t.subst σ'.ty) := by cases h'; rfl
        exact Ty.subst_eq_agree t (Sig2.typ.inj (e₁.symm.trans e₂)) i hi
    | .str r, _, _, _, h, h', i, hi => by
        simp only [Sig2.subst] at h h'
        cases h; cases h'
        rename_i g _ _ g'
        exact Row2.det_agree r _ g g' i hi
    | .sig _, _, _, _, _, _, i, hi | .rcomp _, _, _, _, _, _, i, hi
    | .fct _ _ _, _, _, _, _, _, i, hi => by simp [Sig2.detVars] at hi
  theorem Row2.det_agree {Δ : Ctx2} {σ σ' : Subst2} :
      ∀ (r r₂ : Row2) {n n' : Nat}, FSubXH Δ n r₂ (r.subst σ).fields →
        FSubXH Δ n' r₂ (r.subst σ').fields → ∀ i ∈ r.detVars, σ.ty i = σ'.ty i
    | .cons l c rest, r₂, _, _, g, g', i, hi => by
        simp only [Row2.subst, Row2.fields] at g g'
        simp only [Row2.detVars, List.mem_append] at hi
        rcases hi with hi | hi
        · obtain ⟨s₁, hl, hs⟩ := FSubXH.find g (List.mem_cons_self ..)
          obtain ⟨s₁', hl', hs'⟩ := FSubXH.find g' (List.mem_cons_self ..)
          rw [hl] at hl'; cases hl'
          exact Sig2.det_agree c s₁ hs hs' i hi
        · cases g; cases g'
          rename_i g _ _ _ g'
          exact Row2.det_agree rest r₂ g g' i hi
    | .nil, _, _, _, _, _, i, hi | .tail _, _, _, _, _, _, i, hi => by simp [Row2.detVars] at hi
end

/-- **A determined application has one result.** -/
theorem AppWits.unique {Γ : Ctx2} {s₂ s : Sig2} {ks : List Kind2} {x : ASig2}
    {ts ts' : Nat → Ty} {rs rs' : Nat → Tail2} (hx : x.WK (ks ++ Γ))
    (hw : AppWits exactRel Γ s₂ ks s ts rs) (hw' : AppWits exactRel Γ s₂ ks s ts' rs')
    (hd : AppDet ks s x) :
    x.subst (Subst2.inst ks.length 0 ts' rs') = x.subst (Subst2.inst ks.length 0 ts rs) := by
  obtain ⟨he, n, hs⟩ := hw
  obtain ⟨he', n', hs'⟩ := hw'
  refine ASig2.subst_ext_fv x (fun i hi => ?_) (fun i hi => ?_)
  · by_cases hlt : i < ks.length
    · exact (Sig2.det_agree s s₂ hs hs' i (hd i hi hlt)).symm
    · simp [Subst2.inst, hlt]
  · by_cases hlt : i < ks.length
    · obtain ⟨L, hL⟩ := (ASig2.WK_fv x hx).2 i hi
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hL
      have a := he i hlt
      have b := he' i hlt
      simp only [Subst2.inst, hlt, ite_true]
      simp only [Option.some.injEq] at hL
      rw [hL] at a b
      rw [a.1] at b
      exact (Option.some.inj b.1).symm
    · simp [Subst2.inst, hlt]

mutual
  /-- `C ⊢ M : Ξ`. -/
  inductive DeclM (R : SubRel) : Cx → ModE2 → ASig2 → Prop
    | path {C p t s} : C.env.resolve p = some (t, s) → DeclM R C (.path p) (.ex [] s)
    | struct {C Bs ks s y} : DeclBs R C [] .nil Bs (.ex ks s) → ASig2.close ks s true = some y →
        DeclM R C (.struct Bs) y
    | fct {C rows X S M ks s x} :
        elabS2 (C.bind (rowKinds rows) (rows.map fun r => some r.1)) S = some (.ex ks s) →
        DeclM R (C.fctBody rows ks X s) M x →
        s.RootsAll (ks ++ rowKinds rows) →
        DeclM R C (.fct rows X S M) (.ex [] (.fct (ks ++ rowKinds rows) s x))
    | app {C P₁ P₂ t₁ t₂ ks s x s₂} (ts : Nat → Ty) (rs : Nat → Tail2) :
        C.env.resolve P₁ = some (t₁, .fct ks s x) →
        C.env.resolve P₂ = some (t₂, s₂) →
        s₂.WK C.kinds → s.WK (ks ++ C.kinds) → x.WK (ks ++ C.kinds) →
        R.app C.kinds (.fct ks s x) → AppWits R C.kinds s₂ ks s ts rs → AppDet ks s x →
        DeclM R C (.app P₁ P₂) (x.subst (Subst2.inst ks.length 0 ts rs))
    | seal {C M S x y} : DeclM R C M x → elabS2 C S = some y → R.asub C.kinds x y →
        DeclM R C (.seal M S) y
    | ext {C M₁ M₂ x₁ x₂ y} : DeclM R C M₁ x₁ → DeclM R C M₂ x₂ → ASig2.ext C.kinds x₁ x₂ = some y →
        DeclM R C (.ext M₁ M₂) y
    | over {C M₁ M₂ x₁ x₂ y} : DeclM R C M₁ x₁ → DeclM R C M₂ x₂ →
        ASig2.override C.kinds x₁ x₂ = some y → DeclM R C (.over M₁ M₂) y
    | remove {C M p x y} : DeclM R C M x → ASig2.remove p x = some y → DeclM R C (.remove M p) y
    | with_ {C M Bs ks r ks' s' y} : DeclM R C M (.ex ks (.str r)) →
        DeclBs R C ks r Bs (.ex ks' s') → ASig2.close ks' s' true = some y →
        DeclM R C (.with_ M Bs) y
  /-- One binding. -/
  inductive DeclB (R : SubRel) : Cx → BindE2 → ASig2 → Prop
    | val {C l E τ t} : elabE2 C.env E = some (τ, t) →
        DeclB R C (.val l E) (.ex [] (closedRec [(l, .val τ)]))
    | typ {C l T τ} : elabTy2 C.env T = some τ →
        DeclB R C (.typ l T) (.ex [] (closedRec [(l, .typ τ)]))
    | module {C l M ks s} : DeclM R C M (.ex ks s) → s.atomic = false →
        DeclB R C (.module l M) (.ex ks (closedRec [(l, s)]))
    | sig {C l S x} : elabS2 C S = some x →
        DeclB R C (.sig l S) (.ex [] (closedRec [(l, .sig x)]))
    | include {C M x} : DeclM R C M x → DeclB R C (.include M) x
    | row {C l S r} : elabS2 C S = some (.ex [] (.str r)) →
        DeclB R C (.row l S) (.ex [] (closedRec [(l, .rcomp r)]))
  /-- Bindings after a structure `∃ks.{cur}`; later bindings shadow earlier ones. -/
  inductive DeclBs (R : SubRel) : Cx → List Kind2 → Row2 → Binds2 → ASig2 → Prop
    | nil {C ks cur} : DeclBs R C ks cur .nil (.ex ks (.str cur))
    | cons {C ks cur B Bs kb rB cur' y} :
        DeclB R (C.seqCx ks cur) B (.ex kb (.str rB)) →
        seqRow (kb ++ ks ++ C.kinds) true (cur.rename (· + kb.length)) rB = some cur' →
        DeclBs R C (kb ++ ks) cur' Bs y →
        DeclBs R C ks cur (.cons B Bs) y
end

/-! ## Determinacy -/

mutual
  theorem DeclM.det : ∀ {C : Cx} {M : ModE2} {x y : ASig2}, DeclM exactRel C M x → DeclM exactRel C M y → x = y
    | _, _, _, _, .path h, .path h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .struct d h, .struct d' h' => by
        cases DeclBs.det d d'; rw [h] at h'; cases h'; rfl
    | _, _, _, _, .fct hS d hr, .fct hS' d' _ => by
        rw [hS] at hS'; cases hS'
        rw [DeclM.det d d']
    | _, _, _, _, .app ts rs h₁ h₂ _ _ hx _ hw hd, .app ts' rs' h₁' h₂' _ _ _ _ hw' _ => by
        rw [h₁] at h₁'; cases h₁'
        rw [h₂] at h₂'; cases h₂'
        exact (AppWits.unique hx hw hw' hd).symm
    | _, _, _, _, .seal _ hS _, .seal _ hS' _ => by rw [hS] at hS'; cases hS'; rfl
    | _, _, _, _, .ext d₁ d₂ h, .ext d₁' d₂' h' => by
        rw [DeclM.det d₁ d₁', DeclM.det d₂ d₂', h'] at h; cases h; rfl
    | _, _, _, _, .over d₁ d₂ h, .over d₁' d₂' h' => by
        rw [DeclM.det d₁ d₁', DeclM.det d₂ d₂', h'] at h; cases h; rfl
    | _, _, _, _, .remove d h, .remove d' h' => by
        rw [DeclM.det d d', h'] at h; cases h; rfl
    | _, _, _, _, .with_ d b h, .with_ d' b' h' => by
        cases DeclM.det d d'
        cases DeclBs.det b b'
        rw [h] at h'; cases h'; rfl
  theorem DeclB.det : ∀ {C : Cx} {B : BindE2} {x y : ASig2}, DeclB exactRel C B x → DeclB exactRel C B y → x = y
    | _, _, _, _, .val h, .val h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .typ h, .typ h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .module d _, .module d' _ => by cases DeclM.det d d'; rfl
    | _, _, _, _, .sig h, .sig h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .include d, .include d' => DeclM.det d d'
    | _, _, _, _, .row h, .row h' => by rw [h] at h'; cases h'; rfl
  theorem DeclBs.det : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x y : ASig2},
      DeclBs exactRel C ks cur Bs x → DeclBs exactRel C ks cur Bs y → x = y
    | _, _, _, _, _, _, .nil, .nil => rfl
    | _, _, _, _, _, _, .cons d h b, .cons d' h' b' => by
        cases DeclB.det d d'
        rw [h] at h'; cases h'
        exact DeclBs.det b b'
end

/-! ## Exact subtyping is spec subtyping -/

mutual
  theorem DeclM.toSpec : ∀ {C : Cx} {M : ModE2} {x : ASig2}, DeclM exactRel C M x → DeclM specRel C M x
    | _, _, _, .path h => .path h
    | _, _, _, .struct d h => .struct (DeclBs.toSpec d) h
    | _, _, _, .fct hS d hr => .fct hS (DeclM.toSpec d) hr
    | _, _, _, .app ts rs h₁ h₂ a b c _ ⟨hw, n, hs⟩ hd =>
        .app ts rs h₁ h₂ a b c trivial ⟨hw, n, SubXH.sub hs⟩ hd
    | _, _, _, .seal d hS ⟨n, h⟩ => .seal (DeclM.toSpec d) hS ⟨n, ASubXH.sub h⟩
    | _, _, _, .ext d₁ d₂ h => .ext (DeclM.toSpec d₁) (DeclM.toSpec d₂) h
    | _, _, _, .over d₁ d₂ h => .over (DeclM.toSpec d₁) (DeclM.toSpec d₂) h
    | _, _, _, .remove d h => .remove (DeclM.toSpec d) h
    | _, _, _, .with_ d b h => .with_ (DeclM.toSpec d) (DeclBs.toSpec b) h
  theorem DeclB.toSpec : ∀ {C : Cx} {B : BindE2} {x : ASig2}, DeclB exactRel C B x → DeclB specRel C B x
    | _, _, _, .val h => .val h
    | _, _, _, .typ h => .typ h
    | _, _, _, .module d ha => .module (DeclM.toSpec d) ha
    | _, _, _, .sig h => .sig h
    | _, _, _, .include d => .include (DeclM.toSpec d)
    | _, _, _, .row h => .row h
  theorem DeclBs.toSpec : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x : ASig2},
      DeclBs exactRel C ks cur Bs x → DeclBs specRel C ks cur Bs x
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons d h b => .cons (DeclB.toSpec d) h (DeclBs.toSpec b)
end

end RowModules
