import RowModules.Source2
import RowModules.Match2GenComplete

/-!
# The declarative module judgement (M1.3, step 1)

`C ⊢ M : Ξ`, written `DeclM C M Ξ`, with `DeclB` for one binding and `DeclBs` for a sequence of
bindings after a structure `∃ks.{cur}`. Design: `docs/m1-declarative.md` (user decisions
2026-12-17). The rules have the elaborator's shape (`elabM2`/`elabB2`/`elabBs2`) and differ only
where the elaborator chooses or checks something:

* **Application.** The type witnesses are existential, any well-kinded ones. The row witnesses
  are the exact remainder (D1, `ExactWits`). The argument is a subtype of the instantiated domain
  in the exact-row relation `SubXH`. The instantiation of the codomain must be *determined*
  (`AppDet`): every type parameter the codomain uses occurs in the domain in a `val` or `type`
  component reached through records (user decisions 2026-12-17: reject undetermined
  applications; decide this syntactically, as the elaborator's `appDetB`). Then all witnesses
  passing the premises give the same codomain (`AppWits.unique`).
* **Sealing** asks `ASubXH` instead of building a coercion.
* **Module operations** use the spec's signature operations directly (`ASig2.ext`,
  `ASig2.override`, `ASig2.remove`), which collect unused binders; the elaborator's coercion to
  the collected signature (`finishM`) and its record terms (`Tm.buildR`) are not premises.
* **No terms, no fuel, no run-time checks.** The judgement types modules; `elabM2_sound`
  covers the terms. The `wkB` checks are dropped: they hold in a well-kinded context (M1.2).

Signatures, core types and expressions, and paths are elaborated by their functions (`elabS2`,
`elabTy2`, `elabE2`, `Env2.resolve`): they involve no choice (F-ing's signature elaboration is
likewise syntax-directed), so a relational copy would add nothing.

**Determinacy** (`DeclM.det`): a module has at most one signature.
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

/-- Witnesses for application: exact rows, well-kinded types, and the argument below the
instantiated domain. -/
def AppWits (Γ : Ctx2) (s₂ : Sig2) (ks : List Kind2) (s : Sig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) : Prop :=
  ExactWits Γ ks s₂ s ts rs ∧ ∃ n, SubXH Γ n s₂ (s.subst (Subst2.inst ks.length 0 ts rs))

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
    {ts ts' : Nat → Ty} {rs rs' : Nat → Tail2}
    (hw : AppWits Γ s₂ ks s ts rs) (hw' : AppWits Γ s₂ ks s ts' rs') (hd : AppDet ks s x) :
    x.subst (Subst2.inst ks.length 0 ts' rs') = x.subst (Subst2.inst ks.length 0 ts rs) := by
  obtain ⟨he, n, hs⟩ := hw
  obtain ⟨he', n', hs'⟩ := hw'
  refine ASig2.subst_ext_fv x (fun i hi => ?_) (fun i _ => ?_)
  · by_cases hlt : i < ks.length
    · exact (Sig2.det_agree s s₂ hs hs' i (hd i hi hlt)).symm
    · simp [Subst2.inst, hlt]
  · by_cases hlt : i < ks.length
    · have a := he i hlt
      have b := he' i hlt
      simp only [Subst2.inst, hlt, ite_true]
      revert a b
      generalize ks[i] = k
      cases k with
      | ty => intro a b; rw [a.2, b.2]
      | row L => intro a b; rw [a.1] at b; exact (Option.some.inj b.1).symm
    · simp [Subst2.inst, hlt]

mutual
  /-- `C ⊢ M : Ξ`. -/
  inductive DeclM : Cx → ModE2 → ASig2 → Prop
    | path {C p t s} : C.env.resolve p = some (t, s) → DeclM C (.path p) (.ex [] s)
    | struct {C Bs x} : DeclBs C [] .nil Bs x → DeclM C (.struct Bs) x
    | fct {C rows X S M ks s x} :
        elabS2 (C.bind (rowKinds rows) (rows.map fun r => some r.1)) S = some (.ex ks s) →
        DeclM (C.fctBody rows ks X s) M x →
        s.RootsAll (ks ++ rowKinds rows) →
        DeclM C (.fct rows X S M) (.ex [] (.fct (ks ++ rowKinds rows) s x))
    | app {C P₁ P₂ t₁ t₂ ks s x s₂} (ts : Nat → Ty) (rs : Nat → Tail2) :
        C.env.resolve P₁ = some (t₁, .fct ks s x) →
        C.env.resolve P₂ = some (t₂, s₂) →
        AppWits C.kinds s₂ ks s ts rs → AppDet ks s x →
        DeclM C (.app P₁ P₂) (x.subst (Subst2.inst ks.length 0 ts rs))
    | seal {C M S x y} : DeclM C M x → elabS2 C S = some y → (∃ n, ASubXH C.kinds n x y) →
        DeclM C (.seal M S) y
    | ext {C M₁ M₂ x₁ x₂ y} : DeclM C M₁ x₁ → DeclM C M₂ x₂ → ASig2.ext C.kinds x₁ x₂ = some y →
        DeclM C (.ext M₁ M₂) y
    | over {C M₁ M₂ x₁ x₂ y} : DeclM C M₁ x₁ → DeclM C M₂ x₂ →
        ASig2.override C.kinds x₁ x₂ = some y → DeclM C (.over M₁ M₂) y
    | remove {C M p x y} : DeclM C M x → ASig2.remove p x = some y → DeclM C (.remove M p) y
    | with_ {C M Bs ks r y} : DeclM C M (.ex ks (.str r)) → DeclBs C ks r Bs y →
        DeclM C (.with_ M Bs) y
  /-- One binding. -/
  inductive DeclB : Cx → BindE2 → ASig2 → Prop
    | val {C l E τ t} : elabE2 C.env E = some (τ, t) →
        DeclB C (.val l E) (.ex [] (closedRec [(l, .val τ)]))
    | typ {C l T τ} : elabTy2 C.env T = some τ →
        DeclB C (.typ l T) (.ex [] (closedRec [(l, .typ τ)]))
    | module {C l M ks s} : DeclM C M (.ex ks s) →
        DeclB C (.module l M) (.ex ks (closedRec [(l, s)]))
    | sig {C l S x} : elabS2 C S = some x →
        DeclB C (.sig l S) (.ex [] (closedRec [(l, .sig x)]))
    | include {C M x} : DeclM C M x → DeclB C (.include M) x
    | row {C l S r} : elabS2 C S = some (.ex [] (.str r)) →
        DeclB C (.row l S) (.ex [] (closedRec [(l, .rcomp r)]))
  /-- Bindings after a structure `∃ks.{cur}`; later bindings shadow earlier ones. -/
  inductive DeclBs : Cx → List Kind2 → Row2 → Binds2 → ASig2 → Prop
    | nil {C ks cur} : DeclBs C ks cur .nil (.ex ks (.str cur))
    | cons {C ks cur B Bs kb rB R y} :
        DeclB (C.seqCx ks cur) B (.ex kb (.str rB)) →
        seqRow (kb ++ ks ++ C.kinds) true (cur.rename (· + kb.length)) rB = some R →
        DeclBs C (kb ++ ks) R Bs y →
        DeclBs C ks cur (.cons B Bs) y
end

/-! ## Determinacy -/

mutual
  theorem DeclM.det : ∀ {C : Cx} {M : ModE2} {x y : ASig2}, DeclM C M x → DeclM C M y → x = y
    | _, _, _, _, .path h, .path h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .struct d, .struct d' => DeclBs.det d d'
    | _, _, _, _, .fct hS d hr, .fct hS' d' _ => by
        rw [hS] at hS'; cases hS'
        rw [DeclM.det d d']
    | _, _, _, _, .app ts rs h₁ h₂ hw hd, .app ts' rs' h₁' h₂' hw' _ => by
        rw [h₁] at h₁'; cases h₁'
        rw [h₂] at h₂'; cases h₂'
        exact (AppWits.unique hw hw' hd).symm
    | _, _, _, _, .seal _ hS _, .seal _ hS' _ => by rw [hS] at hS'; cases hS'; rfl
    | _, _, _, _, .ext d₁ d₂ h, .ext d₁' d₂' h' => by
        rw [DeclM.det d₁ d₁', DeclM.det d₂ d₂', h'] at h; cases h; rfl
    | _, _, _, _, .over d₁ d₂ h, .over d₁' d₂' h' => by
        rw [DeclM.det d₁ d₁', DeclM.det d₂ d₂', h'] at h; cases h; rfl
    | _, _, _, _, .remove d h, .remove d' h' => by
        rw [DeclM.det d d', h'] at h; cases h; rfl
    | _, _, _, _, .with_ d b, .with_ d' b' => by
        cases DeclM.det d d'
        exact DeclBs.det b b'
  theorem DeclB.det : ∀ {C : Cx} {B : BindE2} {x y : ASig2}, DeclB C B x → DeclB C B y → x = y
    | _, _, _, _, .val h, .val h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .typ h, .typ h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .module d, .module d' => by cases DeclM.det d d'; rfl
    | _, _, _, _, .sig h, .sig h' => by rw [h] at h'; cases h'; rfl
    | _, _, _, _, .include d, .include d' => DeclM.det d d'
    | _, _, _, _, .row h, .row h' => by rw [h] at h'; cases h'; rfl
  theorem DeclBs.det : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x y : ASig2},
      DeclBs C ks cur Bs x → DeclBs C ks cur Bs y → x = y
    | _, _, _, _, _, _, .nil, .nil => rfl
    | _, _, _, _, _, _, .cons d h b, .cons d' h' b' => by
        cases DeclB.det d d'
        rw [h] at h'; cases h'
        exact DeclBs.det b b'
end

end RowModules
