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
  in the exact-row relation `SubXH`. The instantiation of the codomain must be *determined*:
  every witnesses passing these premises give the same result signature. (User decision: an
  application whose codomain mentions an undetermined type parameter is rejected.)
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
        AppWits C.kinds s₂ ks s ts rs →
        (∀ ts' rs', AppWits C.kinds s₂ ks s ts' rs' →
          x.subst (Subst2.inst ks.length 0 ts' rs') = x.subst (Subst2.inst ks.length 0 ts rs)) →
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
    | _, _, _, _, .app ts rs h₁ h₂ hw _, .app ts' rs' h₁' h₂' hw' hu' => by
        rw [h₁] at h₁'; cases h₁'
        rw [h₂] at h₂'; cases h₂'
        exact hu' ts rs hw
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
