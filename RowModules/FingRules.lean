import RowModules.Fing

/-!
# F-ing's elaboration rules for the row-free fragment (M1.4)

From JFP 2014 (signatures Fig. 11, matching Fig. 13, modules Fig. 14), restricted to the fragment
chosen by the user (2026-12-17). Checked rule by rule against the paper on 2026-12-23. Semantic signatures are represented as ours: an `∃` lists its
binders and a record its fields in the order declared. The rules make no rooting, determinacy,
well-kindedness or well-formedness checks, and use F-ing's subtyping (`FSub`/`FASub`).

* `sig D₁ … Dₙ end`: each declaration in the scope of the earlier ones, labels distinct, the
  record the concatenation of the declared fields, the binders all the declarations' binders.
* `type t`: `∃α. {t : [= α]}`; `S where type p = T`: the abstract type at `p` replaced by `T`
  and its binder dropped.
* `struct B₁ … Bₙ end`: each binding in the scope of the earlier ones, later fields shadowing
  earlier ones; the binders all the bindings' binders.
* `F P`: `F : ∀α. Σ → Ξ`, `P : Σ'` with `Σ' ≤ Σ[τ/α]` for some well-kinded types τ, then
  `Ξ[τ/α]`; `M :> S`: `M : Ξ` with `Ξ ≤ Ξ_S`, then `Ξ_S`.
* `module X = M`: M's signature is not atomic (B-MOD; the TLDI 2010 version lacks the condition).

Differences from the paper's presentation:
* Kinds are Ω only and the core is simply typed, so F-ing's core subtyping is equality.
* Application takes paths and sealing takes any module. In the paper these are derived forms
  (Fig. 2) over variables. The derived `M :> S` keeps M's abstract types as unused binders; the
  rule here drops them.
* Projection is from paths only, not from arbitrary modules (M-DOT).
* `where type` drops the binder with `ASig2.close`, which also drops unused binders and checks
  rooting. Signatures elaborate to explicit ones (F-ing's Lemma 5.3), so neither has an effect.
  That is an argument on paper, not a Lean theorem.
-/

namespace RowModules

/-! ## The fragment -/

mutual
  def SigE2.RF : SigE2 → Prop
    | .path _ => True
    | .decls Ds tl => tl = none ∧ Decls2.RF Ds
    | .fct rows _ S₁ S₂ => rows = [] ∧ SigE2.RF S₁ ∧ SigE2.RF S₂
    | .whereType S _ _ => SigE2.RF S
    | .ext _ _ | .remove _ _ | .diff _ _ | .over _ _ | .with_ _ _ | .join _ _
    | .whereRow _ _ _ => False
  def DeclE2.RF : DeclE2 → Prop
    | .val _ _ | .typ _ | .typEq _ _ => True
    | .module _ S | .sig _ S | .include S => SigE2.RF S
    | .rowAbs _ _ | .rowEq _ _ => False
  def Decls2.RF : Decls2 → Prop
    | .nil => True
    | .cons D Ds => DeclE2.RF D ∧ Decls2.RF Ds
end

mutual
  def ModE2.RF : ModE2 → Prop
    | .path _ => True
    | .struct Bs => Binds2.RF Bs
    | .fct rows _ S M => rows = [] ∧ SigE2.RF S ∧ ModE2.RF M
    | .app _ _ => True
    | .seal M S => ModE2.RF M ∧ SigE2.RF S
    | .ext _ _ | .remove _ _ | .over _ _ | .with_ _ _ => False
  def BindE2.RF : BindE2 → Prop
    | .val _ _ | .typ _ _ => True
    | .module _ M | .include M => ModE2.RF M
    | .sig _ S => SigE2.RF S
    | .row _ _ => False
  def Binds2.RF : Binds2 → Prop
    | .nil => True
    | .cons B Bs => BindE2.RF B ∧ Binds2.RF Bs
end

/-! ## Signatures -/

mutual
  inductive FingS : Cx → SigE2 → ASig2 → Prop
    | path {C p t x} : C.env.resolve p = some (t, .sig x) → FingS C (.path p) x
    | decls {C Ds ks r} : FingDs C [] .nil Ds (.ex ks (.str r)) →
        FingS C (.decls Ds none) (.ex ks (.str r))
    | fct {C X S₁ S₂ ks s x} : FingS (C.bind [] []) S₁ (.ex ks s) →
        FingS (((C.bind [] []).bind ks (anon ks.length)).push { name := some X, sig := s }) S₂ x →
        FingS C (.fct [] X S₁ S₂) (.ex [] (.fct (ks ++ []) s x))
    | whereType {C S p T ks s k τ y} : FingS C S (.ex ks s) →
        s.lookupPath p = some (.typ (.var k)) → ks[k]? = some .ty → elabTy2 C.env T = some τ →
        ASig2.close ks (s.subst (tyAt k (τ.rename (· + ks.length)))) = some y →
        FingS C (.whereType S p T) y
  inductive FingD : Cx → DeclE2 → ASig2 → Prop
    | val {C l T τ} : elabTy2 C.env T = some τ →
        FingD C (.val l T) (.ex [] (closedRec [(l, .val τ)]))
    | typ {C l} : FingD C (.typ l) (.ex [.ty] (closedRec [(l, .typ (.var 0))]))
    | typEq {C l T τ} : elabTy2 C.env T = some τ →
        FingD C (.typEq l T) (.ex [] (closedRec [(l, .typ τ)]))
    | module {C l S ks s} : FingS C S (.ex ks s) →
        FingD C (.module l S) (.ex ks (closedRec [(l, s)]))
    | sig {C l S x} : FingS C S x → FingD C (.sig l S) (.ex [] (closedRec [(l, .sig x)]))
    | include {C S x} : FingS C S x → FingD C (.include S) x
  /-- Declarations after `∃ks.{cur}`: distinct labels, the record extended. -/
  inductive FingDs : Cx → List Kind2 → Row2 → Decls2 → ASig2 → Prop
    | nil {C ks cur} : FingDs C ks cur .nil (.ex ks (.str cur))
    | cons {C ks cur D Ds kd rD y} :
        FingD (C.seqCx ks cur) D (.ex kd (.str rD)) →
        (∀ l ∈ rD.labels, l ∉ cur.labels) → tailLabel ∉ rD.labels →
        FingDs C (kd ++ ks) (Row2.ofFlat ((cur.rename (· + kd.length)).fields ++ rD.fields) none)
          Ds y →
        FingDs C ks cur (.cons D Ds) y
end

/-! ## Modules -/

mutual
  inductive FingM : Cx → ModE2 → ASig2 → Prop
    | path {C p t s} : C.env.resolve p = some (t, s) → FingM C (.path p) (.ex [] s)
    | struct {C Bs y} : FingBs C [] .nil Bs y → FingM C (.struct Bs) y
    | fct {C X S M ks s x} : FingS (C.bind [] []) S (.ex ks s) →
        FingM (((C.bind [] []).bind ks (anon ks.length)).push { name := some X, sig := s }) M x →
        FingM C (.fct [] X S M) (.ex [] (.fct (ks ++ []) s x))
    | app {C P₁ P₂ t₁ t₂ ks s x s₂} (ts : Nat → Ty) :
        C.env.resolve P₁ = some (t₁, .fct ks s x) → C.env.resolve P₂ = some (t₂, s₂) →
        (∀ i (hi : i < ks.length), (ts i).WK C.kinds) →
        FSub C.kinds s₂ (s.subst (Subst2.inst ks.length 0 ts noRows)) →
        FingM C (.app P₁ P₂) (x.subst (Subst2.inst ks.length 0 ts noRows))
    | seal {C M S x y} : FingM C M x → FingS C S y → FASub C.kinds x y → FingM C (.seal M S) y
  inductive FingB : Cx → BindE2 → ASig2 → Prop
    | val {C l E τ t} : elabE2 C.env E = some (τ, t) →
        FingB C (.val l E) (.ex [] (closedRec [(l, .val τ)]))
    | typ {C l T τ} : elabTy2 C.env T = some τ →
        FingB C (.typ l T) (.ex [] (closedRec [(l, .typ τ)]))
    | module {C l M ks s} : FingM C M (.ex ks s) → s.atomic = false →
        FingB C (.module l M) (.ex ks (closedRec [(l, s)]))
    | sig {C l S x} : FingS C S x → FingB C (.sig l S) (.ex [] (closedRec [(l, .sig x)]))
    | include {C M x} : FingM C M x → FingB C (.include M) x
  /-- Bindings after `∃ks.{cur}`: later fields shadow earlier ones. -/
  inductive FingBs : Cx → List Kind2 → Row2 → Binds2 → ASig2 → Prop
    | nil {C ks cur} : FingBs C ks cur .nil (.ex ks (.str cur))
    | cons {C ks cur B Bs kb rB y} :
        FingB (C.seqCx ks cur) B (.ex kb (.str rB)) → tailLabel ∉ rB.labels →
        FingBs C (kb ++ ks)
          (Row2.ofFlat ((cur.rename (· + kb.length)).fields.filter (·.1 ∉ rB.labels) ++ rB.fields)
            none) Bs y →
        FingBs C ks cur (.cons B Bs) y
end

end RowModules
