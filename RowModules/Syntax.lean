/-!
# Semantic signatures of F-ing modules (kind-Ω fragment)

Following Rossberg, Russo & Dreyer, *F-ing Modules* (TLDI 2010), Fig. 7:

    Ξ ::= ∃α.Σ                                   (abstract signatures)
    Σ ::= [τ] | [= τ : Ω] | [= Ξ] | {l : Σ} | ∀α.Σ → Ξ   (concrete signatures)

Type variables are de Bruijn indices. `∃ n. Σ` binds indices `0 … n-1` in `Σ`;
a variable `k ≥ n` inside refers to `k - n` outside. Functor signatures
`∀ n. Σ → Ξ` bind `n` variables in both `Σ` and `Ξ`.

Restrictions of this fragment (see `docs/design.md`):
* only kind Ω, so core types are first-order and binder-free;
* the core language has no subtyping (values match by type equality).
-/

namespace RowModules

abbrev Label := String

/-- Core (Fω, kind Ω) types: binder-free. -/
inductive Ty where
  | var : Nat → Ty
  | int : Ty
  /-- Named base types (`loc`, `day`, …), used by the examples. -/
  | base : String → Ty
  | arr : Ty → Ty → Ty
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- Concrete semantic signatures Σ. -/
  inductive Sig where
    /-- `[τ]`: a value of type τ. -/
    | val : Ty → Sig
    /-- `[= τ : Ω]`: a type component equal to τ. -/
    | typ : Ty → Sig
    /-- `[= Ξ]`: a signature component equal to Ξ. -/
    | sig : ASig → Sig
    /-- `{l₁ : Σ₁, …}`: a structure signature, i.e. a row of fields. -/
    | str : Fields → Sig
    /-- `∀ n. Σ → Ξ`: a (generative) functor signature. -/
    | fct : Nat → Sig → ASig → Sig
  /-- Abstract semantic signatures `∃ n. Σ`. -/
  inductive ASig where
    | ex : Nat → Sig → ASig
  /-- Rows of labelled fields. Lookup is first-match (later duplicates are shadowed);
  well-formed signatures have no duplicate labels (`Sig.WF`). -/
  inductive Fields where
    | nil : Fields
    | cons : Label → Sig → Fields → Fields
end

namespace Fields

def lookup : Fields → Label → Option Sig
  | .nil, _ => none
  | .cons l s r, l' => if l' = l then some s else r.lookup l'

def labels : Fields → List Label
  | .nil => []
  | .cons l _ r => l :: r.labels

def append : Fields → Fields → Fields
  | .nil, r₂ => r₂
  | .cons l s r, r₂ => .cons l s (r.append r₂)

/-- Build a row from a list (convenience for examples). -/
def ofList : List (Label × Sig) → Fields
  | [] => .nil
  | (l, s) :: xs => .cons l s (ofList xs)

end Fields

-- Well-formedness: no duplicate labels at any level of nesting.
mutual
  def Sig.WF : Sig → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.WF
    | .str r => r.labels.Nodup ∧ r.WF
    | .fct _ s x => s.WF ∧ x.WF
  def ASig.WF : ASig → Prop
    | .ex _ s => s.WF
  def Fields.WF : Fields → Prop
    | .nil => True
    | .cons _ s r => s.WF ∧ r.WF
end

end RowModules
