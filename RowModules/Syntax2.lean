import RowModules.Syntax

/-!
# Semantic signatures of Layer 2 (`layer2-spec.md` §1–§2)

    Σ ::= [τ] | [= τ] | [= Ξ] | {r} | [= r] | ∀ks. Σ → Ξ
    r ::= ∅ | l : Σ, r | ..ρ | ..(r)
    Ξ ::= ∃ks. Σ

Layer 2 has its own syntax, separate from Layer 1's (decided 2026-12-11). Layer 1 embeds into it
(`Sig.emb`), and conservativity (K1) is stated as "the embedding commutes with each operation".

**Representation.** Type and row variables share one de Bruijn index space. A binder carries a
list of kinds `ks`; index `i < ks.length` has kind `ks[i]`. A row variable's kind is `row L`: its
lacks constraint `ρ # L` lives in the binder. The spec's `∀ᾱ ρ̄. P ⇒ Σ → Ξ` is `∀ks. Σ → Ξ`
with `ks` listing ᾱ and ρ̄ in some order, and P read off the row kinds. Several constraints on
one row variable are one constraint on their union. Core types `Ty` are Layer 1's: `Ty.var i`
refers to an index of kind `ty`. With one index space, the translation is index-preserving
(`∀ks ↦ ∀|ks|`), so T1 is a plain substitution lemma.

**Tails.** A row ends in `∅` (`Row2.nil`) or a tail `Tail2`: a row variable `..ρ` (`Tail2.var`)
or a nested row `..(r)` (`Tail2.nest`). Nested rows arise only from substitution (D6′); the
translation keeps them as nested records under the reserved label `•` (`tailLabel`).
-/

namespace RowModules

/-- The reserved label `•`: a tail in the target. Source signatures do not use it. -/
def tailLabel : Label := "•"

/-- What a row kind says: the labels the row lacks, and its level (`docs/levels.md`). There is no
default level here, only in the surface syntax. -/
structure RowK where
  lacks : List Label
  lv : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Kinds of bound variables: types, and rows with their lacks constraint and level. -/
inductive Kind2 where
  | ty : Kind2
  | row : RowK → Kind2
  deriving Repr, DecidableEq, Inhabited

mutual
  /-- Concrete signatures Σ. -/
  inductive Sig2 where
    /-- `[τ]` -/
    | val : Ty → Sig2
    /-- `[= τ]` -/
    | typ : Ty → Sig2
    /-- `[= Ξ]` -/
    | sig : ASig2 → Sig2
    /-- `{r}` -/
    | str : Row2 → Sig2
    /-- `[= r]`: a row component [2b]. -/
    | rcomp : Row2 → Sig2
    /-- `∀ks. Σ → Ξ` -/
    | fct : List Kind2 → Sig2 → ASig2 → Sig2
  /-- Abstract signatures `∃ks. Σ` (no row kinds in stage 2a). -/
  inductive ASig2 where
    | ex : List Kind2 → Sig2 → ASig2
  /-- Rows: fields ending in `∅` or a tail. -/
  inductive Row2 where
    | nil : Row2
    | cons : Label → Sig2 → Row2 → Row2
    | tail : Tail2 → Row2
  /-- Tails: `..ρ` or a nested row `..(r)`. -/
  inductive Tail2 where
    | var : Nat → Tail2
    | nest : Row2 → Tail2
end

deriving instance Repr for Sig2, ASig2, Row2, Tail2
deriving instance DecidableEq for Sig2

instance : Inhabited Sig2 := ⟨.typ .int⟩
instance : Inhabited Row2 := ⟨.nil⟩

/-! ## Flat view `⌊r⌋ = (F, t)` -/

mutual
  /-- The fields of the flat view, through nested tails, in order. -/
  def Row2.fields : Row2 → List (Label × Sig2)
    | .nil => []
    | .cons l s r => (l, s) :: r.fields
    | .tail t => t.fields
  def Tail2.fields : Tail2 → List (Label × Sig2)
    | .var _ => []
    | .nest r => r.fields
end

mutual
  /-- The tail of the flat view: `none` for `∅`, `some j` for `..ρ_j`. -/
  def Row2.tailVar : Row2 → Option Nat
    | .nil => none
    | .cons _ _ r => r.tailVar
    | .tail t => t.tailVar
  def Tail2.tailVar : Tail2 → Option Nat
    | .var j => some j
    | .nest r => r.tailVar
end

def Row2.labels (r : Row2) : List Label := r.fields.map Prod.fst

def Row2.lookup (r : Row2) (l : Label) : Option Sig2 := r.fields.lookup l

/-- `flat(r)`: the flat view as a row without nesting. -/
def Row2.ofFlat : List (Label × Sig2) → Option Nat → Row2
  | [], none => .nil
  | [], some j => .tail (.var j)
  | (l, s) :: fs, t => .cons l s (Row2.ofFlat fs t)

def Row2.flat (r : Row2) : Row2 := Row2.ofFlat r.fields r.tailVar

theorem Row2.ofFlat_fields : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).fields = fs
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp [Row2.ofFlat, Row2.fields, Row2.ofFlat_fields fs t]

theorem Row2.ofFlat_tailVar : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).tailVar = t
  | [], none => rfl
  | [], some _ => rfl
  | (_, _) :: fs, t => by simp [Row2.ofFlat, Row2.tailVar, Row2.ofFlat_tailVar fs t]

theorem Row2.flat_fields (r : Row2) : r.flat.fields = r.fields := Row2.ofFlat_fields _ _

theorem Row2.flat_tailVar (r : Row2) : r.flat.tailVar = r.tailVar := Row2.ofFlat_tailVar _ _

/-! ## Contexts and lacks entailment

A context is a list of kinds, innermost first. Entering `∀ks` or `∃ks` prepends `ks`. -/

abbrev Ctx2 := List Kind2

/-- `Γ ⊢ ρ_j # L`. -/
def Ctx2.Lacks (Γ : Ctx2) (j : Nat) (L : List Label) : Prop :=
  ∃ L', Γ[j]? = some (.row L') ∧ ∀ l ∈ L, l ∈ L'.lacks

/-- `Γ ⊢ r # L`: no field of the flat view is in `L`, and the tail lacks `L`. -/
def Row2.Lacks (Γ : Ctx2) (r : Row2) (L : List Label) : Prop :=
  (∀ l ∈ r.labels, l ∉ L) ∧ ∀ j, r.tailVar = some j → Γ.Lacks j L

/-! ## Well-kindedness: every variable is in scope with the right kind -/

def Ty.WK (Γ : Ctx2) : Ty → Prop
  | .var i => Γ[i]? = some .ty
  | .int => True
  | .base _ => True
  | .arr a b => a.WK Γ ∧ b.WK Γ

def Kind2.isRow : Kind2 → Bool
  | .ty => false
  | .row _ => true

mutual
  def Sig2.WK (Γ : Ctx2) : Sig2 → Prop
    | .val t => t.WK Γ
    | .typ t => t.WK Γ
    | .sig x => x.WK Γ
    | .str r => r.WK Γ
    | .rcomp r => r.WK Γ
    | .fct ks s x => s.WK (ks ++ Γ) ∧ x.WK (ks ++ Γ)
  def ASig2.WK (Γ : Ctx2) : ASig2 → Prop
    | .ex ks s => s.WK (ks ++ Γ)
  def Row2.WK (Γ : Ctx2) : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.WK Γ ∧ r.WK Γ
    | .tail t => t.WK Γ
  def Tail2.WK (Γ : Ctx2) : Tail2 → Prop
    | .var j => ∃ L, Γ[j]? = some (.row L)
    | .nest r => r.WK Γ
end

/-! ## Roots of a row variable (spec §1)

`ρ_j` is rooted in Σ if it is the tail of a record or of a row component reachable by a label
path. Paths go through nested tails, and do not enter `[= Ξ]`, `[= r]` or functors. -/

mutual
  def Sig2.Rooted (j : Nat) : Sig2 → Prop
    | .str r => r.tailVar = some j ∨ r.RootedIn j
    | .rcomp r => r.tailVar = some j
    | _ => False
  /-- Rooted inside some field of the flat view. -/
  def Row2.RootedIn (j : Nat) : Row2 → Prop
    | .nil => False
    | .cons _ s r => s.Rooted j ∨ r.RootedIn j
    | .tail t => t.RootedIn j
  def Tail2.RootedIn (j : Nat) : Tail2 → Prop
    | .var _ => False
    | .nest r => r.RootedIn j
end

/-- Every row variable bound by `ks` is rooted in `s` (rule R-row). -/
def Sig2.RootsAll (ks : List Kind2) (s : Sig2) : Prop :=
  ∀ i (h : i < ks.length), ks[i].isRow → s.Rooted i

/-! ## Well-formedness (spec §2)

Distinct labels across nested tails, no reserved label, tails lack their neighbours, and row
binders rooted. Scoping and kinds are `WK`, kept separate. -/

def Row2.LabelsOk (r : Row2) : Prop := r.labels.Nodup ∧ tailLabel ∉ r.labels

mutual
  def Sig2.WF (Γ : Ctx2) : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.WF Γ
    | .str r => r.LabelsOk ∧ (∀ j, r.tailVar = some j → Γ.Lacks j r.labels) ∧ r.WF Γ
    | .rcomp r => r.LabelsOk ∧ (∀ j, r.tailVar = some j → Γ.Lacks j r.labels) ∧ r.WF Γ
    | .fct ks s x => s.RootsAll ks ∧ s.WF (ks ++ Γ) ∧ x.WF (ks ++ Γ)
  def ASig2.WF (Γ : Ctx2) : ASig2 → Prop
    | .ex ks s => s.RootsAll ks ∧ s.WF (ks ++ Γ)
  /-- Every field signature is well-formed. -/
  def Row2.WF (Γ : Ctx2) : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.WF Γ ∧ r.WF Γ
    | .tail t => t.WF Γ
  def Tail2.WF (Γ : Ctx2) : Tail2 → Prop
    | .var _ => True
    | .nest r => r.WF Γ
end

/-! ## Embedding Layer 1 -/

mutual
  def Sig.emb : Sig → Sig2
    | .val t => .val t
    | .typ t => .typ t
    | .sig x => .sig x.emb
    | .str r => .str r.emb
    | .fct n s x => .fct (List.replicate n .ty) s.emb x.emb
  def ASig.emb : ASig → ASig2
    | .ex n s => .ex (List.replicate n .ty) s.emb
  def Fields.emb : Fields → Row2
    | .nil => .nil
    | .cons l s r => .cons l s.emb r.emb
end

theorem Fields.emb_tailVar : ∀ r : Fields, r.emb.tailVar = none
  | .nil => rfl
  | .cons _ _ r => by simp [Fields.emb, Row2.tailVar, Fields.emb_tailVar r]

theorem Fields.emb_labels : ∀ r : Fields, r.emb.labels = r.labels
  | .nil => rfl
  | .cons l s r => by
      have ih := Fields.emb_labels r
      simp only [Row2.labels] at ih
      simp [Row2.labels, Fields.emb, Row2.fields, Fields.labels, ih]

theorem Fields.emb_lookup (l : Label) : ∀ r : Fields, r.emb.lookup l = (r.lookup l).map Sig.emb
  | .nil => rfl
  | .cons k s r => by
      have ih := Fields.emb_lookup l r
      simp only [Row2.lookup] at ih
      by_cases h : l = k
      · subst h; simp [Row2.lookup, Fields.emb, Row2.fields, Fields.lookup]
      · have : (l == k) = false := by simp [h]
        simp [Row2.lookup, Fields.emb, Row2.fields, List.lookup, Fields.lookup, this, h, ih]

end RowModules
