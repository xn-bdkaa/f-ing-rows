import RowModules.Match2Gen
import RowModules.Solve2
import RowModules.Coerce2

/-!
# The solver used by the checker: D8, and unification for unrooted types

`genSolver` is the `Solver` the checker, coercion generation and application use. It is
consulted in two situations (`Match2.lean`):
* every type binder is rooted: the exact type witnesses, with rows from their bounds (D8,
  `d8Solver`, spec §3);
* some type binder is unrooted: `matchG2` (for `∃` and application) or `matchFctG2` (for a
  functor's `∀`) unify the type witnesses, with exact rows (spec §4, step 2). An unrooted
  variable that does not occur in the domain still needs this: lookup gives `int` there, but it
  may occur in the codomain.

Like every solver it is untrusted: the checker re-checks its witnesses, so `subA_sound`,
`coeA2_typed` and `matchApp_sound` hold unchanged. `matchG2` itself is proved sound
(`Match2GenSound.lean`).
-/

namespace RowModules

/-- Witnesses for the `∀ks` of a source functor `∀ks. Σ → Ξ` against `Σ' → Ξ'` (in Γ, which
already contains the target's binders): `Σ' ≤ Σ[w]` and `Ξ[w] ≤ Ξ'`, by the generator. -/
def matchFctG2 (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2) (s' : Sig2)
    (x' : ASig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  let st₀ : G2 := { next := 0, flex := [], eqs := [] }
  let src := s'.subst outG
  let tgt := s.subst (outG.lift ks.length)
  match st₀.wits Γ [] ks src tgt with
  | none => none
  | some (st₂, σw) =>
    match gSub2 Γ f [] src (tgt.subst σw) st₂ with
    | none => none
    | some st₃ =>
      match gASub2 Γ f [] ((x.subst (outG.lift ks.length)).subst σw) (x'.subst outG) st₃ with
      | none => none
      | some st =>
        let M := 2 * st.next + 2 * Γ.length + 2
        match unifyP M st.isFlex st.eqs with
        | none => none
        | some θ =>
          let θ' := groundG st.isFlex θ
          if st.flex.all fun (g, sc) => (θ' g).fv.all fun h => h % 2 = 1 || h ∈ sc then
            let toL : Subst2 := ⟨fun g => .var (backG 0 g), fun g => .var (backG 0 g)⟩
            let fin : Subst2 := ⟨fun g => (θ' g).subst toL.ty, toL.row⟩
            some (fun i => (σw.ty i).subst fin.ty, fun i => (σw.row i).subst fin)
          else none

/-- Every type binder of `ks` is rooted in `tgt`: lookup gives its witness. -/
def allTyRooted (ks : List Kind2) (tgt : Sig2) : Bool :=
  (List.range ks.length).all fun i => ks[i]? != some .ty || (tgt.typeRoot i).isSome

/-- **The checker's solver**: D8 when every type binder is rooted (exact type witnesses, rows
from bounds), the generator otherwise (unified types, exact rows). -/
def genSolver : Solver := fun f Γ ks probs =>
  match probs with
  | [(.ex [] tgt, .ex [] src, false)] =>
      if allTyRooted ks tgt then d8Solver f Γ ks probs else matchG2 f Γ (.ex [] src) (.ex ks tgt)
  | [(x, x', true), (.ex [] s, .ex [] s', false)] =>
      if allTyRooted ks s then d8Solver f Γ ks probs else matchFctG2 f Γ ks s x s' x'
  | _ => d8Solver f Γ ks probs

/-- Algorithmic subtyping with unrooted type variables. Sound by `subA_sound`. -/
def subG? (f : Nat) (Γ : Ctx2) (s t : Sig2) : Bool := subA genSolver f Γ s t

theorem subG?_sound {f : Nat} {Γ : Ctx2} {s t : Sig2} (h : subG? f Γ s t = true) : Sub2 Γ s t :=
  subA_sound genSolver f Γ s t h

namespace GenSolverTests

def rec (xs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat xs none)
def v (i : Nat) : Ty := .var i
def b : Ty := .base "b"

-- `{zero : [b]} ≤ ∃α. {zero : [α]}`: α unrooted. D8 has no type witnesses (it proposes `int`);
-- the generator unifies α := b
#guard !(asubA d8Solver 50 [] (.ex [] (rec [("zero", .val b)])) (.ex [.ty] (rec [("zero", .val (v 0))])))
#guard asubA genSolver 50 [] (.ex [] (rec [("zero", .val b)])) (.ex [.ty] (rec [("zero", .val (v 0))]))
#guard !(asubA genSolver 50 [] (.ex [] (rec [("zero", .val b)]))
  (.ex [.ty] (rec [("zero", .val (v 0)), ("one", .val (.arr (v 0) .int))])))
-- a functor's own `∀α` unrooted, solved from the codomain: `∀α. {} → {y : [α]}` ≤ `{} → {y : [b]}`
#guard subA genSolver 50 []
  (.fct [.ty] (rec []) (.ex [] (rec [("y", .val (v 0))])))
  (.fct [] (rec []) (.ex [] (rec [("y", .val b)])))
#guard !(subA d8Solver 50 []
  (.fct [.ty] (rec []) (.ex [] (rec [("y", .val (v 0))])))
  (.fct [] (rec []) (.ex [] (rec [("y", .val b)]))))
-- coercions are built for them too
#guard (coeA2 genSolver 50 [] (.ex [] (rec [("zero", .val b)]))
  (.ex [.ty] (rec [("zero", .val (v 0))]))).isSome
-- application: `F : ∀α. {x : [α]} → …` applied to `{x : [b]}`
#guard (matchApp genSolver 50 [] (rec [("x", .val b)]) [.ty] (rec [("x", .val (v 0))])).map
  (·.1 0) == some b
#guard (matchApp d8Solver 50 [] (rec [("x", .val b)]) [.ty] (rec [("x", .val (v 0))])).isNone

end GenSolverTests

end RowModules
