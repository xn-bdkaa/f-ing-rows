import RowModules.Match2GenSolver

/-!
# The checker does not terminate: a two-line loop (2026-12-19)

The loop is Rossberg's OCaml one adapted to rows. In the domain of `N`, the `rcomp` component
`p : ⟨..ρ⟩` forces `ρ := (n : N)`, and the second field `q` holds `K`, which mentions `ρ`. So the
contravariant domain check of `N ≤ M` (`M = K[ρ := n : N]`) compares `{n : N}` with `{n : M}`,
which is `N ≤ M` again, three fuel units deeper. The row witness copies `N` itself, the way
impredicative instantiation does in F<:.
-/

namespace RowModules.TermLoop

def unitA : ASig2 := .ex [] (.str .nil)

/-- `K = {p : ⟨..ρ⟩, q : {..ρ}} → {}`, with `ρ` free (var 0). -/
def K : Sig2 := .fct [] (.str (.cons "p" (.rcomp (.tail (.var 0)))
  (.cons "q" (.str (.tail (.var 0))) .nil))) unitA

/-- `N = ∀ρ. {p : ⟨..ρ⟩, q : {n : K}} → {}`. -/
def N : Sig2 := .fct [.row []] (.str (.cons "p" (.rcomp (.tail (.var 0)))
  (.cons "q" (.str (.cons "n" K .nil)) .nil))) unitA

/-- The witness the checker computes for `ρ`. -/
def piece : Tail2 := .nest (.cons "n" N .nil)

def σ : Subst2 := Subst2.inst 1 0 (fun i => [Ty.int].getD i .int) (fun i => [piece].getD i (.var 0))

/-- `M = K[ρ := n : N] = {p : ⟨n : N⟩, q : {n : N}} → {}`. -/
def M : Sig2 := K.subst σ

/-- The domains. -/
def Nd : Sig2 := .str (.cons "p" (.rcomp (.tail (.var 0))) (.cons "q" (.str (.cons "n" K .nil)) .nil))
def Md : Sig2 := .str (.cons "p" (.rcomp (.tail piece)) (.cons "q" (.str (.tail piece)) .nil))

theorem N_eq : N = .fct [.row []] Nd unitA := rfl
theorem M_eq : M = .fct [] Md unitA := by decide

theorem wits_eq : wits [.row []] Md Nd =
    some (fun i => [Ty.int].getD i .int, fun i => [piece].getD i (.var 0)) := by rfl

theorem Nd_subst : Nd.subst σ =
    .str (.cons "p" (.rcomp (.tail piece)) (.cons "q" (.str (.cons "n" M .nil)) .nil)) := by decide

theorem N_wf : N.wfB [] = true := by decide
theorem M_wf : M.wfB [] = true := by decide

theorem subA_self (sv : Solver) (g : Nat) (Γ : Ctx2) (s : Sig2) : subA sv (g + 1) Γ s s = true := by
  rw [subA.eq_def]; simp

theorem q_step (f : Nat) :
    subA Solver.none (f + 2) [] (.str (.tail piece)) (.str (.cons "n" M .nil)) =
      subA Solver.none (f + 1) [] N M := by
  rw [subA, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), recA]
  simp [Row2.tailLeB, Row2.tailVar, Row2.fields, Row2.lookup, List.attach, piece, Tail2.fields,
    List.lookup]

theorem dom_step (f : Nat) :
    subA Solver.none (f + 3) [] Md (Nd.subst σ) = subA Solver.none (f + 1) [] N M := by
  rw [Nd_subst]
  unfold Md
  rw [subA, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), recA]
  simp [Row2.tailLeB, Row2.tailVar, Row2.fields, Row2.lookup, List.attach, subA_self, List.lookup]
  exact q_step f

/-- One unfolding of the top call: the exact witness `ρ := (n : N)` is tried, the solver
proposes nothing. -/
theorem top (f : Nat) : subA Solver.none (f + 1) [] N M =
    (subA Solver.none f [] Md (Nd.subst σ) && asubA Solver.none f [] unitA unitA) := by
  have h : subA Solver.none (f + 1) [] N M =
      subA Solver.none (f + 1) [] (.fct [.row []] Nd unitA) (.fct [] Md unitA) := by
    rw [← N_eq, ← M_eq]
  rw [h, subA]
  simp only [wits_eq]
  have hne : (Sig2.fct [Kind2.row []] Nd unitA = Sig2.fct [] Md unitA) = False := by simp
  have hfit : (witFitsB [] [Kind2.row []] fun i => [piece].getD i (Tail2.var 0)) = true := by
    rfl
  have hσ : Subst2.inst 1 0 (fun i => [Ty.int].getD i Ty.int)
      (fun i => [piece].getD i (Tail2.var 0)) = σ := rfl
  have hu : unitA.subst σ = unitA := rfl
  simp only [hne, List.length_cons, List.length_nil, Nat.zero_add, hσ, hu, ite_false,
    List.append_nil]
  simp only [hfit, Bool.true_and]
  simp [Solver.none]

theorem dom_small : ∀ f, f ≤ 2 → subA Solver.none f [] Md (Nd.subst σ) = false
  | 0, _ => by rw [subA]
  | 1, _ => by
    rw [Nd_subst]; unfold Md
    rw [subA, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), recA]
    have h0 : ∀ s t, subA Solver.none 0 [] s t = false := fun _ _ => by rw [subA]
    simp [Row2.tailLeB, Row2.tailVar, Row2.fields, Row2.lookup, List.attach, List.lookup, h0]
  | 2, _ => by
    rw [Nd_subst]; unfold Md
    rw [subA, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), recA]
    simp [Row2.tailLeB, Row2.tailVar, Row2.fields, Row2.lookup, List.attach, List.lookup, subA_self]
    rw [subA, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), recA]
    simp [Row2.tailLeB, Row2.tailVar, Row2.fields, Row2.lookup, List.attach, piece, Tail2.fields,
      List.lookup]
    rw [subA]
  | _ + 3, h => by omega

/-- **The loop.** With the exact rule, `N ≤ M` is never accepted: every run of the checker
reaches `N ≤ M` again three fuel units deeper (`top`, `dom_step`), so a fuel-free version of the
algorithm does not halt on it. -/
theorem loop_false : ∀ f, subA Solver.none f [] N M = false
  | 0 => by rw [subA]
  | 0 + 1 => by rw [top, dom_small 0 (by omega)]; rfl
  | 1 + 1 => by rw [top, dom_small 1 (by omega)]; rfl
  | 2 + 1 => by rw [top, dom_small 2 (by omega)]; rfl
  | g + 3 + 1 => by rw [top, dom_step, loop_false (g + 1)]; rfl

end RowModules.TermLoop
