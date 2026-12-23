import RowModules.Match2GenComplete
import RowModules.Match2GenSolver

/-!
# The loop that levels exclude

The pair `N ≤ M` is a row version of Lillibridge's loop for translucent sums (Harper and
Lillibridge, POPL 1994; Lillibridge's thesis, 1997), which Rossberg coded in OCaml (Caml list,
July 1999). In the domain of `N`, the component `p : ⟨..ρ⟩` forces `ρ := (n : N)`, and the second
field `q` holds `K`, which mentions `ρ`. So the contravariant domain check of `N ≤ M`
(`M = K[ρ := n : N]`) compares `{n : N}` with `{n : M}`, which is `N ≤ M` again.

Without levels the checker loops on it. That was proved for the system before levelled kinds (tag
`baseline-stratified`, `TermLoop.loop_false`). With levels the witness does not fit: it contains
`N` itself, which binds a row of level `i`, so its level is at least `i + 1` (`piece_level`). The
problem is rejected at once, whatever the annotation (`not_subXH`).
-/

namespace RowModules.TermLoop

def unitA : ASig2 := .ex [] (.str .nil)

/-- `K = {p : ⟨..ρ⟩, q : {..ρ}} → {}`, with `ρ` free (var 0). -/
def K : Sig2 := .fct [] (.str (.cons "p" (.rcomp (.tail (.var 0)))
  (.cons "q" (.str (.tail (.var 0))) .nil))) unitA

/-- `N = ∀ρ@i. {p : ⟨..ρ⟩, q : {n : K}} → {}`. -/
def N (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.cons "p" (.rcomp (.tail (.var 0)))
  (.cons "q" (.str (.cons "n" K .nil)) .nil))) unitA

/-- The only row that can instantiate `ρ`: `n : N`. -/
def piece (i : Nat) : Tail2 := .nest (.cons "n" (N i) .nil)

/-- `M = K[ρ := n : N] = {p : ⟨n : N⟩, q : {n : N}} → {}`. -/
def M (i : Nat) : Sig2 := K.subst (Subst2.inst 1 0 (fun _ => .int) (fun _ => piece i))

/-- **The witness is above its own binder's level.** -/
theorem piece_level {Γ : Ctx2} {i n : Nat} (h : (piece i).LvLe Γ n) : i < n :=
  h.1.1 ⟨[], i⟩ List.mem_cons_self

/-- **`N ≤ M` has no exact derivation**, at any level: the exact remainder is `piece i`. -/
theorem not_subXH (i : Nat) : ¬ ∃ n, SubXH [] n (N i) (M i) := by
  rintro ⟨n, d⟩
  obtain ⟨m, ts, rs, -, ⟨hw, hv⟩, -, -⟩ := SubXH.inv_fct d
  have h₀ := hw 0 (by simp)
  have hr : rs 0 = piece i := (Option.some.inj h₀.1).symm
  have h := hv 0 (by simp) ⟨[], i⟩ rfl
  rw [hr] at h
  exact Nat.lt_irrefl i (piece_level h)

-- rejected, also with the solver, and also against copies at other levels
#guard (List.range 3).all fun i => !subA genSolver 40 [] (N i) (M i)
#guard (List.range 3).all fun i => (List.range 3).all fun j => !subA genSolver 40 [] (N i) (M j)

end RowModules.TermLoop
