import RowModules.Match2GenSolver
import RowModules.Coerce2Complete

/-!
# The checker's solver proposes well-formed witnesses

`genSolver` guards its proposals (`Solver.guard`): they are passed on only when the type
witnesses are well-kinded and the row witnesses well-kinded and well-formed, checked decidably
(`witOkB`, with `Sig2.wfB`). So `SolverOk genSolver` holds whatever D8 and the generator
return (`genSolver_ok`), and C2 completeness covers the solver elaboration uses
(`coe2_complete_gen`).
-/

namespace RowModules

mutual
  theorem Sig2.wfB_sound {Γ : Ctx2} : ∀ s : Sig2, s.wfB Γ = true → s.WF Γ
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .sig x, h => ASig2.wfB_sound x h
    | .str r, h => by
        simp only [Sig2.wfB, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
        refine ⟨⟨h₁, h₂⟩, fun j hj => ?_, Row2.wfB_sound r h₄⟩
        rw [hj] at h₃; exact Ctx2.lacksB_sound h₃
    | .rcomp r, h => by
        simp only [Sig2.wfB, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
        refine ⟨⟨h₁, h₂⟩, fun j hj => ?_, Row2.wfB_sound r h₄⟩
        rw [hj] at h₃; exact Ctx2.lacksB_sound h₃
    | .fct ks s x, h => by
        simp only [Sig2.wfB, Bool.and_eq_true] at h
        exact ⟨Sig2.rootsAllB_sound h.1.1, Sig2.wfB_sound s h.1.2, ASig2.wfB_sound x h.2⟩
  theorem ASig2.wfB_sound {Γ : Ctx2} : ∀ x : ASig2, x.wfB Γ = true → x.WF Γ
    | .ex ks s, h => by
        simp only [ASig2.wfB, Bool.and_eq_true] at h
        exact ⟨Sig2.rootsAllB_sound h.1, Sig2.wfB_sound s h.2⟩
  theorem Row2.wfB_sound {Γ : Ctx2} : ∀ r : Row2, r.wfB Γ = true → r.WF Γ
    | .nil, _ => trivial
    | .cons _ s r, h => by
        simp only [Row2.wfB, Bool.and_eq_true] at h
        exact ⟨Sig2.wfB_sound s h.1, Row2.wfB_sound r h.2⟩
    | .tail t, h => Tail2.wfB_sound t h
  theorem Tail2.wfB_sound {Γ : Ctx2} : ∀ t : Tail2, t.wfB Γ = true → t.WF Γ
    | .var _, _ => trivial
    | .nest r, h => Row2.wfB_sound r h
end

theorem witOkB_sound {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : witOkB Γ ks ts rs = true) :
    (∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Γ) ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Γ ∧ (rs i).WF Γ := by
  simp only [witOkB, Bool.and_eq_true] at h
  obtain ⟨hk, hf⟩ := h
  refine ⟨fun i hi hty => ?_, fun i hi L hrow => ⟨?_, ?_⟩⟩
  · have := List.all_eq_true.mp hk i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, hty] at this
    exact Ty.wkB_sound _ this
  · have := List.all_eq_true.mp hk i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, hrow] at this
    exact Tail2.wkB_sound _ this
  · have := List.all_eq_true.mp hf i (List.mem_range.mpr hi)
    simp only [List.getElem?_eq_getElem hi, hrow] at this
    exact Tail2.wfB_sound _ this

/-- A guarded solver proposes well-kinded, well-formed witnesses. -/
theorem Solver.guard_ok (sv : Solver) : SolverOk sv.guard := by
  intro f Γ ks P ts rs h
  simp only [Solver.guard] at h
  split at h
  · split at h
    · rename_i hok; cases h; exact witOkB_sound hok
    · cases h
  · cases h

/-- **The checker's solver proposes well-kinded, well-formed witnesses.** -/
theorem genSolver_ok : SolverOk genSolver := Solver.guard_ok _

/-- **C2 completeness for the checker's solver**: if `subA genSolver` (or `asubA`) accepts
well-kinded, well-formed signatures, coercion generation succeeds with the same fuel. -/
theorem coe2_complete_gen (f : Nat) :
    (∀ Γ s t, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → subA genSolver f Γ s t = true →
      (coe2 genSolver f Γ s t).isSome) ∧
    (∀ Γ x y, x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → asubA genSolver f Γ x y = true →
      (coeA2 genSolver f Γ x y).isSome) :=
  coe2_complete genSolver genSolver_ok f

end RowModules
