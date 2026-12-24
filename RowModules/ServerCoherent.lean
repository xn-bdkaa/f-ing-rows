import RowModules.CoherenceHide
import RowModules.RealExamplesTests

/-!
# `SERVER` is covered by coherence (2026-12-24)

`SERVER` names the row it hides (`row internal`) and uses it in a functor. Its body has no binders inside apart from
that row component, the implementation's neither, and the exact remainder passes the checks. So these are the
hypotheses of `coeAT_coherent_exact`, computed for the example: which row the checker takes cannot be observed.
-/

namespace RowModules.ServerCoherent
open RowModules RowModules.Source2Tests Interp

mutual
  /-- `MonoR`, decided. -/
  def monoRB : Sig2 → Bool
    | .val _ | .typ _ => true
    | .sig _ => false
    | .rcomp r => decide r.labels.Nodup && monoRBR r
    | .str r => decide r.labels.Nodup && monoRBR r
    | .fct ks s (.ex kx x) => ks.isEmpty && kx.isEmpty && monoRB s && monoRB x
  def monoRBR : Row2 → Bool
    | .nil => true
    | .cons _ s r => monoRB s && monoRBR r
    | .tail (.var _) => true
    | .tail (.nest r) => monoRBR r
end

mutual
  theorem monoRB_sound : ∀ {s : Sig2}, monoRB s = true → MonoR s
    | .val _, _ => .val
    | .typ _, _ => .typ
    | .sig _, h => by simp [monoRB] at h
    | .rcomp r, h => by
        simp only [monoRB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .rcomp (.str h.1 (monoRBR_sound h.2))
    | .str r, h => by
        simp only [monoRB, Bool.and_eq_true, decide_eq_true_eq] at h
        exact .str h.1 (monoRBR_sound h.2)
    | .fct ks s (.ex kx x), h => by
        simp only [monoRB, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨⟨rfl, rfl⟩, h₁⟩, h₂⟩ := h
        exact .fct (monoRB_sound h₁) (monoRB_sound h₂)
  theorem monoRBR_sound : ∀ {r : Row2}, monoRBR r = true → ∀ p ∈ r.fields, MonoR p.2
    | .nil, _ => fun _ h => by simp [Row2.fields] at h
    | .cons _ s r, h => fun p hp => by
        simp only [monoRBR, Bool.and_eq_true] at h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact monoRB_sound h.1
        · exact monoRBR_sound h.2 p hp
    | .tail (.var _), _ => fun _ h => by simp [Row2.fields, Tail2.fields] at h
    | .tail (.nest r), h => fun p hp => monoRBR_sound (r := r) h p hp
end

/-- The hypotheses of `coeAT_coherent_exact` for the module `M` sealed with `S`, in the empty context. -/
def covered (M : ModE2) (S : SigE2) : Bool :=
  match elabModule C₀ M, elabS2 C₀ S with
  | some (.ex kx a, _), some (.ex ky b) =>
    monoRB a && monoRB b && a.wkB kx && a.wfB kx && b.wkB ky && (ASig2.ex ky b).wfB [] && allTyRooted ky b &&
      (match wits ky a b with
        | some w => witFitsB kx ky w.2 && leT kx a (b.subst (Subst2.inst ky.length kx.length w.1 w.2))
        | none => false) && (coeAT [] (.ex kx a) (.ex ky b)).isSome
  | _, _ => false

#guard covered Impl SERVER
-- a server that names no row, and one whose signature is polymorphic inside
#guard covered Impl (.remove SERVER ["internal"])
#guard !covered (.struct (binds [.module "M" Timed])) (.decls (decls [.module "M" (.fct [("σ", ["serve"])] "X"
  (withServe "σ") (withServe "σ"))]) none)

end RowModules.ServerCoherent
