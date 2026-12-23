import RowModules.Join2bLevels

/-!
# From subtyping derivations to the spec's sharing σ (J4 2b)

A common lower bound `∃kZ. Z` of the operands `∃ks₁. {r₁}` and `∃ks₂. {r₂}` comes with
witnesses `(ts₁, rs₁)` and `(ts₂, rs₂)` (`ASubH.ex`). Combined into one substitution on the
solver's context `ks₂ ++ ks₁ ++ Γ` (`joinWit`, with any choice `ext` on the meet's fresh rows),
they give the spec's `LowerUnder` whenever each witness substitution respects kinds and lacks
constraints (`Subst2.Ok`: well-kinded types, well-kinded and well-formed rows that fit)
(`LowerUnder.of_wit`). Then J4 2b's definedness and principality apply to the derivations
directly (`joinFlex_J4_of_sub`).

`ASubH.ex` only asks that the row witnesses fit (`WitFits`): it does not ask them to be
well-kinded or well-formed. That gap is left as an explicit hypothesis here (notes.md, "J4 2b:
from derivations to sharing σ").
-/

namespace RowModules

/-- The two operands' witnesses on the solver's context `ks₂ ++ ks₁ ++ Γ`; Γ is kept (moved
past `kZ`), the row part of a type binder goes out of the way, and the meet's fresh rows take
`ext`. -/
def joinWit (ks₁ ks₂ : List Kind2) (g kz : Nat) (ts₁ ts₂ : Nat → Ty) (rs₁ rs₂ ext : Nat → Tail2) :
    Subst2 where
  ty j := if j < ks₂.length then ts₂ j else if j < (ks₂ ++ ks₁).length then ts₁ (j - ks₂.length)
    else .var (j - (ks₂ ++ ks₁).length + kz)
  row j := if j < (ks₂ ++ ks₁).length then
      (if (ks₂ ++ ks₁)[j]? = some .ty then .var (kz + g + j)
       else if j < ks₂.length then rs₂ j else rs₁ (j - ks₂.length))
    else if j < (ks₂ ++ ks₁).length + g then .var (j - (ks₂ ++ ks₁).length + kz) else ext j

section Bridge

variable {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2} {ts₁ ts₂ : Nat → Ty}
  {rs₁ rs₂ ext : Nat → Tail2}

theorem joinWit_left (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) :
    ((Sig2.str r₁).rename (joinLeft ks₂.length)).subst
        (joinWit ks₁ ks₂ Γ.length kZ.length ts₁ ts₂ rs₁ rs₂ ext) =
      (Sig2.str r₁).subst (Subst2.inst ks₁.length kZ.length ts₁ rs₁) := by
  rw [Sig2.subst_rename]
  obtain ⟨fty, frow⟩ := Sig2.WK_fv _ hkx
  refine Sig2.subst_ext_fv _ (fun i _ => ?_) (fun j hj => ?_)
  · simp only [Subst2.precomp, joinWit, joinLeft, Subst2.inst, List.length_append,
      show ¬ (i + ks₂.length < ks₂.length) from by omega, ↓reduceIte]
    by_cases hi : i < ks₁.length
    · simp only [hi, show i + ks₂.length < ks₂.length + ks₁.length from by omega, ↓reduceIte,
        Nat.add_sub_cancel]
    · simp only [hi, show ¬ (i + ks₂.length < ks₂.length + ks₁.length) from by omega, ↓reduceIte]
      congr 1; omega
  · obtain ⟨L, hL⟩ := frow j hj
    simp only [Subst2.precomp, joinWit, joinLeft, Subst2.inst, List.length_append,
      show ¬ (j + ks₂.length < ks₂.length) from by omega, ↓reduceIte]
    by_cases hi : j < ks₁.length
    · have hk : (ks₂ ++ ks₁)[j + ks₂.length]? = some (.row L) := by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
        rwa [List.getElem?_append_left hi] at hL
      simp only [hi, show j + ks₂.length < ks₂.length + ks₁.length from by omega, ↓reduceIte,
        hk, Nat.add_sub_cancel, Option.some.injEq, reduceCtorEq]
    · have hg : j - ks₁.length < Γ.length := by
        have := lt_of_getElem?_eq_some hL; simp at this; omega
      simp only [hi, show ¬ (j + ks₂.length < ks₂.length + ks₁.length) from by omega,
        show j + ks₂.length < ks₂.length + ks₁.length + Γ.length from by omega, ↓reduceIte]
      congr 1; omega

theorem joinWit_right (hky : (Sig2.str r₂).WK (ks₂ ++ Γ)) :
    ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)).subst
        (joinWit ks₁ ks₂ Γ.length kZ.length ts₁ ts₂ rs₁ rs₂ ext) =
      (Sig2.str r₂).subst (Subst2.inst ks₂.length kZ.length ts₂ rs₂) := by
  rw [Sig2.subst_rename]
  obtain ⟨fty, frow⟩ := Sig2.WK_fv _ hky
  refine Sig2.subst_ext_fv _ (fun i _ => ?_) (fun j hj => ?_)
  · by_cases hi : i < ks₂.length
    · simp only [Subst2.precomp, joinWit, joinRight, Subst2.inst, List.length_append, hi,
        ↓reduceIte]
    · simp only [Subst2.precomp, joinWit, joinRight, Subst2.inst, List.length_append, hi,
        show ¬ (i + ks₁.length < ks₂.length) from by omega,
        show ¬ (i + ks₁.length < ks₂.length + ks₁.length) from by omega, ↓reduceIte]
      congr 1; omega
  · obtain ⟨L, hL⟩ := frow j hj
    by_cases hi : j < ks₂.length
    · have hk : (ks₂ ++ ks₁)[j]? = some (.row L) := by
        rw [List.getElem?_append_left hi]; rwa [List.getElem?_append_left hi] at hL
      simp only [Subst2.precomp, joinWit, joinRight, Subst2.inst, List.length_append, hi,
        show j < ks₂.length + ks₁.length from by omega, ↓reduceIte, hk, Option.some.injEq,
        reduceCtorEq]
    · have hg : j - ks₂.length < Γ.length := by
        have := lt_of_getElem?_eq_some hL; simp at this; omega
      simp only [Subst2.precomp, joinWit, joinRight, Subst2.inst, List.length_append, hi,
        show ¬ (j + ks₁.length < ks₂.length + ks₁.length) from by omega,
        show j + ks₁.length < ks₂.length + ks₁.length + Γ.length from by omega, ↓reduceIte]
      congr 1; omega

/-- **A lower bound's witnesses give the spec's `LowerUnder`**, whenever the witness
substitutions respect kinds, lacks constraints and levels; on the meet's fresh rows any `ext` will do. -/
theorem LowerUnder.of_wit (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (ok₁ : (Subst2.inst ks₁.length kZ.length ts₁ rs₁).Ok (ks₁ ++ Γ) (kZ ++ Γ))
    (ok₂ : (Subst2.inst ks₂.length kZ.length ts₂ rs₂).Ok (ks₂ ++ Γ) (kZ ++ Γ))
    (lv₁ : WitLv (kZ ++ Γ) ks₁ rs₁) (lv₂ : WitLv (kZ ++ Γ) ks₂ rs₂)
    (g₁ : Sub2 (kZ ++ Γ) Z ((Sig2.str r₁).subst (Subst2.inst ks₁.length kZ.length ts₁ rs₁)))
    (g₂ : Sub2 (kZ ++ Γ) Z ((Sig2.str r₂).subst (Subst2.inst ks₂.length kZ.length ts₂ rs₂))) :
    LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z (joinWit ks₁ ks₂ Γ.length kZ.length ts₁ ts₂ rs₁ rs₂ ext) := by
  have hN : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
  -- Γ's variables
  have outer : ∀ j k, (ks₂ ++ ks₁).length ≤ j → (ks₂ ++ ks₁ ++ Γ)[j]? = some k →
      (kZ ++ Γ)[j - (ks₂ ++ ks₁).length + kZ.length]? = some k := fun j k hj h => by
    rw [List.getElem?_append_right hj] at h
    rw [List.getElem?_append_right (by omega)]
    simpa using h
  refine ⟨⟨fun j hj => ?_, fun j L hj => ?_⟩, fun v K hv => ?_, fun j hj => ?_, fun j hj hj' => ?_, fun j hj => ?_,
    by rw [joinWit_left hkx]; exact g₁, by rw [joinWit_right hky]; exact g₂⟩
  · simp only [joinWit]
    by_cases h₂ : j < ks₂.length
    · rw [if_pos h₂]
      have := ok₂.1 j (by
        rw [List.getElem?_append_left h₂]; rwa [List.append_assoc, List.getElem?_append_left h₂] at hj)
      simpa [Subst2.inst, h₂] using this
    · rw [if_neg h₂]
      by_cases h₁ : j < (ks₂ ++ ks₁).length
      · rw [if_pos h₁]
        have := ok₁.1 (j - ks₂.length) (by
          rw [List.getElem?_append_left (by omega)]
          rw [List.getElem?_append_left h₁, List.getElem?_append_right (by omega)] at hj; exact hj)
        simpa [Subst2.inst, show j - ks₂.length < ks₁.length by omega] using this
      · rw [if_neg h₁]; exact outer j _ (by omega) hj
  · simp only [joinWit]
    by_cases h₁ : j < (ks₂ ++ ks₁).length
    · rw [if_pos h₁]
      have hk : (ks₂ ++ ks₁)[j]? = some (.row L) := by rwa [List.getElem?_append_left h₁] at hj
      rw [hk, if_neg (by simp)]
      by_cases h₂ : j < ks₂.length
      · rw [if_pos h₂]
        have := ok₂.2 j L (by
          rw [List.getElem?_append_left h₂]; rwa [List.getElem?_append_left h₂] at hk)
        simpa [Subst2.inst, h₂] using this
      · rw [if_neg h₂]
        have := ok₁.2 (j - ks₂.length) L (by
          rw [List.getElem?_append_left (by omega)]
          rwa [List.getElem?_append_right (by omega)] at hk)
        simpa [Subst2.inst, show j - ks₂.length < ks₁.length by omega] using this
    · rw [if_neg h₁]
      have hjg : j < (ks₂ ++ ks₁).length + Γ.length := by
        have := lt_of_getElem?_eq_some hj; simp at this ⊢; omega
      rw [if_pos hjg]
      have hk := outer j _ (by omega) hj
      exact ⟨⟨L, hk⟩, trivial, Tail2.var_fits hk⟩
  · have hvn := lt_of_getElem?_eq_some hv
    simp only [joinWit]
    rw [if_pos hvn, hv, if_neg (by simp)]
    by_cases h₂ : v < ks₂.length
    · rw [if_pos h₂]
      rw [List.getElem?_append_left h₂, List.getElem?_eq_getElem h₂, Option.some.injEq] at hv
      exact lv₂ v h₂ K hv
    · rw [if_neg h₂]
      have h₁ : v - ks₂.length < ks₁.length := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem h₁,
        Option.some.injEq] at hv
      exact lv₁ _ h₁ K hv
  · simp only [joinWit, hN] at hj ⊢
    rw [if_neg (by omega), if_neg (by omega)]
  · simp only [joinWit]
    rw [if_neg (by omega), if_pos hj']
  · have hjn := lt_of_getElem?_eq_some hj
    simp only [joinWit]
    rw [if_pos hjn, if_pos hj]

end Bridge

/-- **J4 2b from derivations.** For well-kinded, well-formed operands and a well-formed lower
bound `Z` below both instantiated operands, with witnesses that respect kinds, lacks
constraints and levels: the meet is defined; and if the combined witnesses (with some `ext` on the meet's
fresh rows) satisfy the meet's constraints, the join, when defined, is above `∃kZ. Z`. -/
theorem joinFlex_J4_of_sub {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {ts₁ ts₂ : Nat → Ty} {rs₁ rs₂ : Nat → Tail2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (fz : Z.WF (kZ ++ Γ))
    (ok₁ : (Subst2.inst ks₁.length kZ.length ts₁ rs₁).Ok (ks₁ ++ Γ) (kZ ++ Γ))
    (ok₂ : (Subst2.inst ks₂.length kZ.length ts₂ rs₂).Ok (ks₂ ++ Γ) (kZ ++ Γ))
    (lv₁ : WitLv (kZ ++ Γ) ks₁ rs₁) (lv₂ : WitLv (kZ ++ Γ) ks₂ rs₂)
    (g₁ : Sub2 (kZ ++ Γ) Z ((Sig2.str r₁).subst (Subst2.inst ks₁.length kZ.length ts₁ rs₁)))
    (g₂ : Sub2 (kZ ++ Γ) Z ((Sig2.str r₂).subst (Subst2.inst ks₂.length kZ.length ts₂ rs₂))) :
    ∃ m o c, Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
        ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
        ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c) ∧
      ∀ ext : Nat → Tail2,
        MeetSat o (joinWit ks₁ ks₂ Γ.length kZ.length ts₁ ts₂ rs₁ rs₂ ext) →
        ∀ J, ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ = some J → ASub2 Γ (.ex kZ Z) J := by
  have hL := LowerUnder.of_wit (ext := fun _ => .nest .nil) hkx hky ok₁ ok₂ lv₁ lv₂ g₁ g₂
  obtain ⟨m, o, c, hm, -⟩ := joinFlex_J4_defined_wf hkx hky hfx hfy fz hL
  exact ⟨m, o, c, hm, fun ext hS J hJ => joinFlex_J4_principal hkx hky hfx hfy fz
    (LowerUnder.of_wit hkx hky ok₁ ok₂ lv₁ lv₂ g₁ g₂) hm hS hJ⟩

end RowModules
