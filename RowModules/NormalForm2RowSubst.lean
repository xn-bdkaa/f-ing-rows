import RowModules.NormalForm2Canon

/-!
# `nf` under arbitrary substitutions (N2)

For a substitution σ that respects kinds, lacks constraints (`Subst2.Ok`, W4) and levels
(`Subst2.LvOk`), arbitrary rows included:

    nf (Σ[σ]) = nf ((nf Σ)[σ])

(spec §5.3's "commutes with substitution" for rows). Proof by canonicity (N1 extended): Σ and
`nf Σ` are subtypes of each other (N2), subtyping is stable under σ (S1, `Sub2.subst`), and both
instances are well-kinded and well-formed (W4), so their normal forms are equal
(`Sig2.nf_canonical`). For simple substitutions the sharper `nf (Σ[σ]) = (nf Σ)[σ]↓` holds
(`Sig2.nf_simple`).
-/

namespace RowModules

theorem Sig2.nf_subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.Ok Δ Γ)
    (hv : σ.LvOk Δ Γ) {s : Sig2} (wk : s.WK Δ)
    (wf : s.WF Δ) : (s.subst σ).nf = (s.nf.subst σ).nf := by
  have wk' := Sig2.nf_wk s Δ wk
  have wf' := Sig2.nf_wf s Δ wk wf
  exact Sig2.nf_canonical (Sig2.WK_subst hσ s wk) (Sig2.WF_subst hσ s wk wf)
    (Sig2.WK_subst hσ _ wk') (Sig2.WF_subst hσ _ wk' wf')
    (Sub2.subst (hσ.lok hv) (Sig2.nf_eqv s Δ).1) (Sub2.subst (hσ.lok hv) (Sig2.nf_eqv s Δ).2)

theorem ASig2.nf_subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.Ok Δ Γ)
    (hv : σ.LvOk Δ Γ) {x : ASig2} (wk : x.WK Δ)
    (wf : x.WF Δ) : (x.subst σ).nf = (x.nf.subst σ).nf := by
  have wk' := ASig2.nf_wk x Δ wk
  have wf' := ASig2.nf_wf x Δ wk wf
  exact ASig2.nf_canonical (ASig2.WK_subst hσ x wk) (ASig2.WF_subst hσ x wk wf)
    (ASig2.WK_subst hσ _ wk') (ASig2.WF_subst hσ _ wk' wf')
    (ASub2.subst (hσ.lok hv) (ASig2.nf_eqv x Δ).1) (ASub2.subst (hσ.lok hv) (ASig2.nf_eqv x Δ).2)

end RowModules
