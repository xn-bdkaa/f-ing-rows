import RowModules.Target

/-!
# Translating row-free signatures to target types (step 6b)

    ⟦[τ]⟧          = τ
    ⟦[= τ]⟧        = τ → {}
    ⟦[= Ξ]⟧        = ⟦Ξ⟧ → {}
    ⟦{l : Σ, …}⟧   = {l : ⟦Σ⟧, …}          (same order)
    ⟦∀n.Σ → Ξ⟧     = ∀n. ⟦Σ⟧ → ⟦Ξ⟧
    ⟦∃n.Σ⟧         = ∃n. ⟦Σ⟧

Core types contain no records, so `[τ]` and `[= τ]` never collide. Layer 2's translation
(`Translate2.lean`) restricts to this one on row-free signatures (`Sig.tr_emb`). (Layer 1's
term-level row operations were retired with Layer 1.)
-/

namespace RowModules

mutual
  def Sig.tr : Sig → FTy
    | .val t => t.toF
    | .typ t => .arr t.toF .rnil
    | .sig x => .arr x.tr .rnil
    | .str r => r.tr
    | .fct n s x => .all n (.arr s.tr x.tr)
  def ASig.tr : ASig → FTy
    | .ex n s => .ex n s.tr
  def Fields.tr : Fields → FTy
    | .nil => .rnil
    | .cons l s r => .rcons l s.tr r.tr
end

/-- `⟦r⟧` with the record tail `T` in place of `{}`. -/
def Fields.trApp : Fields → FTy → FTy
  | .nil, T => T
  | .cons l s r, T => .rcons l s.tr (r.trApp T)

theorem Fields.trApp_nil : ∀ r : Fields, r.trApp .rnil = r.tr
  | .nil => rfl
  | .cons l s r => by simp [Fields.trApp, Fields.tr, Fields.trApp_nil r]

theorem Fields.tr_append : ∀ r₁ r₂ : Fields, (r₁.append r₂).tr = r₁.trApp r₂.tr
  | .nil, _ => rfl
  | .cons l s r, r₂ => by simp [Fields.append, Fields.trApp, Fields.tr, Fields.tr_append r r₂]

mutual
  theorem Sig.tr_subst (σ : Subst) : ∀ s : Sig, (s.subst σ).tr = s.tr.subst σ
    | .val t => by simp [Sig.subst, Sig.tr, Ty.toF_subst]
    | .typ t => by simp [Sig.subst, Sig.tr, Ty.toF_subst, FTy.subst]
    | .sig x => by simp [Sig.subst, Sig.tr, ASig.tr_subst σ x, FTy.subst]
    | .str r => by simp [Sig.subst, Sig.tr, Fields.tr_subst σ r]
    | .fct n s x => by
        simp [Sig.subst, Sig.tr, Sig.tr_subst _ s, ASig.tr_subst _ x, FTy.subst]
  theorem ASig.tr_subst (σ : Subst) : ∀ x : ASig, (x.subst σ).tr = x.tr.subst σ
    | .ex n s => by simp [ASig.subst, ASig.tr, Sig.tr_subst _ s, FTy.subst]
  theorem Fields.tr_subst (σ : Subst) : ∀ r : Fields, (r.subst σ).tr = r.tr.subst σ
    | .nil => rfl
    | .cons l s r => by simp [Fields.subst, Fields.tr, Sig.tr_subst σ s, Fields.tr_subst σ r, FTy.subst]
end

theorem Fields.tr_lookup (l : Label) : ∀ r : Fields, r.tr.lookup l = (r.lookup l).map Sig.tr
  | .nil => rfl
  | .cons k s r => by
      simp only [Fields.tr, FTy.lookup, Fields.lookup]
      split
      · rfl
      · exact Fields.tr_lookup l r

theorem Sig.tr_shift (k : Nat) (s : Sig) : (s.subst (Subst.shiftBy k)).tr = s.tr.shift k := by
  rw [Sig.tr_subst]; rfl

theorem ASig.tr_shift (k : Nat) (x : ASig) : (x.subst (Subst.shiftBy k)).tr = x.tr.shift k := by
  rw [ASig.tr_subst]; rfl

end RowModules
