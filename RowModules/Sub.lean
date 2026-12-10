import RowModules.Subst

/-!
# Signature subtyping and matching (F-ing, Fig. 10)

    Γ ⊢ [τ] ≤ [τ']              if τ ≡ τ'   (no core subtyping in this fragment)
    Γ ⊢ [= τ] ≤ [= τ']          if τ ≡ τ'
    Γ ⊢ [= Ξ] ≤ [= Ξ']          if Ξ ≤ Ξ' and Ξ' ≤ Ξ
    Γ ⊢ {l : Σ, …} ≤ {l : Σ'}   width and depth
    Γ ⊢ ∀α.Σ → Ξ ≤ ∀α'.Σ' → Ξ'  if Γ,α' ⊢ Σ' ≤ ∃α.Σ ↑ τ and Γ,α' ⊢ Ξ[τ/α] ≤ Ξ'
    Γ ⊢ ∃α.Σ ≤ ∃α'.Σ'           if Γ,α ⊢ Σ ≤ ∃α'.Σ' ↑ τ

Matching `Σ ≤ ∃α.Σ' ↑ τ` is subtyping against `Σ'[τ/α]`; it is the special case
`ASub (.ex 0 Σ) (.ex n Σ')`. The witnesses `τ` are explicit constructor arguments
(`ts`), mirroring F-ing's output mode `↑ τ`. Coercion terms are not modelled.
-/

namespace RowModules

mutual
  inductive Sub : Sig → Sig → Prop
    | val {t} : Sub (.val t) (.val t)
    | typ {t} : Sub (.typ t) (.typ t)
    | sig {x y} : ASub x y → ASub y x → Sub (.sig x) (.sig y)
    | str {r r'} : FSub r r' → Sub (.str r) (.str r')
    | fct {n m s x s' x'} (ts : Nat → Ty) :
        Sub s' (s.subst (Subst.inst n m ts)) →
        ASub (x.subst (Subst.inst n m ts)) x' →
        Sub (.fct n s x) (.fct m s' x')
  /-- Width/depth: every field required on the right exists on the left with a subtype. -/
  inductive FSub : Fields → Fields → Prop
    | nil {r} : FSub r .nil
    | cons {r l s s' rest} :
        r.lookup l = some s → Sub s s' → FSub r rest → FSub r (.cons l s' rest)
  /-- `∃ n. Σ ≤ ∃ m. Σ'`: under the `n` fresh variables of the left, find witnesses
  `ts` for the right's `m` variables. -/
  inductive ASub : ASig → ASig → Prop
    | ex {n m s s'} (ts : Nat → Ty) :
        Sub s (s'.subst (Subst.inst m n ts)) → ASub (.ex n s) (.ex m s')
end

/-- Signature matching `Σ ≤ Ξ`. -/
def Match (s : Sig) (x : ASig) : Prop := ASub (.ex 0 s) x

/-! ## Basic lemmas -/

theorem Fields.lookup_cons_ne {l l' : Label} {s : Sig} {r : Fields} (h : l' ≠ l) :
    (Fields.cons l s r).lookup l' = r.lookup l' := by
  simp [Fields.lookup, h]

/-- `FSub` only depends on the left row through `lookup` at the right row's labels. -/
theorem FSub.congr_left {r r₂ : Fields} :
    ∀ {r' : Fields}, FSub r r' → (∀ l ∈ r'.labels, r₂.lookup l = r.lookup l) → FSub r₂ r'
  | .nil, _, _ => .nil
  | .cons l s' rest, .cons hl hs hrest, h => by
      refine .cons (s := _) ?_ hs (FSub.congr_left hrest ?_)
      · rw [h l (by simp [Fields.labels])]; exact hl
      · intro l' hl'; exact h l' (by simp [Fields.labels, hl'])

/-! ## Reflexivity on well-formed signatures -/

mutual
  theorem Sub.refl : ∀ s : Sig, s.WF → Sub s s
    | .val _, _ => .val
    | .typ _, _ => .typ
    | .sig x, h => .sig (ASub.refl x h) (ASub.refl x h)
    | .str r, ⟨hnd, hwf⟩ => .str (FSub.refl r hnd hwf)
    | .fct n s x, ⟨hs, hx⟩ => by
        refine .fct Ty.var ?_ ?_
        · rw [Sig.subst_inst_self]; exact Sub.refl s hs
        · rw [ASig.subst_inst_self]; exact ASub.refl x hx
  theorem ASub.refl : ∀ x : ASig, x.WF → ASub x x
    | .ex n s, h => by
        refine .ex Ty.var ?_
        rw [Sig.subst_inst_self]; exact Sub.refl s h
  theorem FSub.refl : ∀ r : Fields, r.labels.Nodup → r.WF → FSub r r
    | .nil, _, _ => .nil
    | .cons l s rest, hnd, ⟨hs, hrest⟩ => by
        have hnd' : rest.labels.Nodup := (List.nodup_cons.mp hnd).2
        have hnotin : l ∉ rest.labels := (List.nodup_cons.mp hnd).1
        refine .cons (s := s) (by simp [Fields.lookup]) (Sub.refl s hs) ?_
        refine FSub.congr_left (FSub.refl rest hnd' hrest) ?_
        intro l' hl'
        have : l' ≠ l := fun e => hnotin (e ▸ hl')
        exact Fields.lookup_cons_ne this
end

end RowModules
