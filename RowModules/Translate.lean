import RowModules.Target

/-!
# Translating semantic signatures to target types; term-level row operations (step 6b)

    ⟦[τ]⟧          = τ
    ⟦[= τ]⟧        = τ → {}
    ⟦[= Ξ]⟧        = ⟦Ξ⟧ → {}
    ⟦{l : Σ, …}⟧   = {l : ⟦Σ⟧, …}          (same order)
    ⟦∀n.Σ → Ξ⟧     = ∀n. ⟦Σ⟧ → ⟦Ξ⟧
    ⟦∃n.Σ⟧         = ∃n. ⟦Σ⟧

Core types contain no records, so `[τ]` and `[= τ]` never collide.

The term-level primitives of spec §7 (`restrict`, `concat`, `remove_p`) are built from
projections of a record variable. Each one checks, per field, that the projection has the
expected signature (`Sig.beq`); on well-formed rows the checks always succeed. Because of the
checks, their typing lemmas need no well-formedness hypothesis.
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

/-! ## Selecting fields of a record variable -/

/-- Does projecting `l` from a record of signature `{src}` give exactly `s`? -/
def Fields.hasField (src : Fields) (l : Label) (s : Sig) : Bool :=
  match src.lookup l with
  | some s₀ => Sig.beq s₀ s
  | none => false

theorem Fields.lookup_of_hasField {src : Fields} {l : Label} {s : Sig}
    (h : src.hasField l s = true) : src.lookup l = some s := by
  unfold Fields.hasField at h
  split at h
  · rename_i s₀ hs; rw [hs, Sig.eq_of_beq h]
  · cases h

/-- `{l = y.l | (l, _) ∈ r} ++ tail`, for `y : ⟦src⟧`. -/
def Tm.select (src : Fields) (y : Tm) : Fields → Tm → Option Tm
  | .nil, tail => some tail
  | .cons l s r, tail =>
      if src.hasField l s then (Tm.select src y r tail).map (.rcons l (.proj y l)) else none

theorem Tm.infer_select {Γ : List FTy} {src : Fields} {y tail : Tm} {T : FTy}
    (hy : Tm.infer Γ y = some src.tr) (ht : Tm.infer Γ tail = some T) :
    ∀ (r : Fields) (t : Tm), Tm.select src y r tail = some t → Tm.infer Γ t = some (r.trApp T)
  | .nil, t, h => by simp only [Tm.select] at h; cases h; exact ht
  | .cons l s r, t, h => by
      simp only [Tm.select] at h
      split at h
      · rename_i hf
        cases hs : Tm.select src y r tail with
        | none => rw [hs] at h; cases h
        | some t' =>
            rw [hs] at h; cases h
            have ih := Tm.infer_select hy ht r t' hs
            have hl := Fields.lookup_of_hasField hf
            simp [Tm.infer, hy, Fields.tr_lookup, hl, ih, Fields.trApp]
      · cases h

/-- `restrict` / `concat` at the top: a record of all of `r`'s fields, taken from `y`. -/
theorem Tm.infer_select_nil {Γ : List FTy} {src r : Fields} {y t : Tm}
    (hy : Tm.infer Γ y = some src.tr) (h : Tm.select src y r .rnil = some t) :
    Tm.infer Γ t = some r.tr := by
  rw [← Fields.trApp_nil]; exact Tm.infer_select hy rfl r t h

/-! ## Removal at a path -/

/-- Rebuild `{src}` from `y`, with the first `l` field replaced by `t` (mirrors
`Fields.update`). -/
def Tm.updateRec (src : Fields) (y : Tm) (l : Label) (t : Tm) : Fields → Option Tm
  | .nil => some .rnil
  | .cons k s r =>
      if k = l then (Tm.select src y r .rnil).map (.rcons k t)
      else if src.hasField k s then (Tm.updateRec src y l t r).map (.rcons k (.proj y k))
      else none

theorem Tm.infer_updateRec {Γ : List FTy} {src : Fields} {y t : Tm} {l : Label} {s' : Sig}
    (hy : Tm.infer Γ y = some src.tr) (ht : Tm.infer Γ t = some s'.tr) :
    ∀ (r : Fields) (e : Tm), Tm.updateRec src y l t r = some e →
      Tm.infer Γ e = some (r.update l s').tr
  | .nil, e, h => by simp only [Tm.updateRec] at h; cases h; rfl
  | .cons k s r, e, h => by
      simp only [Tm.updateRec] at h
      split at h
      · rename_i hk
        cases hs : Tm.select src y r .rnil with
        | none => rw [hs] at h; cases h
        | some e' =>
            rw [hs] at h; cases h
            have := Tm.infer_select_nil hy hs
            simp [Tm.infer, ht, this, Fields.update, hk, Fields.tr]
      · rename_i hk
        split at h
        · rename_i hf
          cases hs : Tm.updateRec src y l t r with
          | none => rw [hs] at h; cases h
          | some e' =>
              rw [hs] at h; cases h
              have ih := Tm.infer_updateRec hy ht r e' hs
              have hl := Fields.lookup_of_hasField hf
              simp [Tm.infer, hy, Fields.tr_lookup, hl, ih, Fields.update, hk, Fields.tr]
        · cases h

/-- `remove_p(y)` for `y : ⟦s⟧` (mirrors `Sig.removePath`). -/
def Tm.removePath : List Label → Sig → Tm → Option Tm
  | [l], .str r, y => if l ∈ r.labels then Tm.select r y (r.removeAll [l]) .rnil else none
  | l :: p@(_ :: _), .str r, y =>
      match r.lookup l with
      | some s => (Tm.removePath p s (.proj y l)).bind fun t => Tm.updateRec r y l t r
      | none => none
  | _, _, _ => none

theorem Tm.infer_removePath {Γ : List FTy} :
    ∀ (p : List Label) (s : Sig) (y : Tm) (s' : Sig) (t : Tm),
      Tm.infer Γ y = some s.tr → s.removePath p = some s' → Tm.removePath p s y = some t →
      Tm.infer Γ t = some s'.tr
  | [l], .str r, y, s', t, hy, hs, ht => by
      simp only [Sig.removePath] at hs
      simp only [Tm.removePath] at ht
      split at hs
      · cases hs
        rename_i hmem
        simp only [hmem, ite_true] at ht
        exact Tm.infer_select_nil hy ht
      · cases hs
  | l :: k :: p, .str r, y, s', t, hy, hs, ht => by
      simp only [Sig.removePath] at hs
      simp only [Tm.removePath] at ht
      cases hl : r.lookup l with
      | none => rw [hl] at hs; cases hs
      | some s₀ =>
          rw [hl] at hs ht
          simp only at hs ht
          cases hr : s₀.removePath (k :: p) with
          | none => rw [hr] at hs; cases hs
          | some s₁ =>
              rw [hr] at hs; cases hs
              cases hrt : Tm.removePath (k :: p) s₀ (.proj y l) with
              | none => rw [hrt] at ht; cases ht
              | some t₁ =>
                  rw [hrt] at ht
                  simp only [Option.bind_some] at ht
                  have hy' : Tm.infer Γ (.proj y l) = some s₀.tr := by
                    simp [Tm.infer, hy, Sig.tr, Fields.tr_lookup, hl]
                  have h₁ := Tm.infer_removePath (k :: p) s₀ (.proj y l) s₁ t₁ hy' hr hrt
                  exact Tm.infer_updateRec hy h₁ r t ht
  | [], _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | [_], .val _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | [_], .typ _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | [_], .sig _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | [_], .fct _ _ _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | _ :: _ :: _, .val _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | _ :: _ :: _, .typ _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | _ :: _ :: _, .sig _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs
  | _ :: _ :: _, .fct _ _ _, _, _, _, _, hs, _ => by simp [Sig.removePath] at hs

end RowModules
