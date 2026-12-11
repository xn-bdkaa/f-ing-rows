import RowModules.Syntax2
import RowModules.Subst

/-!
# Substitution on Layer 2 signatures (spec §1, "Substitution")

One substitution acts on both kinds of variables: `σ.ty i` replaces the type variable `i`, and
`σ.row j` replaces the tail `..ρ_j`. Instantiating a row binder with a row `r` maps `..ρ` to the
nested tail `..(r)` (`Subst2.inst` with `Tail2.nest`); this is the only way nesting arises (D6′).

Binders shift both parts together (`Subst2.lift`), since the two kinds share one index space.
-/

namespace RowModules

/-- Lift a renaming under `n` binders. -/
def Ren.lift (f : Nat → Nat) (n : Nat) : Nat → Nat :=
  fun i => if i < n then i else f (i - n) + n

mutual
  def Sig2.rename (f : Nat → Nat) : Sig2 → Sig2
    | .val t => .val (t.rename f)
    | .typ t => .typ (t.rename f)
    | .sig x => .sig (x.rename f)
    | .str r => .str (r.rename f)
    | .rcomp r => .rcomp (r.rename f)
    | .fct ks s x => .fct ks (s.rename (Ren.lift f ks.length)) (x.rename (Ren.lift f ks.length))
  def ASig2.rename (f : Nat → Nat) : ASig2 → ASig2
    | .ex ks s => .ex ks (s.rename (Ren.lift f ks.length))
  def Row2.rename (f : Nat → Nat) : Row2 → Row2
    | .nil => .nil
    | .cons l s r => .cons l (s.rename f) (r.rename f)
    | .tail t => .tail (t.rename f)
  def Tail2.rename (f : Nat → Nat) : Tail2 → Tail2
    | .var j => .var (f j)
    | .nest r => .nest (r.rename f)
end

def Tail2.shift (k : Nat) (t : Tail2) : Tail2 := t.rename (· + k)

/-- A substitution for both kinds of variables. -/
structure Subst2 where
  ty : Nat → Ty
  row : Nat → Tail2

namespace Subst2

/-- The identity substitution. -/
def id : Subst2 := ⟨Ty.var, Tail2.var⟩

/-- Go under `n` binders of either kind. -/
def lift (σ : Subst2) (n : Nat) : Subst2 where
  ty := Subst.lift σ.ty n
  row := fun i => if i < n then .var i else (σ.row (i - n)).shift n

/-- Type substitutions as Layer 2 substitutions (rows unchanged). -/
def ofTy (σ : Subst) : Subst2 := ⟨σ, Tail2.var⟩

/-- A renaming as a substitution. -/
def ofRen (f : Nat → Nat) : Subst2 := ⟨fun i => .var (f i), fun i => .var (f i)⟩

/-- `inst n m ts rs`: instantiate the `n` innermost variables, type variable `i` with `ts i` and
row variable `i` with the tail `rs i`, drop the binders, and move the outer context to depth `m`
(shift the remaining variables by `m`), as Layer 1's `Subst.inst`. Each index uses the part that
matches its kind. A row `r` is passed as the nested tail `..(r)` (`Tail2.nest r`); passing
`..ρ'` (`Tail2.var`) renames. -/
def inst (n m : Nat) (ts : Nat → Ty) (rs : Nat → Tail2) : Subst2 where
  ty := fun i => if i < n then ts i else .var (i - n + m)
  row := fun i => if i < n then rs i else .var (i - n + m)

/-- Pointwise equality on both parts. -/
def Eqv (σ τ : Subst2) : Prop := (∀ i, σ.ty i = τ.ty i) ∧ (∀ i, σ.row i = τ.row i)

end Subst2

mutual
  def Sig2.subst (σ : Subst2) : Sig2 → Sig2
    | .val t => .val (t.subst σ.ty)
    | .typ t => .typ (t.subst σ.ty)
    | .sig x => .sig (x.subst σ)
    | .str r => .str (r.subst σ)
    | .rcomp r => .rcomp (r.subst σ)
    | .fct ks s x => .fct ks (s.subst (σ.lift ks.length)) (x.subst (σ.lift ks.length))
  def ASig2.subst (σ : Subst2) : ASig2 → ASig2
    | .ex ks s => .ex ks (s.subst (σ.lift ks.length))
  def Row2.subst (σ : Subst2) : Row2 → Row2
    | .nil => .nil
    | .cons l s r => .cons l (s.subst σ) (r.subst σ)
    | .tail t => .tail (t.subst σ)
  def Tail2.subst (σ : Subst2) : Tail2 → Tail2
    | .var j => σ.row j
    | .nest r => .nest (r.subst σ)
end

/-! ## Extensionality and identity -/

theorem Subst2.lift_eqv {σ τ : Subst2} (h : σ.Eqv τ) (n : Nat) : (σ.lift n).Eqv (τ.lift n) :=
  ⟨Subst.lift_ext h.1 n, fun i => by simp only [Subst2.lift]; split <;> simp [h.2]⟩

mutual
  theorem Sig2.subst_ext {σ τ : Subst2} (h : σ.Eqv τ) : ∀ s : Sig2, s.subst σ = s.subst τ
    | .val t => by simp [Sig2.subst, Ty.subst_ext h.1]
    | .typ t => by simp [Sig2.subst, Ty.subst_ext h.1]
    | .sig x => by simp [Sig2.subst, ASig2.subst_ext h x]
    | .str r => by simp [Sig2.subst, Row2.subst_ext h r]
    | .rcomp r => by simp [Sig2.subst, Row2.subst_ext h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.subst_ext (Subst2.lift_eqv h _) s,
          ASig2.subst_ext (Subst2.lift_eqv h _) x]
  theorem ASig2.subst_ext {σ τ : Subst2} (h : σ.Eqv τ) : ∀ x : ASig2, x.subst σ = x.subst τ
    | .ex ks s => by simp [ASig2.subst, Sig2.subst_ext (Subst2.lift_eqv h _) s]
  theorem Row2.subst_ext {σ τ : Subst2} (h : σ.Eqv τ) : ∀ r : Row2, r.subst σ = r.subst τ
    | .nil => rfl
    | .cons l s r => by simp [Row2.subst, Sig2.subst_ext h s, Row2.subst_ext h r]
    | .tail t => by simp [Row2.subst, Tail2.subst_ext h t]
  theorem Tail2.subst_ext {σ τ : Subst2} (h : σ.Eqv τ) : ∀ t : Tail2, t.subst σ = t.subst τ
    | .var j => by simp [Tail2.subst, h.2]
    | .nest r => by simp [Tail2.subst, Row2.subst_ext h r]
end

theorem Subst2.lift_id (n : Nat) : (Subst2.id.lift n).Eqv Subst2.id :=
  ⟨Subst.lift_var n, fun i => by
    simp only [Subst2.lift, Subst2.id, Tail2.shift, Tail2.rename]; split <;> simp; omega⟩

mutual
  theorem Sig2.subst_id : ∀ s : Sig2, s.subst Subst2.id = s
    | .val t => by simp [Sig2.subst, Subst2.id, Ty.subst_var]
    | .typ t => by simp [Sig2.subst, Subst2.id, Ty.subst_var]
    | .sig x => by simp [Sig2.subst, ASig2.subst_id x]
    | .str r => by simp [Sig2.subst, Row2.subst_id r]
    | .rcomp r => by simp [Sig2.subst, Row2.subst_id r]
    | .fct ks s x => by
        simp only [Sig2.subst]
        rw [Sig2.subst_ext (Subst2.lift_id _) s, ASig2.subst_ext (Subst2.lift_id _) x,
          Sig2.subst_id s, ASig2.subst_id x]
  theorem ASig2.subst_id : ∀ x : ASig2, x.subst Subst2.id = x
    | .ex ks s => by
        simp only [ASig2.subst]
        rw [Sig2.subst_ext (Subst2.lift_id _) s, Sig2.subst_id s]
  theorem Row2.subst_id : ∀ r : Row2, r.subst Subst2.id = r
    | .nil => rfl
    | .cons l s r => by simp [Row2.subst, Sig2.subst_id s, Row2.subst_id r]
    | .tail t => by simp [Row2.subst, Tail2.subst_id t]
  theorem Tail2.subst_id : ∀ t : Tail2, t.subst Subst2.id = t
    | .var j => rfl
    | .nest r => by simp [Tail2.subst, Row2.subst_id r]
end

/-! ## Renaming is a substitution -/

theorem Ty.rename_eq_subst (f : Nat → Nat) : ∀ t : Ty, t.rename f = t.subst (fun i => .var (f i))
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.rename, Ty.subst, Ty.rename_eq_subst f a, Ty.rename_eq_subst f b]

theorem Subst2.lift_ofRen (f : Nat → Nat) (n : Nat) :
    ((Subst2.ofRen f).lift n).Eqv (Subst2.ofRen (Ren.lift f n)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Subst2.lift, Subst2.ofRen, Subst.lift, Ren.lift]
    split <;> simp [Ty.shift, Ty.rename]
  · simp only [Subst2.lift, Subst2.ofRen, Ren.lift]
    split <;> simp [Tail2.shift, Tail2.rename]

mutual
  theorem Sig2.rename_eq_subst (f : Nat → Nat) : ∀ s : Sig2, s.rename f = s.subst (.ofRen f)
    | .val t => by simp [Sig2.rename, Sig2.subst, Subst2.ofRen, Ty.rename_eq_subst]
    | .typ t => by simp [Sig2.rename, Sig2.subst, Subst2.ofRen, Ty.rename_eq_subst]
    | .sig x => by simp [Sig2.rename, Sig2.subst, ASig2.rename_eq_subst f x]
    | .str r => by simp [Sig2.rename, Sig2.subst, Row2.rename_eq_subst f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.subst, Row2.rename_eq_subst f r]
    | .fct ks s x => by
        simp only [Sig2.rename, Sig2.subst]
        rw [Sig2.subst_ext (Subst2.lift_ofRen f _) s, ASig2.subst_ext (Subst2.lift_ofRen f _) x,
          Sig2.rename_eq_subst _ s, ASig2.rename_eq_subst _ x]
  theorem ASig2.rename_eq_subst (f : Nat → Nat) : ∀ x : ASig2, x.rename f = x.subst (.ofRen f)
    | .ex ks s => by
        simp only [ASig2.rename, ASig2.subst]
        rw [Sig2.subst_ext (Subst2.lift_ofRen f _) s, Sig2.rename_eq_subst _ s]
  theorem Row2.rename_eq_subst (f : Nat → Nat) : ∀ r : Row2, r.rename f = r.subst (.ofRen f)
    | .nil => rfl
    | .cons l s r => by
        simp [Row2.rename, Row2.subst, Sig2.rename_eq_subst f s, Row2.rename_eq_subst f r]
    | .tail t => by simp [Row2.rename, Row2.subst, Tail2.rename_eq_subst f t]
  theorem Tail2.rename_eq_subst (f : Nat → Nat) : ∀ t : Tail2, t.rename f = t.subst (.ofRen f)
    | .var j => rfl
    | .nest r => by simp [Tail2.rename, Tail2.subst, Row2.rename_eq_subst f r]
end

/-! ## Substitution and the flat view

Substitution acts on fields one by one; the tail of the flat view is replaced by the flat view of
its image. -/

mutual
  /-- The flat view after substitution: fields substituted, and a tail variable `j` replaced by
  the fields of `σ.row j`. -/
  theorem Row2.subst_fields (σ : Subst2) : ∀ r : Row2,
      (r.subst σ).fields = r.fields.map (fun p => (p.1, p.2.subst σ)) ++
        (match r.tailVar with | some j => (σ.row j).fields | none => [])
    | .nil => rfl
    | .cons l s r => by
        simp [Row2.subst, Row2.fields, Row2.tailVar, Row2.subst_fields σ r]
    | .tail t => by simp [Row2.subst, Row2.fields, Row2.tailVar, Tail2.subst_fields σ t]
  theorem Tail2.subst_fields (σ : Subst2) : ∀ t : Tail2,
      (t.subst σ).fields = t.fields.map (fun p => (p.1, p.2.subst σ)) ++
        (match t.tailVar with | some j => (σ.row j).fields | none => [])
    | .var j => by simp [Tail2.subst, Tail2.fields, Tail2.tailVar]
    | .nest r => by simp [Tail2.subst, Tail2.fields, Tail2.tailVar, Row2.subst_fields σ r]
end

mutual
  theorem Row2.subst_tailVar (σ : Subst2) : ∀ r : Row2,
      (r.subst σ).tailVar = r.tailVar.bind (fun j => (σ.row j).tailVar)
    | .nil => rfl
    | .cons l s r => by simp [Row2.subst, Row2.tailVar, Row2.subst_tailVar σ r]
    | .tail t => by simp [Row2.subst, Row2.tailVar, Tail2.subst_tailVar σ t]
  theorem Tail2.subst_tailVar (σ : Subst2) : ∀ t : Tail2,
      (t.subst σ).tailVar = t.tailVar.bind (fun j => (σ.row j).tailVar)
    | .var j => by simp [Tail2.subst, Tail2.tailVar]
    | .nest r => by simp [Tail2.subst, Tail2.tailVar, Row2.subst_tailVar σ r]
end

theorem Row2.subst_labels (σ : Subst2) (r : Row2) :
    (r.subst σ).labels = r.labels ++
      (match r.tailVar with | some j => (σ.row j).fields | none => []).map Prod.fst := by
  simp [Row2.labels, Row2.subst_fields, Function.comp_def]

/-! ## Embedding Layer 1 commutes with substitution (K1) -/

theorem Subst2.lift_ofTy (σ : Subst) (n : Nat) :
    ((Subst2.ofTy σ).lift n).Eqv (Subst2.ofTy (σ.lift n)) := by
  refine ⟨fun i => rfl, fun i => ?_⟩
  simp only [Subst2.lift, Subst2.ofTy]
  split <;> simp [Tail2.shift, Tail2.rename]; omega

mutual
  theorem Sig.emb_subst (σ : Subst) : ∀ s : Sig, (s.subst σ).emb = s.emb.subst (.ofTy σ)
    | .val t => rfl
    | .typ t => rfl
    | .sig x => by simp [Sig.subst, Sig.emb, Sig2.subst, ASig.emb_subst σ x]
    | .str r => by simp [Sig.subst, Sig.emb, Sig2.subst, Fields.emb_subst σ r]
    | .fct n s x => by
        simp only [Sig.subst, Sig.emb, Sig2.subst, List.length_replicate]
        rw [Sig2.subst_ext (Subst2.lift_ofTy σ n) s.emb,
          ASig2.subst_ext (Subst2.lift_ofTy σ n) x.emb,
          Sig.emb_subst _ s, ASig.emb_subst _ x]
  theorem ASig.emb_subst (σ : Subst) : ∀ x : ASig, (x.subst σ).emb = x.emb.subst (.ofTy σ)
    | .ex n s => by
        simp only [ASig.subst, ASig.emb, ASig2.subst, List.length_replicate]
        rw [Sig2.subst_ext (Subst2.lift_ofTy σ n) s.emb, Sig.emb_subst _ s]
  theorem Fields.emb_subst (σ : Subst) : ∀ r : Fields, (r.subst σ).emb = r.emb.subst (.ofTy σ)
    | .nil => rfl
    | .cons l s r => by
        simp [Fields.subst, Fields.emb, Row2.subst, Sig.emb_subst σ s, Fields.emb_subst σ r]
end

end RowModules
