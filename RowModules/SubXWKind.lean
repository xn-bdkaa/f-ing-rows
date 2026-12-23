import RowModules.Match2GenExact

/-!
# From `SubXW` to `SubXH` on well-kinded signatures (gap 3, step W)

`kc Γ` ("kind-cleaning") replaces every type variable that is not a type variable of Γ by `int`.
It fixes well-kinded signatures (`Sig2.kc_wk`), makes every type well-kinded (`Ty.kc_WK`),
commutes with lookups and exact remainders (`rowWit_kc`) and with kind-respecting substitutions
(`Sig2.kc_subst`). Applied to a whole `SubXW` derivation, it gives a `SubXH` derivation between
the cleaned signatures (`SubXW.kcH`): every witness is cleaned, hence well-kinded. So a `SubXW`
derivation between well-kinded signatures gives a `SubXH` one (`SubXW.toH`).
-/

namespace RowModules

mutual
  def Sig2.kc (Γ : Ctx2) : Sig2 → Sig2
    | .val t => .val (t.kc Γ)
    | .typ t => .typ (t.kc Γ)
    | .sig x => .sig (x.kc Γ)
    | .str r => .str (r.kc Γ)
    | .rcomp r => .rcomp (r.kc Γ)
    | .fct ks s x => .fct ks (s.kc (ks ++ Γ)) (x.kc (ks ++ Γ))
  def ASig2.kc (Γ : Ctx2) : ASig2 → ASig2
    | .ex ks s => .ex ks (s.kc (ks ++ Γ))
  def Row2.kc (Γ : Ctx2) : Row2 → Row2
    | .nil => .nil
    | .cons l s r => .cons l (s.kc Γ) (r.kc Γ)
    | .tail t => .tail (t.kc Γ)
  def Tail2.kc (Γ : Ctx2) : Tail2 → Tail2
    | .var j => .var j
    | .nest r => .nest (r.kc Γ)
end

/-! ## Types -/

theorem Ty.kc_WK (Γ : Ctx2) : ∀ t : Ty, (t.kc Γ).WK Γ
  | .var i => by
      simp only [Ty.kc]; split
      · assumption
      · trivial
  | .int | .base _ => trivial
  | .arr a b => ⟨Ty.kc_WK Γ a, Ty.kc_WK Γ b⟩

theorem Ty.kc_of_WK {Γ : Ctx2} : ∀ {t : Ty}, t.WK Γ → t.kc Γ = t
  | .var i, h => by simp only [Ty.kc]; rw [if_pos (show Γ[i]? = some .ty from h)]
  | .int, _ | .base _, _ => rfl
  | .arr a b, h => by simp [Ty.kc, Ty.kc_of_WK h.1, Ty.kc_of_WK h.2]

theorem Ty.kc_rename {Γ Γ' : Ctx2} {f : Nat → Nat}
    (hf : ∀ i, Γ'[f i]? = some .ty ↔ Γ[i]? = some .ty) :
    ∀ t : Ty, (t.rename f).kc Γ' = (t.kc Γ).rename f
  | .var i => by
      simp only [Ty.rename, Ty.kc]
      by_cases h : Γ[i]? = some .ty
      · rw [if_pos ((hf i).mpr h), if_pos h]; rfl
      · rw [if_neg (fun h' => h ((hf i).mp h')), if_neg h]; rfl
  | .int | .base _ => rfl
  | .arr a b => by simp [Ty.rename, Ty.kc, Ty.kc_rename hf a, Ty.kc_rename hf b]

theorem Ty.kc_subst {Γ Γ' : Ctx2} {σ τ : Subst}
    (hty : ∀ i, Γ[i]? = some .ty → (σ i).kc Γ' = τ i)
    (hnt : ∀ i, Γ[i]? ≠ some .ty → (σ i).kc Γ' = .int) :
    ∀ t : Ty, (t.subst σ).kc Γ' = (t.kc Γ).subst τ
  | .var i => by
      simp only [Ty.subst, Ty.kc]
      by_cases h : Γ[i]? = some .ty
      · rw [if_pos h, hty i h]; rfl
      · rw [if_neg h, hnt i h]; rfl
  | .int | .base _ => rfl
  | .arr a b => by simp [Ty.subst, Ty.kc, Ty.kc_subst hty hnt a, Ty.kc_subst hty hnt b]

theorem ctx_lift_iff (ks : List Kind2) {Γ Γ' : Ctx2} {f : Nat → Nat}
    (hf : ∀ i, Γ'[f i]? = some .ty ↔ Γ[i]? = some .ty) :
    ∀ i, (ks ++ Γ')[Ren.lift f ks.length i]? = some .ty ↔ (ks ++ Γ)[i]? = some .ty := by
  intro i
  simp only [Ren.lift]
  split
  · rename_i h; rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show f (i - ks.length) + ks.length - ks.length = f (i - ks.length) by omega]
    exact hf _

/-! ## Signatures: renaming -/

mutual
  theorem Sig2.kc_rename {Γ Γ' : Ctx2} {f : Nat → Nat}
      (hf : ∀ i, Γ'[f i]? = some .ty ↔ Γ[i]? = some .ty) :
      ∀ s : Sig2, (s.rename f).kc Γ' = (s.kc Γ).rename f
    | .val t => by simp [Sig2.rename, Sig2.kc, Ty.kc_rename hf t]
    | .typ t => by simp [Sig2.rename, Sig2.kc, Ty.kc_rename hf t]
    | .sig x => by simp [Sig2.rename, Sig2.kc, ASig2.kc_rename hf x]
    | .str r => by simp [Sig2.rename, Sig2.kc, Row2.kc_rename hf r]
    | .rcomp r => by simp [Sig2.rename, Sig2.kc, Row2.kc_rename hf r]
    | .fct ks s x => by
        simp [Sig2.rename, Sig2.kc, Sig2.kc_rename (ctx_lift_iff ks hf) s,
          ASig2.kc_rename (ctx_lift_iff ks hf) x]
  theorem ASig2.kc_rename {Γ Γ' : Ctx2} {f : Nat → Nat}
      (hf : ∀ i, Γ'[f i]? = some .ty ↔ Γ[i]? = some .ty) :
      ∀ x : ASig2, (x.rename f).kc Γ' = (x.kc Γ).rename f
    | .ex ks s => by
        simp [ASig2.rename, ASig2.kc, Sig2.kc_rename (ctx_lift_iff ks hf) s]
  theorem Row2.kc_rename {Γ Γ' : Ctx2} {f : Nat → Nat}
      (hf : ∀ i, Γ'[f i]? = some .ty ↔ Γ[i]? = some .ty) :
      ∀ r : Row2, (r.rename f).kc Γ' = (r.kc Γ).rename f
    | .nil => rfl
    | .cons l s r => by simp [Row2.rename, Row2.kc, Sig2.kc_rename hf s, Row2.kc_rename hf r]
    | .tail t => by simp [Row2.rename, Row2.kc, Tail2.kc_rename hf t]
  theorem Tail2.kc_rename {Γ Γ' : Ctx2} {f : Nat → Nat}
      (hf : ∀ i, Γ'[f i]? = some .ty ↔ Γ[i]? = some .ty) :
      ∀ t : Tail2, (t.rename f).kc Γ' = (t.kc Γ).rename f
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.kc, Row2.kc_rename hf r]
end

theorem shift_iff (ks : List Kind2) (Γ : Ctx2) :
    ∀ i, (ks ++ Γ)[i + ks.length]? = some .ty ↔ Γ[i]? = some .ty := by
  intro i
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

/-! ## Signatures: substitution -/

/-- σ (from Γ to Γ') and τ agree after cleaning: on type variables of Γ, τ is σ cleaned; other
type variables go to something that cleans to `int`; rows are cleaned. -/
structure KcSub (Γ Γ' : Ctx2) (σ τ : Subst2) : Prop where
  ty : ∀ i, Γ[i]? = some .ty → (σ.ty i).kc Γ' = τ.ty i
  nt : ∀ i, Γ[i]? ≠ some .ty → (σ.ty i).kc Γ' = .int
  row : ∀ j, (σ.row j).kc Γ' = τ.row j

theorem KcSub.lift {Γ Γ' : Ctx2} {σ τ : Subst2} (h : KcSub Γ Γ' σ τ) (ks : List Kind2) :
    KcSub (ks ++ Γ) (ks ++ Γ') (σ.lift ks.length) (τ.lift ks.length) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · simp only [Subst2.lift, Subst.lift]
    split
    · rename_i hlt; simp only [Ty.kc]
      rw [if_pos (by rw [List.getElem?_append_left hlt] at hi ⊢; exact hi)]
    · rename_i hlt
      rw [List.getElem?_append_right (by omega)] at hi
      rw [Ty.shift, Ty.kc_rename (Γ := Γ') (fun i => shift_iff ks Γ' i), h.ty _ hi]; rfl
  · simp only [Subst2.lift, Subst.lift]
    split
    · rename_i hlt; simp only [Ty.kc]
      rw [if_neg (by rw [List.getElem?_append_left hlt] at hi ⊢; exact hi)]
    · rename_i hlt
      rw [List.getElem?_append_right (by omega)] at hi
      rw [Ty.shift, Ty.kc_rename (Γ := Γ') (fun i => shift_iff ks Γ' i), h.nt _ hi]; rfl
  · simp only [Subst2.lift]
    split
    · rfl
    · rw [Tail2.shift, Tail2.kc_rename (Γ := Γ') (fun i => shift_iff ks Γ' i), h.row]; rfl

mutual
  theorem Sig2.kc_subst {Γ Γ' : Ctx2} {σ τ : Subst2} (h : KcSub Γ Γ' σ τ) :
      ∀ s : Sig2, (s.subst σ).kc Γ' = (s.kc Γ).subst τ
    | .val t => by simp [Sig2.subst, Sig2.kc, Ty.kc_subst h.ty h.nt t]
    | .typ t => by simp [Sig2.subst, Sig2.kc, Ty.kc_subst h.ty h.nt t]
    | .sig x => by simp [Sig2.subst, Sig2.kc, ASig2.kc_subst h x]
    | .str r => by simp [Sig2.subst, Sig2.kc, Row2.kc_subst h r]
    | .rcomp r => by simp [Sig2.subst, Sig2.kc, Row2.kc_subst h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.kc, Sig2.kc_subst (h.lift ks) s, ASig2.kc_subst (h.lift ks) x]
  theorem ASig2.kc_subst {Γ Γ' : Ctx2} {σ τ : Subst2} (h : KcSub Γ Γ' σ τ) :
      ∀ x : ASig2, (x.subst σ).kc Γ' = (x.kc Γ).subst τ
    | .ex ks s => by simp [ASig2.subst, ASig2.kc, Sig2.kc_subst (h.lift ks) s]
  theorem Row2.kc_subst {Γ Γ' : Ctx2} {σ τ : Subst2} (h : KcSub Γ Γ' σ τ) :
      ∀ r : Row2, (r.subst σ).kc Γ' = (r.kc Γ).subst τ
    | .nil => rfl
    | .cons l s r => by simp [Row2.subst, Row2.kc, Sig2.kc_subst h s, Row2.kc_subst h r]
    | .tail t => by simp [Row2.subst, Row2.kc, Tail2.kc_subst h t]
  theorem Tail2.kc_subst {Γ Γ' : Ctx2} {σ τ : Subst2} (h : KcSub Γ Γ' σ τ) :
      ∀ t : Tail2, (t.subst σ).kc Γ' = (t.kc Γ).subst τ
    | .var j => by simp [Tail2.subst, Tail2.kc, h.row j]
    | .nest r => by simp [Tail2.subst, Tail2.kc, Row2.kc_subst h r]
end

/-! ## Accessors -/

mutual
  theorem Row2.kc_fields (Γ : Ctx2) : ∀ r : Row2, (r.kc Γ).fields = r.fields.map fun p => (p.1, p.2.kc Γ)
    | .nil => rfl
    | .cons l s r => by simp [Row2.kc, Row2.fields, Row2.kc_fields Γ r]
    | .tail t => by simp [Row2.kc, Row2.fields, Tail2.kc_fields Γ t]
  theorem Tail2.kc_fields (Γ : Ctx2) : ∀ t : Tail2, (t.kc Γ).fields = t.fields.map fun p => (p.1, p.2.kc Γ)
    | .var _ => rfl
    | .nest r => by simp [Tail2.kc, Tail2.fields, Row2.kc_fields Γ r]
end

mutual
  theorem Row2.kc_tailVar (Γ : Ctx2) : ∀ r : Row2, (r.kc Γ).tailVar = r.tailVar
    | .nil => rfl
    | .cons _ _ r => by simp [Row2.kc, Row2.tailVar, Row2.kc_tailVar Γ r]
    | .tail t => by simp [Row2.kc, Row2.tailVar, Tail2.kc_tailVar Γ t]
  theorem Tail2.kc_tailVar (Γ : Ctx2) : ∀ t : Tail2, (t.kc Γ).tailVar = t.tailVar
    | .var _ => rfl
    | .nest r => by simp [Tail2.kc, Tail2.tailVar, Row2.kc_tailVar Γ r]
end

theorem Row2.kc_labels (Γ : Ctx2) (r : Row2) : (r.kc Γ).labels = r.labels := by
  simp [Row2.labels, Row2.kc_fields, Function.comp_def]

theorem Tail2.kc_labels (Γ : Ctx2) (t : Tail2) : (t.kc Γ).labels = t.labels := by
  simp [Tail2.labels, Tail2.kc_fields, Function.comp_def]

theorem List.lookup_map_kc (Γ : Ctx2) : ∀ (fs : List (Label × Sig2)) (l : Label),
    (fs.map fun p => (p.1, p.2.kc Γ)).lookup l = (fs.lookup l).map (Sig2.kc Γ)
  | [], _ => rfl
  | (k, s) :: fs, l => by
      simp only [List.map_cons, List.lookup]
      split <;> simp [List.lookup_map_kc Γ fs l]

theorem Row2.kc_lookup (Γ : Ctx2) (r : Row2) (l : Label) :
    (r.kc Γ).lookup l = (r.lookup l).map (Sig2.kc Γ) := by
  simp only [Row2.lookup, Row2.kc_fields, List.lookup_map_kc]

theorem Row2.kc_tailLeB (Γ : Ctx2) (r r' : Row2) : (r.kc Γ).tailLeB (r'.kc Γ) = r.tailLeB r' := by
  simp [Row2.tailLeB, Row2.kc_tailVar]

theorem Row2.ofFlat_kc (Γ : Ctx2) : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).kc Γ = Row2.ofFlat (fs.map fun p => (p.1, p.2.kc Γ)) t
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp [Row2.ofFlat, Row2.kc, Row2.ofFlat_kc Γ fs t]

theorem Sig2.lookupPath_kc (Γ : Ctx2) : ∀ (p : List Label) (s : Sig2),
    (s.kc Γ).lookupPath p = (s.lookupPath p).map (Sig2.kc Γ)
  | [], _ => rfl
  | l :: p, .str r => by
      simp only [Sig2.kc, Sig2.lookupPath, Row2.kc_lookup]
      cases r.lookup l with
      | none => rfl
      | some s => exact Sig2.lookupPath_kc Γ p s
  | _ :: _, .val _ | _ :: _, .typ _ | _ :: _, .sig _ | _ :: _, .rcomp _
  | _ :: _, .fct _ _ _ => rfl

mutual
  theorem Sig2.pathsWhere_kc (Γ : Ctx2) {P : Sig2 → Bool} (hP : ∀ Γ s, P (s.kc Γ) = P s) :
      ∀ s : Sig2, (s.kc Γ).pathsWhere P = s.pathsWhere P
    | .str r => by
        simp only [Sig2.kc, Sig2.pathsWhere]
        rw [show P (.str (r.kc Γ)) = P (.str r) from hP Γ (.str r), Row2.pathsWhere_kc Γ hP r]
    | .val t => by
        simp only [Sig2.kc, Sig2.pathsWhere]; rw [show P (.val (t.kc Γ)) = P (.val t) from hP Γ (.val t)]
    | .typ t => by
        simp only [Sig2.kc, Sig2.pathsWhere]; rw [show P (.typ (t.kc Γ)) = P (.typ t) from hP Γ (.typ t)]
    | .sig x => by
        simp only [Sig2.kc, Sig2.pathsWhere]; rw [show P (.sig (x.kc Γ)) = P (.sig x) from hP Γ (.sig x)]
    | .rcomp r => by
        simp only [Sig2.kc, Sig2.pathsWhere]
        rw [show P (.rcomp (r.kc Γ)) = P (.rcomp r) from hP Γ (.rcomp r)]
    | .fct ks s x => by
        simp only [Sig2.kc, Sig2.pathsWhere]
        rw [show P (.fct ks (s.kc (ks ++ Γ)) (x.kc (ks ++ Γ))) = P (.fct ks s x) from hP Γ (.fct ks s x)]
  theorem Row2.pathsWhere_kc (Γ : Ctx2) {P : Sig2 → Bool} (hP : ∀ Γ s, P (s.kc Γ) = P s) :
      ∀ r : Row2, (r.kc Γ).pathsWhere P = r.pathsWhere P
    | .nil => rfl
    | .cons l s r => by
        simp only [Row2.kc, Row2.pathsWhere, Sig2.pathsWhere_kc Γ hP s, Row2.pathsWhere_kc Γ hP r]
    | .tail (.var _) => rfl
    | .tail (.nest r) => by
        simp only [Row2.kc, Tail2.kc, Row2.pathsWhere, Tail2.pathsWhere, Row2.pathsWhere_kc Γ hP r]
end

theorem Sig2.rowRoot_kc (Γ : Ctx2) (j : Nat) (s : Sig2) : (s.kc Γ).rowRoot j = s.rowRoot j := by
  have h₁ : ∀ Γ (s : Sig2), Sig2.isCompOf j (s.kc Γ) = Sig2.isCompOf j s := by
    intro Γ s; cases s <;> simp [Sig2.kc, Sig2.isCompOf, Row2.kc_tailVar]
  have h₂ : ∀ Γ (s : Sig2), Sig2.isTailOf j (s.kc Γ) = Sig2.isTailOf j s := by
    intro Γ s; cases s <;> simp [Sig2.kc, Sig2.isTailOf, Row2.kc_tailVar]
  simp only [Sig2.rowRoot, Sig2.pathsWhere_kc Γ h₁, Sig2.pathsWhere_kc Γ h₂]

theorem Row2.rem_kc (Γ Γ' : Ctx2) (rs rt : Row2) :
    Row2.rem (rs.kc Γ) (rt.kc Γ') = (Row2.rem rs rt).map (Tail2.kc Γ) := by
  simp only [Row2.rem, Row2.kc_labels]
  split
  · simp only [Option.map_some, Tail2.kc, Row2.ofFlat_kc, Row2.kc_fields, Row2.kc_tailVar,
      List.filter_map, Function.comp_def]
  · rfl

theorem rowWit_kc (Γ Γ' : Ctx2) (src tgt : Sig2) (j : Nat) :
    rowWit (src.kc Γ) (tgt.kc Γ') j = (rowWit src tgt j).map (Tail2.kc Γ) := by
  simp only [rowWit, Sig2.rowRoot_kc]
  cases tgt.rowRoot j with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, Sig2.lookupPath_kc]
    cases tgt.lookupPath p with
    | none => rfl
    | some st =>
      cases src.lookupPath p with
      | none => simp
      | some ss =>
        simp only [Option.map_some, Option.bind_some]
        cases st <;> cases ss <;> simp [Sig2.kc, Row2.rem_kc]

theorem Tail2.kc_fits {Γ Δ : Ctx2} {t : Tail2} {L : List Label} (h : t.Fits Δ L) :
    (t.kc Γ).Fits Δ L := by
  simp only [Tail2.Fits, Tail2.kc_labels, Tail2.kc_tailVar]; exact h

/-! ## Well-kinded signatures are already clean -/

mutual
  theorem Sig2.kc_of_WK {Γ : Ctx2} : ∀ {s : Sig2}, s.WK Γ → s.kc Γ = s
    | .val _, h => by simp [Sig2.kc, Ty.kc_of_WK (Γ := Γ) h]
    | .typ _, h => by simp [Sig2.kc, Ty.kc_of_WK (Γ := Γ) h]
    | .sig _, h => by simp [Sig2.kc, ASig2.kc_of_WK h]
    | .str _, h => by simp [Sig2.kc, Row2.kc_of_WK h]
    | .rcomp _, h => by simp [Sig2.kc, Row2.kc_of_WK h]
    | .fct _ _ _, h => by simp [Sig2.kc, Sig2.kc_of_WK h.1, ASig2.kc_of_WK h.2]
  theorem ASig2.kc_of_WK {Γ : Ctx2} : ∀ {x : ASig2}, x.WK Γ → x.kc Γ = x
    | .ex _ _, h => by simp [ASig2.kc, Sig2.kc_of_WK h]
  theorem Row2.kc_of_WK {Γ : Ctx2} : ∀ {r : Row2}, r.WK Γ → r.kc Γ = r
    | .nil, _ => rfl
    | .cons _ _ _, h => by simp [Row2.kc, Sig2.kc_of_WK h.1, Row2.kc_of_WK h.2]
    | .tail (.var _), _ => rfl
    | .tail (.nest r), h => by
        have e : r.kc Γ = r := Row2.kc_of_WK (show r.WK Γ from h)
        simp [Row2.kc, Tail2.kc, e]
end

/-! ## Cleaning a derivation -/

theorem kcSub_inst {Δ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hint : ∀ i (hi : i < ks.length), ks[i] ≠ .ty → ts i = .int) :
    KcSub (ks ++ Δ) (ks' ++ Δ) (Subst2.inst ks.length ks'.length ts rs)
      (Subst2.inst ks.length ks'.length (fun i => (ts i).kc (ks' ++ Δ))
        (fun i => (rs i).kc (ks' ++ Δ))) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun j => ?_⟩
  · simp only [Subst2.inst]
    split
    · rfl
    · rename_i h
      rw [List.getElem?_append_right (by omega)] at hi
      simp only [Ty.kc]
      rw [if_pos (by rw [List.getElem?_append_right (by omega),
        show i - ks.length + ks'.length - ks'.length = i - ks.length by omega]; exact hi)]
  · simp only [Subst2.inst]
    split
    · rename_i h
      rw [List.getElem?_append_left h, List.getElem?_eq_getElem h] at hi
      rw [hint i h (fun e => hi (by rw [e]))]; rfl
    · rename_i h
      rw [List.getElem?_append_right (by omega)] at hi
      simp only [Ty.kc]
      rw [if_neg (by rw [List.getElem?_append_right (by omega),
        show i - ks.length + ks'.length - ks'.length = i - ks.length by omega]; exact hi)]
  · simp only [Subst2.inst]
    split <;> rfl

theorem ExactWitsW.kc {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (Γt : Ctx2) (h : ExactWitsW ks src tgt ts rs Δ) :
    ExactWits Δ ks (src.kc Δ) (tgt.kc Γt) (fun i => (ts i).kc Δ) (fun i => (rs i).kc Δ) := by
  intro i hi
  have := h i hi
  cases hk : ks[i] with
  | ty => rw [hk] at this; exact ⟨Ty.kc_WK Δ _, by show (rs i).kc Δ = _; rw [this]; rfl⟩
  | row L =>
    rw [hk] at this
    refine ⟨?_, by show (ts i).kc Δ = _; rw [this.2.1]; rfl, Tail2.kc_fits this.2.2⟩
    rw [rowWit_kc, this.1]; rfl

theorem ExactWitsW.kcW {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (Γt : Ctx2) (h : ExactWitsW ks src tgt ts rs Δ) :
    ExactWitsW ks (src.kc Δ) (tgt.kc Γt) (fun i => (ts i).kc Δ) (fun i => (rs i).kc Δ) Δ :=
  (h.kc Γt).weak

theorem ExactWitsW.int {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (h : ExactWitsW ks src tgt ts rs Δ) :
    ∀ i (hi : i < ks.length), ks[i] ≠ .ty → ts i = .int := by
  intro i hi hne
  have := h i hi
  cases hk : ks[i] with
  | ty => exact absurd hk hne
  | row L => rw [hk] at this; exact this.2.1

mutual
  /-- Cleaning a `SubXW` derivation. -/
  theorem SubXW.kcW : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXW Δ n a b →
      SubXW Δ n (a.kc Δ) (b.kc Δ)
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | Δ, _, .str r, .str r', .str ht g => by
        have g' := FSubXW.kcW g
        rw [← Row2.kc_fields] at g'
        exact .str (by rw [Row2.kc_tailLeB]; exact ht) g'
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXW.kcW h₁) (SubXW.kcW h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXW.kcW h₁) (ASubXW.kcW h₂)
    | Δ, _, .fct ks s x, .fct ks' s' x', .fct ts rs he d c => by
        have hK := kcSub_inst (Δ := Δ) (ks' := ks') (rs := rs) he.int
        have d' := SubXW.kcW d
        have c' := ASubXW.kcW c
        rw [Sig2.kc_subst hK] at d'
        rw [ASig2.kc_subst hK] at c'
        exact .fct _ _ (he.kcW (ks ++ Δ)) d' c'
  theorem ASubXW.kcW : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXW Δ n x y →
      ASubXW Δ n (x.kc Δ) (y.kc Δ)
    | Δ, _, .ex ks s, .ex ks' s', .ex ts rs he d => by
        have hK := kcSub_inst (Δ := Δ) (ks' := ks) (rs := rs) he.int
        have d' := SubXW.kcW d
        rw [Sig2.kc_subst hK] at d'
        exact .ex _ _ (he.kcW (ks' ++ Δ)) d'
  theorem FSubXW.kcW : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXW Δ n r fs → FSubXW Δ n (r.kc Δ) (fs.map fun p => (p.1, p.2.kc Δ))
    | _, _, _, _, .nil => .nil
    | Δ, _, r, _, .cons hl h g =>
        .cons (by rw [Row2.kc_lookup, hl]; rfl) (SubXW.kcW h) (FSubXW.kcW g)
end

/-! ## Cleaning only changes types -/

mutual
  theorem Sig2.kc_er : ∀ {Γ : Ctx2} (s : Sig2), (s.kc Γ).er = s.er
    | _, .val _ => rfl
    | _, .typ _ => rfl
    | _, .sig x => by simp [Sig2.kc, Sig2.er, ASig2.kc_er x]
    | _, .str r => by simp [Sig2.kc, Sig2.er, Row2.kc_er r]
    | _, .rcomp r => by simp [Sig2.kc, Sig2.er, Row2.kc_er r]
    | _, .fct ks s x => by simp [Sig2.kc, Sig2.er, Sig2.kc_er s, ASig2.kc_er x]
  theorem ASig2.kc_er : ∀ {Γ : Ctx2} (x : ASig2), (x.kc Γ).er = x.er
    | _, .ex ks s => by simp [ASig2.kc, ASig2.er, Sig2.kc_er s]
  theorem Row2.kc_er : ∀ {Γ : Ctx2} (r : Row2), (r.kc Γ).er = r.er
    | _, .nil => rfl
    | _, .cons _ s r => by simp [Row2.kc, Row2.er, Sig2.kc_er s, Row2.kc_er r]
    | _, .tail t => by simp [Row2.kc, Row2.er, Tail2.kc_er t]
  theorem Tail2.kc_er : ∀ {Γ : Ctx2} (t : Tail2), (t.kc Γ).er = t.er
    | _, .var _ => rfl
    | _, .nest r => by simp [Tail2.kc, Tail2.er, Row2.kc_er r]
end

theorem WitLv.kc {Δ Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2} (h : WitLv Δ ks rs) :
    WitLv Δ ks (fun i => (rs i).kc Γ) := h.er fun _ _ => Tail2.kc_er _

end RowModules
