import RowModules.CheckerRooted

/-!
# Exact subtyping depends on types only through equations (gap 3, step G3)

`Sig2.er` erases every type (to `int`), keeping the skeleton: records, labels, tails, binders.
Exact row witnesses are found on the skeleton (`rowWit_er`), and substitution commutes with
erasure (`Sig2.er_subst`). So two `SubXH` derivations between erase-equal signatures have the
same shape, and the second can be given the first one's height (`SubXH.reheight`). Elaboration
completeness uses this when the checker's solver picks other type witnesses than a derivation.
-/

namespace RowModules

mutual
  def Sig2.er : Sig2 → Sig2
    | .val _ => .val .int
    | .typ _ => .typ .int
    | .sig x => .sig x.er
    | .str r => .str r.er
    | .rcomp r => .rcomp r.er
    | .fct ks s x => .fct ks s.er x.er
  def ASig2.er : ASig2 → ASig2
    | .ex ks s => .ex ks s.er
  def Row2.er : Row2 → Row2
    | .nil => .nil
    | .cons l s r => .cons l s.er r.er
    | .tail t => .tail t.er
  def Tail2.er : Tail2 → Tail2
    | .var j => .var j
    | .nest r => .nest r.er
end

/-! ## Accessors -/

mutual
  theorem Row2.er_fields : ∀ r : Row2, r.er.fields = r.fields.map fun p => (p.1, p.2.er)
    | .nil => rfl
    | .cons l s r => by simp [Row2.er, Row2.fields, Row2.er_fields r]
    | .tail t => by simp [Row2.er, Row2.fields, Tail2.er_fields t]
  theorem Tail2.er_fields : ∀ t : Tail2, t.er.fields = t.fields.map fun p => (p.1, p.2.er)
    | .var _ => rfl
    | .nest r => by simp [Tail2.er, Tail2.fields, Row2.er_fields r]
end

mutual
  theorem Row2.er_tailVar : ∀ r : Row2, r.er.tailVar = r.tailVar
    | .nil => rfl
    | .cons _ _ r => by simp [Row2.er, Row2.tailVar, Row2.er_tailVar r]
    | .tail t => by simp [Row2.er, Row2.tailVar, Tail2.er_tailVar t]
  theorem Tail2.er_tailVar : ∀ t : Tail2, t.er.tailVar = t.tailVar
    | .var _ => rfl
    | .nest r => by simp [Tail2.er, Tail2.tailVar, Row2.er_tailVar r]
end

theorem Row2.er_labels (r : Row2) : r.er.labels = r.labels := by
  simp [Row2.labels, Row2.er_fields, Function.comp_def]

theorem List.lookup_map_snd_er : ∀ (fs : List (Label × Sig2)) (l : Label),
    (fs.map fun p => (p.1, p.2.er)).lookup l = (fs.lookup l).map Sig2.er
  | [], _ => rfl
  | (k, s) :: fs, l => by
      simp only [List.map_cons, List.lookup]
      split <;> simp [List.lookup_map_snd_er fs l]

theorem Row2.er_lookup (r : Row2) (l : Label) : r.er.lookup l = (r.lookup l).map Sig2.er := by
  simp only [Row2.lookup, Row2.er_fields, List.lookup_map_snd_er]

theorem Row2.er_tailLeB (r r' : Row2) : r.er.tailLeB r'.er = r.tailLeB r' := by
  simp [Row2.tailLeB, Row2.er_tailVar]

theorem Row2.ofFlat_er : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (Row2.ofFlat fs t).er = Row2.ofFlat (fs.map fun p => (p.1, p.2.er)) t
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp [Row2.ofFlat, Row2.er, Row2.ofFlat_er fs t]

theorem Sig2.lookupPath_er : ∀ (p : List Label) (s : Sig2),
    s.er.lookupPath p = (s.lookupPath p).map Sig2.er
  | [], _ => rfl
  | l :: p, .str r => by
      simp only [Sig2.er, Sig2.lookupPath, Row2.er_lookup]
      cases r.lookup l with
      | none => rfl
      | some s => exact Sig2.lookupPath_er p s
  | _ :: _, .val _ | _ :: _, .typ _ | _ :: _, .sig _ | _ :: _, .rcomp _
  | _ :: _, .fct _ _ _ => rfl

mutual
  theorem Sig2.pathsWhere_er {P : Sig2 → Bool} (hP : ∀ s, P s.er = P s) :
      ∀ s : Sig2, s.er.pathsWhere P = s.pathsWhere P
    | .str r => by
        simp only [Sig2.er, Sig2.pathsWhere]
        rw [show P (.str r.er) = P (.str r) from hP (.str r), Row2.pathsWhere_er hP r]
    | .val t => by
        simp only [Sig2.er, Sig2.pathsWhere]; rw [show P (.val .int) = P (.val t) from hP (.val t)]
    | .typ t => by
        simp only [Sig2.er, Sig2.pathsWhere]; rw [show P (.typ .int) = P (.typ t) from hP (.typ t)]
    | .sig x => by
        simp only [Sig2.er, Sig2.pathsWhere]; rw [show P (.sig x.er) = P (.sig x) from hP (.sig x)]
    | .rcomp r => by
        simp only [Sig2.er, Sig2.pathsWhere]
        rw [show P (.rcomp r.er) = P (.rcomp r) from hP (.rcomp r)]
    | .fct ks s x => by
        simp only [Sig2.er, Sig2.pathsWhere]
        rw [show P (.fct ks s.er x.er) = P (.fct ks s x) from hP (.fct ks s x)]
  theorem Row2.pathsWhere_er {P : Sig2 → Bool} (hP : ∀ s, P s.er = P s) :
      ∀ r : Row2, r.er.pathsWhere P = r.pathsWhere P
    | .nil => rfl
    | .cons l s r => by
        simp only [Row2.er, Row2.pathsWhere, Sig2.pathsWhere_er hP s, Row2.pathsWhere_er hP r]
    | .tail (.var _) => rfl
    | .tail (.nest r) => by
        simp only [Row2.er, Tail2.er, Row2.pathsWhere, Tail2.pathsWhere, Row2.pathsWhere_er hP r]
end

theorem Sig2.rowRoot_er (j : Nat) (s : Sig2) : s.er.rowRoot j = s.rowRoot j := by
  have h₁ : ∀ s : Sig2, Sig2.isCompOf j s.er = Sig2.isCompOf j s := by
    intro s; cases s <;> simp [Sig2.er, Sig2.isCompOf, Row2.er_tailVar]
  have h₂ : ∀ s : Sig2, Sig2.isTailOf j s.er = Sig2.isTailOf j s := by
    intro s; cases s <;> simp [Sig2.er, Sig2.isTailOf, Row2.er_tailVar]
  simp only [Sig2.rowRoot, Sig2.pathsWhere_er h₁, Sig2.pathsWhere_er h₂]

theorem Row2.rem_er (rs rt : Row2) : Row2.rem rs.er rt.er = (Row2.rem rs rt).map Tail2.er := by
  simp only [Row2.rem, Row2.er_labels]
  split
  · simp only [Option.map_some, Tail2.er, Row2.ofFlat_er, Row2.er_fields, Row2.er_tailVar,
      List.filter_map, Function.comp_def]
  · rfl

theorem rowWit_er (src tgt : Sig2) (j : Nat) :
    rowWit src.er tgt.er j = (rowWit src tgt j).map Tail2.er := by
  simp only [rowWit, Sig2.rowRoot_er]
  cases tgt.rowRoot j with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some, Sig2.lookupPath_er]
    cases tgt.lookupPath p with
    | none => rfl
    | some st =>
      cases src.lookupPath p with
      | none => simp
      | some ss =>
        simp only [Option.map_some, Option.bind_some]
        cases st <;> cases ss <;> simp [Sig2.er, Row2.rem_er]

/-! ## Renaming and substitution -/

mutual
  theorem Sig2.er_rename (f : Nat → Nat) : ∀ s : Sig2, (s.rename f).er = s.er.rename f
    | .val _ | .typ _ => by simp [Sig2.rename, Sig2.er, Ty.rename]
    | .sig x => by simp [Sig2.rename, Sig2.er, ASig2.er_rename f x]
    | .str r => by simp [Sig2.rename, Sig2.er, Row2.er_rename f r]
    | .rcomp r => by simp [Sig2.rename, Sig2.er, Row2.er_rename f r]
    | .fct ks s x => by
        simp [Sig2.rename, Sig2.er, Sig2.er_rename _ s, ASig2.er_rename _ x]
  theorem ASig2.er_rename (f : Nat → Nat) : ∀ x : ASig2, (x.rename f).er = x.er.rename f
    | .ex ks s => by simp [ASig2.rename, ASig2.er, Sig2.er_rename _ s]
  theorem Row2.er_rename (f : Nat → Nat) : ∀ r : Row2, (r.rename f).er = r.er.rename f
    | .nil => rfl
    | .cons l s r => by simp [Row2.rename, Row2.er, Sig2.er_rename f s, Row2.er_rename f r]
    | .tail t => by simp [Row2.rename, Row2.er, Tail2.er_rename f t]
  theorem Tail2.er_rename (f : Nat → Nat) : ∀ t : Tail2, (t.rename f).er = t.er.rename f
    | .var _ => rfl
    | .nest r => by simp [Tail2.rename, Tail2.er, Row2.er_rename f r]
end

/-- `τ` is `σ` erased on rows (types do not matter once erased). -/
def Subst2.ErOf (σ τ : Subst2) : Prop := ∀ j, τ.row j = (σ.row j).er

theorem Subst2.ErOf.lift {σ τ : Subst2} (h : σ.ErOf τ) (k : Nat) : (σ.lift k).ErOf (τ.lift k) := by
  intro j
  simp only [Subst2.lift]
  split
  · rfl
  · simp only [Tail2.shift, Tail2.er_rename, h (j - k)]

mutual
  theorem Sig2.er_subst {σ τ : Subst2} (h : σ.ErOf τ) : ∀ s : Sig2, (s.subst σ).er = s.er.subst τ
    | .val _ | .typ _ => by simp [Sig2.subst, Sig2.er, Ty.subst]
    | .sig x => by simp [Sig2.subst, Sig2.er, ASig2.er_subst h x]
    | .str r => by simp [Sig2.subst, Sig2.er, Row2.er_subst h r]
    | .rcomp r => by simp [Sig2.subst, Sig2.er, Row2.er_subst h r]
    | .fct ks s x => by
        simp [Sig2.subst, Sig2.er, Sig2.er_subst (h.lift _) s, ASig2.er_subst (h.lift _) x]
  theorem ASig2.er_subst {σ τ : Subst2} (h : σ.ErOf τ) : ∀ x : ASig2, (x.subst σ).er = x.er.subst τ
    | .ex ks s => by simp [ASig2.subst, ASig2.er, Sig2.er_subst (h.lift _) s]
  theorem Row2.er_subst {σ τ : Subst2} (h : σ.ErOf τ) : ∀ r : Row2, (r.subst σ).er = r.er.subst τ
    | .nil => rfl
    | .cons l s r => by simp [Row2.subst, Row2.er, Sig2.er_subst h s, Row2.er_subst h r]
    | .tail t => by simp [Row2.subst, Row2.er, Tail2.er_subst h t]
  theorem Tail2.er_subst {σ τ : Subst2} (h : σ.ErOf τ) : ∀ t : Tail2, (t.subst σ).er = t.er.subst τ
    | .var j => by simp [Tail2.subst, Tail2.er, h j]
    | .nest r => by simp [Tail2.subst, Tail2.er, Row2.er_subst h r]
end

/-! ## Levels do not depend on types -/

mutual
  theorem Sig2.LvLe_er {n : Nat} : ∀ {Γ : Ctx2} (s : Sig2), s.er.LvLe Γ n ↔ s.LvLe Γ n
    | _, .val _ => Iff.rfl
    | _, .typ _ => Iff.rfl
    | _, .sig x => ASig2.LvLe_er x
    | _, .str r => Row2.LvLe_er r
    | _, .rcomp r => Row2.LvLe_er r
    | _, .fct ks s x => by simp only [Sig2.er, Sig2.LvLe, Sig2.LvLe_er s, ASig2.LvLe_er x]
  theorem ASig2.LvLe_er {n : Nat} : ∀ {Γ : Ctx2} (x : ASig2), x.er.LvLe Γ n ↔ x.LvLe Γ n
    | _, .ex ks s => by simp only [ASig2.er, ASig2.LvLe, Sig2.LvLe_er s]
  theorem Row2.LvLe_er {n : Nat} : ∀ {Γ : Ctx2} (r : Row2), r.er.LvLe Γ n ↔ r.LvLe Γ n
    | _, .nil => Iff.rfl
    | _, .cons _ s r => by simp only [Row2.er, Row2.LvLe, Sig2.LvLe_er s, Row2.LvLe_er r]
    | _, .tail t => Tail2.LvLe_er t
  theorem Tail2.LvLe_er {n : Nat} : ∀ {Γ : Ctx2} (t : Tail2), t.er.LvLe Γ n ↔ t.LvLe Γ n
    | _, .var _ => Iff.rfl
    | _, .nest r => Row2.LvLe_er r
end

theorem WitLv.er {Γ : Ctx2} {ks : List Kind2} {rs rs' : Nat → Tail2} (h : WitLv Γ ks rs)
    (e : ∀ i < ks.length, (rs' i).er = (rs i).er) : WitLv Γ ks rs' := fun i hi K hk =>
  (Tail2.LvLe_er _).mp (e i hi ▸ (Tail2.LvLe_er _).mpr (h i hi K hk))

/-! ## Exact subtyping without kinding the type witnesses

`SubXW` is `SubXH` without the requirement that type witnesses be well-kinded: completeness of
the checker never uses it (the checker substitutes its own, well-kinded witnesses), and the
generator's derivations (`Match2GenExact.lean`) do not provide it at nested levels. Nor do they
respect the binders' levels: the relation that does is `SubXWT` (`SubXWT.lean`), and
`SubXWT.reheight` transfers levels to a generator's derivation. -/

def ExactWitsW (ks : List Kind2) (src tgt : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) (Δ : Ctx2) :
    Prop :=
  ∀ i (hi : i < ks.length), match ks[i] with
    | .ty => rs i = .nest .nil
    | .row L => rowWit src tgt i = some (rs i) ∧ ts i = .int ∧ (rs i).Fits Δ L.lacks

/-- Weak exact witnesses that respect the binders' levels. -/
structure ExactWitsWK (ks : List Kind2) (src tgt : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2)
    (Δ : Ctx2) : Prop where
  w : ExactWitsW ks src tgt ts rs Δ
  lv : WitLv Δ ks rs

mutual
  inductive SubXW : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | val {Δ n a} : SubXW Δ (n + 1) (.val a) (.val a)
    | typ {Δ n a} : SubXW Δ (n + 1) (.typ a) (.typ a)
    | str {Δ n r r'} : r.tailLeB r' = true → FSubXW Δ n r r'.fields →
        SubXW Δ (n + 1) (.str r) (.str r')
    | rcomp {Δ n r r'} : SubXW Δ n (.str r) (.str r') → SubXW Δ n (.str r') (.str r) →
        SubXW Δ (n + 1) (.rcomp r) (.rcomp r')
    | sig {Δ n x y} : ASubXW Δ n x y → ASubXW Δ n y x → SubXW Δ (n + 1) (.sig x) (.sig y)
    | fct {Δ n ks s x ks' s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsW ks s' s ts rs (ks' ++ Δ) →
        SubXW (ks' ++ Δ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubXW (ks' ++ Δ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubXW Δ (n + 1) (.fct ks s x) (.fct ks' s' x')
  inductive ASubXW : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Δ n ks s ks' s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsW ks' s s' ts rs (ks ++ Δ) →
        SubXW (ks ++ Δ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubXW Δ (n + 1) (.ex ks s) (.ex ks' s')
  inductive FSubXW : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Δ n r} : FSubXW Δ n r []
    | cons {Δ n r l s₁ s₂ fs} : r.lookup l = some s₁ → SubXW Δ n s₁ s₂ → FSubXW Δ n r fs →
        FSubXW Δ n r ((l, s₂) :: fs)
end

theorem ExactWits.weak {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (h : ExactWits Δ ks src tgt ts rs) : ExactWitsW ks src tgt ts rs Δ := by
  intro i hi
  have := h i hi
  cases hk : ks[i] with
  | ty => rw [hk] at this; exact this.2
  | row L => rw [hk] at this; exact this

mutual
  theorem SubXH.weak : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXH Δ n a b → SubXW Δ n a b
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | _, _, _, _, .str ht g => .str ht (FSubXH.weak g)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXH.weak h₁) (SubXH.weak h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXH.weak h₁) (ASubXH.weak h₂)
    | _, _, _, _, .fct ts rs hw d c => .fct ts rs hw.wits.weak (SubXH.weak d) (ASubXH.weak c)
  theorem ASubXH.weak : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXH Δ n x y → ASubXW Δ n x y
    | _, _, _, _, .ex ts rs hw d => .ex ts rs hw.wits.weak (SubXH.weak d)
  theorem FSubXH.weak : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Δ n r fs → FSubXW Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons hl (SubXH.weak h) (FSubXH.weak g)
end

mutual
  theorem SubXW.mono : ∀ {Δ : Ctx2} {n m : Nat} {a b : Sig2}, SubXW Δ n a b → n ≤ m →
      SubXW Δ m a b
    | _, _, m + 1, _, _, .val, _ => .val
    | _, _, m + 1, _, _, .typ, _ => .typ
    | _, _, m + 1, _, _, .str ht g, h => .str ht (FSubXW.mono g (by omega))
    | _, _, m + 1, _, _, .rcomp h₁ h₂, h => .rcomp (SubXW.mono h₁ (by omega)) (SubXW.mono h₂ (by omega))
    | _, _, m + 1, _, _, .sig h₁ h₂, h =>
        .sig (ASubXW.mono h₁ (by omega)) (ASubXW.mono h₂ (by omega))
    | _, _, m + 1, _, _, .fct ts rs hw d c, h =>
        .fct ts rs hw (SubXW.mono d (by omega)) (ASubXW.mono c (by omega))
    | _, _, 0, _, _, .val, h | _, _, 0, _, _, .typ, h | _, _, 0, _, _, .str _ _, h
    | _, _, 0, _, _, .rcomp _ _, h | _, _, 0, _, _, .sig _ _, h
    | _, _, 0, _, _, .fct _ _ _ _ _, h => by omega
  theorem ASubXW.mono : ∀ {Δ : Ctx2} {n m : Nat} {x y : ASig2}, ASubXW Δ n x y → n ≤ m →
      ASubXW Δ m x y
    | _, _, m + 1, _, _, .ex ts rs hw d, h => .ex ts rs hw (SubXW.mono d (by omega))
    | _, _, 0, _, _, .ex _ _ _ _, h => by omega
  theorem FSubXW.mono : ∀ {Δ : Ctx2} {n m : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXW Δ n r fs → n ≤ m → FSubXW Δ m r fs
    | _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, _, .cons hl h g, hle => .cons hl (SubXW.mono h hle) (FSubXW.mono g hle)
end

/-! ## Exact witnesses of erase-equal signatures -/

theorem ExactWitsW.er_agree {Δ Δ' : Ctx2} {ks : List Kind2} {src tgt src' tgt' : Sig2}
    {ts ts' : Nat → Ty} {rs rs' : Nat → Tail2} (h : ExactWitsW ks src tgt ts rs Δ)
    (h' : ExactWitsW ks src' tgt' ts' rs' Δ') (es : src'.er = src.er) (et : tgt'.er = tgt.er) :
    ∀ i < ks.length, (rs' i).er = (rs i).er := by
  intro i hi
  have a := h i hi
  have b := h' i hi
  cases hk : ks[i] with
  | ty => rw [hk] at a b; rw [a, b]
  | row L =>
    rw [hk] at a b
    have e₁ := rowWit_er src tgt i
    have e₂ := rowWit_er src' tgt' i
    rw [a.1, Option.map_some] at e₁
    rw [b.1, Option.map_some, es, et, e₁] at e₂
    exact (Option.some.inj e₂).symm

theorem inst_er_eq {k m : Nat} {ts ts' : Nat → Ty} {rs rs' : Nat → Tail2}
    (h : ∀ i < k, (rs' i).er = (rs i).er) {s s' : Sig2} (e : s'.er = s.er) :
    (s'.subst (Subst2.inst k m ts' rs')).er = (s.subst (Subst2.inst k m ts rs)).er := by
  let τ := Subst2.inst k m (fun _ => .int) (fun i => (rs i).er)
  have h₁ : (Subst2.inst k m ts rs).ErOf τ := fun j => by
    simp only [τ, Subst2.inst]; split <;> rfl
  have h₂ : (Subst2.inst k m ts' rs').ErOf τ := fun j => by
    simp only [τ, Subst2.inst]; split
    · rename_i hj; exact (h j hj).symm
    · rfl
  rw [Sig2.er_subst h₁, Sig2.er_subst h₂, e]

theorem inst_er_eqA {k m : Nat} {ts ts' : Nat → Ty} {rs rs' : Nat → Tail2}
    (h : ∀ i < k, (rs' i).er = (rs i).er) {x x' : ASig2} (e : x'.er = x.er) :
    (x'.subst (Subst2.inst k m ts' rs')).er = (x.subst (Subst2.inst k m ts rs)).er := by
  let τ := Subst2.inst k m (fun _ => .int) (fun i => (rs i).er)
  have h₁ : (Subst2.inst k m ts rs).ErOf τ := fun j => by
    simp only [τ, Subst2.inst]; split <;> rfl
  have h₂ : (Subst2.inst k m ts' rs').ErOf τ := fun j => by
    simp only [τ, Subst2.inst]; split
    · rename_i hj; exact (h j hj).symm
    · rfl
  rw [ASig2.er_subst h₁, ASig2.er_subst h₂, e]

theorem fields_er_eq {r r' : Row2} (e : r'.er = r.er) :
    r'.fields.map (fun p => (p.1, p.2.er)) = r.fields.map (fun p => (p.1, p.2.er)) := by
  rw [← Row2.er_fields, ← Row2.er_fields, e]

/-! ## Heights -/

mutual
  /-- **Heights depend only on the skeleton**: a derivation between erase-equal signatures can be
  given the height of another. -/
  theorem SubXW.reheight : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXW Δ n a b →
      ∀ {m : Nat} {a' b' : Sig2}, SubXW Δ m a' b' → a'.er = a.er → b'.er = b.er → SubXW Δ n a' b'
    | _, _, _, _, .val, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea
        exact .val
    | _, _, _, _, .typ, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea
        exact .typ
    | _, _, .str r, .str r', .str _ g, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea eb
        rename_i r₂ r₂' _ ht' g'
        exact .str ht' (FSubXW.reheight g g' ea (fields_er_eq eb))
    | _, _, .rcomp r, .rcomp r', .rcomp h₁ h₂, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea eb
        rename_i r₂ r₂' _ h₁' h₂'
        exact .rcomp (SubXW.reheight h₁ h₁' (by simp [Sig2.er, ea]) (by simp [Sig2.er, eb]))
          (SubXW.reheight h₂ h₂' (by simp [Sig2.er, eb]) (by simp [Sig2.er, ea]))
    | _, _, .sig x, .sig y, .sig h₁ h₂, _, _, _, d', ea, eb => by
        cases d' with
        | sig h₁' h₂' =>
          simp only [Sig2.er, Sig2.sig.injEq] at ea eb
          exact .sig (ASubXW.reheight h₁ h₁' ea eb) (ASubXW.reheight h₂ h₂' eb ea)
        | val => simp [Sig2.er] at ea
        | typ => simp [Sig2.er] at ea
        | str _ _ => simp [Sig2.er] at ea
        | rcomp _ _ => simp [Sig2.er] at ea
        | fct _ _ _ _ _ => simp [Sig2.er] at ea
    | _, _, .fct ks s x, .fct ks' s' x', .fct ts rs he d c, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea eb
        rename_i ks₂ s₂ x₂ ks₂' s₂' x₂' _ ts₂ rs₂ he₂ d₂ c₂
        obtain ⟨rfl, es, ex⟩ := ea
        obtain ⟨rfl, es', ex'⟩ := eb
        have ag := ExactWitsW.er_agree he he₂ es' es
        exact .fct ts₂ rs₂ he₂ (SubXW.reheight d d₂ es' (inst_er_eq ag es))
          (ASubXW.reheight c c₂ (inst_er_eqA ag ex) ex')
  theorem ASubXW.reheight : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXW Δ n x y →
      ∀ {m : Nat} {x' y' : ASig2}, ASubXW Δ m x' y' → x'.er = x.er → y'.er = y.er →
        ASubXW Δ n x' y'
    | _, _, .ex ks s, .ex ks' s', .ex ts rs he d, _, _, _, d', ea, eb => by
        cases d'
        rename_i ks₂ s₂ ks₂' s₂' _ ts₂ rs₂ he₂ d₂
        simp [ASig2.er] at ea eb
        obtain ⟨rfl, es⟩ := ea
        obtain ⟨rfl, es'⟩ := eb
        have ag := ExactWitsW.er_agree he he₂ es es'
        exact .ex ts₂ rs₂ he₂ (SubXW.reheight d d₂ es (inst_er_eq ag es'))
  theorem FSubXW.reheight : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXW Δ n r fs → ∀ {m : Nat} {r' : Row2} {fs' : List (Label × Sig2)}, FSubXW Δ m r' fs' →
        r'.er = r.er → fs'.map (fun p => (p.1, p.2.er)) = fs.map (fun p => (p.1, p.2.er)) →
        FSubXW Δ n r' fs'
    | _, _, _, _, .nil, _, _, _, d', _, ef => by
        cases d' with
        | nil => exact .nil
        | cons => simp at ef
    | _, _, r, _, .cons (l := l) (s₁ := s₁) hl h g, _, r', _, d', er, ef =>
        match d', ef with
        | .nil, ef => by simp at ef
        | .cons (l := l₂) (s₁ := s₁') hl' h' g', ef₀ => by
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at ef₀
          obtain ⟨⟨el, e₂⟩, ef₂⟩ := ef₀
          subst el
          have e₁ : s₁'.er = s₁.er := by
            have := Row2.er_lookup r' l₂
            rw [er, Row2.er_lookup, hl, hl'] at this
            exact (Option.some.inj this).symm
          exact .cons hl' (SubXW.reheight h h' e₁ e₂) (FSubXW.reheight g g' er ef₂)
end

end RowModules
