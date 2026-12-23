import RowModules.Match2GenSound
import RowModules.Join2Glb

/-!
# Completeness of matching with unrooted type variables, for exact rows (M2)

`matchG2` is complete for types, given exact rows (user decision 2026-12-16, option B): if
`∃ks. Σ ≤ ∃ks'. Σ'` holds with witnesses whose rows are, at every level, the exact remainders
(and whose types are well-kinded), then `matchG2` succeeds. The relation is `SubXH`: subtyping
with exact row witnesses and fields found by lookup.

`matchG2_complete` covers records, row components, functors, `∃` and `[= Ξ]` components.
For `[= Ξ]` (stage 2, `sig_complete`) the relation asks for equal normal forms, which follows from
mutual subtyping for well-formed signatures. `nf` commutes with the reading (`ASig2.nf_Jg`), so
the global normal forms are equal under it; the structural equations are then complete
(`ASig2.structEqs_complete`) for a globally injective variant of the row renaming (`dblR`), and
they transfer back to the assignment because renamings are cancellable.
-/

namespace RowModules

/-! ## The exact remainder commutes with row renamings -/

theorem List.lookup_map_val {β γ : Type} (g : β → γ) :
    ∀ (l : List (Label × β)) (v : Label), (l.map fun x => (x.1, g x.2)).lookup v = (l.lookup v).map g :=
  fun l v => lookup_map_snd (fun _ b => g b) l v

theorem Row2.lookup_subst_rowVar {σ : Subst2} (hσ : σ.RowVar) (r : Row2) (l : Label) :
    (r.subst σ).lookup l = (r.lookup l).map (·.subst σ) := by
  simp only [Row2.lookup, Row2.subst_fields]
  cases h : r.tailVar with
  | none => simp only [List.append_nil, List.lookup_map_val]
  | some j =>
    obtain ⟨m, e⟩ := hσ j
    simp only [e, Tail2.fields, List.append_nil, List.lookup_map_val]

theorem Sig2.lookupPath_subst_rowVar {σ : Subst2} (hσ : σ.RowVar) :
    ∀ (p : List Label) (s : Sig2), (s.subst σ).lookupPath p = (s.lookupPath p).map (·.subst σ)
  | [], _ => rfl
  | l :: p, .str r => by
      simp only [Sig2.subst, Sig2.lookupPath, Row2.lookup_subst_rowVar hσ]
      cases r.lookup l with
      | none => rfl
      | some s => exact Sig2.lookupPath_subst_rowVar hσ p s
  | _ :: _, .val _ | _ :: _, .typ _ | _ :: _, .sig _ | _ :: _, .rcomp _
  | _ :: _, .fct _ _ _ => rfl

theorem Row2.labels_subst_rowVar {σ : Subst2} (hσ : σ.RowVar) (r : Row2) :
    (r.subst σ).labels = r.labels := by
  simp only [Row2.labels, Row2.subst_fields]
  cases h : r.tailVar with
  | none => simp
  | some j => obtain ⟨m, e⟩ := hσ j; simp [e, Tail2.fields]

theorem Row2.tailVar_subst_rowVar {σ : Subst2} (hσ : σ.RowVar) (r : Row2) :
    (r.subst σ).tailVar = r.tailVar.bind fun j => (σ.row j).tailVar := Row2.subst_tailVar σ r

theorem Row2.rem_subst_rowVar {σ σ' : Subst2} (hσ : σ.RowVar) (hσ' : σ'.RowVar) (rs rt : Row2) :
    Row2.rem (rs.subst σ) (rt.subst σ') = (Row2.rem rs rt).map (·.subst σ) := by
  simp only [Row2.rem, Row2.labels_subst_rowVar hσ, Row2.labels_subst_rowVar hσ']
  split
  · simp only [Option.map_some, Tail2.subst, Option.some.injEq, Tail2.nest.injEq]
    rw [Row2.ofFlat_subst_rowVar hσ, Row2.subst_fields, Row2.tailVar_subst_rowVar hσ]
    cases h : rs.tailVar with
    | none => simp only [List.append_nil, List.filter_map]; rfl
    | some j =>
      obtain ⟨m, e⟩ := hσ j
      simp only [e, Tail2.fields, List.append_nil, List.filter_map]; rfl
  · rfl

-- Paths where a predicate holds, under a substitution that relabels the predicate.
mutual
  theorem Sig2.pathsWhere_subst {σ : Subst2} (hσ : σ.RowVar) {P P' : Sig2 → Bool}
      (hP : ∀ s, P' (s.subst σ) = P s) : ∀ s : Sig2, (s.subst σ).pathsWhere P' = s.pathsWhere P
    | .str r => by
        have := hP (.str r)
        simp only [Sig2.subst] at this
        simp only [Sig2.subst, Sig2.pathsWhere, this, Row2.pathsWhere_subst hσ hP r]
    | .val t => by have := hP (.val t); simp only [Sig2.subst] at this ⊢; simp [Sig2.pathsWhere, this]
    | .typ t => by have := hP (.typ t); simp only [Sig2.subst] at this ⊢; simp [Sig2.pathsWhere, this]
    | .sig x => by have := hP (.sig x); simp only [Sig2.subst] at this ⊢; simp [Sig2.pathsWhere, this]
    | .rcomp r => by have := hP (.rcomp r); simp only [Sig2.subst] at this ⊢; simp [Sig2.pathsWhere, this]
    | .fct ks s x => by
        have := hP (.fct ks s x); simp only [Sig2.subst] at this ⊢; simp [Sig2.pathsWhere, this]
  theorem Row2.pathsWhere_subst {σ : Subst2} (hσ : σ.RowVar) {P P' : Sig2 → Bool}
      (hP : ∀ s, P' (s.subst σ) = P s) : ∀ r : Row2, (r.subst σ).pathsWhere P' = r.pathsWhere P
    | .nil => rfl
    | .cons l s r => by
        simp only [Row2.subst, Row2.pathsWhere, Sig2.pathsWhere_subst hσ hP s,
          Row2.pathsWhere_subst hσ hP r]
    | .tail (.var j) => by
        obtain ⟨m, e⟩ := hσ j
        simp [Row2.subst, Tail2.subst, e, Row2.pathsWhere, Tail2.pathsWhere]
    | .tail (.nest r) => by
        simp only [Row2.subst, Tail2.subst, Row2.pathsWhere, Tail2.pathsWhere]
        exact Row2.pathsWhere_subst hσ hP r
end

/-- A row renaming that hits `j` exactly at `j` keeps `j`'s root. -/
theorem Sig2.rowRoot_subst {σ : Subst2} (hσ : σ.RowVar) {j : Nat}
    (hj : ∀ k, (σ.row k).tailVar = some j ↔ k = j) (s : Sig2) :
    (s.subst σ).rowRoot j = s.rowRoot j := by
  have key : ∀ (r : Row2), ((r.subst σ).tailVar == some j) = (r.tailVar == some j) := fun r => by
    rw [Row2.tailVar_subst_rowVar hσ]
    cases h : r.tailVar with
    | none => rfl
    | some k =>
      simp only [Option.bind_some]
      by_cases e : k = j
      · subst e; simp [(hj k).mpr rfl]
      · have h₁ : (σ.row k).tailVar ≠ some j := fun h' => e ((hj k).mp h')
        have h₂ : ((σ.row k).tailVar == some j) = false := by simpa using h₁
        rw [h₂]; simp [e]
  have pc : ∀ s : Sig2, Sig2.isCompOf j (s.subst σ) = Sig2.isCompOf j s := fun s => by
    cases s <;> simp only [Sig2.subst, Sig2.isCompOf]; exact key _
  have pt : ∀ s : Sig2, Sig2.isTailOf j (s.subst σ) = Sig2.isTailOf j s := fun s => by
    cases s <;> simp only [Sig2.subst, Sig2.isTailOf]; exact key _
  simp only [Sig2.rowRoot, Sig2.pathsWhere_subst hσ pc, Sig2.pathsWhere_subst hσ pt]

/-- **The exact remainder commutes with row renamings**: of the source, and (keeping the
witness's own variable) of the target. -/
theorem rowWit_subst_rowVar {σ τ : Subst2} (hσ : σ.RowVar) (hτ : τ.RowVar) {i : Nat}
    (hi : ∀ k, (τ.row k).tailVar = some i ↔ k = i) (src tgt : Sig2) :
    rowWit (src.subst σ) (tgt.subst τ) i = (rowWit src tgt i).map (·.subst σ) := by
  simp only [rowWit, Option.bind_eq_bind, Sig2.rowRoot_subst hτ hi]
  cases tgt.rowRoot i with
  | none => rfl
  | some p =>
    simp only [Option.bind_some, Sig2.lookupPath_subst_rowVar hτ, Sig2.lookupPath_subst_rowVar hσ]
    cases tgt.lookupPath p with
    | none => rfl
    | some st =>
      cases src.lookupPath p with
      | none => simp
      | some ss =>
        simp only [Option.map_some, Option.bind_some]
        cases st <;> cases ss <;> simp only [Sig2.subst] <;>
          first | rfl | exact Row2.rem_subst_rowVar hσ hτ _ _


/-! ## Subtyping with exact rows -/

/-- Witnesses for the binders `ks` (under Δ) are exact: well-kinded types, exact remainders for
rows (fitting their constraints), and placeholders at the other kind. -/
def ExactWits (Δ : Ctx2) (ks : List Kind2) (src tgt : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) :
    Prop :=
  ∀ i (hi : i < ks.length), match ks[i] with
    | .ty => (ts i).WK Δ ∧ rs i = .nest .nil
    | .row L => rowWit src tgt i = some (rs i) ∧ ts i = .int ∧ (rs i).Fits Δ L.lacks

/-- Exact witnesses for subtyping: they also respect the binders' levels. Application asks for
`ExactWits` only. -/
structure ExactWitsK (Δ : Ctx2) (ks : List Kind2) (src tgt : Sig2) (ts : Nat → Ty)
    (rs : Nat → Tail2) : Prop where
  wits : ExactWits Δ ks src tgt ts rs
  lv : WitLv Δ ks rs

mutual
  /-- `Δ ⊢ Σ ≤ Σ'` with exact row witnesses at every level and fields found by lookup; height at
  most `n`. Stage 1: no `[= Ξ]` components. -/
  inductive SubXH : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | val {Δ n a} : SubXH Δ (n + 1) (.val a) (.val a)
    | typ {Δ n a} : SubXH Δ (n + 1) (.typ a) (.typ a)
    | str {Δ n r r'} : r.tailLeB r' = true → FSubXH Δ n r r'.fields →
        SubXH Δ (n + 1) (.str r) (.str r')
    | rcomp {Δ n r r'} : SubXH Δ n (.str r) (.str r') → SubXH Δ n (.str r') (.str r) →
        SubXH Δ (n + 1) (.rcomp r) (.rcomp r')
    /-- `[= Ξ]`: mutual subtyping, with equal normal forms (which follows for well-formed
    signatures, `ASig2.nf_canonical`). -/
    | sig {Δ n x y} : ASubXH Δ n x y → ASubXH Δ n y x → SubXH Δ (n + 1) (.sig x) (.sig y)
    | fct {Δ n ks s x ks' s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsK (ks' ++ Δ) ks s' s ts rs →
        SubXH (ks' ++ Δ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubXH (ks' ++ Δ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubXH Δ (n + 1) (.fct ks s x) (.fct ks' s' x')
  inductive ASubXH : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Δ n ks s ks' s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsK (ks ++ Δ) ks' s s' ts rs →
        SubXH (ks ++ Δ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubXH Δ (n + 1) (.ex ks s) (.ex ks' s')
  inductive FSubXH : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Δ n r} : FSubXH Δ n r []
    | cons {Δ n r l s₁ s₂ fs} : r.lookup l = some s₁ → SubXH Δ n s₁ s₂ → FSubXH Δ n r fs →
        FSubXH Δ n r ((l, s₂) :: fs)
end

theorem ExactWits.fits {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (h : ExactWits Δ ks src tgt ts rs) : WitLacks Δ ks rs := by
  intro i hi L hk
  have := h i hi
  rw [hk] at this
  exact this.2.2

theorem ExactWitsK.fits {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (h : ExactWitsK Δ ks src tgt ts rs) : WitFits Δ ks rs :=
  fun i hi L hk => ⟨h.wits.fits i hi L hk, h.lv i hi L hk⟩

mutual
  /-- Exact-row subtyping is subtyping. -/
  theorem SubXH.sub : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXH Δ n a b → SubH Δ n a b
    | _, _, _, _, .val => .refl
    | _, _, _, _, .typ => .refl
    | _, _, _, _, .str ht g => .str (FSubXH.sub g) (Row2.tailLeB_sound ht)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXH.sub h₁) (SubXH.sub h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXH.sub h₁) (ASubXH.sub h₂)
    | _, _, _, _, .fct ts rs hw d c => .fct ts rs hw.fits (SubXH.sub d) (ASubXH.sub c)
  theorem ASubXH.sub : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXH Δ n x y → ASubH Δ n x y
    | _, _, _, _, .ex ts rs hw d => .ex ts rs hw.fits (SubXH.sub d)
  theorem FSubXH.sub : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Δ n r fs → FSubH Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons (List.mem_of_lookup hl) (SubXH.sub h) (FSubXH.sub g)
end

/-! ## Inversion -/

theorem SubXH.inv {Δ : Ctx2} {n : Nat} {a b : Sig2} (h : SubXH Δ n a b) :
    ∃ m, n = m + 1 ∧ (
      (∃ t, a = .val t ∧ b = .val t) ∨ (∃ t, a = .typ t ∧ b = .typ t) ∨
      (∃ r r', a = .str r ∧ b = .str r' ∧ r.tailLeB r' = true ∧ FSubXH Δ m r r'.fields) ∨
      (∃ r r', a = .rcomp r ∧ b = .rcomp r' ∧ SubXH Δ m (.str r) (.str r') ∧
        SubXH Δ m (.str r') (.str r)) ∨
      (∃ ks s x ks' s' x' ts rs, a = .fct ks s x ∧ b = .fct ks' s' x' ∧
        ExactWits (ks' ++ Δ) ks s' s ts rs ∧
        SubXH (ks' ++ Δ) m s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
        ASubXH (ks' ++ Δ) m (x.subst (Subst2.inst ks.length ks'.length ts rs)) x') ∨
      (∃ x y, a = .sig x ∧ b = .sig y)) := by
  cases h with
  | val => exact ⟨_, rfl, .inl ⟨_, rfl, rfl⟩⟩
  | typ => exact ⟨_, rfl, .inr (.inl ⟨_, rfl, rfl⟩)⟩
  | str ht g => exact ⟨_, rfl, .inr (.inr (.inl ⟨_, _, rfl, rfl, ht, g⟩))⟩
  | rcomp h₁ h₂ => exact ⟨_, rfl, .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, h₁, h₂⟩)))⟩
  | fct ts rs hw d c =>
    exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, ts, rs, rfl, rfl, hw.wits, d, c⟩))))⟩
  | sig _ _ => exact ⟨_, rfl, .inr (.inr (.inr (.inr (.inr ⟨_, _, rfl, rfl⟩))))⟩

theorem ASubXH.inv {Δ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2}
    (h : ASubXH Δ n (.ex ks s) (.ex ks' s')) :
    ∃ m ts rs, n = m + 1 ∧ ExactWits (ks ++ Δ) ks' s s' ts rs ∧
      SubXH (ks ++ Δ) m s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) := by
  cases h with
  | ex ts rs hw d => exact ⟨_, ts, rs, rfl, hw.wits, d⟩


/-- `Δ ⊢ Ξ ≤ Ξ'` with exact outer witnesses that need not respect the binders' levels: the
problem of functor application, which does not check them. -/
def ASubXA (Δ : Ctx2) (n : Nat) : ASig2 → ASig2 → Prop
  | .ex ks s, .ex ks' s' => ∃ m ts rs, n = m + 1 ∧ ExactWits (ks ++ Δ) ks' s s' ts rs ∧
      SubXH (ks ++ Δ) m s (s'.subst (Subst2.inst ks'.length ks.length ts rs))

theorem ASubXH.app {Δ : Ctx2} {n : Nat} : ∀ {x y : ASig2}, ASubXH Δ n x y → ASubXA Δ n x y
  | .ex _ _, .ex _ _, h => h.inv

/-! ## Invariants -/

/-- The state and the assignment ρg of its flexible slots: flexible slots even and below the
counter; ρg fixes the rest; each slot's value mentions only its scope; the equations hold and
mention only existing ids. -/
structure SPt (st : G2) (ρg : Subst) : Prop where
  bound : ∀ x ∈ st.flex, x.1 % 2 = 0 ∧ x.1 < 2 * st.next
  fixr : ∀ g, (∀ x ∈ st.flex, x.1 ≠ g) → ρg g = .var g
  flexok : ∀ x ∈ st.flex, ∀ h ∈ (ρg x.1).fvs, h % 2 = 1 ∨ h ∈ x.2
  eqs : ∀ e ∈ st.eqs, e.1.subst ρg = e.2.subst ρg
  eqb : ∀ e ∈ st.eqs, ∀ h, h ∈ e.1.fvs ∨ h ∈ e.2.fvs → h % 2 = 1 ∨ h < 2 * st.next

/-- The scope: constants older than the counter and not flexible; the renaming R into Δ keeps
kinds, is injective on rigid ids in scope, and U picks preimages of Δ's variables. -/
structure ScPt (Γ : Ctx2) (sc : Scope) (st : G2) (Δ : Ctx2) (R U : Nat → Nat) : Prop where
  scb : ∀ x ∈ sc, x.1 % 2 = 0 ∧ x.1 < 2 * st.next ∧ ∀ y ∈ st.flex, y.1 ≠ x.1
  kinds : ∀ g, Allowed sc g → kindOfG Γ sc g = Δ[R g]?
  inj : ∀ g h, Allowed sc g → Allowed sc h → R g = R h → g = h
  surj : ∀ v < Δ.length, Allowed sc (U v) ∧ R (U v) = v

/-- Ids that exist at `st`. -/
def BndG (st : G2) (l : List Nat) : Prop := ∀ g ∈ l, g % 2 = 1 ∨ g < 2 * st.next

/-- ρ' agrees with ρ on the ids existing at `st`. -/
def AgreeG (st : G2) (ρ ρ' : Subst) : Prop := ∀ g, g % 2 = 1 ∨ g < 2 * st.next → ρ' g = ρ g

theorem AgreeG.refl (st : G2) (ρ : Subst) : AgreeG st ρ ρ := fun _ _ => rfl

theorem AgreeG.trans {st st' : G2} {ρ ρ' ρ'' : Subst} (h : AgreeG st ρ ρ') (h' : AgreeG st' ρ' ρ'')
    (hn : st.next ≤ st'.next) : AgreeG st ρ ρ'' := fun g hg =>
  (h' g (by omega)).trans (h g hg)

theorem BndG.mono {st st' : G2} (hn : st.next ≤ st'.next) {l : List Nat} (h : BndG st l) : BndG st' l :=
  fun g hg => by have := h g hg; omega

theorem SPt.fin {st : G2} {ρg : Subst} (h : SPt st ρg) : Fin2 st ρg :=
  ⟨h.eqs, h.fixr, h.flexok, fun x hx => (h.bound x hx).1⟩

theorem ScPt.ptF {Γ : Ctx2} {sc : Scope} {st F : G2} {Δ : Ctx2} {R U : Nat → Nat} {ρg : Subst}
    (hs : SPt st ρg) (h : ScPt Γ sc st Δ R U) (he : G2.Ext st F) : Pt Γ F sc st Δ R := by
  refine ⟨he, fun x hx => (hs.bound x hx).2, h.scb, fun g K hK => ?_⟩
  have hA : Allowed sc g := by
    simp only [kindOfG] at hK
    split at hK
    · exact .inl (by omega)
    · obtain ⟨y, hy, e⟩ : ∃ y ∈ sc, y.1 = g := by
        have hm := List.mem_of_lookup hK
        exact ⟨_, hm, rfl⟩
      exact .inr (List.mem_map.mpr ⟨y, hy, e⟩)
  rw [← h.kinds g hA]; exact hK

theorem ScPt.pt {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat} {ρg : Subst}
    (hs : SPt st ρg) (h : ScPt Γ sc st Δ R U) : Pt Γ st sc st Δ R := h.ptF hs (.refl _)

/-- An agreeing assignment reads the same on existing ids. -/
theorem Jg_agree_ty {R : Nat → Nat} {ρ ρ' : Subst} {st : G2} (h : AgreeG st ρ ρ') {g : Nat}
    (hg : g % 2 = 1 ∨ g < 2 * st.next) : (Jg R ρ').ty g = (Jg R ρ).ty g := by
  simp only [Jg_ty, h g hg]

theorem Sig2.subst_Jg_agree {R : Nat → Nat} {ρ ρ' : Subst} {st : G2} (h : AgreeG st ρ ρ') (s : Sig2)
    (hb : BndG st s.tyFv) : s.subst (Jg R ρ') = s.subst (Jg R ρ) :=
  Sig2.subst_ext_fv s (fun j hj => Jg_agree_ty h (hb j hj)) (fun _ _ => rfl)

theorem ASig2.subst_Jg_agree {R : Nat → Nat} {ρ ρ' : Subst} {st : G2} (h : AgreeG st ρ ρ') (x : ASig2)
    (hb : BndG st x.tyFv) : x.subst (Jg R ρ') = x.subst (Jg R ρ) :=
  ASig2.subst_ext_fv x (fun j hj => Jg_agree_ty h (hb j hj)) (fun _ _ => rfl)


theorem TyOkG.agree {ρ ρ' : Subst} {sc : Scope} {st : G2} (h : AgreeG st ρ ρ') {l : List Nat}
    (hb : BndG st l) (ht : TyOkG ρ sc l) : TyOkG ρ' sc l := fun g hg => by
  rw [h g (hb g hg)]; exact ht g hg

theorem Jg_rowVar (R : Nat → Nat) (ρ : Subst) : (Jg R ρ).RowVar := fun j => ⟨R j, rfl⟩


/-! ## The generator's checks succeed -/

theorem fitsG_complete {Γ Δ : Ctx2} {sc : Scope} {R : Nat → Nat} {ρ : Subst} {w : Tail2}
    {L : List Label} (h : (w.subst (Jg R ρ)).Fits Δ L)
    (hk : ∀ g, Allowed sc g → kindOfG Γ sc g = Δ[R g]?) (hr : ∀ g ∈ w.rowFv, Allowed sc g) :
    fitsG Γ sc w L = true := by
  have hl := Tail2.subst_rowRen_labels (Jg_rowRen R ρ) w
  have ht := Tail2.subst_rowRen_tailVar (Jg_rowRen R ρ) w
  obtain ⟨nd, nb, dis, tl⟩ := h
  rw [hl] at nd nb dis
  simp only [fitsG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨nd, nb⟩, fun l hl' => by simpa using dis l hl'⟩, ?_⟩
  cases hw : w.tailVar with
  | none => rfl
  | some k =>
    have hk' := Tail2.tailVar_rowFv w k hw
    obtain ⟨l₁, l₂⟩ := tl (R k) (by rw [ht, hw]; rfl)
    rw [hl] at l₂
    have lk : ∀ L', Δ.Lacks (R k) L' → lacksG Γ sc k L' = true := fun L' ⟨L'', h₁, h₂⟩ => by
      simp only [lacksG, hk k (hr k hk'), h₁]
      exact List.all_eq_true.mpr fun l hl => by simpa using h₂ l hl
    simp only [Bool.and_eq_true]
    exact ⟨lk L l₁, lk _ l₂⟩

theorem List.mapM_isSome {α β : Type} (g : α → Option β) :
    ∀ l : List α, (∀ x ∈ l, (g x).isSome) → ∃ ys, l.mapM g = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
      obtain ⟨ys, hys⟩ := List.mapM_isSome g l fun z hz => h z (List.mem_cons_of_mem _ hz)
      exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem G2.wits_complete {Γ : Ctx2} {st : G2} {sc : Scope} {ks : List Kind2} {src tgt : Sig2}
    (h : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
      ∃ w, rowWit src tgt i = some w ∧ fitsG Γ sc w L.lacks = true) :
    ∃ st' σw, st.wits Γ sc ks src tgt = some (st', σw) := by
  obtain ⟨rsL, hrs⟩ := List.mapM_isSome (fun i =>
    match (ks[i]? : Option Kind2) with
    | some (.row L) => (rowWit src tgt i).bind fun w => if fitsG Γ sc w L.lacks = true then some w else none
    | _ => some (.nest .nil)) (List.range ks.length) (by
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [List.getElem?_eq_getElem hi']
      cases hk : ks[i] with
      | ty => rfl
      | row L =>
        obtain ⟨w, hw, hf⟩ := h i hi' L hk
        simp [hw, hf])
  have : (st.wits Γ sc ks src tgt).isSome := by
    simp only [G2.wits, Option.bind_eq_bind]
    generalize hX : (List.mapM (m := Option) _ (List.range ks.length) : Option (List Tail2)) = X
    have : X = some rsL := by rw [← hX]; exact hrs
    subst this; rfl
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp this
  exact ⟨a, b, hab⟩

/-! ## The invariants at a binder -/

theorem consts_lookup (b : Nat) (ks : List Kind2) (g : Nat) :
    (ks.mapIdx fun i k => (gSlot (b + i), k)).lookup g =
      if h : g % 2 = 0 ∧ 2 * b ≤ g ∧ g < 2 * (b + ks.length) then some ks[g / 2 - b] else none := by
  split
  · rename_i h
    have hm : (g, ks[g / 2 - b]) ∈ ks.mapIdx fun i k => (gSlot (b + i), k) := by
      rw [List.mem_mapIdx]; exact ⟨g / 2 - b, by omega, by simp only [gSlot]; congr 1; omega⟩
    cases hl : (ks.mapIdx fun i k => (gSlot (b + i), k)).lookup g with
    | none => exact absurd hm (List.lookup_none_not_mem hl)
    | some K =>
      have hm' := List.mem_of_lookup hl
      rw [List.mem_mapIdx] at hm'
      obtain ⟨j, hj, e⟩ := hm'
      simp only [Prod.mk.injEq, gSlot] at e
      obtain ⟨e₁, rfl⟩ := e
      congr 2; omega
  · rename_i h
    cases hl : (ks.mapIdx fun i k => (gSlot (b + i), k)).lookup g with
    | none => rfl
    | some K =>
      have hm := List.mem_of_lookup hl
      rw [List.mem_mapIdx] at hm
      obtain ⟨i, hi, e⟩ := hm
      simp only [Prod.mk.injEq, gSlot] at e
      omega


theorem ScPt.mono {Γ : Ctx2} {sc : Scope} {st st' : G2} {Δ : Ctx2} {R U : Nat → Nat}
    (h : ScPt Γ sc st Δ R U) (he : G2.Ext st st') : ScPt Γ sc st' Δ R U := by
  refine ⟨fun x hx => ?_, h.kinds, h.inj, h.surj⟩
  obtain ⟨a, b, c⟩ := h.scb x hx
  refine ⟨a, by have := he.next; omega, fun y hy e => ?_⟩
  rcases he.fresh y hy with h₀ | ⟨h₀, -⟩
  · exact c y h₀ e
  · omega

/-- Preimages under the extended renaming: the new constants, then the old preimages. -/
def extU (U : Nat → Nat) (b n : Nat) (v : Nat) : Nat := if v < n then gSlot (b + v) else U (v - n)

theorem kindOfG_cons {Γ : Ctx2} {sc : Scope} {b : Nat} {ks : List Kind2} {g : Nat}
    (h : ¬ (g % 2 = 0 ∧ 2 * b ≤ g ∧ g < 2 * (b + ks.length))) :
    kindOfG Γ (ks.mapIdx (fun i k => (gSlot (b + i), k)) ++ sc) g = kindOfG Γ sc g := by
  simp only [kindOfG]
  split
  · rfl
  · rw [List.lookup_append, consts_lookup, dif_neg h]; rfl

theorem ScPt.step' {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat}
    (h : ScPt Γ sc st Δ R U) {ρg : Subst} (hs : SPt st ρg) {ks : List Kind2} {st₂ : G2}
    (hscb : ∀ x ∈ (st.consts ks).1 ++ sc, x.1 % 2 = 0 ∧ x.1 < 2 * st₂.next ∧
      ∀ y ∈ st₂.flex, y.1 ≠ x.1) :
    ScPt Γ ((st.consts ks).1 ++ sc) st₂ (ks ++ Δ) (extR R st.next ks.length)
      (extU U st.next ks.length) := by
  have old : ∀ g, Allowed sc g → g % 2 = 1 ∨ g < 2 * st.next := fun g hg => (h.pt hs).allowed_lt hg
  have mem_new : ∀ i < ks.length, gSlot (st.next + i) ∈ ((st.consts ks).1 ++ sc).map Prod.fst :=
    fun i hi => List.mem_map.mpr ⟨_, List.mem_append_left _ (by
      rw [G2.consts_scope, List.mem_mapIdx]; exact ⟨i, hi, rfl⟩), rfl⟩
  -- an id allowed in the extended scope is a new constant or an old one
  have cases' : ∀ g, Allowed ((st.consts ks).1 ++ sc) g →
      (∃ i < ks.length, g = gSlot (st.next + i)) ∨ (Allowed sc g ∧ (g % 2 = 1 ∨ g < 2 * st.next)) := by
    intro g hg
    rcases hg with hg | hg
    · exact .inr ⟨.inl hg, .inl hg⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      rcases List.mem_append.mp hy with hy | hy
      · rw [G2.consts_scope] at hy
        obtain ⟨i, hi, rfl⟩ := mem_consts hy
        exact .inl ⟨i, hi, rfl⟩
      · have hA : Allowed sc y.1 := .inr (List.mem_map.mpr ⟨y, hy, rfl⟩)
        exact .inr ⟨hA, old _ hA⟩
  refine ⟨hscb, fun g hg => ?_, fun g g' hg hg' e => ?_, fun v hv => ?_⟩
  · rcases cases' g hg with ⟨i, hi, rfl⟩ | ⟨hA, ho⟩
    · rw [extR_slot _ _ _ i hi, List.getElem?_append_left hi, G2.consts_scope]
      unfold kindOfG
      rw [if_neg (by simp only [gSlot]; omega), List.lookup_append, consts_lookup,
        dif_pos (by simp only [gSlot]; omega)]
      simp only [Option.some_or, List.getElem?_eq_getElem hi, Option.some.injEq]
      congr 1; simp only [gSlot]; omega
    · rw [extR_old ho, List.getElem?_append_right (by omega), Nat.add_sub_cancel, G2.consts_scope,
        kindOfG_cons (by omega)]
      exact h.kinds g hA
  · rcases cases' g hg with ⟨i, hi, rfl⟩ | ⟨hA, ho⟩ <;>
      rcases cases' g' hg' with ⟨i', hi', rfl⟩ | ⟨hA', ho'⟩
    · rw [extR_slot _ _ _ i hi, extR_slot _ _ _ i' hi'] at e; subst e; rfl
    · rw [extR_slot _ _ _ i hi, extR_old ho'] at e; omega
    · rw [extR_old ho, extR_slot _ _ _ i' hi'] at e; omega
    · rw [extR_old ho, extR_old ho'] at e
      exact h.inj g g' hA hA' (by omega)
  · simp only [List.length_append] at hv
    by_cases hvn : v < ks.length
    · simp only [extU, hvn, ite_true]
      exact ⟨.inr (mem_new v hvn), extR_slot _ _ _ v hvn⟩
    · simp only [extU, hvn, ite_false]
      obtain ⟨hA, hR⟩ := h.surj (v - ks.length) (by omega)
      refine ⟨hA.mono fun x hx => List.mem_append_right _ hx, ?_⟩
      rw [extR_old (old _ hA), hR]; omega

theorem ScPt.step {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat}
    (h : ScPt Γ sc st Δ R U) {ρg : Subst} (hs : SPt st ρg) {ks ks₂ : List Kind2} {src tgt : Sig2}
    {st₂ : G2} {σw : Subst2}
    (hw : (st.consts ks).2.1.wits Γ ((st.consts ks).1 ++ sc) ks₂ src tgt = some (st₂, σw)) :
    ScPt Γ ((st.consts ks).1 ++ sc) st₂ (ks ++ Δ) (extR R st.next ks.length)
      (extU U st.next ks.length) :=
  h.step' hs ((h.ptF hs ((G2.consts_ext st ks).trans (G2.wits_ext hw))).step hw (.refl _)).scb

/-- At the state right after the constants are allocated. -/
theorem ScPt.step₁ {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat}
    (h : ScPt Γ sc st Δ R U) {ρg : Subst} (hs : SPt st ρg) (ks : List Kind2) :
    ScPt Γ ((st.consts ks).1 ++ sc) (st.consts ks).2.1 (ks ++ Δ) (extR R st.next ks.length)
      (extU U st.next ks.length) := by
  refine h.step' hs fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · rw [G2.consts_scope] at hx
    obtain ⟨i, hi, rfl⟩ := mem_consts hx
    refine ⟨by simp [gSlot], by simp only [G2.consts_next, gSlot]; omega, fun y hy e => ?_⟩
    rw [G2.consts_flex] at hy
    have := (hs.bound y hy).2; simp only [gSlot] at e; omega
  · obtain ⟨a, b, c⟩ := h.scb x hx
    exact ⟨a, by simp only [G2.consts_next]; omega, fun y hy => c y (by rwa [G2.consts_flex] at hy)⟩

/-- The assignment extended with the declarative type witnesses at the new flexible slots. -/
def updT (ρ : Subst) (b : Nat) (ks : List Kind2) (w : Nat → Ty) : Subst := fun g =>
  if g % 2 = 0 ∧ 2 * b ≤ g ∧ g < 2 * (b + ks.length) ∧ ks[g / 2 - b]? = some .ty then w (g / 2 - b)
  else ρ g

theorem updT_slot (ρ : Subst) (b : Nat) (ks : List Kind2) (w : Nat → Ty) {i : Nat}
    (hi : i < ks.length) (hk : ks[i] = .ty) : updT ρ b ks w (gSlot (b + i)) = w i := by
  unfold updT
  rw [if_pos ⟨by simp only [gSlot]; omega, by simp only [gSlot]; omega, by simp only [gSlot]; omega, by
    rw [show gSlot (b + i) / 2 - b = i by simp only [gSlot]; omega, List.getElem?_eq_getElem hi, hk]⟩]
  congr 1; simp only [gSlot]; omega

theorem updT_old (ρ : Subst) (b : Nat) (ks : List Kind2) (w : Nat → Ty) {g : Nat}
    (h : g % 2 = 1 ∨ g < 2 * b) : updT ρ b ks w g = ρ g := by
  simp only [updT]; rw [if_neg (by omega)]

theorem SPt.step {sc : Scope} {st : G2} {ρg : Subst} (hs : SPt st ρg) {Γ : Ctx2} {ks ks₂ : List Kind2}
    {src tgt : Sig2} {st₂ : G2} {σw : Subst2} {Δ' : Ctx2} {U' : Nat → Nat} {ts : Nat → Ty}
    (hw : (st.consts ks).2.1.wits Γ ((st.consts ks).1 ++ sc) ks₂ src tgt = some (st₂, σw))
    (hU : ∀ v < Δ'.length, Allowed ((st.consts ks).1 ++ sc) (U' v))
    (hts : ∀ i (hi : i < ks₂.length), ks₂[i] = .ty → (ts i).WK Δ') :
    let ρ₂ := updT ρg (st.next + ks.length) ks₂ fun i => (ts i).subst fun v => .var (U' v)
    SPt st₂ ρ₂ ∧ AgreeG st ρg ρ₂ := by
  intro ρ₂
  obtain ⟨hn, he, hf, -⟩ := G2.wits_spec hw
  rw [G2.consts_next] at hn
  have agree : AgreeG st ρg ρ₂ := fun g hg => updT_old _ _ _ _ (by omega)
  refine ⟨⟨fun x hx => ?_, fun g hg => ?_, fun x hx h' hh => ?_, fun e he' => ?_,
    fun e he' h' hh => ?_⟩, agree⟩
  · rcases (hf x).mp hx with h₀ | ⟨i, hi, -, rfl⟩
    · rw [G2.consts_flex] at h₀
      obtain ⟨a, b⟩ := hs.bound x h₀; exact ⟨a, by omega⟩
    · exact ⟨by simp [gSlot], by simp only [G2.consts_next, gSlot]; omega⟩
  · -- not flexible: not a new type slot, not an old flexible slot
    have notNew : ¬ (g % 2 = 0 ∧ 2 * (st.next + ks.length) ≤ g ∧
        g < 2 * (st.next + ks.length + ks₂.length) ∧ ks₂[g / 2 - (st.next + ks.length)]? = some .ty) := by
      rintro ⟨a, b, c, d⟩
      have hi : g / 2 - (st.next + ks.length) < ks₂.length := by omega
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at d
      refine hg _ ((hf _).mpr (.inr ⟨_, hi, d, rfl⟩)) ?_
      simp only [G2.consts_next, gSlot]; omega
    show updT _ _ _ _ g = _
    simp only [updT]; rw [if_neg notNew]
    exact hs.fixr g fun x hx => hg x ((hf x).mpr (.inl (by rw [G2.consts_flex]; exact hx)))
  · rcases (hf x).mp hx with h₀ | ⟨i, hi, hk, rfl⟩
    · rw [G2.consts_flex] at h₀
      have hb := hs.bound x h₀
      rw [show ρ₂ x.1 = ρg x.1 from updT_old _ _ _ _ (by omega)] at hh
      exact hs.flexok x h₀ h' hh
    · simp only [G2.consts_next] at hh
      rw [show ρ₂ (gSlot (st.next + ks.length + i)) = _ from updT_slot _ _ _ _ hi hk] at hh
      rw [Ty.fvs_subst] at hh
      obtain ⟨v, hv, hh⟩ := List.mem_flatMap.mp hh
      simp only [Ty.fvs, List.mem_singleton] at hh; subst hh
      have hvl : v < Δ'.length := lt_of_getElem?_eq_some (Ty.WK_fvs _ (hts i hi hk) v hv)
      rcases hU v hvl with h₁ | h₁
      · exact .inl h₁
      · exact .inr h₁
  · rw [he, show (st.consts ks).2.1.eqs = st.eqs from rfl] at he'
    rw [Ty.subst_ext_fvs e.1 fun h hh => agree h (hs.eqb e he' h (.inl hh)),
      Ty.subst_ext_fvs e.2 fun h hh => agree h (hs.eqb e he' h (.inr hh))]
    exact hs.eqs e he'
  · rw [he, show (st.consts ks).2.1.eqs = st.eqs from rfl] at he'
    have := hs.eqb e he' h' hh; omega

/-- Reading the declarative witness back: `U'` then `R'` is the identity on Δ'. -/
theorem read_wit {Δ' : Ctx2} {R' U' : Nat → Nat} (hs : ∀ v < Δ'.length, R' (U' v) = v) {t : Ty}
    (ht : t.WK Δ') : (t.subst fun v => .var (U' v)).subst (fun h => .var (R' h)) = t := by
  rw [Ty.subst_comp]
  refine (Ty.subst_ext_fvs t fun v hv => ?_).trans (Ty.subst_var t)
  simp only [Subst.comp, Ty.subst, hs v (lt_of_getElem?_eq_some (Ty.WK_fvs _ ht v hv))]


/-! ## Inversion by shape -/

theorem SubXH.inv_val {Δ : Ctx2} {n : Nat} {a b : Ty} (h : SubXH Δ n (.val a) (.val b)) :
    a = b := by cases h; rfl
theorem SubXH.inv_typ {Δ : Ctx2} {n : Nat} {a b : Ty} (h : SubXH Δ n (.typ a) (.typ b)) :
    a = b := by cases h; rfl
theorem SubXH.inv_sig' {Δ : Ctx2} {n : Nat} {x y : ASig2} (h : SubXH Δ n (.sig x) (.sig y)) :
    ∃ m, n = m + 1 ∧ ASubXH Δ m x y ∧ ASubXH Δ m y x := by
  cases h with | sig d₁ d₂ => exact ⟨_, rfl, d₁, d₂⟩
theorem SubXH.inv_str {Δ : Ctx2} {n : Nat} {r r' : Row2} (h : SubXH Δ n (.str r) (.str r')) :
    ∃ m, n = m + 1 ∧ r.tailLeB r' = true ∧ FSubXH Δ m r r'.fields := by
  cases h with | str ht g => exact ⟨_, rfl, ht, g⟩
theorem SubXH.inv_rcomp {Δ : Ctx2} {n : Nat} {r r' : Row2} (h : SubXH Δ n (.rcomp r) (.rcomp r')) :
    ∃ m, n = m + 1 ∧ SubXH Δ m (.str r) (.str r') ∧ SubXH Δ m (.str r') (.str r) := by
  cases h with | rcomp h₁ h₂ => exact ⟨_, rfl, h₁, h₂⟩
theorem SubXH.inv_fct {Δ : Ctx2} {n : Nat} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : SubXH Δ n (.fct ks s x) (.fct ks' s' x')) :
    ∃ m ts rs, n = m + 1 ∧ ExactWitsK (ks' ++ Δ) ks s' s ts rs ∧
      SubXH (ks' ++ Δ) m s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) ∧
      ASubXH (ks' ++ Δ) m (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' := by
  cases h with | fct ts rs hw d c => exact ⟨_, ts, rs, rfl, hw, d, c⟩
theorem FSubXH.inv {Δ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs : List (Label × Sig2)}, FSubXH Δ n r fs →
      ∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ SubXH Δ n s₁ p.2
  | [], _, p, hp => by simp at hp
  | (l, s₂) :: fs, h, p, hp => by
    cases h with
    | cons hl h₁ g =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, hl, h₁⟩
      · exact FSubXH.inv g p hp

/-! ## Agreement and existence under binders -/

theorem lift_Jg_agree {R : Nat → Nat} {ρ ρ' : Subst} {st : G2} (h : AgreeG st ρ ρ') (n : Nat)
    {j : Nat} (hj : n ≤ j → (j - n) % 2 = 1 ∨ j - n < 2 * st.next) :
    ((Jg R ρ').lift n).ty j = ((Jg R ρ).lift n).ty j := by
  simp only [Subst2.lift, Subst.lift]
  split
  · rfl
  · rw [Jg_agree_ty h (hj (by omega))]

theorem Sig2.subst_lift_Jg_agree {R : Nat → Nat} {ρ ρ' : Subst} {st : G2} (h : AgreeG st ρ ρ')
    (n : Nat) (s : Sig2) (hb : BndG st (unbind2 n s.tyFv)) :
    s.subst ((Jg R ρ').lift n) = s.subst ((Jg R ρ).lift n) :=
  Sig2.subst_ext_fv s (fun j hj => lift_Jg_agree h n fun hjn =>
    hb (j - n) (mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel hjn]; exact hj))) (fun _ _ => rfl)

theorem ASig2.subst_lift_Jg_agree {R : Nat → Nat} {ρ ρ' : Subst} {st : G2} (h : AgreeG st ρ ρ')
    (n : Nat) (x : ASig2) (hb : BndG st (unbind2 n x.tyFv)) :
    x.subst ((Jg R ρ').lift n) = x.subst ((Jg R ρ).lift n) :=
  ASig2.subst_ext_fv x (fun j hj => lift_Jg_agree h n fun hjn =>
    hb (j - n) (mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel hjn]; exact hj))) (fun _ _ => rfl)

theorem bnd_const {st st₂ : G2} {ks : List Kind2} (hn : st.next + ks.length ≤ st₂.next)
    {tys rows : List Nat} (h : BndG st (unbind2 ks.length tys)) {i : Nat}
    (hi : FromSubst (st.consts ks).2.2 tys rows i) : i % 2 = 1 ∨ i < 2 * st₂.next := by
  rw [G2.consts_subst] at hi
  rcases fromSubst_const hi with ⟨k, hk, rfl⟩ | hi
  · right; simp only [gSlot]; omega
  · have := h i hi; omega

theorem bnd_wit {Γ : Ctx2} {st st₂ : G2} {sc : Scope} {ks : List Kind2} {src tgt : Sig2}
    {σw : Subst2} (hw : st.wits Γ sc ks src tgt = some (st₂, σw)) {tys rows : List Nat}
    (h : BndG st (unbind2 ks.length tys)) (hs : BndG st₂ src.tyFv) {i : Nat}
    (hi : FromSubst σw tys rows i) : i % 2 = 1 ∨ i < 2 * st₂.next := by
  obtain ⟨hn, -⟩ := G2.wits_spec hw
  rcases fromSubst_wit hw hi with ⟨k, hk, -, rfl⟩ | hi | hi
  · right; simp only [gSlot]; omega
  · have := h i hi; omega
  · exact hs i hi

theorem BndG.unbind_left {st : G2} {n : Nat} {l₁ l₂ : List Nat}
    (h : BndG st (unbind2 n (l₁ ++ l₂))) : BndG st (unbind2 n l₁) := fun g hg =>
  h g (mem_unbind2_iff.mpr (List.mem_append_left _ (mem_unbind2_iff.mp hg)))

theorem BndG.unbind_right {st : G2} {n : Nat} {l₁ l₂ : List Nat}
    (h : BndG st (unbind2 n (l₁ ++ l₂))) : BndG st (unbind2 n l₂) := fun g hg =>
  h g (mem_unbind2_iff.mpr (List.mem_append_right _ (mem_unbind2_iff.mp hg)))

/-- The lifted reading keeps a bound variable's own index, and only there. -/
theorem lift_Jg_hits (R : Nat → Nat) (ρ : Subst) {k i : Nat} (hi : i < k) (j : Nat) :
    (((Jg R ρ).lift k).row j).tailVar = some i ↔ j = i := by
  simp only [Subst2.lift]
  split
  · simp [Tail2.tailVar]
  · simp only [Jg_row, Tail2.shift, Tail2.rename, Tail2.tailVar, Option.some.injEq]; omega


/-! ## A binder, completely -/

theorem fix_consts {st : G2} {ρg : Subst} (hs : SPt st ρg) (ks : List Kind2) :
    ∀ i < ks.length, ρg (gSlot (st.next + i)) = .var (gSlot (st.next + i)) := fun i _ =>
  hs.fixr _ fun x hx e => by have := (hs.bound x hx).2; simp only [gSlot] at e; omega

/-- **At a binder**: constants for `ksC` (side `A`), witnesses for `ksW` (side `B`). The
generator's witnesses exist, the invariants hold at the new point with the declarative type
witnesses assigned to the new slots, and the instantiation read back is the declarative one. -/
theorem binder_complete {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat}
    {ρg : Subst} (hs : SPt st ρg) (h : ScPt Γ sc st Δ R U) {ksC ksW : List Kind2} {A B : Sig2}
    {ts : Nat → Ty} {rs : Nat → Tail2}
    (hx : ExactWits (ksC ++ Δ) ksW (A.subst ((Jg R ρg).lift ksC.length))
      (B.subst ((Jg R ρg).lift ksW.length)) ts rs)
    (tA : TyOkG ρg sc (unbind2 ksC.length A.tyFv)) (rA : RowOkG sc (unbind2 ksC.length A.rowFv))
    (bA : BndG st (unbind2 ksC.length A.tyFv)) :
    ∃ st₂ σw, (st.consts ksC).2.1.wits Γ ((st.consts ksC).1 ++ sc) ksW
        (A.subst (st.consts ksC).2.2) B = some (st₂, σw) ∧
      SPt st₂ (updT ρg (st.next + ksC.length) ksW
        fun i => (ts i).subst fun v => .var (extU U st.next ksC.length v)) ∧
      AgreeG st ρg (updT ρg (st.next + ksC.length) ksW
        fun i => (ts i).subst fun v => .var (extU U st.next ksC.length v)) ∧
      ScPt Γ ((st.consts ksC).1 ++ sc) st₂ (ksC ++ Δ) (extR R st.next ksC.length)
        (extU U st.next ksC.length) ∧
      (Subst2.inst ksW.length ksC.length
        (fun i => (σw.ty i).subst (Jg (extR R st.next ksC.length) (updT ρg (st.next + ksC.length) ksW
          fun i => (ts i).subst fun v => .var (extU U st.next ksC.length v))).ty)
        (fun i => (σw.row i).subst (Jg (extR R st.next ksC.length) (updT ρg (st.next + ksC.length) ksW
          fun i => (ts i).subst fun v => .var (extU U st.next ksC.length v))))).Eqv
        (Subst2.inst ksW.length ksC.length ts rs) := by
  have hp := h.pt hs
  have h₁ := h.step₁ hs ksC
  have fixC := fix_consts hs ksC
  -- the source in global form, read back
  have srcRead : (A.subst (st.consts ksC).2.2).subst (Jg (extR R st.next ksC.length) ρg) =
      A.subst ((Jg R ρg).lift ksC.length) := by
    rw [G2.consts_subst]
    exact const_sig fixC A (OldTy.of_ok hp tA) (OldRow.of_ok hp rA)
  -- the exact remainders, in global form
  have rem : ∀ i (hi : i < ksW.length) L, ksW[i] = .row L →
      ∃ w, rowWit (A.subst (st.consts ksC).2.2) B i = some w ∧
        w.subst (Jg (extR R st.next ksC.length) ρg) = rs i := by
    intro i hi L hk
    have := hx i hi
    rw [hk] at this
    have e := rowWit_subst_rowVar (Jg_rowVar (extR R st.next ksC.length) ρg)
      (Subst2.RowVar.lift (Jg_rowVar R ρg) ksW.length) (lift_Jg_hits R ρg hi)
      (A.subst (st.consts ksC).2.2) B
    rw [srcRead, this.1] at e
    obtain ⟨w, hw, ew⟩ := Option.map_eq_some_iff.mp e.symm
    exact ⟨w, hw, ew⟩
  have rowOkSrc : RowOkG ((st.consts ksC).1 ++ sc) (A.subst (st.consts ksC).2.2).rowFv :=
    fun g hg => step_rowOk_const rA (Sig2.mem_rowFv_subst _ _ _ hg)
  obtain ⟨st₂, σw, hw⟩ := G2.wits_complete (Γ := Γ) (st := (st.consts ksC).2.1)
    (sc := (st.consts ksC).1 ++ sc) (ks := ksW) (src := A.subst (st.consts ksC).2.2) (tgt := B)
    fun i hi L hk => by
      obtain ⟨w, hw, ew⟩ := rem i hi L hk
      have := hx i hi
      rw [hk] at this
      refine ⟨w, hw, fitsG_complete (ew ▸ this.2.2) h₁.kinds fun g hg => ?_⟩
      exact rowOkSrc g ((rowWit_fv hw).2 g hg)
  have h₂ := h.step hs hw
  have hts : ∀ i (hi : i < ksW.length), ksW[i] = .ty → (ts i).WK (ksC ++ Δ) := fun i hi hk => by
    have := hx i hi; rw [hk] at this; exact this.1
  obtain ⟨hs₂, hag⟩ := SPt.step (sc := sc) hs hw (fun v hv => (h₂.surj v hv).1) hts
  refine ⟨st₂, σw, hw, hs₂, hag, h₂, fun i => ?_, fun i => ?_⟩
  · obtain ⟨-, -, -, hty, hint, -, -, -, -⟩ := G2.wits_spec hw
    simp only [Subst2.inst]
    split
    · rename_i hi
      cases hk : ksW[i] with
      | ty =>
        rw [hty i hi hk, Ty.subst, Jg_ty, G2.consts_next, updT_slot _ _ _ _ hi hk]
        exact read_wit (fun v hv => (h₂.surj v hv).2) (hts i hi hk)
      | row L =>
        have := hx i hi; rw [hk] at this
        rw [hint i hi (by simp [hk]), this.2.1]; rfl
    · rfl
  · obtain ⟨-, -, -, -, -, -, hrw, hnil, -⟩ := G2.wits_spec hw
    simp only [Subst2.inst]
    split
    · rename_i hi
      cases hk : ksW[i] with
      | ty =>
        have := hx i hi; rw [hk] at this
        rw [hnil i hi hk, this.2]; rfl
      | row L =>
        obtain ⟨w, hw', ew⟩ := rem i hi L hk
        have e₁ := (hrw i hi L hk).1
        rw [hw'] at e₁
        cases e₁
        rw [← ew]
        -- the remainder mentions only ids that exist before the new slots
        refine Tail2.subst_ext_fv _ (fun g hg => ?_) (fun _ _ => rfl)
        have hb := bnd_const (st₂ := (st.consts ksC).2.1) (by simp [G2.consts_next]) bA
          (Sig2.mem_tyFv_subst _ _ _ ((rowWit_fv hw').1 g hg))
        simp only [Jg_ty]
        rw [updT_old _ _ _ _ (by simpa [G2.consts_next] using hb)]
    · rfl


/-! ## The generator succeeds -/

theorem Ty.subst_ren_inj {R : Nat → Nat} {P : Nat → Prop}
    (hinj : ∀ g h, P g → P h → R g = R h → g = h) :
    ∀ a b : Ty, (∀ x ∈ a.fvs, P x) → (∀ x ∈ b.fvs, P x) →
      a.subst (fun h => .var (R h)) = b.subst (fun h => .var (R h)) → a = b
  | .var g, .var h, ha, hb, e => by
      simp only [Ty.subst, Ty.var.injEq] at e
      rw [hinj g h (ha g (by simp [Ty.fvs])) (hb h (by simp [Ty.fvs])) e]
  | .int, .int, _, _, _ => rfl
  | .base x, .base y, _, _, e => by simpa [Ty.subst] using e
  | .arr a₁ a₂, .arr b₁ b₂, ha, hb, e => by
      simp only [Ty.subst, Ty.arr.injEq] at e
      rw [Ty.subst_ren_inj hinj a₁ b₁ (fun x hx => ha x (by simp [Ty.fvs, hx]))
          (fun x hx => hb x (by simp [Ty.fvs, hx])) e.1,
        Ty.subst_ren_inj hinj a₂ b₂ (fun x hx => ha x (by simp [Ty.fvs, hx]))
          (fun x hx => hb x (by simp [Ty.fvs, hx])) e.2]
  | .var _, .int, _, _, e | .var _, .base _, _, _, e | .var _, .arr _ _, _, _, e
  | .int, .var _, _, _, e | .int, .base _, _, _, e | .int, .arr _ _, _, _, e
  | .base _, .var _, _, _, e | .base _, .int, _, _, e | .base _, .arr _ _, _, _, e
  | .arr _ _, .var _, _, _, e | .arr _ _, .int, _, _, e | .arr _ _, .base _, _, _, e => by
      simp [Ty.subst] at e

/-- Equal readings of two types whose ids are in scope: the types under ρg are equal. -/
theorem read_eq {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat} {ρg : Subst}
    (h : ScPt Γ sc st Δ R U) {a b : Ty} (ha : TyOkG ρg sc a.fvs) (hb : TyOkG ρg sc b.fvs)
    (e : a.subst (Jg R ρg).ty = b.subst (Jg R ρg).ty) : a.subst ρg = b.subst ρg := by
  rw [Jg_tysubst, Jg_tysubst] at e
  refine Ty.subst_ren_inj h.inj _ _ (fun x hx => ?_) (fun x hx => ?_) e
  · rw [Ty.fvs_subst] at hx
    obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hx
    exact ha g hg x hx
  · rw [Ty.fvs_subst] at hx
    obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hx
    exact hb g hg x hx

theorem SPt.addEq {st : G2} {ρg : Subst} (hs : SPt st ρg) {a b : Ty} (e : a.subst ρg = b.subst ρg)
    (ha : BndG st a.fvs) (hb : BndG st b.fvs) : SPt (st.addEq (a, b)) ρg := by
  refine ⟨hs.bound, hs.fixr, hs.flexok, fun e' he => ?_, fun e' he h' hh => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact e
    · exact hs.eqs e' he
  · rcases List.mem_cons.mp he with rfl | he
    · rcases hh with hh | hh
      · exact ha h' hh
      · exact hb h' hh
    · exact hs.eqb e' he h' hh

theorem gRec2_fold_complete {Γ : Ctx2} {f : Nat} {sc : Scope} {r r' : Row2} {st₀ : G2} {ρ₀ : Subst}
    (H : ∀ x ∈ r'.fields, ∃ s₀, r.lookup x.1 = some s₀ ∧ ∀ st ρ, SPt st ρ → AgreeG st₀ ρ₀ ρ →
      G2.Ext st₀ st → ∃ st' ρ', gSub2 Γ f sc s₀ x.2 st = some st' ∧ SPt st' ρ' ∧ AgreeG st ρ ρ') :
    ∀ (fs : List { x // x ∈ r'.fields }) (st : G2) (ρ : Subst), SPt st ρ → AgreeG st₀ ρ₀ ρ →
      G2.Ext st₀ st → ∃ st' ρ', fs.foldl (init := some st) (fun acc (x : { x // x ∈ r'.fields }) =>
        acc.bind fun st => match r.lookup x.1.1 with
          | some s => gSub2 Γ f sc s x.1.2 st
          | none => none) = some st' ∧ SPt st' ρ' ∧ AgreeG st ρ ρ'
  | [], st, ρ, hs, _, _ => ⟨st, ρ, rfl, hs, .refl _ _⟩
  | x :: xs, st, ρ, hs, ha, he => by
      obtain ⟨s₀, hl, hc⟩ := H x.1 x.2
      obtain ⟨st₁, ρ₁, h₁, hs₁, ha₁⟩ := hc st ρ hs ha he
      have e₁ := gSub2_ext f sc s₀ x.1.2 st st₁ h₁
      obtain ⟨st', ρ', h', hs', ha'⟩ := gRec2_fold_complete H xs st₁ ρ₁ hs₁
        (ha.trans ha₁ he.next) (he.trans e₁)
      refine ⟨st', ρ', ?_, hs', ha₁.trans ha' e₁.next⟩
      simp only [List.foldl_cons, Option.bind_some, hl, h₁]
      exact h'

/-! ## `[= Ξ]` components: structural equations of normal forms -/

theorem Subst2.RowVar_Jg (R : Nat → Nat) (ρ : Subst) : (Jg R ρ).RowVar := fun j => ⟨R j, rfl⟩

/-- `nf` commutes with the reading (a type substitution and a row renaming). -/
theorem ASig2.nf_Jg (R : Nat → Nat) (ρ : Subst) (x : ASig2) :
    (x.subst (Jg R ρ)).nf = x.nf.subst (Jg R ρ) := by
  have e : (Jg R ρ).Eqv (Subst2.tr (Jg R ρ).ty fun g => some (R g)) :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  rw [ASig2.subst_ext e, ASig2.nf_tr, ← ASig2.subst_ext e,
    ASig2.flatten_rowVar (Subst2.RowVar_Jg R ρ), ASig2.flatten_nf]

/-- A globally injective renaming agreeing with `2·R` on the allowed ids. -/
noncomputable def dblR (sc : Scope) (R : Nat → Nat) (g : Nat) : Nat :=
  @ite _ (Allowed sc g) (Classical.propDecidable _) (2 * R g) (2 * g + 1)

theorem dblR_allowed {sc : Scope} {R : Nat → Nat} {g : Nat} (h : Allowed sc g) :
    dblR sc R g = 2 * R g := by
  unfold dblR; rw [if_pos h]

theorem dblR_inj {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat}
    (h : ScPt Γ sc st Δ R U) (g g' : Nat) (e : dblR sc R g = dblR sc R g') : g = g' := by
  unfold dblR at e
  by_cases a : Allowed sc g <;> by_cases a' : Allowed sc g'
  · rw [if_pos a, if_pos a'] at e; exact h.inj g g' a a' (by omega)
  · rw [if_pos a, if_neg a'] at e; omega
  · rw [if_neg a, if_pos a'] at e; omega
  · rw [if_neg a, if_neg a'] at e; omega

/-- Under binders, a type substitution followed by a renaming. -/
theorem Ty.subst_lift_ren (ρ : Subst) (f : Nat → Nat) (k : Nat) (a : Ty) :
    a.subst (Subst.lift (fun g => (ρ g).subst fun h => .var (f h)) k) =
      (a.subst (Subst.lift ρ k)).subst fun h => .var (if h < k then h else f (h - k) + k) := by
  rw [Ty.subst_comp]
  refine Ty.subst_ext (fun i => ?_) a
  simp only [Subst.lift, Subst.comp]
  by_cases hi : i < k
  · simp [hi, Ty.subst]
  · simp only [hi, ite_false, Ty.shift, Ty.rename_eq_subst, Ty.subst_comp]
    refine Ty.subst_ext (fun h => ?_) _
    simp [Subst.comp, Ty.subst]; omega

theorem DHolds.of_ren {ρ : Subst} {f : Nat → Nat} (hf : ∀ g g', f g = f g' → g = g')
    {E : List DEqn} (h : DHolds (fun g => (ρ g).subst fun h => .var (f h)) E) : DHolds ρ E := by
  intro q hq
  have e := h q hq
  rw [Ty.subst_lift_ren, Ty.subst_lift_ren] at e
  refine Ty.subst_ren_inj (P := fun _ => True) (fun g g' _ _ e => ?_) _ _ (fun _ _ => trivial)
    (fun _ _ => trivial) e
  by_cases a : g < q.2.2 <;> by_cases a' : g' < q.2.2 <;> simp only [a, a', ite_true, ite_false] at e
  · exact e
  · omega
  · omega
  · have := hf _ _ (by omega : f (g - q.2.2) = f (g' - q.2.2)); omega

/-- **Completeness for `[= Ξ]`**: equal normal forms under the reading give structural equations
that hold under the assignment. -/
theorem sig_complete {Γ : Ctx2} {sc : Scope} {st : G2} {Δ : Ctx2} {R U : Nat → Nat} {ρg : Subst}
    (h : ScPt Γ sc st Δ R U) {x y : ASig2}
    (tx : TyOkG ρg sc x.tyFv) (ty : TyOkG ρg sc y.tyFv) (rx : RowOkG sc x.rowFv)
    (ry : RowOkG sc y.rowFv) (e : (x.subst (Jg R ρg)).nf = (y.subst (Jg R ρg)).nf) :
    ∃ E, ASig2.structEqs 0 x.nf y.nf = some E ∧ DHolds ρg E := by
  rw [ASig2.nf_Jg, ASig2.nf_Jg] at e
  let D : Subst2 := ⟨fun v => .var (2 * v), fun v => .var (2 * v)⟩
  have agree : ∀ z : ASig2, TyOkG ρg sc z.tyFv → RowOkG sc z.rowFv →
      (z.nf.subst (Jg R ρg)).subst D = z.nf.subst (Jg (dblR sc R) ρg) := by
    intro z tz rz
    rw [ASig2.subst_comp]
    refine ASig2.subst_ext_fv _ (fun g hg => ?_) (fun g hg => ?_)
    · have hg := (ASig2.fv_nf z).1 g hg
      show ((Jg R ρg).ty g).subst D.ty = (Jg (dblR sc R) ρg).ty g
      rw [Jg_ty, Jg_ty, Ty.subst_comp]
      refine Ty.subst_ext_fvs _ fun v hv => ?_
      show Ty.var (2 * R v) = Ty.var (dblR sc R v)
      rw [dblR_allowed (tz g hg v hv)]
    · have hg := (ASig2.fv_nf z).2 g hg
      show ((Jg R ρg).row g).subst D = (Jg (dblR sc R) ρg).row g
      rw [Jg_row, Jg_row]
      show Tail2.var (2 * R g) = Tail2.var (dblR sc R g)
      rw [dblR_allowed (rz g hg)]
  have e' : x.nf.subst ((Jg (dblR sc R) ρg).lift 0) = y.nf.subst ((Jg (dblR sc R) ρg).lift 0) := by
    rw [ASig2.subst_ext (Subst2.lift_zero _), ASig2.subst_ext (Subst2.lift_zero _),
      ← agree x tx rx, ← agree y ty ry, e]
  have hinj : (Jg (dblR sc R) ρg).RowInj := fun j j' m a b => by
    rw [Jg_row, Tail2.var.injEq] at a b
    exact dblR_inj h j j' (a.trans b.symm)
  have hv : ∀ z : ASig2, ∀ j ∈ z.rowFv, ∃ m, ((Jg (dblR sc R) ρg).lift 0).row j = .var m :=
    fun _ j _ => Subst2.RowVar.lift (Subst2.RowVar_Jg _ _) 0 j
  obtain ⟨E, hE, hD⟩ := ASig2.structEqs_complete _ hinj 0 x.nf y.nf (hv _) (hv _) e'
  exact ⟨E, hE, DHolds.of_ren (dblR_inj h) hD⟩

/-- Closing an equation under binders with constants the assignment fixes. -/
theorem closeD_subst {ρ : Subst} {b k : Nat}
    (hfix : ∀ i < k, ρ (gSlot (b + i)) = .var (gSlot (b + i))) (t : Ty) :
    (closeD b k t).subst ρ = (t.subst (Subst.lift ρ k)).subst
      fun i => if i < k then .var (gSlot (b + i)) else .var (i - k) := by
  simp only [closeD, Ty.subst_comp]
  refine Ty.subst_ext (fun i => ?_) t
  simp only [Subst.lift, Subst.comp]
  by_cases hi : i < k
  · simp [hi, Ty.subst, hfix i hi]
  · simp only [hi, ite_false, Ty.subst, Ty.shift, Ty.rename_eq_subst, Ty.subst_comp]
    conv => lhs; rw [← Ty.subst_var (ρ (i - k))]
    refine Ty.subst_ext (fun h => ?_) _
    simp [Subst.comp, Ty.subst]; omega

theorem SPt.addDEqs {st : G2} {ρg : Subst} (hs : SPt st ρg) {E : List DEqn} (hD : DHolds ρg E)
    (hb : ∀ e ∈ E, ∀ i, i ∈ e.1.fvs ∨ i ∈ e.2.1.fvs →
      UnderP (fun g => g % 2 = 1 ∨ g < 2 * st.next) e.2.2 i) :
    SPt (st.addDEqs E) ρg := by
  have hmax : ∀ e ∈ E, e.2.2 ≤ (E.map (·.2.2)).foldl max 0 := fun e he =>
    (foldl_max_ge _ 0).2 _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hfix : ∀ i, ρg (gSlot (st.next + i)) = .var (gSlot (st.next + i)) := fun i =>
    hs.fixr _ fun z hz e => by have := (hs.bound z hz).2; simp only [gSlot] at e; omega
  refine ⟨fun z hz => ?_, hs.fixr, hs.flexok, fun q hq => ?_, fun q hq g hg => ?_⟩
  · have := hs.bound z hz; simp only [G2.addDEqs]; omega
  · simp only [G2.addDEqs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨e, he, rfl⟩ | hq
    · simp only
      rw [closeD_subst (fun i _ => hfix i), closeD_subst (fun i _ => hfix i), hD e he]
    · exact hs.eqs q hq
  · simp only [G2.addDEqs, List.mem_append, List.mem_map] at hq ⊢
    rcases hq with ⟨e, he, rfl⟩ | hq
    · have key : ∀ t : Ty, (∀ i ∈ t.fvs, UnderP (fun g => g % 2 = 1 ∨ g < 2 * st.next) e.2.2 i) →
          g ∈ (closeD st.next e.2.2 t).fvs →
          g % 2 = 1 ∨ g < 2 * (st.next + (E.map (·.2.2)).foldl max 0) := by
        intro t ht hg
        simp only [closeD] at hg
        rw [Ty.fvs_subst] at hg
        obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
        have := hmax e he
        by_cases hik : i < e.2.2
        · simp only [hik, ite_true, Ty.fvs, List.mem_singleton, gSlot] at hg; omega
        · simp only [hik, ite_false, Ty.fvs, List.mem_singleton] at hg
          rcases ht i hi with h₀ | h₀
          · omega
          · rw [hg]; omega
      rcases hg with hg | hg
      · exact key _ (fun i hi => hb e he i (.inl hi)) hg
      · exact key _ (fun i hi => hb e he i (.inr hi)) hg
    · have := hs.eqb q hq g hg; omega

section Main

variable {Γ : Ctx2}

mutual
  theorem gSub2_complete : ∀ (f : Nat) (sc : Scope) (s t : Sig2) (st : G2) (Δ : Ctx2)
      (R U : Nat → Nat) (ρg : Subst) (n : Nat),
      SubXH Δ n (s.subst (Jg R ρg)) (t.subst (Jg R ρg)) → n ≤ f → SPt st ρg → ScPt Γ sc st Δ R U →
      TyOkG ρg sc s.tyFv → TyOkG ρg sc t.tyFv → RowOkG sc s.rowFv → RowOkG sc t.rowFv →
      BndG st s.tyFv → BndG st t.tyFv →
      ∃ st' ρ', gSub2 Γ f sc s t st = some st' ∧ SPt st' ρ' ∧ AgreeG st ρg ρ'
    | 0, _, _, _, _, _, _, _, _, n, hd, hn, _, _, _, _, _, _, _, _ => by
        obtain ⟨m, rfl, -⟩ := hd.inv; omega
    | f + 1, sc, s, t, st, Δ, R, U, ρg, n, hd, hn, hs, h, ts, tt, rs, rt, bs, bt => by
      cases s <;> cases t <;> simp only [Sig2.subst] at hd
      all_goals try (obtain ⟨m, rfl, hc⟩ := hd.inv
                     simp only [reduceCtorEq, false_and, exists_false, false_or, or_false,
                       and_false, exists_and_left, exists_and_right] at hc
                     done)
      · rename_i a b
        have e := read_eq h ts tt hd.inv_val
        exact ⟨_, ρg, by simp only [gSub2], hs.addEq e bs bt, .refl _ _⟩
      · rename_i a b
        have e := read_eq h ts tt hd.inv_typ
        exact ⟨_, ρg, by simp only [gSub2], hs.addEq e bs bt, .refl _ _⟩
      · rename_i x y
        obtain ⟨m, rfl, d₁, d₂⟩ := hd.inv_sig'
        have e₀ := G2.Ext.refl st
        obtain ⟨st₂, ρ₂, h₂, hs₂, ha₂⟩ := gASub2_complete f sc x y st Δ R U ρg m d₁.app
          (by omega) hs h ts tt rs rt bs bt
        have e₂ := gASub2_ext f sc x y _ st₂ h₂
        have d₂' : ASubXH Δ m (y.subst (Jg R ρ₂)) (x.subst (Jg R ρ₂)) := by
          rw [ASig2.subst_Jg_agree ha₂ y (bt.mono e₀.next), ASig2.subst_Jg_agree ha₂ x (bs.mono e₀.next)]
          exact d₂
        obtain ⟨st', ρ', h', hs', ha'⟩ := gASub2_complete f sc y x st₂ Δ R U ρ₂ m d₂'.app (by omega) hs₂
          (h.mono (e₀.trans e₂)) (tt.agree ha₂ (bt.mono e₀.next)) (ts.agree ha₂ (bs.mono e₀.next))
          rt rs (bt.mono (e₀.trans e₂).next) (bs.mono (e₀.trans e₂).next)
        refine ⟨st', ρ', by simp only [gSub2, Option.bind_some, h₂, h'], hs',
          ((AgreeG.refl st ρg).trans ha₂ e₀.next).trans ha' (e₀.trans e₂).next⟩
      · rename_i r r'
        obtain ⟨st', ρ', h', hs', ha'⟩ := gRec2_complete f sc r r' st Δ R U ρg n hd (by omega) hs h
          ts tt rs rt bs bt
        exact ⟨st', ρ', by simp only [gSub2]; exact h', hs', ha'⟩
      · rename_i r r'
        obtain ⟨m, rfl, d₁, d₂⟩ := hd.inv_rcomp
        obtain ⟨st₁, ρ₁, h₁, hs₁, ha₁⟩ := gRec2_complete f sc r r' st Δ R U ρg m d₁ (by omega) hs h
          ts tt rs rt bs bt
        have e₁ := gRec2_ext f sc r r' st st₁ h₁
        have d₂' : SubXH Δ m (Sig2.str (r'.subst (Jg R ρ₁))) (Sig2.str (r.subst (Jg R ρ₁))) := by
          have e₁' := Sig2.subst_Jg_agree (R := R) ha₁ (.str r) bs
          have e₂' := Sig2.subst_Jg_agree (R := R) ha₁ (.str r') bt
          simp only [Sig2.subst] at e₁' e₂'
          rw [e₁', e₂']; exact d₂
        obtain ⟨st', ρ', h', hs', ha'⟩ := gRec2_complete f sc r' r st₁ Δ R U ρ₁ m d₂' (by omega) hs₁
          (h.mono e₁) (tt.agree ha₁ bt) (ts.agree ha₁ bs) rt rs (bt.mono e₁.next) (bs.mono e₁.next)
        refine ⟨st', ρ', ?_, hs', ha₁.trans ha' e₁.next⟩
        simp only [gSub2, h₁, Option.bind_some, h']
      · rename_i ks s₀ x ks' s' x'
        obtain ⟨m, ts', rs', rfl, ⟨hx, -⟩, d, c⟩ := hd.inv_fct
        -- the binder: constants for `ks'`, witnesses for `ks`
        obtain ⟨st₂, σw, hw, hs₂, hag, h₂, heqv⟩ := binder_complete (A := s') (B := s₀) hs h hx
          (TyOkG.unbind_left tt) (RowOkG.unbind_left rt) (BndG.unbind_left bt)
        obtain ⟨hn₂, -, -, -, -, hout, -, -, hrout⟩ := G2.wits_spec hw
        rw [G2.consts_next] at hn₂
        let ρ₂ := updT ρg (st.next + ks'.length) ks
          fun i => (ts' i).subst fun v => .var (extU U st.next ks'.length v)
        have fix₂ : ∀ i < ks'.length, ρ₂ (gSlot (st.next + i)) = .var (gSlot (st.next + i)) :=
          fun i hi => by
            rw [show ρ₂ (gSlot (st.next + i)) = ρg (gSlot (st.next + i)) from
              updT_old _ _ _ _ (by simp only [gSlot]; omega)]
            exact fix_consts hs ks' i hi
        have hp := h.pt hs
        -- the constant side, read back
        have cS : ((s'.subst (st.consts ks').2.2)).subst (Jg (extR R st.next ks'.length) ρ₂) =
            s'.subst ((Jg R ρg).lift ks'.length) := by
          rw [G2.consts_subst, const_sig fix₂ s'
              (OldTy.of_ok hp ((TyOkG.unbind_left tt).agree hag (BndG.unbind_left bt)))
              (OldRow.of_ok hp (RowOkG.unbind_left rt)),
            Sig2.subst_lift_Jg_agree hag _ _ (BndG.unbind_left bt)]
        have cX : ((x'.subst (st.consts ks').2.2)).subst (Jg (extR R st.next ks'.length) ρ₂) =
            x'.subst ((Jg R ρg).lift ks'.length) := by
          rw [G2.consts_subst, const_asig fix₂ x'
              (OldTy.of_ok hp ((TyOkG.unbind_right tt).agree hag (BndG.unbind_right bt)))
              (OldRow.of_ok hp (RowOkG.unbind_right rt)),
            ASig2.subst_lift_Jg_agree hag _ _ (BndG.unbind_right bt)]
        -- the witness side, read back
        have wS : (s₀.subst σw).subst (Jg (extR R st.next ks'.length) ρ₂) =
            (s₀.subst ((Jg R ρg).lift ks.length)).subst
              (Subst2.inst ks.length ks'.length ts' rs') := by
          rw [wit_sig hout hrout s₀
              (OldTy.of_ok hp ((TyOkG.unbind_left ts).agree hag (BndG.unbind_left bs)))
              (OldRow.of_ok hp (RowOkG.unbind_left rs)),
            Sig2.subst_lift_Jg_agree hag _ _ (BndG.unbind_left bs), Sig2.subst_ext heqv]
        have wX : (x.subst σw).subst (Jg (extR R st.next ks'.length) ρ₂) =
            (x.subst ((Jg R ρg).lift ks.length)).subst
              (Subst2.inst ks.length ks'.length ts' rs') := by
          rw [wit_asig hout hrout x
              (OldTy.of_ok hp ((TyOkG.unbind_right ts).agree hag (BndG.unbind_right bs)))
              (OldRow.of_ok hp (RowOkG.unbind_right rs)),
            ASig2.subst_lift_Jg_agree hag _ _ (BndG.unbind_right bs), ASig2.subst_ext heqv]
        -- scope and existence of the four instantiated signatures
        have hp₂ := h₂.ptF hs₂ (.refl _)
        have hF₂ := hs₂.fin
        have t₁ : TyOkG ρ₂ ((st.consts ks').1 ++ sc) (s'.subst (st.consts ks').2.2).tyFv :=
          fun g hg => step_tyOk_const hp₂ hF₂ ((TyOkG.unbind_left tt).agree hag (BndG.unbind_left bt))
            (Sig2.mem_tyFv_subst _ _ _ hg)
        have r₁ : RowOkG ((st.consts ks').1 ++ sc) (s'.subst (st.consts ks').2.2).rowFv :=
          fun g hg => step_rowOk_const (RowOkG.unbind_left rt) (Sig2.mem_rowFv_subst _ _ _ hg)
        have b₁ : BndG st₂ (s'.subst (st.consts ks').2.2).tyFv := fun g hg =>
          bnd_const (by omega) (BndG.unbind_left bt) (Sig2.mem_tyFv_subst _ _ _ hg)
        have t₂ : TyOkG ρ₂ ((st.consts ks').1 ++ sc) (s₀.subst σw).tyFv :=
          fun g hg => step_tyOk_wit hF₂ hw (.refl _)
            ((TyOkG.unbind_left ts).agree hag (BndG.unbind_left bs)) t₁ (Sig2.mem_tyFv_subst _ _ _ hg)
        have r₂ : RowOkG ((st.consts ks').1 ++ sc) (s₀.subst σw).rowFv :=
          fun g hg => step_rowOk_wit hw (RowOkG.unbind_left rs) r₁ (Sig2.mem_rowFv_subst _ _ _ hg)
        have b₂ : BndG st₂ (s₀.subst σw).tyFv := fun g hg =>
          bnd_wit hw ((BndG.unbind_left bs).mono (by simp [G2.consts_next])) b₁
            (Sig2.mem_tyFv_subst _ _ _ hg)
        have t₃ : TyOkG ρ₂ ((st.consts ks').1 ++ sc) (x.subst σw).tyFv :=
          fun g hg => step_tyOk_wit hF₂ hw (.refl _)
            ((TyOkG.unbind_right ts).agree hag (BndG.unbind_right bs)) t₁ (ASig2.mem_tyFv_subst _ _ _ hg)
        have r₃ : RowOkG ((st.consts ks').1 ++ sc) (x.subst σw).rowFv :=
          fun g hg => step_rowOk_wit hw (RowOkG.unbind_right rs) r₁ (ASig2.mem_rowFv_subst _ _ _ hg)
        have b₃ : BndG st₂ (x.subst σw).tyFv := fun g hg =>
          bnd_wit hw ((BndG.unbind_right bs).mono (by simp [G2.consts_next])) b₁
            (ASig2.mem_tyFv_subst _ _ _ hg)
        have t₄ : TyOkG ρ₂ ((st.consts ks').1 ++ sc) (x'.subst (st.consts ks').2.2).tyFv :=
          fun g hg => step_tyOk_const hp₂ hF₂ ((TyOkG.unbind_right tt).agree hag (BndG.unbind_right bt))
            (ASig2.mem_tyFv_subst _ _ _ hg)
        have r₄ : RowOkG ((st.consts ks').1 ++ sc) (x'.subst (st.consts ks').2.2).rowFv :=
          fun g hg => step_rowOk_const (RowOkG.unbind_right rt) (ASig2.mem_rowFv_subst _ _ _ hg)
        have b₄ : BndG st₂ (x'.subst (st.consts ks').2.2).tyFv := fun g hg =>
          bnd_const (by omega) (BndG.unbind_right bt) (ASig2.mem_tyFv_subst _ _ _ hg)
        -- the domain
        obtain ⟨st₃, ρ₃, h₃, hs₃, ha₃⟩ := gSub2_complete f _ _ _ st₂ _ _ _ ρ₂ m
          (by rw [cS, wS]; exact d) (by omega) hs₂ h₂ t₁ t₂ r₁ r₂ b₁ b₂
        have e₃ := gSub2_ext f _ _ _ st₂ st₃ h₃
        -- the codomain
        have c' : ASubXH (ks' ++ Δ) m ((x.subst σw).subst (Jg (extR R st.next ks'.length) ρ₃))
            ((x'.subst (st.consts ks').2.2).subst (Jg (extR R st.next ks'.length) ρ₃)) := by
          rw [ASig2.subst_Jg_agree ha₃ _ b₃, ASig2.subst_Jg_agree ha₃ _ b₄, wX, cX]; exact c
        obtain ⟨st', ρ', h', hs', ha'⟩ := gASub2_complete f _ _ _ st₃ _ _ _ ρ₃ m c'.app (by omega) hs₃
          (h₂.mono e₃) (t₃.agree ha₃ b₃) (t₄.agree ha₃ b₄) r₃ r₄ (b₃.mono e₃.next) (b₄.mono e₃.next)
        refine ⟨st', ρ', ?_, hs', hag.trans (ha₃.trans ha' e₃.next) (by omega)⟩
        simp only [gSub2, hw, h₃, Option.bind_some, h']
  theorem gASub2_complete : ∀ (f : Nat) (sc : Scope) (x y : ASig2) (st : G2) (Δ : Ctx2)
      (R U : Nat → Nat) (ρg : Subst) (n : Nat),
      ASubXA Δ n (x.subst (Jg R ρg)) (y.subst (Jg R ρg)) → n ≤ f → SPt st ρg → ScPt Γ sc st Δ R U →
      TyOkG ρg sc x.tyFv → TyOkG ρg sc y.tyFv → RowOkG sc x.rowFv → RowOkG sc y.rowFv →
      BndG st x.tyFv → BndG st y.tyFv →
      ∃ st' ρ', gASub2 Γ f sc x y st = some st' ∧ SPt st' ρ' ∧ AgreeG st ρg ρ'
    | 0, _, .ex _ _, .ex _ _, _, _, _, _, _, n, hd, hn, _, _, _, _, _, _, _, _ => by
        obtain ⟨m, _, _, rfl, -⟩ := hd; omega
    | f + 1, sc, .ex ks s, .ex ks' s', st, Δ, R, U, ρg, n, hd, hn, hs, h, ts, tt, rs, rt, bs, bt => by
      simp only [ASig2.subst] at hd
      obtain ⟨m, ts', rs', rfl, hx, d⟩ := hd
      obtain ⟨st₂, σw, hw, hs₂, hag, h₂, heqv⟩ := binder_complete (A := s) (B := s') hs h hx ts rs bs
      obtain ⟨hn₂, -, -, -, -, hout, -, -, hrout⟩ := G2.wits_spec hw
      rw [G2.consts_next] at hn₂
      let ρ₂ := updT ρg (st.next + ks.length) ks'
        fun i => (ts' i).subst fun v => .var (extU U st.next ks.length v)
      have fix₂ : ∀ i < ks.length, ρ₂ (gSlot (st.next + i)) = .var (gSlot (st.next + i)) :=
        fun i hi => by
          rw [show ρ₂ (gSlot (st.next + i)) = ρg (gSlot (st.next + i)) from
            updT_old _ _ _ _ (by simp only [gSlot]; omega)]
          exact fix_consts hs ks i hi
      have hp := h.pt hs
      have cS : ((s.subst (st.consts ks).2.2)).subst (Jg (extR R st.next ks.length) ρ₂) =
          s.subst ((Jg R ρg).lift ks.length) := by
        rw [G2.consts_subst, const_sig fix₂ s (OldTy.of_ok hp (ts.agree hag bs)) (OldRow.of_ok hp rs),
          Sig2.subst_lift_Jg_agree hag _ _ bs]
      have wS : (s'.subst σw).subst (Jg (extR R st.next ks.length) ρ₂) =
          (s'.subst ((Jg R ρg).lift ks'.length)).subst (Subst2.inst ks'.length ks.length ts' rs') := by
        rw [wit_sig hout hrout s' (OldTy.of_ok hp (tt.agree hag bt)) (OldRow.of_ok hp rt),
          Sig2.subst_lift_Jg_agree hag _ _ bt, Sig2.subst_ext heqv]
      have hp₂ := h₂.ptF hs₂ (.refl _)
      have hF₂ := hs₂.fin
      have t₁ : TyOkG ρ₂ ((st.consts ks).1 ++ sc) (s.subst (st.consts ks).2.2).tyFv :=
        fun g hg => step_tyOk_const hp₂ hF₂ (ts.agree hag bs) (Sig2.mem_tyFv_subst _ _ _ hg)
      have r₁ : RowOkG ((st.consts ks).1 ++ sc) (s.subst (st.consts ks).2.2).rowFv :=
        fun g hg => step_rowOk_const rs (Sig2.mem_rowFv_subst _ _ _ hg)
      have b₁ : BndG st₂ (s.subst (st.consts ks).2.2).tyFv := fun g hg =>
        bnd_const (by omega) bs (Sig2.mem_tyFv_subst _ _ _ hg)
      have t₂ : TyOkG ρ₂ ((st.consts ks).1 ++ sc) (s'.subst σw).tyFv :=
        fun g hg => step_tyOk_wit hF₂ hw (.refl _) (tt.agree hag bt) t₁ (Sig2.mem_tyFv_subst _ _ _ hg)
      have r₂ : RowOkG ((st.consts ks).1 ++ sc) (s'.subst σw).rowFv :=
        fun g hg => step_rowOk_wit hw rt r₁ (Sig2.mem_rowFv_subst _ _ _ hg)
      have b₂ : BndG st₂ (s'.subst σw).tyFv := fun g hg =>
        bnd_wit hw (bt.mono (by simp [G2.consts_next])) b₁ (Sig2.mem_tyFv_subst _ _ _ hg)
      obtain ⟨st', ρ', h', hs', ha'⟩ := gSub2_complete f _ _ _ st₂ _ _ _ ρ₂ m
        (by rw [cS, wS]; exact d) (by omega) hs₂ h₂ t₁ t₂ r₁ r₂ b₁ b₂
      refine ⟨st', ρ', ?_, hs', hag.trans ha' (by omega)⟩
      simp only [gASub2, hw, h']
  theorem gRec2_complete : ∀ (f : Nat) (sc : Scope) (r r' : Row2) (st : G2) (Δ : Ctx2)
      (R U : Nat → Nat) (ρg : Subst) (n : Nat),
      SubXH Δ n (Sig2.str (r.subst (Jg R ρg))) (Sig2.str (r'.subst (Jg R ρg))) → n ≤ f + 1 →
      SPt st ρg → ScPt Γ sc st Δ R U →
      TyOkG ρg sc r.tyFv → TyOkG ρg sc r'.tyFv → RowOkG sc r.rowFv → RowOkG sc r'.rowFv →
      BndG st r.tyFv → BndG st r'.tyFv →
      ∃ st' ρ', gRec2 Γ f sc r r' st = some st' ∧ SPt st' ρ' ∧ AgreeG st ρg ρ'
    | f, sc, r, r', st, Δ, R, U, ρg, n, hd, hn, hs, h, ts, tt, rs, rt, bs, bt => by
      obtain ⟨m, rfl, htl, g⟩ := hd.inv_str
      -- the tails
      have htl' : r.tailLeB r' = true := by
        simp only [Row2.tailLeB, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq,
          Row2.subst_tailVar] at htl ⊢
        cases hk : r'.tailVar with
        | none => exact .inl rfl
        | some k =>
          rw [hk] at htl
          simp only [Option.bind_some, Jg_row, Tail2.tailVar, reduceCtorEq, false_or] at htl
          cases hk' : r.tailVar with
          | none => rw [hk'] at htl; simp at htl
          | some k' =>
            rw [hk'] at htl
            simp only [Option.bind_some, Jg_row, Tail2.tailVar, Option.some.injEq] at htl
            right
            rw [h.inj k k' (rt k (Row2.tailVar_rowFv _ _ hk)) (rs k' (Row2.tailVar_rowFv _ _ hk')) htl]
      have fieldOk : ∀ p ∈ r.fields, TyOkG ρg sc p.2.tyFv ∧ RowOkG sc p.2.rowFv ∧ BndG st p.2.tyFv :=
        fun p hp => ⟨fun g hg => ts g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨p, hp, hg⟩),
          fun g hg => rs g (Row2.rowFv_fields r p hp g hg),
          fun g hg => bs g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨p, hp, hg⟩)⟩
      have fieldOk' : ∀ p ∈ r'.fields, TyOkG ρg sc p.2.tyFv ∧ RowOkG sc p.2.rowFv ∧ BndG st p.2.tyFv :=
        fun p hp => ⟨fun g hg => tt g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨p, hp, hg⟩),
          fun g hg => rt g (Row2.rowFv_fields r' p hp g hg),
          fun g hg => bt g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨p, hp, hg⟩)⟩
      have H : ∀ x ∈ r'.fields, ∃ s₀, r.lookup x.1 = some s₀ ∧ ∀ st₁ ρ₁, SPt st₁ ρ₁ →
          AgreeG st ρg ρ₁ → G2.Ext st st₁ → ∃ st' ρ', gSub2 Γ f sc s₀ x.2 st₁ = some st' ∧
            SPt st' ρ' ∧ AgreeG st₁ ρ₁ ρ' := by
        intro p hp
        obtain ⟨s₁, hl, hsub⟩ := FSubXH.inv g (p.1, p.2.subst (Jg R ρg)) (by
          rw [Row2.subst_fields]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
        rw [Row2.lookup_subst_rowVar (Jg_rowVar R ρg)] at hl
        obtain ⟨s₀, hl₀, rfl⟩ := Option.map_eq_some_iff.mp hl
        have hm := List.mem_of_lookup hl₀
        obtain ⟨tk, rk, bk⟩ := fieldOk _ hm
        obtain ⟨tk', rk', bk'⟩ := fieldOk' p hp
        refine ⟨s₀, hl₀, fun st₁ ρ₁ hs₁ ha₁ he₁ => ?_⟩
        have hsub' : SubXH Δ m (s₀.subst (Jg R ρ₁)) (p.2.subst (Jg R ρ₁)) := by
          rw [Sig2.subst_Jg_agree ha₁ _ bk, Sig2.subst_Jg_agree ha₁ _ bk']; exact hsub
        exact gSub2_complete f sc s₀ p.2 st₁ Δ R U ρ₁ m hsub' (by omega) hs₁ (h.mono he₁)
          (tk.agree ha₁ bk) (tk'.agree ha₁ bk') rk rk' (bk.mono he₁.next) (bk'.mono he₁.next)
      obtain ⟨st', ρ', h', hs', ha'⟩ := gRec2_fold_complete H _ st ρg hs (.refl _ _) (.refl _)
      exact ⟨st', ρ', by simp only [gRec2, htl', ite_true]; exact h', hs', ha'⟩
end

end Main


/-! ## M2 for unrooted types: completeness for exact rows -/

theorem Ty.mem_fvs_subst_var {ρ : Subst} {h : Nat} (hρ : ρ h = .var h) :
    ∀ t : Ty, h ∈ t.fvs → h ∈ (t.subst ρ).fvs := fun t ht => by
  rw [Ty.fvs_subst]; exact List.mem_flatMap.mpr ⟨h, ht, by simp [hρ, Ty.fvs]⟩

theorem G2.isFlex_false {st : G2} {g : Nat} (h : ∀ x ∈ st.flex, x.1 ≠ g) : st.isFlex g = false := by
  simp only [G2.isFlex, List.any_eq_false, beq_iff_eq]; exact fun x hx e => h x hx e

/-- **M2 for unrooted type variables (completeness, stage 1).** If `∃ks. Σ ≤ ∃ks'. Σ'` holds
with exact row witnesses at every level, `matchG2` succeeds with enough fuel. The outer witnesses
need not respect levels (`ASubXA`), so this also covers application. -/
theorem matchG2_completeA {f n : Nat} {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    (hd : ASubXA Γ n (.ex ks s) (.ex ks' s')) (hn : n ≤ f + 1) :
    (matchG2 f Γ (.ex ks s) (.ex ks' s')).isSome := by
  let st₀ : G2 := { next := 0, flex := [], eqs := [] }
  have hs₀ : SPt st₀ Ty.var :=
    ⟨fun _ h => by simp [st₀] at h, fun _ _ => rfl, fun _ h => by simp [st₀] at h,
      fun _ h => by simp [st₀] at h, fun _ h => by simp [st₀] at h⟩
  have h₀ : ScPt Γ [] st₀ Γ (· / 2) gOuter := by
    refine ⟨fun _ h => by simp at h, fun g hg => ?_, fun g g' hg hg' e => ?_, fun v _ => ?_⟩
    · rcases hg with hg | hg
      · simp [kindOfG, hg]
      · simp at hg
    · rcases hg with hg | hg
      · rcases hg' with hg' | hg'
        · omega
        · simp at hg'
      · simp at hg
    · exact ⟨.inl (by simp only [gOuter]; omega), by simp only [gOuter]; omega⟩
  have hodd : ∀ i, (Ty.var : Subst) (gOuter i) = .var (gOuter i) := fun _ => rfl
  have eS : (s.subst (outG.lift ks.length)).subst ((Jg (· / 2) Ty.var).lift ks.length) = s := by
    rw [Sig2.subst_comp, Sig2.subst_ext (outG_read hodd _), Sig2.subst_id]
  have eT : (s'.subst (outG.lift ks'.length)).subst ((Jg (· / 2) Ty.var).lift ks'.length) = s' := by
    rw [Sig2.subst_comp, Sig2.subst_ext (outG_read hodd _), Sig2.subst_id]
  have hd' : ASubXA Γ n ((ASig2.ex ks (s.subst (outG.lift ks.length))).subst (Jg (· / 2) Ty.var))
      ((ASig2.ex ks' (s'.subst (outG.lift ks'.length))).subst (Jg (· / 2) Ty.var)) := by
    simp only [ASig2.subst, eS, eT]; exact hd
  -- outer ids are odd: in scope and existing
  have tyOk : ∀ {k : List Kind2} {t : Sig2},
      TyOkG Ty.var [] (ASig2.ex k (t.subst (outG.lift k.length))).tyFv := fun g hg h hh => by
    simp only [ASig2.tyFv] at hg
    simp only [Ty.fvs, List.mem_singleton] at hh; subst hh
    exact .inl (outG_ty hg)
  have rowOk : ∀ {k : List Kind2} {t : Sig2},
      RowOkG [] (ASig2.ex k (t.subst (outG.lift k.length))).rowFv := fun g hg => by
    simp only [ASig2.rowFv] at hg; exact .inl (outG_row hg)
  have bnd : ∀ {k : List Kind2} {t : Sig2},
      BndG st₀ (ASig2.ex k (t.subst (outG.lift k.length))).tyFv := fun g hg => by
    simp only [ASig2.tyFv] at hg; exact .inl (outG_ty hg)
  obtain ⟨st, ρ', hgen, hsp, -⟩ := gASub2_complete (f + 1) [] _ _ st₀ Γ (· / 2) gOuter Ty.var n
    hd' hn hs₀ h₀ tyOk tyOk rowOk rowOk bnd bnd
  simp only [gASub2, List.append_nil] at hgen
  split at hgen
  · cases hgen
  · rename_i st₂ σw hw
    -- the equations have a unifier
    have hrig : RigidInjP (2 * st.next + 2 * Γ.length + 2) st.isFlex ρ' := by
      have nf : ∀ i, ¬ Flex (2 * st.next + 2 * Γ.length + 2) st.isFlex i → ∀ x ∈ st.flex, x.1 ≠ i :=
        fun i hi x hx e => hi ⟨by have := (hsp.bound x hx).2; omega, by
          simp only [G2.isFlex, List.any_eq_true, beq_iff_eq]; exact ⟨x, hx, e⟩⟩
      refine ⟨fun i hi => ⟨i, hsp.fixr i (nf i hi)⟩, fun i i' hi hi' e => ?_⟩
      rw [hsp.fixr i (nf i hi), hsp.fixr i' (nf i' hi')] at e
      exact Ty.var.inj e
    obtain ⟨θ, hθ⟩ := unifyP_complete _ _ ρ' hrig st.eqs hsp.eqs
    have spec := unifyP_spec _ _ _ _ hθ
    -- the escape check passes
    have hesc : (st.flex.all fun (x : Nat × List Nat) =>
        (groundG st.isFlex θ x.1).fv.all fun h => h % 2 = 1 || h ∈ x.2) = true := by
      refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun h hh => ?_
      rw [Ty.fv_eq_fvs] at hh
      simp only [groundG] at hh
      rw [Ty.fvs_subst] at hh
      obtain ⟨h₀, hh₀, hh⟩ := List.mem_flatMap.mp hh
      by_cases hf : st.isFlex h₀ = true
      · simp [hf, Ty.fvs] at hh
      · simp only [hf, Bool.false_eq_true, ite_false, Ty.fvs, List.mem_singleton] at hh
        subst hh
        have hfix : ρ' h = .var h := hsp.fixr h fun y hy e => hf (by
          simp only [G2.isFlex, List.any_eq_true, beq_iff_eq]; exact ⟨y, hy, e⟩)
        have := Ty.mem_fvs_subst_var hfix _ hh₀
        rw [spec.mgu ρ' hsp.eqs] at this
        rcases hsp.flexok x hx h this with h₁ | h₁
        · simp [h₁]
        · simp [h₁]
    simp only [st₀] at hw hgen
    simp only [matchG2, hw, hgen, hθ, hesc, ite_true, Option.isSome_some]

theorem matchG2_complete {f n : Nat} {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    (hd : ASubXH Γ n (.ex ks s) (.ex ks' s')) (hn : n ≤ f + 1) :
    (matchG2 f Γ (.ex ks s) (.ex ks' s')).isSome := matchG2_completeA hd.app hn

end RowModules
