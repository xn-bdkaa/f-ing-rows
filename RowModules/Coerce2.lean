import RowModules.Ops2
import RowModules.Translate2
import RowModules.Solve2

/-!
# Coercions with tails (spec §6, C2)

`coe2 Σ Σ'` builds a target function `⟦Σ⟧ → ⟦Σ'⟧`, generalizing Layer 1's `coe`. It follows the
checker `subA` (same fuel, same witness choice: exact remainder first, then the D8 solver).

* Equal signatures get the identity; `[= Ξ]` and `[= r]` get the dummy `λ_. {}` (lazy
  flattening, D6′: components carry no data).
* **Records** are rebuilt following the *target's* nesting. A field of the target is found in the
  source by its **access path**: the `•` steps through the source's nested tails, then the label
  (`Row2.access`). The target's tail `..ρ` is the source's `•` field at the end of its own nesting
  (`Row2.tailAccess`); a nested tail `..(r)` of the target is rebuilt as a record from the same
  source. So `{r} ≤ {flat(r)}` and back are both coercions, and nesting is invisible.
* **Functors** instantiate the left functor with the chosen witnesses, as types: `⟦τ⟧` at type
  binders, `⟦r⟧` at row binders (T1).
* **Abstract signatures** unpack, coerce, and repack.

**C2** (`coe2_typed`): whenever `coe2 Σ Σ' = some f` for well-kinded Σ, Σ', then
`f : ⟦Σ⟧ → ⟦Σ'⟧` in every target context. Translation uses T1, which needs well-kindedness, so
`coe2` checks that the witnesses are well-kinded (the exact ones always are).
-/

namespace RowModules

/-! ## Well-kindedness, decidably -/

def Ty.wkB (Γ : Ctx2) : Ty → Bool
  | .var i => Γ[i]? == some .ty
  | .int => true
  | .base _ => true
  | .arr a b => a.wkB Γ && b.wkB Γ

mutual
  def Sig2.wkB (Γ : Ctx2) : Sig2 → Bool
    | .val t => t.wkB Γ
    | .typ t => t.wkB Γ
    | .sig x => x.wkB Γ
    | .str r => r.wkB Γ
    | .rcomp r => r.wkB Γ
    | .fct ks s x => s.wkB (ks ++ Γ) && x.wkB (ks ++ Γ)
  def ASig2.wkB (Γ : Ctx2) : ASig2 → Bool
    | .ex ks s => s.wkB (ks ++ Γ)
  def Row2.wkB (Γ : Ctx2) : Row2 → Bool
    | .nil => true
    | .cons _ s r => s.wkB Γ && r.wkB Γ
    | .tail t => t.wkB Γ
  def Tail2.wkB (Γ : Ctx2) : Tail2 → Bool
    | .var j => match Γ[j]? with
      | some (.row _) => true
      | _ => false
    | .nest r => r.wkB Γ
end

theorem Ty.wkB_sound {Γ : Ctx2} : ∀ t : Ty, t.wkB Γ = true → t.WK Γ
  | .var i, h => by simpa [Ty.wkB, Ty.WK] using h
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, h => by
      simp only [Ty.wkB, Bool.and_eq_true] at h
      exact ⟨Ty.wkB_sound a h.1, Ty.wkB_sound b h.2⟩

mutual
  theorem Sig2.wkB_sound {Γ : Ctx2} : ∀ s : Sig2, s.wkB Γ = true → s.WK Γ
    | .val t, h => Ty.wkB_sound t h
    | .typ t, h => Ty.wkB_sound t h
    | .sig x, h => ASig2.wkB_sound x h
    | .str r, h => Row2.wkB_sound r h
    | .rcomp r, h => Row2.wkB_sound r h
    | .fct ks s x, h => by
        simp only [Sig2.wkB, Bool.and_eq_true] at h
        exact ⟨Sig2.wkB_sound s h.1, ASig2.wkB_sound x h.2⟩
  theorem ASig2.wkB_sound {Γ : Ctx2} : ∀ x : ASig2, x.wkB Γ = true → x.WK Γ
    | .ex ks s, h => Sig2.wkB_sound (Γ := ks ++ Γ) s h
  theorem Row2.wkB_sound {Γ : Ctx2} : ∀ r : Row2, r.wkB Γ = true → r.WK Γ
    | .nil, _ => trivial
    | .cons _ s r, h => by
        simp only [Row2.wkB, Bool.and_eq_true] at h
        exact ⟨Sig2.wkB_sound s h.1, Row2.wkB_sound r h.2⟩
    | .tail t, h => Tail2.wkB_sound t h
  theorem Tail2.wkB_sound {Γ : Ctx2} : ∀ t : Tail2, t.wkB Γ = true → t.WK Γ
    | .var j, h => by
        simp only [Tail2.wkB] at h
        split at h
        · rename_i L hL; exact ⟨L, hL⟩
        · simp at h
    | .nest r, h => Row2.wkB_sound r h
end

/-- The witnesses are well-kinded for the binders `ks` under Γ. -/
def witWKB (Γ : Ctx2) (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : Bool :=
  (List.range ks.length).all fun i =>
    match (ks[i]? : Option Kind2) with
    | some Kind2.ty => (ts i).wkB Γ
    | some (Kind2.row _) => (rs i).wkB Γ
    | none => true

/-! ## Kind-respecting substitutions -/

def Subst2.KOk (σ : Subst2) (Δ Γ : Ctx2) : Prop :=
  (∀ i, Δ[i]? = some .ty → (σ.ty i).WK Γ) ∧ (∀ i L, Δ[i]? = some (.row L) → (σ.row i).WK Γ)

theorem Subst2.KOk.lift {σ : Subst2} {Δ Γ : Ctx2} (h : σ.KOk Δ Γ) (ks : List Kind2) :
    (σ.lift ks.length).KOk (ks ++ Δ) (ks ++ Γ) := by
  have hr := Ctx2.RenOk.shift Γ ks
  constructor
  · intro i hi
    simp only [Subst2.lift, Subst.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true, Ty.WK]
      rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
    · simp only [hlt, ite_false]
      rw [List.getElem?_append_right (by omega)] at hi
      exact Ty.WK_rename hr _ (h.1 _ hi)
  · intro i L hi
    simp only [Subst2.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      refine ⟨L, ?_⟩
      rw [List.getElem?_append_left hlt] at hi ⊢; exact hi
    · simp only [hlt, ite_false]
      rw [List.getElem?_append_right (by omega)] at hi
      exact Tail2.WK_rename hr _ (h.2 _ _ hi)

theorem Ty.WK_substK {σ : Subst2} {Δ Γ : Ctx2} (h : σ.KOk Δ Γ) :
    ∀ t : Ty, t.WK Δ → (t.subst σ.ty).WK Γ
  | .var i, ht => h.1 i ht
  | .int, _ => trivial
  | .base _, _ => trivial
  | .arr a b, ht => ⟨Ty.WK_substK h a ht.1, Ty.WK_substK h b ht.2⟩

mutual
  theorem Sig2.WK_substK {σ : Subst2} {Δ Γ : Ctx2} (h : σ.KOk Δ Γ) :
      ∀ s : Sig2, s.WK Δ → (s.subst σ).WK Γ
    | .val t, hs => Ty.WK_substK h t hs
    | .typ t, hs => Ty.WK_substK h t hs
    | .sig x, hs => ASig2.WK_substK h x hs
    | .str r, hs => Row2.WK_substK h r hs
    | .rcomp r, hs => Row2.WK_substK h r hs
    | .fct ks s x, hs => ⟨Sig2.WK_substK (h.lift ks) s hs.1, ASig2.WK_substK (h.lift ks) x hs.2⟩
  theorem ASig2.WK_substK {σ : Subst2} {Δ Γ : Ctx2} (h : σ.KOk Δ Γ) :
      ∀ x : ASig2, x.WK Δ → (x.subst σ).WK Γ
    | .ex ks s, hs => Sig2.WK_substK (h.lift ks) s hs
  theorem Row2.WK_substK {σ : Subst2} {Δ Γ : Ctx2} (h : σ.KOk Δ Γ) :
      ∀ r : Row2, r.WK Δ → (r.subst σ).WK Γ
    | .nil, _ => trivial
    | .cons _ s r, hs => ⟨Sig2.WK_substK h s hs.1, Row2.WK_substK h r hs.2⟩
    | .tail t, hs => Tail2.WK_substK h t hs
  theorem Tail2.WK_substK {σ : Subst2} {Δ Γ : Ctx2} (h : σ.KOk Δ Γ) :
      ∀ t : Tail2, t.WK Δ → (t.subst σ).WK Γ
    | .var j, ⟨L, hL⟩ => h.2 j L hL
    | .nest r, hs => Row2.WK_substK h r hs
end

/-- An instantiation with well-kinded witnesses respects kinds. -/
theorem Subst2.inst_kok {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hw : witWKB (ks' ++ Γ) ks ts rs = true) :
    (Subst2.inst ks.length ks'.length ts rs).KOk (ks ++ Γ) (ks' ++ Γ) := by
  have get : ∀ i (hi : i < ks.length), (match (ks[i]? : Option Kind2) with
      | some Kind2.ty => (ts i).wkB (ks' ++ Γ)
      | some (Kind2.row _) => (rs i).wkB (ks' ++ Γ)
      | none => true) = true := fun i hi => List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  constructor
  · intro i hi
    simp only [Subst2.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      have := get i hlt
      rw [List.getElem?_append_left hlt] at hi
      rw [hi] at this
      exact Ty.wkB_sound _ this
    · simp only [hlt, ite_false, Ty.WK]
      rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega)]
      simpa using hi
  · intro i L hi
    simp only [Subst2.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      have := get i hlt
      rw [List.getElem?_append_left hlt] at hi
      rw [hi] at this
      exact Tail2.wkB_sound _ this
    · simp only [hlt, ite_false]
      rw [List.getElem?_append_right (by omega)] at hi
      refine ⟨L, ?_⟩
      rw [List.getElem?_append_right (by omega)]
      simpa using hi

/-! ## Access paths -/

/-- Projections along a path. -/
def Tm.projs (e : Tm) : List Label → Tm
  | [] => e
  | l :: p => Tm.projs (.proj e l) p

def FTy.lookupPath (T : FTy) : List Label → Option FTy
  | [] => some T
  | l :: p => (T.lookup l).bind (FTy.lookupPath · p)

theorem Tm.infer_projs {Γ : List FTy} : ∀ (p : List Label) {e : Tm} {T A : FTy},
    Tm.infer Γ e = some T → T.lookupPath p = some A → Tm.infer Γ (e.projs p) = some A
  | [], _, _, _, he, hp => by simp [FTy.lookupPath] at hp; subst hp; exact he
  | l :: p, e, T, A, he, hp => by
      simp only [FTy.lookupPath, Option.bind_eq_some_iff] at hp
      obtain ⟨B, hB, hp⟩ := hp
      exact Tm.infer_projs p (Tm.infer_proj he hB) hp

/-- Where field `l` of the flat view sits in `⟦r⟧`: `•` steps, then `l`. Named labels before it
must not be `•`, so that `•` finds the tail. -/
def Row2.access (l : Label) : Row2 → Option (List Label × Sig2)
  | .nil => none
  | .cons k c rest =>
      if k = l then some ([l], c)
      else if k = tailLabel then none
      else Row2.access l rest
  | .tail (.var _) => none
  | .tail (.nest r) => (Row2.access l r).map fun pc => (tailLabel :: pc.1, pc.2)

/-- Where the flat view's tail variable sits in `⟦r⟧`. -/
def Row2.tailAccess : Row2 → Option (List Label × Nat)
  | .nil => none
  | .cons k _ rest => if k = tailLabel then none else Row2.tailAccess rest
  | .tail (.var j) => some ([tailLabel], j)
  | .tail (.nest r) => (Row2.tailAccess r).map fun pj => (tailLabel :: pj.1, pj.2)

/-- An access path starts with the label or `•`. -/
theorem Row2.access_shape {l : Label} : ∀ {r : Row2} {p : List Label} {c : Sig2},
    r.access l = some (p, c) → ∃ q p', p = q :: p' ∧ (q = l ∨ q = tailLabel)
  | .nil, _, _, h => by simp [Row2.access] at h
  | .cons k c' rest, p, c, h => by
      simp only [Row2.access] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨l, [], h.1.symm, Or.inl rfl⟩
      · split at h
        · simp at h
        · exact Row2.access_shape h
  | .tail (.var _), _, _, h => by simp [Row2.access] at h
  | .tail (.nest r), p, c, h => by
      simp only [Row2.access, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', _⟩, _, e⟩ := h
      simp only [Prod.mk.injEq] at e
      exact ⟨tailLabel, p', e.1.symm, Or.inr rfl⟩

theorem Row2.access_tr {l : Label} : ∀ {r : Row2} {p : List Label} {c : Sig2},
    r.access l = some (p, c) → r.tr.lookupPath p = some c.tr
  | .nil, _, _, h => by simp [Row2.access] at h
  | .cons k c' rest, p, c, h => by
      simp only [Row2.access] at h
      split at h
      · rename_i e; subst e
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Row2.tr, FTy.lookupPath, FTy.lookup]
      · split at h
        · simp at h
        · rename_i hk hkt
          have ih := Row2.access_tr h
          -- the first label of p is l or •, neither of which is k
          obtain ⟨q, p', rfl, hq⟩ := Row2.access_shape h
          have hq : q ≠ k := by
            rcases hq with rfl | rfl
            · exact fun e => hk e.symm
            · exact fun e => hkt e.symm
          simp only [Row2.tr, FTy.lookupPath, FTy.lookup, hq, ite_false] at ih ⊢
          exact ih
  | .tail (.var _), _, _, h => by simp [Row2.access] at h
  | .tail (.nest r), p, c, h => by
      simp only [Row2.access, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', c'⟩, h', e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [Row2.tr, Tail2.tr, FTy.lookupPath, FTy.lookup, Row2.access_tr h']


theorem Row2.tailAccess_shape : ∀ {r : Row2} {p : List Label} {j : Nat},
    r.tailAccess = some (p, j) → ∃ p', p = tailLabel :: p'
  | .nil, _, _, h => by simp [Row2.tailAccess] at h
  | .cons k _ rest, p, j, h => by
      simp only [Row2.tailAccess] at h
      split at h
      · simp at h
      · exact Row2.tailAccess_shape h
  | .tail (.var _), p, _, h => by
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], h.1.symm⟩
  | .tail (.nest r), p, j, h => by
      simp only [Row2.tailAccess, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', _⟩, _, e⟩ := h
      simp only [Prod.mk.injEq] at e
      exact ⟨p', e.1.symm⟩

theorem Row2.tailAccess_tr : ∀ {r : Row2} {p : List Label} {j : Nat},
    r.tailAccess = some (p, j) → r.tr.lookupPath p = some (.var j)
  | .nil, _, _, h => by simp [Row2.tailAccess] at h
  | .cons k c rest, p, j, h => by
      simp only [Row2.tailAccess] at h
      split at h
      · simp at h
      · rename_i hk
        have ih := Row2.tailAccess_tr h
        obtain ⟨p', rfl⟩ := Row2.tailAccess_shape h
        have hq : tailLabel ≠ k := fun e => hk e.symm
        simp only [Row2.tr, FTy.lookupPath, FTy.lookup, hq, ite_false] at ih ⊢
        exact ih
  | .tail (.var _), p, j, h => by
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Row2.tr, Tail2.tr, FTy.lookupPath, FTy.lookup]
  | .tail (.nest r), p, j, h => by
      simp only [Row2.tailAccess, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', j'⟩, h', e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [Row2.tr, Tail2.tr, FTy.lookupPath, FTy.lookup, Row2.tailAccess_tr h']

theorem Row2.access_WK {Γ : Ctx2} {l : Label} : ∀ {r : Row2} {p : List Label} {c : Sig2},
    r.WK Γ → r.access l = some (p, c) → c.WK Γ
  | .nil, _, _, _, h => by simp [Row2.access] at h
  | .cons k c' rest, p, c, hw, h => by
      simp only [Row2.access] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h; exact hw.1
      · split at h
        · simp at h
        · exact Row2.access_WK hw.2 h
  | .tail (.var _), _, _, _, h => by simp [Row2.access] at h
  | .tail (.nest r), p, c, hw, h => by
      simp only [Row2.access, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', c'⟩, h', e⟩ := h
      simp only [Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact Row2.access_WK (r := r) hw h'

/-! ## Witness choice, as in the checker -/

/-- The checks (fct) makes on candidate witnesses. -/
def fctOk (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2)
    (ks' : List Kind2) (s' : Sig2) (x' : ASig2) (ts : Nat → Ty) (rs : Nat → Tail2) : Bool :=
  witFitsB (ks' ++ Γ) ks rs && witWKB (ks' ++ Γ) ks ts rs &&
    subA sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) &&
    asubA sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x'

/-- The witnesses (fct) uses: the exact ones if they pass, else the solver's. -/
def pickFct (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2)
    (ks' : List Kind2) (s' : Sig2) (x' : ASig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  match wits ks s' s with
  | some (ts, rs) =>
    if fctOk sv f Γ ks s x ks' s' x' ts rs then some (ts, rs) else
      match sv f (ks' ++ Γ) ks [(x, x', true), (.ex [] s, .ex [] s', false)] with
      | some (ts', rs') => if fctOk sv f Γ ks s x ks' s' x' ts' rs' then some (ts', rs') else none
      | none => none
  | none =>
      match sv f (ks' ++ Γ) ks [(x, x', true), (.ex [] s, .ex [] s', false)] with
      | some (ts', rs') => if fctOk sv f Γ ks s x ks' s' x' ts' rs' then some (ts', rs') else none
      | none => none

/-- The checks (ex) makes on candidate witnesses. -/
def exOk (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2)
    (ks' : List Kind2) (s' : Sig2) (ts : Nat → Ty) (rs : Nat → Tail2) : Bool :=
  witFitsB (ks ++ Γ) ks' rs && witWKB (ks ++ Γ) ks' ts rs &&
    subA sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))

/-- The witnesses (ex) uses. -/
def pickEx (sv : Solver) (f : Nat) (Γ : Ctx2) (ks : List Kind2) (s : Sig2)
    (ks' : List Kind2) (s' : Sig2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  match wits ks' s s' with
  | some (ts, rs) =>
    if exOk sv f Γ ks s ks' s' ts rs then some (ts, rs) else
      match sv f (ks ++ Γ) ks' [(.ex [] s', .ex [] s, false)] with
      | some (ts', rs') => if exOk sv f Γ ks s ks' s' ts' rs' then some (ts', rs') else none
      | none => none
  | none =>
      match sv f (ks ++ Γ) ks' [(.ex [] s', .ex [] s, false)] with
      | some (ts', rs') => if exOk sv f Γ ks s ks' s' ts' rs' then some (ts', rs') else none
      | none => none

theorem pickFct_ok {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2}
    {ks' : List Kind2} {s' : Sig2} {x' : ASig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickFct sv f Γ ks s x ks' s' x' = some (ts, rs)) :
    fctOk sv f Γ ks s x ks' s' x' ts rs = true := by
  unfold pickFct at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; assumption
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; assumption
        · cases h
      · cases h
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; assumption
      · cases h
    · cases h

theorem pickEx_ok {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2}
    {ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickEx sv f Γ ks s ks' s' = some (ts, rs)) : exOk sv f Γ ks s ks' s' ts rs = true := by
  unfold pickEx at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; assumption
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; assumption
        · cases h
      · cases h
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; assumption
      · cases h
    · cases h

theorem pickFct_wk {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2}
    {ks' : List Kind2} {s' : Sig2} {x' : ASig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickFct sv f Γ ks s x ks' s' x' = some (ts, rs)) : witWKB (ks' ++ Γ) ks ts rs = true := by
  have := pickFct_ok h
  simp only [fctOk, Bool.and_eq_true] at this
  exact this.1.1.2

theorem pickEx_wk {sv : Solver} {f : Nat} {Γ : Ctx2} {ks : List Kind2} {s : Sig2}
    {ks' : List Kind2} {s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : pickEx sv f Γ ks s ks' s' = some (ts, rs)) : witWKB (ks ++ Γ) ks' ts rs = true := by
  have := pickEx_ok h
  simp only [exOk, Bool.and_eq_true] at this
  exact this.1.2

/-- The witness types of an instantiation, as a list. -/
def Subst2.witTys (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) : List FTy :=
  (List.range ks.length).map (Subst2.instF ks ts rs)

/-! ## The generator -/

mutual
  def coe2 (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Option Tm
    | 0, _, _, _ => none
    | f + 1, Γ, s, t =>
      if s = t then some (.lam s.tr (.var 0)) else
      match s, t with
      | .str r, .str r' => (coeR sv f Γ r r').map (.lam r.tr)
      | .rcomp r, .rcomp r' => some (.lam (Sig2.rcomp r).tr (.lam r'.tr .rnil))
      | .sig x, .sig y => some (.lam (Sig2.sig x).tr (.lam y.tr .rnil))
      | .fct ks s₀ x, .fct ks' s' x' =>
        match pickFct sv f Γ ks s₀ x ks' s' x' with
        | none => none
        | some (ts, rs) =>
          match coe2 sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts rs)),
            coeA2 sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' with
          | some cd, some cc => some (.lam (Sig2.fct ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
              (.app cc (.app (.tapp (.var 1) (Subst2.witTys ks ts rs)) (.app cd (.var 0)))))))
          | _, _ => none
      | _, _ => none
  termination_by f => (f, 0, 0)
  /-- The body of a record coercion, with the source record as term variable 0; it follows the
  target row's nesting. -/
  def coeR (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Option Tm
    | _, _, _, .nil => some .rnil
    | f, Γ, r, .cons l c' rest =>
      match r.access l with
      | none => none
      | some (p, c) =>
        match coe2 sv f Γ c c', coeR sv f Γ r rest with
        | some k, some t => some (.rcons l (.app k ((Tm.var 0).projs p)) t)
        | _, _ => none
    | _, _, r, .tail (.var j) =>
      match r.tailAccess with
      | some (p, j') => if j' = j then some (.rcons tailLabel ((Tm.var 0).projs p) .rnil) else none
      | none => none
    | f, Γ, r, .tail (.nest r'') => (coeR sv f Γ r r'').map fun t => .rcons tailLabel t .rnil
  termination_by f _ _ r' => (f, 1, sizeOf r')
  def coeA2 (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Option Tm
    | 0, _, _, _ => none
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      match pickEx sv f Γ ks s ks' s' with
      | none => none
      | some (ts, rs) =>
        match coe2 sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) with
        | some c => some (.lam (ASig2.ex ks s).tr (.unpack ks.length (.var 0)
            (.pack (Subst2.witTys ks' ts rs) (.app c (.var 0))
              (s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)))))
        | none => none
  termination_by f => (f, 0, 0)
end

/-! ## C2: coercions are well-typed -/

/-- Applying `∀ks. A` (shifted under `m` binders) to the witness types gives `A` instantiated:
the type-level side of T1. -/
theorem Subst2.tapp_inst_tr (ks : List Kind2) (Γ : Ctx2) (m : Nat) (ts : Nat → Ty)
    (rs : Nat → Tail2) (A : FTy) :
    (A.subst ((Subst.shiftBy m).lift ks.length)).fsubst
        (FSubst.inst ks.length (FSubst.ofList (Subst2.witTys ks ts rs))) =
      A.fsubst ((Subst2.inst ks.length m ts rs).toF (ks ++ Γ)) := by
  rw [FTy.subst_eq_fsubst, FTy.fsubst_comp]
  apply FTy.fsubst_ext
  intro i
  by_cases hi : i < ks.length
  · simp only [Subst.toF, Subst.lift, hi, ite_true, Ty.toF, FTy.fsubst, FSubst.inst,
      FSubst.ofList, Subst2.witTys, Subst2.toF, Subst2.inst, List.getElem?_append_left hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some, Subst2.instF]
  · simp only [Subst.toF, Subst.lift, hi, ite_false, Subst.shiftBy, Ty.shift, Ty.rename, Ty.toF,
      FTy.fsubst, FSubst.inst, show ¬ (i - ks.length + m + ks.length < ks.length) by omega,
      Subst2.toF, Subst2.inst, List.getElem?_append_right (Nat.le_of_not_lt hi)]
    have e : i - ks.length + m + ks.length - ks.length = i - ks.length + m := by omega
    rw [e]
    cases Γ[i - ks.length]? with
    | none => rfl
    | some k => cases k <;> rfl

theorem Subst2.witTys_length (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) :
    (Subst2.witTys ks ts rs).length = ks.length := by simp [Subst2.witTys]

mutual
  theorem coe2_typed (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2) (e : Tm)
      (Γt : List FTy), s.WK Γ → t.WK Γ → coe2 sv f Γ s t = some e →
        Tm.infer Γt e = some (.arr s.tr t.tr)
    | 0, _, _, _, _, _, _, _, h => by simp [coe2] at h
    | f + 1, Γ, s, t, e, Γt, hs, ht, h => by
        unfold coe2 at h
        by_cases hst : s = t
        · simp only [hst, ite_true, Option.some.injEq] at h
          subst h; subst hst; simp [Tm.infer]
        · simp only [hst, ite_false] at h
          split at h
          · -- records
            rename_i r r'
            obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
            exact Tm.infer_lam (coeR_typed sv f Γ r r' b Γt hs ht hb)
          · simp only [Option.some.injEq] at h; subst h; simp [Tm.infer, Sig2.tr]
          · simp only [Option.some.injEq] at h; subst h; simp [Tm.infer, Sig2.tr]
          · -- functors
            rename_i ks s₀ x ks' s' x'
            split at h
            · simp at h
            · rename_i ts rs hp
              split at h
              · rename_i cd cc hcd hcc
                simp only [Option.some.injEq] at h
                subst h
                have hk := Subst2.inst_kok (pickFct_wk hp)
                obtain ⟨hs₀, hx⟩ := hs
                obtain ⟨hs', hx'⟩ := ht
                obtain ⟨Γ₂, hΓ₂⟩ : ∃ Γ₂, Γ₂ = s'.tr :: FCtx.shift ks'.length
                    ((Sig2.fct ks s₀ x).tr :: Γt) := ⟨_, rfl⟩
                have h1 := coe2_typed sv f _ _ _ cd Γ₂ hs' (Sig2.WK_substK hk s₀ hs₀) hcd
                have h2 := coeA2_typed sv f _ _ _ cc Γ₂ (ASig2.WK_substK hk x hx) hx' hcc
                rw [Sig2.tr_subst _ s₀ hs₀] at h1
                rw [ASig2.tr_subst _ x hx] at h2
                have hf : Tm.infer Γ₂ (.var 1) = some (.all ks.length
                    ((FTy.arr s₀.tr x.tr).subst ((Subst.shiftBy ks'.length).lift ks.length))) := by
                  rw [hΓ₂]; rfl
                have hv := Tm.infer_tapp (ts := Subst2.witTys ks ts rs) hf
                  (Subst2.witTys_length ks ts rs)
                rw [Subst2.tapp_inst_tr ks Γ] at hv
                simp only [FTy.fsubst] at hv
                have h0 : Tm.infer Γ₂ (.var 0) = some s'.tr := by rw [hΓ₂]; rfl
                have hb := Tm.infer_app h2 (Tm.infer_app hv (Tm.infer_app h1 h0))
                rw [hΓ₂] at hb
                exact Tm.infer_lam (Tm.infer_tlam (Tm.infer_lam hb))
              · simp at h
          · simp at h
  termination_by f => (f, 0, 0)
  theorem coeR_typed (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2) (e : Tm)
      (Γt : List FTy), r.WK Γ → r'.WK Γ → coeR sv f Γ r r' = some e →
        Tm.infer (r.tr :: Γt) e = some r'.tr
    | _, _, _, .nil, e, _, _, _, h => by
        simp only [coeR, Option.some.injEq] at h; subst h; rfl
    | f, Γ, r, .cons l c' rest, e, Γt, hr, hr', h => by
        simp only [coeR] at h
        split at h
        · simp at h
        · rename_i p c hac
          split at h
          · rename_i k t hk ht
            simp only [Option.some.injEq] at h
            subst h
            have h1 := coe2_typed sv f Γ c c' k (r.tr :: Γt) (Row2.access_WK hr hac) hr'.1 hk
            have h2 := coeR_typed sv f Γ r rest t Γt hr hr'.2 ht
            have hp := Tm.infer_projs (Γ := r.tr :: Γt) p (e := .var 0) rfl (Row2.access_tr hac)
            exact Tm.infer_rcons (Tm.infer_app h1 hp) h2
          · simp at h
    | _, _, r, .tail (.var j), e, Γt, _, _, h => by
        simp only [coeR] at h
        split at h
        · rename_i p j' hta
          split at h
          · rename_i hj
            subst hj
            simp only [Option.some.injEq] at h
            subst h
            have hp := Tm.infer_projs (Γ := r.tr :: Γt) p (e := .var 0) rfl (Row2.tailAccess_tr hta)
            exact Tm.infer_rcons hp rfl
          · simp at h
        · simp at h
    | f, Γ, r, .tail (.nest r''), e, Γt, hr, hr', h => by
        simp only [coeR] at h
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
        exact Tm.infer_rcons (coeR_typed sv f Γ r r'' t Γt hr hr' ht) rfl
  termination_by f _ _ r' => (f, 1, sizeOf r')
  theorem coeA2_typed (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2) (e : Tm)
      (Γt : List FTy), x.WK Γ → y.WK Γ → coeA2 sv f Γ x y = some e →
        Tm.infer Γt e = some (.arr x.tr y.tr)
    | 0, _, _, _, _, _, _, _, h => by simp [coeA2] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', e, Γt, hx, hy, h => by
        simp only [coeA2] at h
        split at h
        · simp at h
        · rename_i ts rs hp
          split at h
          · rename_i c hc
            simp only [Option.some.injEq] at h
            subst h
            have hk := Subst2.inst_kok (pickEx_wk hp)
            obtain ⟨Γ', hΓ'⟩ : ∃ Γ', Γ' = s.tr :: FCtx.shift ks.length ((ASig2.ex ks s).tr :: Γt) :=
              ⟨_, rfl⟩
            have h1 := coe2_typed sv f _ _ _ c Γ' hx (Sig2.WK_substK hk s' hy) hc
            rw [Sig2.tr_subst _ s' hy] at h1
            have h0 : Tm.infer Γ' (.var 0) = some s.tr := by rw [hΓ']; rfl
            have hp' := Tm.infer_pack (ts := Subst2.witTys ks' ts rs)
              (B := s'.tr.subst ((Subst.shiftBy ks.length).lift ks'.length)) (Tm.infer_app h1 h0)
              (by rw [Subst2.witTys_length, Subst2.tapp_inst_tr ks' Γ])
            rw [Subst2.witTys_length] at hp'
            rw [hΓ'] at hp'
            have hu := Tm.infer_unpack (C := (ASig2.ex ks' s').tr) (n := ks.length) (B := s.tr)
              (Γ := (ASig2.ex ks s).tr :: Γt) (e₁ := .var 0) rfl hp'
            exact Tm.infer_lam hu
          · simp at h
  termination_by f => (f, 0, 0)
end

end RowModules
