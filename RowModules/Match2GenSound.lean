import RowModules.Match2Gen
import RowModules.Match2Complete
import RowModules.NormalForm2Canon
import RowModules.Join2bLacks

/-!
# Soundness of matching with unrooted type variables (M2)

`matchG2_sound`: if `matchG2` returns witnesses, then `∃ks. Σ ≤ ∃ks'. Σ'` holds with them.

**Interpretation.** After solving, a global id is read back in a local context Δ through a
renaming ρ (constants and outer variables to Δ's variables) after the solution θ:
`J ρ θ = ⟨g ↦ (θ g)[ρ], g ↦ ρ g⟩`. Going under a binder of arity n extends ρ with the new
constants and shifts the rest; the escape check makes θ's images mention only ids in scope, so
the interpretation of everything already met is just shifted.

**State.** The generator's state only grows (`G2.Ext`); flexible slots are even, and fresh when
added, so constants allocated later are never flexible.
-/

namespace RowModules

/-! ## The state only grows -/

/-- `b` extends `a`: more equations and flexible slots; new slots above `a`'s counter, below
`b`'s. -/
structure G2.Ext (a b : G2) : Prop where
  next : a.next ≤ b.next
  eqs : ∀ e ∈ a.eqs, e ∈ b.eqs
  flex : ∀ x ∈ a.flex, x ∈ b.flex
  fresh : ∀ x ∈ b.flex, x ∈ a.flex ∨ (2 * a.next ≤ x.1 ∧ x.1 < 2 * b.next ∧ x.1 % 2 = 0)

theorem G2.Ext.refl (a : G2) : G2.Ext a a := ⟨Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

theorem G2.Ext.trans {a b c : G2} (h : G2.Ext a b) (h' : G2.Ext b c) : G2.Ext a c := by
  refine ⟨Nat.le_trans h.next h'.next, fun e he => h'.eqs e (h.eqs e he),
    fun x hx => h'.flex x (h.flex x hx), fun x hx => ?_⟩
  rcases h'.fresh x hx with hx | ⟨a₁, a₂, a₃⟩
  · rcases h.fresh x hx with hx | ⟨b₁, b₂, b₃⟩
    · exact .inl hx
    · exact .inr ⟨b₁, by have := h'.next; omega, b₃⟩
  · exact .inr ⟨by have := h.next; omega, a₂, a₃⟩

theorem G2.Ext.addEq (st : G2) (e : Eqn) : G2.Ext st (st.addEq e) :=
  ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => .inl h⟩

theorem G2.Ext.addDEqs (st : G2) (E : List DEqn) : G2.Ext st (st.addDEqs E) :=
  ⟨Nat.le_add_right _ _, fun _ h => List.mem_append_right _ h, fun _ h => h, fun _ h => .inl h⟩

theorem G2.consts_ext (st : G2) (ks : List Kind2) : G2.Ext st (st.consts ks).2.1 :=
  ⟨Nat.le_add_right _ _, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩

theorem G2.consts_next (st : G2) (ks : List Kind2) : (st.consts ks).2.1.next = st.next + ks.length := rfl

theorem G2.consts_flex (st : G2) (ks : List Kind2) : (st.consts ks).2.1.flex = st.flex := rfl

/-- What `wits` returns: fresh flexible slots for the type binders (scope `sc`), exact
remainders that fit for the row binders. -/
theorem G2.wits_spec {Γ : Ctx2} {st st' : G2} {sc : Scope} {ks : List Kind2} {src tgt : Sig2}
    {σw : Subst2} (h : st.wits Γ sc ks src tgt = some (st', σw)) :
    st'.next = st.next + ks.length ∧ st'.eqs = st.eqs ∧
      (∀ x, x ∈ st'.flex ↔ x ∈ st.flex ∨
        ∃ i, ∃ hi : i < ks.length, ks[i] = .ty ∧ x = (gSlot (st.next + i), sc.map Prod.fst)) ∧
      (∀ i (hi : i < ks.length), ks[i] = .ty → σw.ty i = .var (gSlot (st.next + i))) ∧
      (∀ i (hi : i < ks.length), ks[i] ≠ .ty → σw.ty i = .int) ∧
      (∀ i, ks.length ≤ i → σw.ty i = .var (i - ks.length)) ∧
      (∀ i (hi : i < ks.length) L, ks[i] = .row L →
        rowWit src tgt i = some (σw.row i) ∧ fitsG Γ sc (σw.row i) L = true) ∧
      (∀ i (hi : i < ks.length), ks[i] = .ty → σw.row i = .nest .nil) ∧
      (∀ i, ks.length ≤ i → σw.row i = .var (i - ks.length)) := by
  simp only [G2.wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rsL, hrs, rfl, rfl⟩ := h
  obtain ⟨hlen, hspec⟩ := List.mapM_option_spec _ _ _ hrs
  refine ⟨rfl, rfl, fun x => ?_, fun i hi hk => ?_, fun i hi hk => ?_, fun i hi => ?_,
    fun i hi L hk => ?_, fun i hi hk => ?_, fun i hi => ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_filterMap, List.mem_range]
    constructor
    · rintro (⟨g, ⟨i, hi, hg⟩, rfl⟩ | h)
      · split at hg
        · rename_i hk
          simp only [Option.some.injEq] at hg; subst hg
          exact .inr ⟨i, hi, by simpa [List.getElem?_eq_getElem hi] using hk, rfl⟩
        · cases hg
      · exact .inl h
    · rintro (h | ⟨i, hi, hk, rfl⟩)
      · exact .inr h
      · exact .inl ⟨_, ⟨i, hi, by simp [List.getElem?_eq_getElem hi, hk]⟩, rfl⟩
  · simp [instG, Subst2.inst, hi, List.getElem?_eq_getElem hi, hk]
  · simp [instG, Subst2.inst, hi, List.getElem?_eq_getElem hi, hk]
  · simp [instG, Subst2.inst, show ¬ i < ks.length by omega]
  · obtain ⟨hk', hg⟩ := hspec i (by simpa using hi)
    simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at hg
    have e : (instG ks.length (fun i => if ks[i]? = some .ty then .var (gSlot (st.next + i)) else .int)
        (fun i => rsL.getD i (.nest .nil))).row i = rsL[i] := by
      simp [instG, Subst2.inst, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    rw [e]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨w, hw, hg⟩ := hg
    split at hg
    · simp only [Option.some.injEq] at hg; subst hg; exact ⟨hw, by assumption⟩
    · cases hg
  · obtain ⟨hk', hg⟩ := hspec i (by simpa using hi)
    simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk, Option.some.injEq] at hg
    simp [instG, Subst2.inst, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', ← hg]
  · simp [instG, Subst2.inst, show ¬ i < ks.length by omega]

theorem G2.wits_ext {Γ : Ctx2} {st st' : G2} {sc : Scope} {ks : List Kind2} {src tgt : Sig2}
    {σw : Subst2} (h : st.wits Γ sc ks src tgt = some (st', σw)) : G2.Ext st st' := by
  obtain ⟨hn, he, hf, -⟩ := G2.wits_spec h
  refine ⟨by omega, fun e h => he ▸ h, fun x hx => (hf x).mpr (.inl hx), fun x hx => ?_⟩
  rcases (hf x).mp hx with h | ⟨i, hi, -, rfl⟩
  · exact .inl h
  · exact .inr ⟨by simp only [gSlot]; omega, by simp only [gSlot]; omega, by simp [gSlot]⟩

theorem gRec2_fold_ext {Γ : Ctx2} {f : Nat} {sc : Scope} {r : Row2}
    (H : ∀ s t st st', gSub2 Γ f sc s t st = some st' → G2.Ext st st') :
    ∀ (fs : List { x // x ∈ (r' : Row2).fields }) (st st' : G2),
      fs.foldl (init := some st) (fun acc (x : { x // x ∈ r'.fields }) =>
        acc.bind fun st => match r.lookup x.1.1 with
          | some s => gSub2 Γ f sc s x.1.2 st
          | none => none) = some st' → G2.Ext st st'
  | [], st, st', h => by simp only [List.foldl_nil, Option.some.injEq] at h; subst h; exact .refl _
  | x :: xs, st, st', h => by
      simp only [List.foldl_cons] at h
      cases e : (some st).bind fun st => match r.lookup x.1.1 with
          | some s => gSub2 Γ f sc s x.1.2 st
          | none => none with
      | none =>
        rw [e] at h
        exfalso; clear e; induction xs with
        | nil => cases h
        | cons y ys ih => exact ih (by simpa using h)
      | some st₁ =>
        rw [e] at h
        simp only [Option.bind_some] at e
        split at e
        · exact (H _ _ _ _ e).trans (gRec2_fold_ext H xs st₁ st' h)
        · cases e

mutual
  theorem gSub2_ext {Γ : Ctx2} : ∀ (f : Nat) (sc : Scope) (s t : Sig2) (st st' : G2),
      gSub2 Γ f sc s t st = some st' → G2.Ext st st'
    | 0, _, _, _, _, _, h => by simp [gSub2] at h
    | f + 1, sc, s, t, st, st', h => by
      cases s <;> cases t <;> simp only [gSub2, reduceCtorEq, Option.some.injEq] at h
      all_goals first
        | (subst h; exact G2.Ext.addEq _ _)
        | skip
      · rename_i x y
        obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        exact (gASub2_ext f _ _ _ _ _ h₁).trans (gASub2_ext f _ _ _ _ _ h₂)
      · exact gRec2_ext _ _ _ _ _ _ h
      · rename_i r r'
        obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        exact (gRec2_ext _ _ _ _ _ _ h₁).trans (gRec2_ext _ _ _ _ _ _ h₂)
      · rename_i ks s₀ x ks' s' x'
        split at h
        · cases h
        · rename_i st₂ σw hw
          obtain ⟨st₃, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
          exact (G2.consts_ext st ks').trans ((G2.wits_ext hw).trans
            ((gSub2_ext f _ _ _ _ _ h₃).trans (gASub2_ext f _ _ _ _ _ h₄)))
  theorem gASub2_ext {Γ : Ctx2} : ∀ (f : Nat) (sc : Scope) (x y : ASig2) (st st' : G2),
      gASub2 Γ f sc x y st = some st' → G2.Ext st st'
    | 0, _, _, _, _, _, h => by simp [gASub2] at h
    | f + 1, sc, .ex ks s, .ex ks' s', st, st', h => by
      simp only [gASub2] at h
      split at h
      · cases h
      · rename_i st₂ σw hw
        exact (G2.consts_ext st ks).trans ((G2.wits_ext hw).trans (gSub2_ext f _ _ _ _ _ h))
  theorem gRec2_ext {Γ : Ctx2} : ∀ (f : Nat) (sc : Scope) (r r' : Row2) (st st' : G2),
      gRec2 Γ f sc r r' st = some st' → G2.Ext st st'
    | f, sc, r, r', st, st', h => by
      simp only [gRec2] at h
      split at h
      · exact gRec2_fold_ext (fun s t st st' h => gSub2_ext f sc s t st st' h) _ st st' h
      · cases h
end


/-! ## Free variables -/

theorem Ty.fv_eq_fvs : ∀ t : Ty, t.fv = t.fvs
  | .var _ => rfl
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by simp [Ty.fv, Ty.fvs, Ty.fv_eq_fvs a, Ty.fv_eq_fvs b]

theorem Tail2.rowFv_shift (k : Nat) (t : Tail2) : (t.shift k).rowFv = t.rowFv.map (· + k) := by
  have e : (Subst2.ofRen (· + k)).Eqv (Subst2.simple (fun i => some (i + k)) (fun i => some (i + k))) :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  rw [Tail2.shift, Tail2.rename_eq_subst, Tail2.subst_ext e, Tail2.rowFv_simple]
  induction t.rowFv <;> simp_all

def FromSubstR (σ : Subst2) (rows : List Nat) (i : Nat) : Prop := ∃ j ∈ rows, i ∈ (σ.row j).rowFv

theorem FromSubstR.unlift {σ : Subst2} {k i : Nat} {rows : List Nat}
    (h : FromSubstR (σ.lift k) rows (i + k)) : FromSubstR σ (unbind2 k rows) i := by
  obtain ⟨j, hj, hi⟩ := h
  simp only [Subst2.lift] at hi
  split at hi
  · simp [Tail2.rowFv] at hi; omega
  · rename_i hjk
    refine ⟨j - k, mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel (by omega)]; exact hj), ?_⟩
    rw [Tail2.rowFv_shift] at hi
    obtain ⟨m, hm, e⟩ := List.mem_map.mp hi
    rw [show m = i by omega] at hm; exact hm

mutual
  theorem Sig2.mem_rowFv_subst : ∀ (s : Sig2) (σ : Subst2) (i : Nat), i ∈ (s.subst σ).rowFv →
      FromSubstR σ s.rowFv i
    | .val _, _, _, h | .typ _, _, _, h => by simp [Sig2.subst, Sig2.rowFv] at h
    | .sig x, σ, i, h => ASig2.mem_rowFv_subst x σ i h
    | .str r, σ, i, h => Row2.mem_rowFv_subst r σ i h
    | .rcomp r, σ, i, h => Row2.mem_rowFv_subst r σ i h
    | .fct ks s x, σ, i, h => by
        simp only [Sig2.subst, Sig2.rowFv, mem_unbind2_iff, List.mem_append] at h
        have : FromSubstR (σ.lift ks.length) (s.rowFv ++ x.rowFv) (i + ks.length) := by
          rcases h with h | h
          · obtain ⟨j, hj, hi⟩ := Sig2.mem_rowFv_subst s _ _ h
            exact ⟨j, List.mem_append_left _ hj, hi⟩
          · obtain ⟨j, hj, hi⟩ := ASig2.mem_rowFv_subst x _ _ h
            exact ⟨j, List.mem_append_right _ hj, hi⟩
        simpa [Sig2.rowFv] using this.unlift
  theorem ASig2.mem_rowFv_subst : ∀ (x : ASig2) (σ : Subst2) (i : Nat), i ∈ (x.subst σ).rowFv →
      FromSubstR σ x.rowFv i
    | .ex ks s, σ, i, h => by
        simp only [ASig2.subst, ASig2.rowFv, mem_unbind2_iff] at h
        obtain ⟨j, hj, hi⟩ := Sig2.mem_rowFv_subst s _ _ h
        exact FromSubstR.unlift ⟨j, hj, hi⟩
  theorem Row2.mem_rowFv_subst : ∀ (r : Row2) (σ : Subst2) (i : Nat), i ∈ (r.subst σ).rowFv →
      FromSubstR σ r.rowFv i
    | .nil, _, _, h => by simp [Row2.subst, Row2.rowFv] at h
    | .cons _ s r, σ, i, h => by
        simp only [Row2.subst, Row2.rowFv, List.mem_append] at h
        rcases h with h | h
        · obtain ⟨j, hj, hi⟩ := Sig2.mem_rowFv_subst s σ i h
          exact ⟨j, by simp [Row2.rowFv, hj], hi⟩
        · obtain ⟨j, hj, hi⟩ := Row2.mem_rowFv_subst r σ i h
          exact ⟨j, by simp [Row2.rowFv, hj], hi⟩
    | .tail t, σ, i, h => Tail2.mem_rowFv_subst t σ i h
  theorem Tail2.mem_rowFv_subst : ∀ (t : Tail2) (σ : Subst2) (i : Nat), i ∈ (t.subst σ).rowFv →
      FromSubstR σ t.rowFv i
    | .var j, σ, i, h => ⟨j, by simp [Tail2.rowFv], h⟩
    | .nest r, σ, i, h => Row2.mem_rowFv_subst r σ i h
end


/-! ## Free variables of structural equations -/

/-- What `structEqs` relates under `k` more binders: a bound variable, or a free one of the
inputs. -/
def UnderP (P : Nat → Prop) (k i : Nat) : Prop := i < k ∨ P (i - k)

theorem UnderP.lift {P : Nat → Prop} {n k i : Nat} (h : UnderP (UnderP P n) k i) :
    UnderP P (n + k) i := by
  rcases h with h | h | h
  · left; omega
  · left; omega
  · right; rw [show i - k - n = i - (n + k) by omega] at h; exact h

theorem UnderP.lift_list {P : Nat → Prop} {n : Nat} {l : List Nat}
    (h : ∀ i ∈ unbind2 n l, P i) : ∀ i ∈ l, UnderP P n i := fun i hi => by
  by_cases hk : i < n
  · exact .inl hk
  · exact .inr (h _ (mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel (by omega)]; exact hi)))

mutual
  theorem Sig2.structEqs_mem : ∀ (P : Nat → Prop) (d : Nat) (s t : Sig2) (E : List DEqn),
      Sig2.structEqs d s t = some E → (∀ i ∈ s.tyFv, P i) → (∀ i ∈ t.tyFv, P i) →
      ∀ e ∈ E, ∃ k, e.2.2 = d + k ∧ ∀ i, i ∈ e.1.fvs ∨ i ∈ e.2.1.fvs → UnderP P k i
    | P, d, .val a, t, E, h, hs, ht | P, d, .typ a, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h
        intro e he
        simp only [List.mem_singleton] at he; subst he
        refine ⟨0, rfl, fun i hi => .inr ?_⟩
        rcases hi with hi | hi
        · exact hs i (by simpa [Sig2.tyFv] using hi)
        · exact ht i (by simpa [Sig2.tyFv] using hi)
    | P, d, .sig x, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        exact ASig2.structEqs_mem P d x _ E h hs ht
    | P, d, .str r, t, E, h, hs, ht | P, d, .rcomp r, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        exact Row2.structEqs_mem P d r _ E h hs ht
    | P, d, .fct ks s x, t, E, h, hs, ht => by
        cases t <;> simp only [Sig2.structEqs, reduceCtorEq] at h
        rename_i ks' s' x'
        split at h
        · rename_i hk
          subst hk
          split at h
          · rename_i E₁ E₂ h₁ h₂
            simp only [Option.some.injEq] at h
            subst h
            have hs' := UnderP.lift_list (P := P) (n := ks.length) hs
            have ht' := UnderP.lift_list (P := P) (n := ks.length) ht
            intro e he
            rcases List.mem_append.mp he with he | he
            · obtain ⟨k, hk, hi⟩ := Sig2.structEqs_mem (UnderP P ks.length) _ s s' E₁ h₁
                (fun i hi => hs' i (List.mem_append_left _ hi))
                (fun i hi => ht' i (List.mem_append_left _ hi)) e he
              exact ⟨ks.length + k, by omega, fun i h => (hi i h).lift⟩
            · obtain ⟨k, hk, hi⟩ := ASig2.structEqs_mem (UnderP P ks.length) _ x x' E₂ h₂
                (fun i hi => hs' i (List.mem_append_right _ hi))
                (fun i hi => ht' i (List.mem_append_right _ hi)) e he
              exact ⟨ks.length + k, by omega, fun i h => (hi i h).lift⟩
          · cases h
        · cases h
  theorem ASig2.structEqs_mem : ∀ (P : Nat → Prop) (d : Nat) (x y : ASig2) (E : List DEqn),
      ASig2.structEqs d x y = some E → (∀ i ∈ x.tyFv, P i) → (∀ i ∈ y.tyFv, P i) →
      ∀ e ∈ E, ∃ k, e.2.2 = d + k ∧ ∀ i, i ∈ e.1.fvs ∨ i ∈ e.2.1.fvs → UnderP P k i
    | P, d, .ex ks s, .ex ks' s', E, h, hs, ht => by
        simp only [ASig2.structEqs] at h
        split at h
        · rename_i hk
          subst hk
          intro e he
          obtain ⟨k, hk, hi⟩ := Sig2.structEqs_mem (UnderP P ks.length) _ s s' E h
            (UnderP.lift_list hs) (UnderP.lift_list ht) e he
          exact ⟨ks.length + k, by omega, fun i h => (hi i h).lift⟩
        · cases h
  theorem Row2.structEqs_mem : ∀ (P : Nat → Prop) (d : Nat) (r r' : Row2) (E : List DEqn),
      Row2.structEqs d r r' = some E → (∀ i ∈ r.tyFv, P i) → (∀ i ∈ r'.tyFv, P i) →
      ∀ e ∈ E, ∃ k, e.2.2 = d + k ∧ ∀ i, i ∈ e.1.fvs ∨ i ∈ e.2.1.fvs → UnderP P k i
    | P, d, .nil, r', E, h, _, _ => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq, Option.some.injEq] at h
        subst h; intro e he; simp at he
    | P, d, .cons l s r, r', E, h, hs, ht => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq] at h
        rename_i l' s' r'
        split at h
        · split at h
          · rename_i E₁ E₂ h₁ h₂
            simp only [Option.some.injEq] at h
            subst h
            intro e he
            rcases List.mem_append.mp he with he | he
            · exact Sig2.structEqs_mem P d s s' E₁ h₁
                (fun i hi => hs i (by simp [Row2.tyFv, hi])) (fun i hi => ht i (by simp [Row2.tyFv, hi])) e he
            · exact Row2.structEqs_mem P d r r' E₂ h₂
                (fun i hi => hs i (by simp [Row2.tyFv, hi])) (fun i hi => ht i (by simp [Row2.tyFv, hi])) e he
          · cases h
        · cases h
    | P, d, .tail t, r', E, h, hs, ht => by
        cases r' <;> simp only [Row2.structEqs, reduceCtorEq] at h
        exact Tail2.structEqs_mem P d t _ E h hs ht
  theorem Tail2.structEqs_mem : ∀ (P : Nat → Prop) (d : Nat) (t t' : Tail2) (E : List DEqn),
      Tail2.structEqs d t t' = some E → (∀ i ∈ t.tyFv, P i) → (∀ i ∈ t'.tyFv, P i) →
      ∀ e ∈ E, ∃ k, e.2.2 = d + k ∧ ∀ i, i ∈ e.1.fvs ∨ i ∈ e.2.1.fvs → UnderP P k i
    | P, d, .var j, t', E, h, _, _ => by
        cases t' <;> simp only [Tail2.structEqs, reduceCtorEq] at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; intro e he; simp at he
        · cases h
    | P, d, .nest r, t', E, h, hs, ht => by
        cases t' <;> simp only [Tail2.structEqs, reduceCtorEq] at h
        exact Row2.structEqs_mem P d r _ E h hs ht
end


/-! ## `nf` adds no free type variables -/

theorem ASig2.tyFv_nf (x : ASig2) : ∀ i ∈ x.nf.tyFv, i ∈ x.tyFv := by
  intro i hi
  refine Classical.byContradiction fun hn => ?_
  let κ : Subst := fun j => if j = i then .int else .var j
  have hx : (Sig2.sig x).subst (Subst2.ofTy κ) = Sig2.sig x := by
    refine (Sig2.subst_ext_fv (σ := Subst2.ofTy κ) (τ := Subst2.id) _ (fun j hj => ?_)
      (fun _ _ => rfl)).trans (Sig2.subst_id _)
    have : j ≠ i := fun e => hn (e ▸ hj)
    show (if j = i then Ty.int else Ty.var j) = Ty.var j
    rw [if_neg this]
  have e := Sig2.nf_ofTy κ (Sig2.sig x)
  rw [hx] at e
  have hi' : i ∈ (Sig2.sig x).nf.tyFv := hi
  rw [e] at hi'
  rcases Sig2.mem_tyFv_subst _ _ _ hi' with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · simp only [Subst2.ofTy, κ] at hj
    split at hj
    · simp [Ty.fvs] at hj
    · rename_i hne
      simp only [Ty.fvs, List.mem_singleton] at hj
      exact hne hj.symm
  · simp [Subst2.ofTy, Tail2.tyFv] at hj

/-! ## Free variables of the exact remainder -/

theorem Sig2.lookupPath_fv : ∀ (p : List Label) (s c : Sig2), s.lookupPath p = some c →
    (∀ g ∈ c.tyFv, g ∈ s.tyFv) ∧ ∀ g ∈ c.rowFv, g ∈ s.rowFv
  | [], s, c, h => by simp only [Sig2.lookupPath, Option.some.injEq] at h; subst h; exact ⟨fun _ h => h, fun _ h => h⟩
  | l :: p, .str r, c, h => by
      simp only [Sig2.lookupPath] at h
      split at h
      · rename_i s hs
        have hm := List.mem_of_lookup hs
        obtain ⟨a, b⟩ := Sig2.lookupPath_fv p s c h
        refine ⟨fun g hg => ?_, fun g hg => ?_⟩
        · show g ∈ r.tyFv
          rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨_, hm, a g hg⟩
        · exact Row2.rowFv_fields r _ hm g (b g hg)
      · cases h
  | _ :: _, .val _, _, h | _ :: _, .typ _, _, h | _ :: _, .sig _, _, h
  | _ :: _, .rcomp _, _, h | _ :: _, .fct _ _ _, _, h => by simp [Sig2.lookupPath] at h

theorem rem_fv {rs rt : Row2} {w : Tail2} (h : Row2.rem rs rt = some w) :
    (∀ g ∈ w.tyFv, g ∈ rs.tyFv) ∧ ∀ g ∈ w.rowFv, g ∈ rs.rowFv := by
  simp only [Row2.rem] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩
    · simp only [Tail2.tyFv, Row2.tyFv_eq, Row2.ofFlat_fields, List.mem_flatMap] at hg ⊢
      obtain ⟨q, hq, hg⟩ := hg; exact ⟨q, (List.mem_filter.mp hq).1, hg⟩
    · simp only [Tail2.rowFv] at hg
      rcases Row2.rowFv_ofFlat hg with ⟨q, hq, hg⟩ | ht
      · exact Row2.rowFv_fields rs q (List.mem_filter.mp hq).1 g hg
      · exact Row2.tailVar_rowFv rs g ht
  · cases h

theorem rowWit_fv {src tgt : Sig2} {i : Nat} {w : Tail2} (h : rowWit src tgt i = some w) :
    (∀ g ∈ w.tyFv, g ∈ src.tyFv) ∧ ∀ g ∈ w.rowFv, g ∈ src.rowFv := by
  simp only [rowWit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, -, st, -, ss, hs, h⟩ := h
  obtain ⟨a, b⟩ := Sig2.lookupPath_fv p src ss hs
  split at h
  · obtain ⟨c, d⟩ := rem_fv h; exact ⟨fun g hg => a g (c g hg), fun g hg => b g (d g hg)⟩
  · obtain ⟨c, d⟩ := rem_fv h; exact ⟨fun g hg => a g (c g hg), fun g hg => b g (d g hg)⟩
  · cases h

/-! ## Reading global ids back -/

/-- Global ids read back through the solution θ, then the renaming ρ into Δ. -/
def Jg (ρ : Nat → Nat) (θ : Subst) : Subst2 :=
  (Subst2.ofTy θ).comp ⟨fun h => .var (ρ h), fun h => .var (ρ h)⟩

theorem Jg_ty (ρ : Nat → Nat) (θ : Subst) (g : Nat) :
    (Jg ρ θ).ty g = (θ g).subst fun h => .var (ρ h) := rfl

theorem Jg_row (ρ : Nat → Nat) (θ : Subst) (g : Nat) : (Jg ρ θ).row g = .var (ρ g) := rfl

theorem Jg_rowRen (ρ : Nat → Nat) (θ : Subst) : RowRen (Jg ρ θ) ρ := fun _ => rfl

/-- Ids that stay rigid in scope: outer variables and the constants of the scope. -/
def Allowed (sc : Scope) (g : Nat) : Prop := g % 2 = 1 ∨ g ∈ sc.map Prod.fst

theorem Allowed.mono {sc sc' : Scope} (h : ∀ x ∈ sc, x ∈ sc') {g : Nat} (hg : Allowed sc g) :
    Allowed sc' g := by
  rcases hg with hg | hg
  · exact .inl hg
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
    exact .inr (List.mem_map.mpr ⟨x, h x hx, rfl⟩)

/-- What the final solution satisfies: the equations, the identity on rigid ids, the escape
check; flexible slots are even. -/
structure Fin2 (F : G2) (θ : Subst) : Prop where
  eqs : ∀ e ∈ F.eqs, e.1.subst θ = e.2.subst θ
  fix : ∀ g, (∀ x ∈ F.flex, x.1 ≠ g) → θ g = .var g
  esc : ∀ x ∈ F.flex, ∀ h ∈ (θ x.1).fvs, h % 2 = 1 ∨ h ∈ x.2
  even : ∀ x ∈ F.flex, x.1 % 2 = 0

/-- A point of the walk: scope `sc`, state `st` (extended by the final `F`), and the renaming
ρ of the rigid ids in scope into Δ, respecting kinds. -/
structure Pt (Γ : Ctx2) (F : G2) (sc : Scope) (st : G2) (Δ : Ctx2) (ρ : Nat → Nat) : Prop where
  ext : G2.Ext st F
  bound : ∀ x ∈ st.flex, x.1 < 2 * st.next
  scb : ∀ x ∈ sc, x.1 % 2 = 0 ∧ x.1 < 2 * st.next ∧ ∀ y ∈ st.flex, y.1 ≠ x.1
  kinds : ∀ g K, kindOfG Γ sc g = some K → Δ[ρ g]? = some K

/-- Flexible slots of the final state are old ones or above the counter. -/
theorem Pt.flex_cases {Γ : Ctx2} {F : G2} {sc : Scope} {st : G2} {Δ : Ctx2} {ρ : Nat → Nat}
    (hp : Pt Γ F sc st Δ ρ) {x : Nat × List Nat} (hx : x ∈ F.flex) :
    (x ∈ st.flex ∧ x.1 < 2 * st.next) ∨ 2 * st.next ≤ x.1 := by
  rcases hp.ext.fresh x hx with h | ⟨h, -⟩
  · exact .inl ⟨h, hp.bound x h⟩
  · exact .inr h

/-- Rigid ids in scope are fixed by θ. -/
theorem Pt.fix {Γ : Ctx2} {F : G2} {θ : Subst} {sc : Scope} {st : G2} {Δ : Ctx2}
    {ρ : Nat → Nat} (hF : Fin2 F θ) (hp : Pt Γ F sc st Δ ρ) {g : Nat} (hg : Allowed sc g) :
    θ g = .var g := by
  refine hF.fix g fun x hx e => ?_
  rcases hg with hg | hg
  · have := hF.even x hx; omega
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
    obtain ⟨-, hb, hn⟩ := hp.scb y hy
    rcases hp.flex_cases hx with ⟨h, -⟩ | h
    · exact hn x h e
    · omega

/-- Ids at least `2 * st.next` (later slots) are not rigid in scope. -/
theorem Pt.allowed_lt {Γ : Ctx2} {F : G2} {sc : Scope} {st : G2} {Δ : Ctx2} {ρ : Nat → Nat}
    (hp : Pt Γ F sc st Δ ρ) {g : Nat} (hg : Allowed sc g) : g % 2 = 1 ∨ g < 2 * st.next := by
  rcases hg with hg | hg
  · exact .inl hg
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
    exact .inr (hp.scb y hy).2.1

/-- Extend ρ under `n` new constants (slots `b … b+n-1`). -/
def extR (ρ : Nat → Nat) (b n : Nat) (g : Nat) : Nat :=
  if g % 2 = 0 ∧ 2 * b ≤ g ∧ g < 2 * (b + n) then g / 2 - b else ρ g + n

theorem extR_slot (ρ : Nat → Nat) (b n i : Nat) (hi : i < n) : extR ρ b n (gSlot (b + i)) = i := by
  unfold extR; rw [if_pos (by simp only [gSlot]; omega)]; simp only [gSlot]; omega

theorem extR_old {ρ : Nat → Nat} {b n g : Nat} (h : g % 2 = 1 ∨ g < 2 * b) :
    extR ρ b n g = ρ g + n := by
  simp only [extR]; rw [if_neg (by omega)]

/-- Renaming by the extension shifts a type whose ids are old. -/
theorem Ty.subst_extR {ρ : Nat → Nat} {b n : Nat} (t : Ty)
    (h : ∀ h ∈ t.fvs, h % 2 = 1 ∨ h < 2 * b) :
    t.subst (fun h => .var (extR ρ b n h)) = (t.subst fun h => .var (ρ h)).shift n := by
  rw [Ty.shift, Ty.rename_eq_subst, Ty.subst_comp]
  exact Ty.subst_ext_fvs t fun i hi => by
    simp only [Subst.comp, Ty.subst, extR_old (h i hi)]

theorem List.lookup_none_not_mem {β} : ∀ {xs : List (Nat × β)} {l : Nat} {v : β},
    xs.lookup l = none → (l, v) ∉ xs
  | [], _, _, _, hm => by simp at hm
  | (a, b) :: xs, l, v, h, hm => by
      simp only [List.lookup] at h
      split at h
      · cases h
      · rename_i hne
        rcases List.mem_cons.mp hm with e | hm
        · simp only [Prod.mk.injEq] at e; simp [e.1] at hne
        · exact List.lookup_none_not_mem h hm

theorem List.lookup_of_mem_nodupN {β} {xs : List (Nat × β)} {l : Nat} {v : β}
    (hnd : (xs.map Prod.fst).Nodup) (hm : (l, v) ∈ xs) : xs.lookup l = some v := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
      obtain ⟨a, b⟩ := x
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with h | h
      · cases h; simp [List.lookup]
      · have hne : l ≠ a := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(l, v), h, rfl⟩)
        have : (l == a) = false := by simp [hne]
        simp only [List.lookup, this]
        exact ih hnd.2 h

/-- The kinds of a scope extended with constants. -/
theorem kindOfG_consts {Γ : Ctx2} {sc : Scope} {b : Nat} {ks : List Kind2} {g : Nat} {K : Kind2}
    (h : kindOfG Γ (ks.mapIdx (fun i k => (gSlot (b + i), k)) ++ sc) g = some K) :
    (∃ i, ∃ hi : i < ks.length, g = gSlot (b + i) ∧ ks[i] = K) ∨
      (kindOfG Γ sc g = some K ∧ ¬ (g % 2 = 0 ∧ 2 * b ≤ g ∧ g < 2 * (b + ks.length))) := by
  simp only [kindOfG] at h ⊢
  split at h
  · rename_i hg; exact .inr ⟨by rw [if_pos hg]; exact h, by omega⟩
  · rename_i hg
    rw [if_neg hg]
    rw [List.lookup_append] at h
    cases hl : (ks.mapIdx fun i k => (gSlot (b + i), k)).lookup g with
    | some K' =>
      rw [hl] at h; simp only [Option.some_or, Option.some.injEq] at h; subst h
      left
      have hm := List.mem_of_lookup hl
      rw [List.mem_mapIdx] at hm
      obtain ⟨i, hi, e⟩ := hm
      simp only [Prod.mk.injEq] at e
      exact ⟨i, hi, e.1.symm, e.2⟩
    | none =>
      rw [hl] at h; simp only [Option.none_or] at h
      refine .inr ⟨h, fun ⟨h₀, h₁, h₂⟩ => ?_⟩
      have hi : g / 2 - b < ks.length := by omega
      have hm : (g, ks[g / 2 - b]) ∈ ks.mapIdx fun i k => (gSlot (b + i), k) := by
        rw [List.mem_mapIdx]; exact ⟨_, hi, by simp only [gSlot]; congr 1; omega⟩
      exact List.lookup_none_not_mem hl hm

/-! ## Fits, through the reading -/

theorem fitsG_sound {Γ Δ : Ctx2} {sc : Scope} {ρ : Nat → Nat} {θ : Subst} {w : Tail2}
    {L : List Label} (h : fitsG Γ sc w L = true)
    (hk : ∀ g K, kindOfG Γ sc g = some K → Δ[ρ g]? = some K) :
    (w.subst (Jg ρ θ)).Fits Δ L := by
  have hl := Tail2.subst_rowRen_labels (Jg_rowRen ρ θ) w
  have ht := Tail2.subst_rowRen_tailVar (Jg_rowRen ρ θ) w
  simp only [fitsG, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨nd, nb⟩, dis⟩, tl⟩ := h
  refine ⟨hl ▸ nd, hl ▸ nb, fun l hl' => by rw [hl] at hl'; simpa using dis l hl', fun k hk' => ?_⟩
  rw [ht] at hk'
  obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp hk'
  rw [hk₀] at tl
  simp only [Bool.and_eq_true] at tl
  have lk : ∀ L', lacksG Γ sc k₀ L' = true → Δ.Lacks (ρ k₀) L' := fun L' h' => by
    simp only [lacksG] at h'
    split at h'
    · rename_i L'' hK
      exact ⟨L'', hk _ _ hK, fun l hl => by simpa using List.all_eq_true.mp h' l hl⟩
    · cases h'
  exact ⟨lk L tl.1, hl ▸ lk _ tl.2⟩


/-! ## Binders: constants and witnesses, read back -/

/-- The instantiation by constants, then the extended reading, is the lifted reading. -/
theorem const_agree {ρ : Nat → Nat} {θ : Subst} {b n : Nat}
    (hfix : ∀ i < n, θ (gSlot (b + i)) = .var (gSlot (b + i))) (j : Nat) :
    ((n ≤ j → ∀ h ∈ (θ (j - n)).fvs, h % 2 = 1 ∨ h < 2 * b) →
      ((instG n (fun i => .var (gSlot (b + i))) (fun i => .var (gSlot (b + i)))).comp
        (Jg (extR ρ b n) θ)).ty j = ((Jg ρ θ).lift n).ty j) ∧
    ((n ≤ j → (j - n) % 2 = 1 ∨ j - n < 2 * b) →
      ((instG n (fun i => .var (gSlot (b + i))) (fun i => .var (gSlot (b + i)))).comp
        (Jg (extR ρ b n) θ)).row j = ((Jg ρ θ).lift n).row j) := by
  refine ⟨fun hT => ?_, fun hR => ?_⟩
  · simp only [Subst2.comp, instG, Subst2.inst, Subst2.lift, Subst.lift]
    by_cases hj : j < n
    · simp only [hj, ite_true, Ty.subst, Jg_ty, hfix j hj, extR_slot ρ b n j hj]
    · simp only [hj, ite_false, Ty.subst, Jg_ty, Nat.add_zero]
      exact Ty.subst_extR _ (hT (by omega))
  · simp only [Subst2.comp, instG, Subst2.inst, Subst2.lift]
    by_cases hj : j < n
    · simp only [hj, ite_true, Tail2.subst, Jg_row, extR_slot ρ b n j hj]
    · simp only [hj, ite_false, Tail2.subst, Jg_row, Nat.add_zero, extR_old (hR (by omega))]
      rfl

/-- The witnesses' instantiation, then the extended reading, is the lifted reading followed by
the instantiation with the read witnesses. -/
theorem wit_agree {ρ : Nat → Nat} {θ : Subst} {b n m : Nat} {σw : Subst2}
    (hty : ∀ i, m ≤ i → σw.ty i = .var (i - m))
    (hrow : ∀ i, m ≤ i → σw.row i = .var (i - m)) (j : Nat) :
    ((m ≤ j → ∀ h ∈ (θ (j - m)).fvs, h % 2 = 1 ∨ h < 2 * b) →
      (σw.comp (Jg (extR ρ b n) θ)).ty j =
        (((Jg ρ θ).lift m).comp (Subst2.inst m n (fun i => (σw.ty i).subst (Jg (extR ρ b n) θ).ty)
          (fun i => (σw.row i).subst (Jg (extR ρ b n) θ)))).ty j) ∧
    ((m ≤ j → (j - m) % 2 = 1 ∨ j - m < 2 * b) →
      (σw.comp (Jg (extR ρ b n) θ)).row j =
        (((Jg ρ θ).lift m).comp (Subst2.inst m n (fun i => (σw.ty i).subst (Jg (extR ρ b n) θ).ty)
          (fun i => (σw.row i).subst (Jg (extR ρ b n) θ)))).row j) := by
  refine ⟨fun hT => ?_, fun hR => ?_⟩
  · simp only [Subst2.comp, Subst2.lift, Subst.lift]
    by_cases hj : j < m
    · simp [hj, Ty.subst, Subst2.inst]
    · simp only [hj, ite_false, hty j (by omega), Ty.subst]
      have e : (Subst2.inst m n (fun i => (σw.ty i).subst (Jg (extR ρ b n) θ).ty)
          (fun i => (σw.row i).subst (Jg (extR ρ b n) θ))).ty =
          fun i => if i < m then (σw.ty i).subst (Jg (extR ρ b n) θ).ty else .var (i - m + n) := rfl
      rw [e, Ty.shift_subst_inst2, Jg_ty, Jg_ty]
      exact Ty.subst_extR _ (hT (by omega))
  · simp only [Subst2.comp, Subst2.lift]
    by_cases hj : j < m
    · simp [hj, Tail2.subst, Subst2.inst]
    · simp only [hj, ite_false, hrow j (by omega), Tail2.subst, Jg_row]
      rw [Tail2.shift_subst_inst]
      simp [Tail2.shift, Tail2.rename, extR_old (hR (by omega))]


/-! ## The invariant at a binder -/

theorem mem_consts {b : Nat} {ks : List Kind2} {x : Nat × Kind2}
    (h : x ∈ ks.mapIdx fun i k => (gSlot (b + i), k)) :
    ∃ i, ∃ hi : i < ks.length, x = (gSlot (b + i), ks[i]) := by
  rw [List.mem_mapIdx] at h
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, hi, e.symm⟩

theorem Pt.step {Γ : Ctx2} {F : G2} {sc : Scope} {st : G2} {Δ : Ctx2} {ρ : Nat → Nat}
    (hp : Pt Γ F sc st Δ ρ) {ks ks₂ : List Kind2} {src tgt : Sig2} {st₂ : G2} {σw : Subst2}
    (hw : (st.consts ks).2.1.wits Γ ((st.consts ks).1 ++ sc) ks₂ src tgt = some (st₂, σw))
    (he : G2.Ext st₂ F) :
    Pt Γ F ((st.consts ks).1 ++ sc) st₂ (ks ++ Δ) (extR ρ st.next ks.length) := by
  obtain ⟨hn, -, hf, -⟩ := G2.wits_spec hw
  rw [G2.consts_next] at hn
  have oldNew : ∀ y ∈ st₂.flex, (y ∈ st.flex ∧ y.1 < 2 * st.next) ∨
      2 * (st.next + ks.length) ≤ y.1 ∧ y.1 < 2 * st₂.next := fun y hy => by
    rcases (hf y).mp hy with h | ⟨i, hi, -, rfl⟩
    · rw [G2.consts_flex] at h; exact .inl ⟨h, hp.bound y h⟩
    · right; simp only [G2.consts_next, gSlot]; omega
  refine ⟨he, fun x hx => ?_, fun x hx => ?_, fun g K hK => ?_⟩
  · rcases oldNew x hx with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := mem_consts hx
      refine ⟨by simp [gSlot], by simp only [gSlot]; omega, fun y hy e => ?_⟩
      rcases oldNew y hy with ⟨-, h⟩ | ⟨h, -⟩ <;> simp only [gSlot] at e <;> omega
    · obtain ⟨a, b, c⟩ := hp.scb x hx
      refine ⟨a, by omega, fun y hy e => ?_⟩
      rcases oldNew y hy with ⟨h, -⟩ | ⟨h, -⟩
      · exact c y h e
      · omega
  · rcases kindOfG_consts hK with ⟨i, hi, rfl, rfl⟩ | ⟨h, hn⟩
    · rw [extR_slot ρ _ _ i hi, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    · rw [show extR ρ st.next ks.length g = ρ g + ks.length by unfold extR; rw [if_neg hn],
        List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      exact hp.kinds g K h

/-! ## Free variables through the instantiations -/

theorem fromSubst_const {b n i : Nat} {tys rows : List Nat}
    (h : FromSubst (instG n (fun i => .var (gSlot (b + i))) (fun i => .var (gSlot (b + i)))) tys rows i) :
    (∃ k < n, i = gSlot (b + k)) ∨ i ∈ unbind2 n tys := by
  rcases h with ⟨j, hj, hi⟩ | ⟨j, -, hi⟩
  · simp only [instG, Subst2.inst] at hi
    split at hi
    · simp only [Ty.fvs, List.mem_singleton] at hi; exact .inl ⟨j, by omega, hi⟩
    · simp only [Ty.fvs, List.mem_singleton] at hi
      exact .inr (mem_unbind2_iff.mpr (by rw [hi]; rwa [show j - n + 0 + n = j by omega]))
  · simp only [instG, Subst2.inst] at hi
    split at hi <;> simp [Tail2.tyFv] at hi

theorem fromSubstR_const {b n i : Nat} {rows : List Nat}
    (h : FromSubstR (instG n (fun i => .var (gSlot (b + i))) (fun i => .var (gSlot (b + i)))) rows i) :
    (∃ k < n, i = gSlot (b + k)) ∨ i ∈ unbind2 n rows := by
  obtain ⟨j, hj, hi⟩ := h
  simp only [instG, Subst2.inst] at hi
  split at hi
  · simp only [Tail2.rowFv, List.mem_singleton] at hi; exact .inl ⟨j, by omega, hi⟩
  · simp only [Tail2.rowFv, List.mem_singleton] at hi
    exact .inr (mem_unbind2_iff.mpr (by rw [hi]; rwa [show j - n + 0 + n = j by omega]))

theorem fromSubst_wit {Γ : Ctx2} {st st₂ : G2} {sc : Scope} {ks : List Kind2} {src tgt : Sig2}
    {σw : Subst2} (hw : st.wits Γ sc ks src tgt = some (st₂, σw)) {i : Nat} {tys rows : List Nat}
    (h : FromSubst σw tys rows i) :
    (∃ k, ∃ hk : k < ks.length, ks[k] = .ty ∧ i = gSlot (st.next + k)) ∨ i ∈ unbind2 ks.length tys ∨
      i ∈ src.tyFv := by
  obtain ⟨-, -, -, hty, hint, hout, hrw, hnil, hrout⟩ := G2.wits_spec hw
  rcases h with ⟨j, hj, hi⟩ | ⟨j, -, hi⟩
  · by_cases hjk : j < ks.length
    · by_cases hk : ks[j] = .ty
      · rw [hty j hjk hk] at hi
        simp only [Ty.fvs, List.mem_singleton] at hi
        exact .inl ⟨j, hjk, hk, hi⟩
      · rw [hint j hjk hk] at hi; simp [Ty.fvs] at hi
    · rw [hout j (by omega)] at hi
      simp only [Ty.fvs, List.mem_singleton] at hi
      exact .inr (.inl (mem_unbind2_iff.mpr (by rw [hi, Nat.sub_add_cancel (by omega)]; exact hj)))
  · by_cases hjk : j < ks.length
    · cases hk : ks[j] with
      | ty => rw [hnil j hjk hk] at hi; simp [Tail2.tyFv, Row2.tyFv] at hi
      | row L =>
        obtain ⟨hr, -⟩ := hrw j hjk L hk
        exact .inr (.inr ((rowWit_fv hr).1 i hi))
    · rw [hrout j (by omega)] at hi; simp [Tail2.tyFv] at hi

theorem fromSubstR_wit {Γ : Ctx2} {st st₂ : G2} {sc : Scope} {ks : List Kind2} {src tgt : Sig2}
    {σw : Subst2} (hw : st.wits Γ sc ks src tgt = some (st₂, σw)) {i : Nat} {rows : List Nat}
    (h : FromSubstR σw rows i) : i ∈ unbind2 ks.length rows ∨ i ∈ src.rowFv := by
  obtain ⟨-, -, -, -, -, -, hrw, hnil, hrout⟩ := G2.wits_spec hw
  obtain ⟨j, hj, hi⟩ := h
  by_cases hjk : j < ks.length
  · cases hk : ks[j] with
    | ty => rw [hnil j hjk hk] at hi; simp [Tail2.rowFv, Row2.rowFv] at hi
    | row L =>
      obtain ⟨hr, -⟩ := hrw j hjk L hk
      exact .inr ((rowWit_fv hr).2 i hi)
  · rw [hrout j (by omega)] at hi
    simp only [Tail2.rowFv, List.mem_singleton] at hi
    exact .inl (mem_unbind2_iff.mpr (by rw [hi, Nat.sub_add_cancel (by omega)]; exact hj))


/-! ## Records: the fold, field by field -/

theorem gRec2_fold_spec {Γ : Ctx2} {f : Nat} {sc : Scope} {r : Row2}
    (H : ∀ s t st st', gSub2 Γ f sc s t st = some st' → G2.Ext st st') :
    ∀ (fs : List { x // x ∈ (r' : Row2).fields }) (st st' : G2),
      fs.foldl (init := some st) (fun acc (x : { x // x ∈ r'.fields }) =>
        acc.bind fun st => match r.lookup x.1.1 with
          | some s => gSub2 Γ f sc s x.1.2 st
          | none => none) = some st' →
      ∀ x ∈ fs, ∃ s₀ sa sb, r.lookup x.1.1 = some s₀ ∧ gSub2 Γ f sc s₀ x.1.2 sa = some sb ∧
        G2.Ext st sa ∧ G2.Ext sb st'
  | [], _, _, _, x, hx => by simp at hx
  | y :: ys, st, st', h, x, hx => by
      simp only [List.foldl_cons] at h
      cases e : (some st).bind fun st => match r.lookup y.1.1 with
          | some s => gSub2 Γ f sc s y.1.2 st
          | none => none with
      | none =>
        rw [e] at h
        exfalso; clear e hx; induction ys with
        | nil => cases h
        | cons z zs ih => exact ih (by simpa using h)
      | some st₁ =>
        rw [e] at h
        simp only [Option.bind_some] at e
        have rest := gRec2_fold_spec H ys st₁ st' h
        have ext₁ := gRec2_fold_ext H ys st₁ st' h
        split at e
        · rename_i s₀ hl
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨s₀, st, st₁, hl, e, .refl _, ext₁⟩
          · obtain ⟨a, b, c, d, g, k, l⟩ := rest x hx
            exact ⟨a, b, c, d, g, (H _ _ _ _ e).trans k, l⟩
        · cases e

theorem Pt.mono {Γ : Ctx2} {F : G2} {sc : Scope} {st st₁ : G2} {Δ : Ctx2} {ρ : Nat → Nat}
    (hp : Pt Γ F sc st Δ ρ) (h : G2.Ext st st₁) (h' : G2.Ext st₁ F) : Pt Γ F sc st₁ Δ ρ := by
  refine ⟨h', fun x hx => ?_, fun x hx => ?_, hp.kinds⟩
  · rcases h.fresh x hx with h₀ | ⟨-, h₀, -⟩
    · have := hp.bound x h₀; have := h.next; omega
    · exact h₀
  · obtain ⟨a, b, c⟩ := hp.scb x hx
    refine ⟨a, by have := h.next; omega, fun y hy e => ?_⟩
    rcases h.fresh y hy with h₀ | ⟨h₀, -⟩
    · exact c y h₀ e
    · omega

/-! ## `[= Ξ]`: structural equations -/

theorem foldl_max_ge : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨Nat.le_refl _, fun _ h => by simp at h⟩
  | y :: ys, a => by
      obtain ⟨h₁, h₂⟩ := foldl_max_ge ys (max a y)
      refine ⟨by simp only [List.foldl_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp only [List.foldl_cons]; omega
      · exact h₂ x hx

def TyOkG (θ : Subst) (sc : Scope) (l : List Nat) : Prop := ∀ g ∈ l, ∀ h ∈ (θ g).fvs, Allowed sc h

def RowOkG (sc : Scope) (l : List Nat) : Prop := ∀ g ∈ l, Allowed sc g

/-- The structural equations of the normal forms, closed and solved, make the two components
equivalent under the reading. -/
theorem sig_sound {Γ : Ctx2} {F : G2} {θ : Subst} (hF : Fin2 F θ) {sc : Scope} {st st' : G2}
    {Δ : Ctx2} {ρ : Nat → Nat} {x y : ASig2} (hp : Pt Γ F sc st Δ ρ) (he : G2.Ext st' F)
    (h : (ASig2.structEqs 0 x.nf y.nf).map st.addDEqs = some st')
    (tx : TyOkG θ sc x.tyFv) (ty : TyOkG θ sc y.tyFv) :
    Sub2 Δ ((Sig2.sig x).subst (Jg ρ θ)) ((Sig2.sig y).subst (Jg ρ θ)) := by
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp h
  let b := st.next
  let D := (E.map (·.2.2)).foldl max 0
  -- the closing constants are not flexible
  have hfix : ∀ i < D, θ (gSlot (b + i)) = .var (gSlot (b + i)) := fun i hi =>
    hF.fix _ fun z hz e => by
      rcases he.fresh z hz with h₀ | ⟨h₀, -⟩
      · have := hp.bound z h₀; simp only [gSlot] at e; omega
      · simp only [G2.addDEqs, gSlot] at h₀ e; omega
  -- each equation holds under θ, lifted
  have hD : DHolds θ E := by
    intro e heE
    obtain ⟨k, hk, hmem⟩ := ASig2.structEqs_mem (fun g => ∀ h ∈ (θ g).fvs, Allowed sc h) 0 _ _ E hE
      (fun g hg => tx g (ASig2.tyFv_nf x g hg)) (fun g hg => ty g (ASig2.tyFv_nf y g hg)) e heE
    simp only [Nat.zero_add] at hk
    have hkD : k ≤ D := hk ▸ (foldl_max_ge (E.map (·.2.2)) 0).2 _ (List.mem_map.mpr ⟨e, heE, rfl⟩)
    have closed : (closeD b e.2.2 e.1).subst θ = (closeD b e.2.2 e.2.1).subst θ :=
      hF.eqs _ (he.eqs _ (by
        simp only [G2.addDEqs]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨e, heE, rfl⟩)))
    let κ : Subst := fun h => if h % 2 = 0 ∧ 2 * b ≤ h ∧ h < 2 * (b + k) then .var (h / 2 - b)
      else .var (h + k)
    have back : ∀ t : Ty, (∀ i ∈ t.fvs, UnderP (fun g => ∀ h ∈ (θ g).fvs, Allowed sc h) k i) →
        ((closeD b k t).subst θ).subst κ = t.subst (θ.lift k) := by
      intro t ht
      simp only [closeD, Ty.subst_comp]
      refine Ty.subst_ext_fvs t fun i hi => ?_
      simp only [Subst.comp, Subst.lift]
      by_cases hik : i < k
      · simp only [hik, ite_true, Ty.subst, hfix i (by omega), κ]
        rw [if_pos (by simp only [gSlot]; omega)]; simp only [gSlot]; congr 1; omega
      · simp only [hik, ite_false, Ty.subst]
        rcases ht i hi with h₀ | h₀
        · omega
        · rw [Ty.shift, Ty.rename_eq_subst]
          refine Ty.subst_ext_fvs _ fun h hh => ?_
          simp only [κ]
          rcases hp.allowed_lt (h₀ h hh) with h₁ | h₁ <;> rw [if_neg (by omega)]
    rw [hk] at closed ⊢
    rw [← back e.1 (fun i hi => hmem i (.inl hi)), ← back e.2.1 (fun i hi => hmem i (.inr hi)),
      closed]
  have eq := ASig2.structEqs_sound 0 x.nf y.nf E θ hE hD
  rw [ASig2.subst_ext (σ := Subst2.ofTy (Subst.lift θ 0)) (τ := Subst2.ofTy θ)
    ⟨fun i => Subst.lift_zero θ i, fun _ => rfl⟩,
    ASig2.subst_ext (σ := Subst2.ofTy (Subst.lift θ 0)) (τ := Subst2.ofTy θ)
    ⟨fun i => Subst.lift_zero θ i, fun _ => rfl⟩] at eq
  have nfEq : x.nf.subst (Jg ρ θ) = y.nf.subst (Jg ρ θ) := by
    simp only [Jg, ← ASig2.subst_comp, eq]
  have lok : (Jg ρ θ).LOk [] Δ := fun _ _ h => by simp at h
  obtain ⟨x₁, x₂⟩ := ASig2.nf_eqv x []
  obtain ⟨y₁, y₂⟩ := ASig2.nf_eqv y []
  have a : ASub2 Δ (x.subst (Jg ρ θ)) (y.subst (Jg ρ θ)) :=
    ASub2.trans (ASub2.subst lok x₁) (nfEq ▸ ASub2.subst lok y₂)
  have b' : ASub2 Δ (y.subst (Jg ρ θ)) (x.subst (Jg ρ θ)) :=
    ASub2.trans (ASub2.subst lok y₁) (nfEq ▸ ASub2.subst lok x₂)
  obtain ⟨n₁, a⟩ := a
  obtain ⟨n₂, b'⟩ := b'
  exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono a (by omega)) (ASubH.mono b' (by omega))⟩


/-! ## Signatures under the two instantiations -/

theorem G2.consts_subst (st : G2) (ks : List Kind2) :
    (st.consts ks).2.2 = instG ks.length (fun i => .var (gSlot (st.next + i)))
      (fun i => .var (gSlot (st.next + i))) := rfl

theorem G2.consts_scope (st : G2) (ks : List Kind2) :
    (st.consts ks).1 = ks.mapIdx fun i k => (gSlot (st.next + i), k) := rfl

/-- Old ids of a list (under `n` binders). -/
def OldTy (θ : Subst) (b n : Nat) (l : List Nat) : Prop :=
  ∀ g ∈ unbind2 n l, ∀ h ∈ (θ g).fvs, h % 2 = 1 ∨ h < 2 * b

def OldRow (b n : Nat) (l : List Nat) : Prop := ∀ g ∈ unbind2 n l, g % 2 = 1 ∨ g < 2 * b

theorem OldTy.at {θ : Subst} {b n : Nat} {l : List Nat} (h : OldTy θ b n l) {j : Nat} (hj : j ∈ l) :
    n ≤ j → ∀ h' ∈ (θ (j - n)).fvs, h' % 2 = 1 ∨ h' < 2 * b := fun hjn =>
  h (j - n) (mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel hjn]; exact hj))

theorem OldRow.at {b n : Nat} {l : List Nat} (h : OldRow b n l) {j : Nat} (hj : j ∈ l) :
    n ≤ j → (j - n) % 2 = 1 ∨ j - n < 2 * b := fun hjn =>
  h (j - n) (mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel hjn]; exact hj))

theorem const_sig {ρ : Nat → Nat} {θ : Subst} {b n : Nat}
    (hfix : ∀ i < n, θ (gSlot (b + i)) = .var (gSlot (b + i))) (s : Sig2)
    (ht : OldTy θ b n s.tyFv) (hr : OldRow b n s.rowFv) :
    (s.subst (instG n (fun i => .var (gSlot (b + i))) (fun i => .var (gSlot (b + i))))).subst
      (Jg (extR ρ b n) θ) = s.subst ((Jg ρ θ).lift n) := by
  rw [Sig2.subst_comp]
  exact Sig2.subst_ext_fv s (fun j hj => (const_agree hfix j).1 (ht.at hj))
    (fun j hj => (const_agree hfix j).2 (hr.at hj))

theorem const_asig {ρ : Nat → Nat} {θ : Subst} {b n : Nat}
    (hfix : ∀ i < n, θ (gSlot (b + i)) = .var (gSlot (b + i))) (x : ASig2)
    (ht : OldTy θ b n x.tyFv) (hr : OldRow b n x.rowFv) :
    (x.subst (instG n (fun i => .var (gSlot (b + i))) (fun i => .var (gSlot (b + i))))).subst
      (Jg (extR ρ b n) θ) = x.subst ((Jg ρ θ).lift n) := by
  rw [ASig2.subst_comp]
  exact ASig2.subst_ext_fv x (fun j hj => (const_agree hfix j).1 (ht.at hj))
    (fun j hj => (const_agree hfix j).2 (hr.at hj))

theorem wit_sig {ρ : Nat → Nat} {θ : Subst} {b n m : Nat} {σw : Subst2}
    (hty : ∀ i, m ≤ i → σw.ty i = .var (i - m)) (hrow : ∀ i, m ≤ i → σw.row i = .var (i - m))
    (s : Sig2) (ht : OldTy θ b m s.tyFv) (hr : OldRow b m s.rowFv) :
    (s.subst σw).subst (Jg (extR ρ b n) θ) =
      (s.subst ((Jg ρ θ).lift m)).subst (Subst2.inst m n
        (fun i => (σw.ty i).subst (Jg (extR ρ b n) θ).ty) (fun i => (σw.row i).subst (Jg (extR ρ b n) θ))) := by
  rw [Sig2.subst_comp, Sig2.subst_comp]
  exact Sig2.subst_ext_fv s (fun j hj => (wit_agree hty hrow j).1 (ht.at hj))
    (fun j hj => (wit_agree hty hrow j).2 (hr.at hj))

theorem wit_asig {ρ : Nat → Nat} {θ : Subst} {b n m : Nat} {σw : Subst2}
    (hty : ∀ i, m ≤ i → σw.ty i = .var (i - m)) (hrow : ∀ i, m ≤ i → σw.row i = .var (i - m))
    (x : ASig2) (ht : OldTy θ b m x.tyFv) (hr : OldRow b m x.rowFv) :
    (x.subst σw).subst (Jg (extR ρ b n) θ) =
      (x.subst ((Jg ρ θ).lift m)).subst (Subst2.inst m n
        (fun i => (σw.ty i).subst (Jg (extR ρ b n) θ).ty) (fun i => (σw.row i).subst (Jg (extR ρ b n) θ))) := by
  rw [ASig2.subst_comp, ASig2.subst_comp]
  exact ASig2.subst_ext_fv x (fun j hj => (wit_agree hty hrow j).1 (ht.at hj))
    (fun j hj => (wit_agree hty hrow j).2 (hr.at hj))

theorem OldTy.of_ok {Γ : Ctx2} {F : G2} {θ : Subst} {sc : Scope} {st : G2} {Δ : Ctx2}
    {ρ : Nat → Nat} (hp : Pt Γ F sc st Δ ρ) {n : Nat} {l : List Nat}
    (h : TyOkG θ sc (unbind2 n l)) : OldTy θ st.next n l :=
  fun g hg h' hh => hp.allowed_lt (h g hg h' hh)

theorem OldRow.of_ok {Γ : Ctx2} {F : G2} {sc : Scope} {st : G2} {Δ : Ctx2} {ρ : Nat → Nat}
    (hp : Pt Γ F sc st Δ ρ) {n : Nat} {l : List Nat} (h : RowOkG sc (unbind2 n l)) :
    OldRow st.next n l :=
  fun g hg => hp.allowed_lt (h g hg)

theorem TyOkG.mono {θ : Subst} {sc sc' : Scope} (hs : ∀ x ∈ sc, x ∈ sc') {l : List Nat}
    (h : TyOkG θ sc l) : TyOkG θ sc' l := fun g hg h' hh => (h g hg h' hh).mono hs

theorem RowOkG.mono {sc sc' : Scope} (hs : ∀ x ∈ sc, x ∈ sc') {l : List Nat}
    (h : RowOkG sc l) : RowOkG sc' l := fun g hg => (h g hg).mono hs


/-! ## Scope at a binder -/

section Step

variable {Γ : Ctx2} {F : G2} {θ : Subst} {sc : Scope} {st : G2} {Δ : Ctx2} {ρ : Nat → Nat}
  {ks ks₂ : List Kind2} {src tgt : Sig2} {st₂ : G2} {σw : Subst2}

theorem step_fix (hp' : Pt Γ F ((st.consts ks).1 ++ sc) st₂ (ks ++ Δ) (extR ρ st.next ks.length))
    (hF : Fin2 F θ) : ∀ i < ks.length, θ (gSlot (st.next + i)) = .var (gSlot (st.next + i)) :=
  fun i hi => hp'.fix hF (.inr (List.mem_map.mpr ⟨(gSlot (st.next + i), ks[i]),
    List.mem_append_left _ (by rw [G2.consts_scope, List.mem_mapIdx]; exact ⟨i, hi, rfl⟩), rfl⟩))

theorem step_tyOk_const (hp' : Pt Γ F ((st.consts ks).1 ++ sc) st₂ (ks ++ Δ) (extR ρ st.next ks.length))
    (hF : Fin2 F θ) {tys rows : List Nat} (h : TyOkG θ sc (unbind2 ks.length tys)) {i : Nat}
    (hi : FromSubst (st.consts ks).2.2 tys rows i) :
    ∀ h' ∈ (θ i).fvs, Allowed ((st.consts ks).1 ++ sc) h' := by
  rw [G2.consts_subst] at hi
  rcases fromSubst_const hi with ⟨k, hk, rfl⟩ | hi
  · rw [step_fix hp' hF k hk]
    intro h' hh; simp only [Ty.fvs, List.mem_singleton] at hh; subst hh
    exact .inr (List.mem_map.mpr ⟨_, List.mem_append_left _ (by
      rw [G2.consts_scope, List.mem_mapIdx]; exact ⟨k, hk, rfl⟩), rfl⟩)
  · exact fun h' hh => (h i hi h' hh).mono fun x hx => List.mem_append_right _ hx

theorem step_rowOk_const {rows : List Nat} (h : RowOkG sc (unbind2 ks.length rows)) {i : Nat}
    (hi : FromSubstR (st.consts ks).2.2 rows i) : Allowed ((st.consts ks).1 ++ sc) i := by
  rw [G2.consts_subst] at hi
  rcases fromSubstR_const hi with ⟨k, hk, rfl⟩ | hi
  · exact .inr (List.mem_map.mpr ⟨_, List.mem_append_left _ (by
      rw [G2.consts_scope, List.mem_mapIdx]; exact ⟨k, hk, rfl⟩), rfl⟩)
  · exact (h i hi).mono fun x hx => List.mem_append_right _ hx

theorem step_tyOk_wit (hF : Fin2 F θ)
    (hw : (st.consts ks).2.1.wits Γ ((st.consts ks).1 ++ sc) ks₂ src tgt = some (st₂, σw))
    (he : G2.Ext st₂ F) {tys rows : List Nat} (h : TyOkG θ sc (unbind2 ks₂.length tys))
    (hs : TyOkG θ ((st.consts ks).1 ++ sc) src.tyFv) {i : Nat} (hi : FromSubst σw tys rows i) :
    ∀ h' ∈ (θ i).fvs, Allowed ((st.consts ks).1 ++ sc) h' := by
  obtain ⟨-, -, hf, -⟩ := G2.wits_spec hw
  rcases fromSubst_wit hw hi with ⟨k, hk, hkt, rfl⟩ | hi | hi
  · have hm := he.flex _ ((hf _).mpr (.inr ⟨k, hk, hkt, rfl⟩))
    intro h' hh
    rcases hF.esc _ hm h' hh with h₀ | h₀
    · exact .inl h₀
    · exact .inr h₀
  · exact fun h' hh => (h i hi h' hh).mono fun x hx => List.mem_append_right _ hx
  · exact hs i hi

theorem step_rowOk_wit
    (hw : (st.consts ks).2.1.wits Γ ((st.consts ks).1 ++ sc) ks₂ src tgt = some (st₂, σw))
    {rows : List Nat} (h : RowOkG sc (unbind2 ks₂.length rows))
    (hs : RowOkG ((st.consts ks).1 ++ sc) src.rowFv) {i : Nat} (hi : FromSubstR σw rows i) :
    Allowed ((st.consts ks).1 ++ sc) i := by
  rcases fromSubstR_wit hw hi with hi | hi
  · exact (h i hi).mono fun x hx => List.mem_append_right _ hx
  · exact hs i hi

theorem step_fits (hp' : Pt Γ F ((st.consts ks).1 ++ sc) st₂ (ks ++ Δ) (extR ρ st.next ks.length))
    (hw : (st.consts ks).2.1.wits Γ ((st.consts ks).1 ++ sc) ks₂ src tgt = some (st₂, σw)) :
    WitFits (ks ++ Δ) ks₂ (fun i => (σw.row i).subst (Jg (extR ρ st.next ks.length) θ)) := by
  obtain ⟨-, -, -, -, -, -, hrw, -, -⟩ := G2.wits_spec hw
  intro i hi L hk
  exact fitsG_sound (hrw i hi L hk).2 hp'.kinds

end Step


/-! ## Soundness of the generator -/

theorem Jg_tysubst (ρ : Nat → Nat) (θ : Subst) (a : Ty) :
    a.subst (Jg ρ θ).ty = (a.subst θ).subst (fun h => .var (ρ h)) := (Ty.subst_comp θ _ a).symm

theorem TyOkG.unbind_left {θ : Subst} {sc : Scope} {n : Nat} {l₁ l₂ : List Nat}
    (h : TyOkG θ sc (unbind2 n (l₁ ++ l₂))) : TyOkG θ sc (unbind2 n l₁) := fun g hg =>
  h g (mem_unbind2_iff.mpr (List.mem_append_left _ (mem_unbind2_iff.mp hg)))

theorem TyOkG.unbind_right {θ : Subst} {sc : Scope} {n : Nat} {l₁ l₂ : List Nat}
    (h : TyOkG θ sc (unbind2 n (l₁ ++ l₂))) : TyOkG θ sc (unbind2 n l₂) := fun g hg =>
  h g (mem_unbind2_iff.mpr (List.mem_append_right _ (mem_unbind2_iff.mp hg)))

theorem RowOkG.unbind_left {sc : Scope} {n : Nat} {l₁ l₂ : List Nat}
    (h : RowOkG sc (unbind2 n (l₁ ++ l₂))) : RowOkG sc (unbind2 n l₁) := fun g hg =>
  h g (mem_unbind2_iff.mpr (List.mem_append_left _ (mem_unbind2_iff.mp hg)))

theorem RowOkG.unbind_right {sc : Scope} {n : Nat} {l₁ l₂ : List Nat}
    (h : RowOkG sc (unbind2 n (l₁ ++ l₂))) : RowOkG sc (unbind2 n l₂) := fun g hg =>
  h g (mem_unbind2_iff.mpr (List.mem_append_right _ (mem_unbind2_iff.mp hg)))

section Main

variable {Γ : Ctx2} {F : G2} {θ : Subst}

mutual
  theorem gSub2_sound (hF : Fin2 F θ) :
      ∀ (f : Nat) (sc : Scope) (s t : Sig2) (st st' : G2) (Δ : Ctx2) (ρ : Nat → Nat),
        gSub2 Γ f sc s t st = some st' → G2.Ext st' F → Pt Γ F sc st Δ ρ →
        TyOkG θ sc s.tyFv → TyOkG θ sc t.tyFv → RowOkG sc s.rowFv → RowOkG sc t.rowFv →
        Sub2 Δ (s.subst (Jg ρ θ)) (t.subst (Jg ρ θ))
    | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [gSub2] at h
    | f + 1, sc, s, t, st, st', Δ, ρ, h, he, hp, ts, tt, rs, rt => by
      cases s <;> cases t <;> simp only [gSub2, reduceCtorEq] at h
      · rename_i a b
        simp only [Option.some.injEq] at h; subst h
        have e := hF.eqs _ (he.eqs _ List.mem_cons_self)
        show Sub2 Δ (.val (a.subst (Jg ρ θ).ty)) (.val (b.subst (Jg ρ θ).ty))
        rw [Jg_tysubst, Jg_tysubst, e]; exact Sub2.refl _ _
      · rename_i a b
        simp only [Option.some.injEq] at h; subst h
        have e := hF.eqs _ (he.eqs _ List.mem_cons_self)
        show Sub2 Δ (.typ (a.subst (Jg ρ θ).ty)) (.typ (b.subst (Jg ρ θ).ty))
        rw [Jg_tysubst, Jg_tysubst, e]; exact Sub2.refl _ _
      · rename_i x y
        obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        have e₂ := gASub2_ext f sc y x st₁ st' h₂
        have e₁ := gASub2_ext f sc x y st st₁ h₁
        obtain ⟨n₁, a⟩ := gASub2_sound hF f sc x y st st₁ Δ ρ h₁ (e₂.trans he) hp ts tt rs rt
        obtain ⟨n₂, b⟩ := gASub2_sound hF f sc y x st₁ st' Δ ρ h₂ he (hp.mono e₁ (e₂.trans he))
          tt ts rt rs
        exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono a (by omega)) (ASubH.mono b (by omega))⟩
      · exact gRec2_sound hF f sc _ _ st st' Δ ρ h he hp ts tt rs rt
      · rename_i r r'
        obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        have e₁ := gRec2_ext f sc r r' st st₁ h₁
        have e₂ := gRec2_ext f sc r' r st₁ st' h₂
        obtain ⟨n₁, a⟩ := gRec2_sound hF f sc r r' st st₁ Δ ρ h₁ (e₂.trans he) hp ts tt rs rt
        obtain ⟨n₂, b⟩ := gRec2_sound hF f sc r' r st₁ st' Δ ρ h₂ he
          (hp.mono e₁ (e₂.trans he)) tt ts rt rs
        exact ⟨max n₁ n₂ + 1, .rcomp (SubH.mono a (by omega)) (SubH.mono b (by omega))⟩
      · rename_i ks s₀ x ks' s' x'
        split at h
        · cases h
        · rename_i st₂ σw hw
          obtain ⟨st₃, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h
          have e₄ := gASub2_ext f _ _ _ st₃ st' h₄
          have e₃ := gSub2_ext f _ _ _ st₂ st₃ h₃
          have he₂ : G2.Ext st₂ F := e₃.trans (e₄.trans he)
          have hp' := hp.step hw he₂
          obtain ⟨-, -, -, -, -, hout, -, -, hrout⟩ := G2.wits_spec hw
          -- the four instantiated signatures are in scope
          have t₁ : TyOkG θ ((st.consts ks').1 ++ sc) (s'.subst (st.consts ks').2.2).tyFv :=
            fun g hg => step_tyOk_const hp' hF (TyOkG.unbind_left tt) (Sig2.mem_tyFv_subst _ _ _ hg)
          have r₁ : RowOkG ((st.consts ks').1 ++ sc) (s'.subst (st.consts ks').2.2).rowFv :=
            fun g hg => step_rowOk_const (RowOkG.unbind_left rt) (Sig2.mem_rowFv_subst _ _ _ hg)
          have t₂ : TyOkG θ ((st.consts ks').1 ++ sc) (s₀.subst σw).tyFv :=
            fun g hg => step_tyOk_wit hF hw he₂ (TyOkG.unbind_left ts) t₁ (Sig2.mem_tyFv_subst _ _ _ hg)
          have r₂ : RowOkG ((st.consts ks').1 ++ sc) (s₀.subst σw).rowFv :=
            fun g hg => step_rowOk_wit hw (RowOkG.unbind_left rs) r₁ (Sig2.mem_rowFv_subst _ _ _ hg)
          have t₃ : TyOkG θ ((st.consts ks').1 ++ sc) (x.subst σw).tyFv :=
            fun g hg => step_tyOk_wit hF hw he₂ (TyOkG.unbind_right ts) t₁ (ASig2.mem_tyFv_subst _ _ _ hg)
          have r₃ : RowOkG ((st.consts ks').1 ++ sc) (x.subst σw).rowFv :=
            fun g hg => step_rowOk_wit hw (RowOkG.unbind_right rs) r₁ (ASig2.mem_rowFv_subst _ _ _ hg)
          have t₄ : TyOkG θ ((st.consts ks').1 ++ sc) (x'.subst (st.consts ks').2.2).tyFv :=
            fun g hg => step_tyOk_const hp' hF (TyOkG.unbind_right tt) (ASig2.mem_tyFv_subst _ _ _ hg)
          have r₄ : RowOkG ((st.consts ks').1 ++ sc) (x'.subst (st.consts ks').2.2).rowFv :=
            fun g hg => step_rowOk_const (RowOkG.unbind_right rt) (ASig2.mem_rowFv_subst _ _ _ hg)
          obtain ⟨n₁, d⟩ := gSub2_sound hF f _ _ _ st₂ st₃ _ _ h₃ (e₄.trans he) hp' t₁ t₂ r₁ r₂
          obtain ⟨n₂, c⟩ := gASub2_sound hF f _ _ _ st₃ st' _ _ h₄ he (hp'.mono e₃ (e₄.trans he))
            t₃ t₄ r₃ r₄
          have fix := step_fix hp' hF
          rw [G2.consts_subst] at d c
          rw [const_sig fix s' (OldTy.of_ok hp (TyOkG.unbind_left tt))
              (OldRow.of_ok hp (RowOkG.unbind_left rt)),
            wit_sig hout hrout s₀ (OldTy.of_ok hp (TyOkG.unbind_left ts))
              (OldRow.of_ok hp (RowOkG.unbind_left rs))] at d
          rw [const_asig fix x' (OldTy.of_ok hp (TyOkG.unbind_right tt))
              (OldRow.of_ok hp (RowOkG.unbind_right rt)),
            wit_asig hout hrout x (OldTy.of_ok hp (TyOkG.unbind_right ts))
              (OldRow.of_ok hp (RowOkG.unbind_right rs))] at c
          exact ⟨max n₁ n₂ + 1, .fct _ _ (step_fits hp' hw) (SubH.mono d (by omega))
            (ASubH.mono c (by omega))⟩
  theorem gASub2_sound (hF : Fin2 F θ) :
      ∀ (f : Nat) (sc : Scope) (x y : ASig2) (st st' : G2) (Δ : Ctx2) (ρ : Nat → Nat),
        gASub2 Γ f sc x y st = some st' → G2.Ext st' F → Pt Γ F sc st Δ ρ →
        TyOkG θ sc x.tyFv → TyOkG θ sc y.tyFv → RowOkG sc x.rowFv → RowOkG sc y.rowFv →
        ASub2 Δ (x.subst (Jg ρ θ)) (y.subst (Jg ρ θ))
    | 0, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by simp [gASub2] at h
    | f + 1, sc, .ex ks s, .ex ks' s', st, st', Δ, ρ, h, he, hp, ts, tt, rs, rt => by
      simp only [gASub2] at h
      split at h
      · cases h
      · rename_i st₂ σw hw
        have he₂ : G2.Ext st₂ F := (gSub2_ext f _ _ _ _ _ h).trans he
        have hp' := hp.step hw he₂
        obtain ⟨-, -, -, -, -, hout, -, -, hrout⟩ := G2.wits_spec hw
        have t₁ : TyOkG θ ((st.consts ks).1 ++ sc) (s.subst (st.consts ks).2.2).tyFv :=
          fun g hg => step_tyOk_const hp' hF ts (Sig2.mem_tyFv_subst _ _ _ hg)
        have r₁ : RowOkG ((st.consts ks).1 ++ sc) (s.subst (st.consts ks).2.2).rowFv :=
          fun g hg => step_rowOk_const rs (Sig2.mem_rowFv_subst _ _ _ hg)
        have t₂ : TyOkG θ ((st.consts ks).1 ++ sc) (s'.subst σw).tyFv :=
          fun g hg => step_tyOk_wit hF hw he₂ tt t₁ (Sig2.mem_tyFv_subst _ _ _ hg)
        have r₂ : RowOkG ((st.consts ks).1 ++ sc) (s'.subst σw).rowFv :=
          fun g hg => step_rowOk_wit hw rt r₁ (Sig2.mem_rowFv_subst _ _ _ hg)
        obtain ⟨n, d⟩ := gSub2_sound hF f _ _ _ st₂ st' _ _ h he hp' t₁ t₂ r₁ r₂
        rw [G2.consts_subst, const_sig (step_fix hp' hF) s (OldTy.of_ok hp ts) (OldRow.of_ok hp rs),
          wit_sig hout hrout s' (OldTy.of_ok hp tt) (OldRow.of_ok hp rt)] at d
        exact ⟨n + 1, .ex _ _ (step_fits hp' hw) d⟩
  theorem gRec2_sound (hF : Fin2 F θ) :
      ∀ (f : Nat) (sc : Scope) (r r' : Row2) (st st' : G2) (Δ : Ctx2) (ρ : Nat → Nat),
        gRec2 Γ f sc r r' st = some st' → G2.Ext st' F → Pt Γ F sc st Δ ρ →
        TyOkG θ sc r.tyFv → TyOkG θ sc r'.tyFv → RowOkG sc r.rowFv → RowOkG sc r'.rowFv →
        Sub2 Δ (Sig2.str (r.subst (Jg ρ θ))) (Sig2.str (r'.subst (Jg ρ θ)))
    | f, sc, r, r', st, st', Δ, ρ, h, he, hp, ts, tt, rs, rt => by
      simp only [gRec2] at h
      split at h
      · rename_i htl
        have spec := gRec2_fold_spec (fun s t st st' h => gSub2_ext f sc s t st st' h) _ st st' h
        have fld : ∀ p ∈ r'.fields, ∃ s₀, r.lookup p.1 = some s₀ ∧
            Sub2 Δ (s₀.subst (Jg ρ θ)) (p.2.subst (Jg ρ θ)) := by
          intro p hp₀
          obtain ⟨s₀, sa, sb, hl, hc, ea, eb⟩ := spec ⟨p, hp₀⟩ (List.mem_attach _ _)
          have hm := List.mem_of_lookup hl
          have tyR : ∀ q ∈ r.fields, TyOkG θ sc q.2.tyFv := fun q hq g hg =>
            ts g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨q, hq, hg⟩)
          have tyR' : ∀ q ∈ r'.fields, TyOkG θ sc q.2.tyFv := fun q hq g hg =>
            tt g (by rw [Row2.tyFv_eq]; exact List.mem_flatMap.mpr ⟨q, hq, hg⟩)
          exact ⟨s₀, hl, gSub2_sound hF f sc s₀ p.2 sa sb Δ ρ hc (eb.trans he)
            (hp.mono ea ((gSub2_ext f sc _ _ _ _ hc).trans (eb.trans he)))
            (tyR _ hm) (tyR' _ hp₀) (fun g hg => rs g (Row2.rowFv_fields r _ hm g hg))
            (fun g hg => rt g (Row2.rowFv_fields r' _ hp₀ g hg))⟩
        obtain ⟨n, g⟩ := FSubH.of_all (Γ := Δ) (r := r.subst (Jg ρ θ)) (r'.subst (Jg ρ θ)).fields
          (by
            intro q hq
            rw [Row2.subst_fields] at hq
            rcases List.mem_append.mp hq with hq | hq
            · obtain ⟨p, hp₀, rfl⟩ := List.mem_map.mp hq
              obtain ⟨s₀, hl, hsub⟩ := fld p hp₀
              exact ⟨s₀.subst (Jg ρ θ),
                Row2.subst_mem (Jg ρ θ) (p := (p.1, s₀)) (List.mem_of_lookup hl), hsub⟩
            · cases e : r'.tailVar with
              | none => rw [e] at hq; cases hq
              | some j => rw [e] at hq; simp [Jg_row, Tail2.fields] at hq)
        refine ⟨n + 1, .str g ?_⟩
        have tl := Row2.tailLeB_sound htl
        simp only [Row2.TailLe, Row2.subst_tailVar] at tl ⊢
        rcases tl with tl | tl
        · left; rw [tl]; rfl
        · right; rw [tl]
      · cases h
end

end Main


/-! ## M2 for unrooted types: `matchG2` is sound -/

theorem eqvTrans {σ τ υ : Subst2} (h : σ.Eqv τ) (h' : τ.Eqv υ) : σ.Eqv υ :=
  ⟨fun i => (h.1 i).trans (h'.1 i), fun j => (h.2 j).trans (h'.2 j)⟩

theorem backG_eq (n : Nat) : backG n = extR (· / 2) 0 n := by
  funext g
  simp only [backG, extR]
  by_cases h : g % 2 = 0 ∧ g < 2 * n
  · rw [if_pos h, if_pos (by omega)]; omega
  · rw [if_neg h, if_neg (by omega)]

/-- A signature in global form, read back at the top, is itself. -/
theorem outG_read {θ : Subst} (hodd : ∀ i, θ (gOuter i) = .var (gOuter i)) (n : Nat) :
    ((outG.lift n).comp ((Jg (· / 2) θ).lift n)).Eqv Subst2.id := by
  refine eqvTrans (Subst2.lift_comp _ _ n) (eqvTrans
    (Subst2.lift_eqv (τ := Subst2.id) ⟨fun i => ?_, fun i => ?_⟩ n) (Subst2.lift_id n))
  · simp only [Subst2.comp, outG, Ty.subst, Jg_ty, Subst2.id]; rw [hodd]; simp only [Ty.subst, gOuter]
    congr 1; omega
  · simp only [Subst2.comp, outG, Tail2.subst, Jg_row, Subst2.id, gOuter]; congr 1; omega

theorem outG_ty {n g : Nat} {s : Sig2} (h : g ∈ unbind2 n (s.subst (outG.lift n)).tyFv) :
    g % 2 = 1 := by
  rcases Sig2.mem_tyFv_subst _ _ _ (mem_unbind2_iff.mp h) with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · simp only [Subst2.lift, Subst.lift, outG] at hj
    split at hj
    · simp only [Ty.fvs, List.mem_singleton] at hj; omega
    · simp only [Ty.shift, Ty.rename, Ty.fvs, List.mem_singleton, gOuter] at hj; omega
  · simp only [Subst2.lift, outG] at hj
    split at hj <;> simp [Tail2.tyFv, Tail2.shift, Tail2.rename] at hj

theorem outG_row {n g : Nat} {s : Sig2} (h : g ∈ unbind2 n (s.subst (outG.lift n)).rowFv) :
    g % 2 = 1 := by
  obtain ⟨j, -, hj⟩ := Sig2.mem_rowFv_subst _ _ _ (mem_unbind2_iff.mp h)
  simp only [Subst2.lift, outG] at hj
  split at hj
  · simp only [Tail2.rowFv, List.mem_singleton] at hj; omega
  · simp only [Tail2.shift, Tail2.rename, Tail2.rowFv, List.mem_singleton, gOuter] at hj; omega

/-- **M2 for unrooted type variables (soundness).** If `matchG2` returns witnesses, they fit
and `∃ks. Σ ≤ ∃ks'. Σ'` holds with them; no hypotheses on the signatures. -/
theorem matchG2_sound {f : Nat} {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2}
    {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : matchG2 f Γ (.ex ks s) (.ex ks' s') = some (ts, rs)) :
    WitFits (ks ++ Γ) ks' rs ∧
      Sub2 (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) := by
  simp only [matchG2] at h
  let st₀ : G2 := { next := 0, flex := [], eqs := [] }
  generalize hsrc : (s.subst (outG.lift ks.length)).subst (st₀.consts ks).2.2 = src at h
  generalize htgt : s'.subst (outG.lift ks'.length) = tgt at h
  split at h
  · cases h
  · rename_i st₂ σw hw
    split at h
    · cases h
    · rename_i st hg
      split at h
      · cases h
      · rename_i θ hθ
        split at h
        · rename_i hesc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          let θ' := groundG st.isFlex θ
          have spec := unifyP_spec _ _ _ _ hθ
          have e₂ : G2.Ext st₂ st := gSub2_ext _ _ _ _ _ _ hg
          have e₀ : G2.Ext st₀ st := (G2.consts_ext st₀ ks).trans ((G2.wits_ext hw).trans e₂)
          -- the final facts
          have hF : Fin2 st θ' := by
            refine ⟨fun e he => ?_, fun g hg' => ?_, fun x hx h' hh => ?_, fun x hx => ?_⟩
            · have g : ∀ a : Ty, a.subst θ' =
                  (a.subst θ).subst (fun h => if st.isFlex h then .int else .var h) :=
                fun a => (Ty.subst_comp _ _ a).symm
              rw [g, g, spec.sound e he]
            · have : st.isFlex g = false := by
                simp only [G2.isFlex, List.any_eq_false, beq_iff_eq]
                exact fun x hx e => hg' x hx e
              show (θ g).subst (fun h => if st.isFlex h then .int else .var h) = _
              rw [spec.rigid g (by simp [Flex, this])]
              simp [Ty.subst, this]
            · have := List.all_eq_true.mp hesc x hx
              simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
              exact this h' (by rw [Ty.fv_eq_fvs]; exact hh)
            · rcases e₀.fresh x hx with h₀ | ⟨-, -, h₀⟩
              · simp [st₀] at h₀
              · exact h₀
          have hodd : ∀ i, θ' (gOuter i) = .var (gOuter i) := fun i =>
            hF.fix _ fun x hx e => by have := hF.even x hx; simp only [gOuter] at e; omega
          -- the base point and the first binder
          have hp₀ : Pt Γ st [] st₀ Γ (· / 2) := by
            refine ⟨e₀, fun x hx => by simp [st₀] at hx, fun x hx => by simp at hx,
              fun g K hK => ?_⟩
            simp only [kindOfG] at hK
            split at hK
            · exact hK
            · simp at hK
          rw [← List.append_nil (st₀.consts ks).1] at hw hg
          have hp := hp₀.step hw e₂
          obtain ⟨-, -, -, -, -, hout, -, -, hrout⟩ := G2.wits_spec hw
          have hfix := step_fix hp hF
          -- in scope
          have ok₀ : TyOkG θ' [] (unbind2 ks.length (s.subst (outG.lift ks.length)).tyFv) :=
            fun g hg' h' hh => by
              have hgo := outG_ty hg'
              rw [hp₀.fix hF (.inl hgo)] at hh
              simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
          have rok₀ : RowOkG [] (unbind2 ks.length (s.subst (outG.lift ks.length)).rowFv) :=
            fun g hg' => .inl (outG_row hg')
          have ok₁ : TyOkG θ' [] (unbind2 ks'.length tgt.tyFv) := fun g hg' h' hh => by
            rw [← htgt] at hg'
            have hgo := outG_ty hg'
            rw [hp₀.fix hF (.inl hgo)] at hh
            simp only [Ty.fvs, List.mem_singleton] at hh; subst hh; exact .inl hgo
          have rok₁ : RowOkG [] (unbind2 ks'.length tgt.rowFv) := fun g hg' =>
            .inl (outG_row (htgt ▸ hg'))
          have tS : TyOkG θ' ((st₀.consts ks).1 ++ []) src.tyFv := fun g hg' => by
            rw [← hsrc] at hg'
            exact step_tyOk_const hp hF ok₀ (Sig2.mem_tyFv_subst _ _ _ hg')
          have rS : RowOkG ((st₀.consts ks).1 ++ []) src.rowFv := fun g hg' => by
            rw [← hsrc] at hg'
            exact step_rowOk_const rok₀ (Sig2.mem_rowFv_subst _ _ _ hg')
          have tT : TyOkG θ' ((st₀.consts ks).1 ++ []) (tgt.subst σw).tyFv := fun g hg' =>
            step_tyOk_wit hF hw e₂ ok₁ tS (Sig2.mem_tyFv_subst _ _ _ hg')
          have rT : RowOkG ((st₀.consts ks).1 ++ []) (tgt.subst σw).rowFv := fun g hg' =>
            step_rowOk_wit hw rok₁ rS (Sig2.mem_rowFv_subst _ _ _ hg')
          have main := gSub2_sound hF f _ src (tgt.subst σw) st₂ st _ _ hg (.refl _) hp tS tT rS rT
          -- read back
          have eS : src.subst (Jg (extR (· / 2) st₀.next ks.length) θ') = s := by
            rw [← hsrc, G2.consts_subst, const_sig hfix _ (OldTy.of_ok hp₀ ok₀)
              (OldRow.of_ok hp₀ rok₀), Sig2.subst_comp, Sig2.subst_ext (outG_read hodd _),
              Sig2.subst_id]
          have eT : (tgt.subst σw).subst (Jg (extR (· / 2) st₀.next ks.length) θ') =
              s'.subst (Subst2.inst ks'.length ks.length
                (fun i => (σw.ty i).subst (Jg (extR (· / 2) st₀.next ks.length) θ').ty)
                (fun i => (σw.row i).subst (Jg (extR (· / 2) st₀.next ks.length) θ'))) := by
            rw [wit_sig hout hrout tgt (OldTy.of_ok hp₀ ok₁) (OldRow.of_ok hp₀ rok₁), ← htgt,
              Sig2.subst_comp (outG.lift _), Sig2.subst_ext (outG_read hodd _), Sig2.subst_id]
          rw [eS, eT] at main
          have hb : (st₀.next = 0) := rfl
          rw [hb, ← backG_eq] at main
          have fits := step_fits (θ := θ') hp hw
          rw [hb, ← backG_eq] at fits
          exact ⟨fits, main⟩
        · cases h

end RowModules

namespace RowModules

/-- `matchG2` decides subtyping soundly (with the witnesses it returns). -/
theorem matchG2_asub {f : Nat} {Γ : Ctx2} {x y : ASig2} {w : (Nat → Ty) × (Nat → Tail2)}
    (h : matchG2 f Γ x y = some w) : ASub2 Γ x y := by
  obtain ⟨ks, s⟩ := x
  obtain ⟨ks', s'⟩ := y
  obtain ⟨hw, hs⟩ := matchG2_sound h
  exact ASub2.ex_of _ _ hw hs

end RowModules
