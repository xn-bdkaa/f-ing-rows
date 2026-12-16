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
      σw.ty = (fun i => if i < ks.length then .var (gSlot (st.next + i)) else .var (i - ks.length)) ∧
      (∀ i (hi : i < ks.length) L, ks[i] = .row L →
        rowWit src tgt i = some (σw.row i) ∧ fitsG Γ sc (σw.row i) L = true) ∧
      (∀ i, ks.length ≤ i → σw.row i = .var (i - ks.length)) := by
  simp only [G2.wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rsL, hrs, rfl, rfl⟩ := h
  obtain ⟨hlen, hspec⟩ := List.mapM_option_spec _ _ _ hrs
  refine ⟨rfl, rfl, fun x => ?_, ?_, fun i hi L hk => ?_, fun i hi => ?_⟩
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
  · funext i; simp [instG, Subst2.inst]
  · obtain ⟨hk', hg⟩ := hspec i (by simpa using hi)
    simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at hg
    have e : (instG ks.length (fun i => .var (gSlot (st.next + i)))
        (fun i => rsL.getD i (.nest .nil))).row i = rsL[i] := by
      simp [instG, Subst2.inst, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
    rw [e]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨w, hw, hg⟩ := hg
    split at hg
    · simp only [Option.some.injEq] at hg; subst hg; exact ⟨hw, by assumption⟩
    · cases hg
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
        obtain ⟨E, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact G2.Ext.addDEqs _ _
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

end RowModules
