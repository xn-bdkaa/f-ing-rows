import RowModules.CheckerExact
import RowModules.Solve2

/-!
# M4 on the first-order fragment (gap 4, D8)

Spec M4 (user decision 2026-12-19: first-order fragment, semantic proviso): if some row
witnesses satisfy the premises of (fct), D8's solved witnesses do, provided every glb taken is
greatest among the lower bounds that occur. First-order: every row binder of the left functor
occurs in its domain and codomain only as the tail of records reachable through record fields.

Part 1 (this file's first section): the fragment, the order on row witnesses, and the domain
(P4): a first-order signature instantiated with a row that has *more* labels and *smaller*
components is a subtype of its instance with the smaller row.
-/

namespace RowModules

/-! ## Inversion of the spec relation -/

theorem SubH.str_inv {Γ : Ctx2} {n : Nat} {a b : Row2} (h : SubH Γ n (.str a) (.str b)) :
    ∃ m, FSubH Γ m a b.fields ∧ a.TailLe b := by
  cases h with
  | refl => exact ⟨n, FSubH.refl a, Row2.TailLe.refl a⟩
  | str g ht => exact ⟨_, g, ht⟩

theorem SubH.typ_inv {Γ : Ctx2} {n : Nat} {a b : Ty} (h : SubH Γ n (.typ a) (.typ b)) : a = b := by
  cases h; rfl

theorem FSubH.mem {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs : List (Label × Sig2)}, FSubH Γ n r fs → ∀ {p}, p ∈ fs →
      ∃ c, (p.1, c) ∈ r.fields ∧ SubH Γ n c p.2
  | _, .nil, _, h => by simp at h
  | _, .cons hm hs g, _, h => by
      rcases List.mem_cons.mp h with h | h
      · subst h; exact ⟨_, hm, hs⟩
      · exact FSubH.mem g h

/-! ## The fragment -/

mutual
  /-- Every row variable below `k` occurs only as the tail of a record reached through record
  fields. -/
  def Sig2.RowFO (k : Nat) : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .str r => r.RowFO k
    | .sig x => ∀ j ∈ (Sig2.sig x).rowFv, k ≤ j
    | .rcomp r => ∀ j ∈ (Sig2.rcomp r).rowFv, k ≤ j
    | .fct ks s x => ∀ j ∈ (Sig2.fct ks s x).rowFv, k ≤ j
  def Row2.RowFO (k : Nat) : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.RowFO k ∧ r.RowFO k
    | .tail (.var _) => True
    | .tail (.nest r) => r.RowFO k
end

/-! ## The order on row witnesses -/

/-- `t` is at least `t'` for instantiating a record's tail on the left of `≤`: every field of `t'`
is in `t` with a subtype, and `t'` has no tail or `t`'s. -/
def RowGe (Δ : Ctx2) (t t' : Tail2) : Prop :=
  (∀ p ∈ t'.fields, ∃ c, (p.1, c) ∈ t.fields ∧ Sub2 Δ c p.2) ∧
    (t'.tailVar = none ∨ t'.tailVar = t.tailVar)

theorem Sub2.of_fields {Δ : Ctx2} {r r' : Row2}
    (h : ∀ p ∈ r'.fields, ∃ c, (p.1, c) ∈ r.fields ∧ Sub2 Δ c p.2) (ht : r.TailLe r') :
    Sub2 Δ (.str r) (.str r') := by
  obtain ⟨n, g⟩ := FSubH.of_all (Γ := Δ) (r := r) r'.fields h
  exact ⟨n + 1, .str g ht⟩

section Mono

variable {Δ : Ctx2} {k : Nat} {ts : Nat → Ty} {rs rs' : Nat → Tail2}

theorem inst_rows_out {k m : Nat} {ts : Nat → Ty} {rs rs' : Nat → Tail2} {s : Sig2}
    (h : ∀ j ∈ s.rowFv, k ≤ j) :
    s.subst (Subst2.inst k m ts rs) = s.subst (Subst2.inst k m ts rs') :=
  Sig2.subst_ext_fv s (fun _ _ => rfl) (fun j hj => by
    simp only [Subst2.inst, show ¬ j < k from Nat.not_lt.mpr (h j hj), ite_false])

mutual
  /-- **P4**: a first-order signature, instantiated with larger rows, is a subtype. -/
  theorem Sig2.mono_FO (hge : ∀ j < k, RowGe Δ (rs j) (rs' j)) :
      ∀ s : Sig2, s.RowFO k →
        Sub2 Δ (s.subst (Subst2.inst k 0 ts rs)) (s.subst (Subst2.inst k 0 ts rs'))
    | .val _, _ | .typ _, _ => Sub2.refl _ _
    | .sig x, h => by rw [inst_rows_out (rs' := rs') h]; exact Sub2.refl _ _
    | .rcomp r, h => by rw [inst_rows_out (rs' := rs') h]; exact Sub2.refl _ _
    | .fct ks s x, h => by rw [inst_rows_out (rs' := rs') h]; exact Sub2.refl _ _
    | .str r, h => by
        obtain ⟨hf, ht⟩ := Row2.mono_FO hge r h
        exact Sub2.of_fields hf ht
  theorem Row2.mono_FO (hge : ∀ j < k, RowGe Δ (rs j) (rs' j)) :
      ∀ r : Row2, r.RowFO k →
        (∀ p ∈ (r.subst (Subst2.inst k 0 ts rs')).fields,
          ∃ c, (p.1, c) ∈ (r.subst (Subst2.inst k 0 ts rs)).fields ∧ Sub2 Δ c p.2) ∧
        (r.subst (Subst2.inst k 0 ts rs)).TailLe (r.subst (Subst2.inst k 0 ts rs'))
    | .nil, _ => ⟨fun p hp => by simp [Row2.subst, Row2.fields] at hp, Or.inl rfl⟩
    | .cons l s r, ⟨hs, hr⟩ => by
        obtain ⟨hf, ht⟩ := Row2.mono_FO hge r hr
        refine ⟨fun p hp => ?_, ?_⟩
        · simp only [Row2.subst, Row2.fields, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨_, List.mem_cons_self, Sig2.mono_FO hge s hs⟩
          · obtain ⟨c, hc, hsub⟩ := hf p hp
            exact ⟨c, List.mem_cons_of_mem _ hc, hsub⟩
        · simpa [Row2.TailLe, Row2.subst, Row2.tailVar] using ht
    | .tail (.var j), _ => by
        by_cases hj : j < k
        · obtain ⟨g₁, g₂⟩ := hge j hj
          refine ⟨fun p hp => ?_, ?_⟩
          · simp only [Row2.subst, Tail2.subst, Subst2.inst, hj, ite_true, Row2.fields] at hp ⊢
            exact g₁ p hp
          · simp only [Row2.TailLe, Row2.subst, Tail2.subst, Subst2.inst, hj, ite_true,
              Row2.tailVar]
            exact g₂
        · refine ⟨fun p hp => ?_, Or.inr ?_⟩
          · simp [Row2.subst, Tail2.subst, Subst2.inst, hj, Row2.fields, Tail2.fields] at hp
          · simp [Row2.subst, Tail2.subst, Subst2.inst, hj, Row2.tailVar, Tail2.tailVar]
    | .tail (.nest r), h => by
        obtain ⟨hf, ht⟩ := Row2.mono_FO hge r h
        exact ⟨fun p hp => hf p hp, ht⟩
end

end Mono

/-! ## The codomain (P5) -/

/-- Record pairs reached by walking two signatures along matching fields (as `collectS` does). -/
inductive Reach : Sig2 → Sig2 → Row2 → Row2 → Prop
  | here {r r' : Row2} : Reach (.str r) (.str r') r r'
  | field {r₀ r₀' r r' : Row2} {l : Label} {a b : Sig2} : r₀.lookup l = some a →
      (l, b) ∈ r₀'.fields → Reach a b r r' → Reach (.str r₀) (.str r₀') r r'

/-- What the solved rows must give at a reached pair whose source record ends in row `j`. -/
def CodOk (Δ : Ctx2) (rs' : Nat → Tail2) (j : Nat) (r r' : Row2) : Prop :=
  (∀ p ∈ r'.fields, p.1 ∉ r.labels → ∃ G, (p.1, G) ∈ (rs' j).fields ∧ Sub2 Δ G p.2) ∧
    ∀ π, r'.tailVar = some π → (rs' j).tailVar = some π

theorem SubH.str_left {Γ : Ctx2} {n : Nat} {a : Row2} {t : Sig2} (h : SubH Γ n (.str a) t) :
    ∃ b, t = .str b := by
  cases h with
  | refl => exact ⟨a, rfl⟩
  | str _ _ => exact ⟨_, rfl⟩

theorem lookup_of_mem_nodupL {r : Row2} {l : Label} {c : Sig2} (hn : r.labels.Nodup)
    (h : (l, c) ∈ r.fields) : r.lookup l = some c := Row2.lookup_of_mem hn h

section Cod

variable {Δ : Ctx2} {k : Nat} {ts : Nat → Ty} {rs rs' : Nat → Tail2}

mutual
  /-- **P5**: the solved rows keep the codomain below its target, given `CodOk` at every reached
  pair. -/
  theorem Sig2.cod_FO :
      ∀ C : Sig2, C.RowFO k → (C.subst (Subst2.inst k 0 ts rs)).WF Δ →
        ∀ C', Sub2 Δ (C.subst (Subst2.inst k 0 ts rs)) C' →
          (∀ r r', Reach C C' r r' → ∀ j, r.tailVar = some j → j < k → CodOk Δ rs' j r r') →
          Sub2 Δ (C.subst (Subst2.inst k 0 ts rs')) C'
    | .val _, _, _, _, h, _ | .typ _, _, _, _, h, _ => h
    | .sig x, hf, _, _, h, _ => by rw [inst_rows_out (rs := rs') hf]; exact h
    | .rcomp r, hf, _, _, h, _ => by rw [inst_rows_out (rs := rs') hf]; exact h
    | .fct ks s x, hf, _, _, h, _ => by rw [inst_rows_out (rs := rs') hf]; exact h
    | .str r, hf, hw, C', ⟨n, h⟩, hc => by
        obtain ⟨r', rfl⟩ := SubH.str_left h
        obtain ⟨m, g, ht⟩ := SubH.str_inv h
        have hnd : (r.subst (Subst2.inst k 0 ts rs)).labels.Nodup := hw.1.1
        have hndr : r.labels.Nodup := by
          rw [Row2.subst_labels] at hnd; exact (List.nodup_append.mp hnd).1
        have comps := Row2.cod_FO r hf
        refine Sub2.of_fields (fun p hp => ?_) ?_
        · obtain ⟨c₀, hc₀, hsub⟩ := FSubH.mem g hp
          rw [Row2.subst_fields] at hc₀
          rcases List.mem_append.mp hc₀ with hc₀ | hc₀
          · obtain ⟨⟨l, c⟩, hlc, e⟩ := List.mem_map.mp hc₀
            simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            have hwc : (c.subst (Subst2.inst k 0 ts rs)).WF Δ :=
              Row2.WF_of_fields hw.2.2 _ (Row2.mem_subst_fields hlc)
            refine ⟨c.subst (Subst2.inst k 0 ts rs'), Row2.mem_subst_fields hlc,
              comps _ _ hlc hwc p.2 ⟨m, hsub⟩ fun r₁ r₁' hr j hj hjk => hc r₁ r₁' ?_ j hj hjk⟩
            exact Reach.field (lookup_of_mem_nodupL hndr hlc) hp hr
          · cases htv : r.tailVar with
            | none => rw [htv] at hc₀; cases hc₀
            | some j =>
              rw [htv] at hc₀
              by_cases hjk : j < k
              · simp only [Subst2.inst, hjk, ite_true] at hc₀
                have hnot : p.1 ∉ r.labels := by
                  intro hin
                  rw [Row2.subst_labels, htv] at hnd
                  simp only [Subst2.inst, hjk, ite_true] at hnd
                  exact (List.nodup_append.mp hnd).2.2 _ hin _
                    (List.mem_map.mpr ⟨_, hc₀, rfl⟩) rfl
                obtain ⟨G, hG, hGs⟩ := (hc r r' .here j htv hjk).1 p hp hnot
                refine ⟨G, ?_, hGs⟩
                rw [Row2.subst_fields, htv]
                simp only [Subst2.inst, hjk, ite_true]
                exact List.mem_append_right _ hG
              · simp [Subst2.inst, hjk, Tail2.fields] at hc₀
        · cases hπ : r'.tailVar with
          | none => exact Or.inl hπ
          | some π =>
            right
            rcases ht with ht | ht
            · rw [hπ] at ht; cases ht
            rw [hπ, Row2.subst_tailVar] at ht
            rw [Row2.subst_tailVar]
            cases htv : r.tailVar with
            | none => rw [htv] at ht; cases ht
            | some j =>
              rw [htv] at ht
              simp only [Option.bind_some] at ht ⊢
              by_cases hjk : j < k
              · simp only [Subst2.inst, hjk, ite_true]
                rw [hπ, (hc r r' .here j htv hjk).2 π hπ]
              · simp only [Subst2.inst, hjk, ite_false] at ht ⊢; rw [hπ]; exact ht
  /-- The components of a first-order row, one by one. -/
  theorem Row2.cod_FO :
      ∀ r : Row2, r.RowFO k → ∀ l c, (l, c) ∈ r.fields →
        (c.subst (Subst2.inst k 0 ts rs)).WF Δ →
        ∀ C', Sub2 Δ (c.subst (Subst2.inst k 0 ts rs)) C' →
          (∀ r₁ r₁', Reach c C' r₁ r₁' → ∀ j, r₁.tailVar = some j → j < k → CodOk Δ rs' j r₁ r₁') →
          Sub2 Δ (c.subst (Subst2.inst k 0 ts rs')) C'
    | .nil, _, _, _, h => by simp [Row2.fields] at h
    | .cons l₀ s r, ⟨hs, hr⟩, l, c, h => by
        simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · exact Sig2.cod_FO c hs
        · exact Row2.cod_FO r hr l c h
    | .tail (.var _), _, _, _, h => by simp [Row2.fields, Tail2.fields] at h
    | .tail (.nest r), hr, l, c, h => Row2.cod_FO r hr l c h
end

end Cod

/-! ## What the solver collects (P3) -/

/-- A fold that only ever adds empty bounds leaves its start. -/
theorem foldl_bounds_nil {α : Type} {g : α → Bounds} :
    ∀ (l : List α) (init : Bounds), (∀ x ∈ l, g x = ([], [])) →
      l.foldl (fun acc x => (acc.1 ++ (g x).1, acc.2 ++ (g x).2)) init = init
  | [], _, _ => rfl
  | x :: l, init, h => by
      simp only [List.foldl_cons, h x List.mem_cons_self, List.append_nil]
      exact foldl_bounds_nil l init (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem foldl_lookup_nil {ra : Row2} {g : Sig2 → Sig2 → Bounds} :
    ∀ (l : List (Label × Sig2)) (init : Bounds),
      (∀ p ∈ l, ∀ ca, ra.lookup p.1 = some ca → g ca p.2 = ([], [])) →
      l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init = init
  | [], _, _ => rfl
  | p :: l, init, h => by
      simp only [List.foldl_cons]
      have e : (match ra.lookup p.1 with
          | some ca => (init.1 ++ (g ca p.2).1, init.2 ++ (g ca p.2).2)
          | none => init) = init := by
        cases hl : ra.lookup p.1 with
        | none => rfl
        | some ca => simp [h p List.mem_cons_self ca hl]
      rw [e]
      exact foldl_lookup_nil l init (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem Row2.mem_rowFv_of_lookup {r : Row2} {l : Label} {c : Sig2} (h : r.lookup l = some c) :
    ∀ j ∈ c.rowFv, j ∈ r.rowFv := fun j hj =>
  Row2.rowFv_fields r (l, c) (List.mem_of_lookup h) j hj

mutual
  /-- Without flexible rows on the source side, nothing is collected. -/
  theorem collectS_noflex (n : Nat) : ∀ (f da db : Nat) (pos : Bool) (a b : Sig2),
      (∀ j ∈ a.rowFv, j < da ∨ da + n ≤ j) → collectS n f da db pos a b = ([], [])
    | 0, _, _, _, _, _, _ => rfl
    | f + 1, da, db, pos, a, b, h => by
      cases a <;> cases b <;> simp only [collectS]
      case fct.fct ka sa xa kb sb xb =>
        have h' : ∀ j ∈ sa.rowFv, j < da + ka.length ∨ da + ka.length + n ≤ j := fun j hj => by
          by_cases hj' : j < ka.length
          · left; omega
          · have := h (j - ka.length) (by
              simp only [Sig2.rowFv]
              exact mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel (by omega)]
                                            exact List.mem_append_left _ hj))
            omega
        have h'' : ∀ j ∈ xa.rowFv, j < da + ka.length ∨ da + ka.length + n ≤ j := fun j hj => by
          by_cases hj' : j < ka.length
          · left; omega
          · have := h (j - ka.length) (by
              simp only [Sig2.rowFv]
              exact mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel (by omega)]
                                            exact List.mem_append_right _ hj))
            omega
        rw [collectS_noflex n f _ _ _ sa sb h', collectA_noflex n f _ _ _ xa xb h'']
        rfl
      case str.str ra rb =>
        refine (foldl_lookup_nil (g := fun ca b => collectS n f da db pos ca b) _ _
          fun p _ ca hl => collectS_noflex n f da db pos ca p.2 fun j hj =>
            h j (Row2.mem_rowFv_of_lookup hl j hj)).trans ?_
        have hhere : (match ra.tailVar with
            | some j =>
              if (pos && decide (da ≤ j) && decide (j < da + n)) = true then
                ((fieldsNotIn rb.fields ra.labels).filterMap fun p =>
                    (p.2.unshift? db).map fun u => (j - da, p.1, u),
                 match rb.tailVar with
                 | some k => if db ≤ k then [(j - da, k - db)] else []
                 | none => [])
              else ([], [])
            | none => ([], []) : Bounds) = ([], []) := by
          cases ht : ra.tailVar with
          | none => rfl
          | some j =>
            have := h j (Row2.tailVar_rowFv ra j ht)
            simp only
            rw [if_neg (by simp; omega)]
        exact hhere
      case sig.sig xa xb =>
        rw [collectA_noflex n f da db pos xa xb h, collectA_noflex n f da db (!pos) xa xb h]
        rfl
      case rcomp.rcomp ra rb =>
        rw [collectS_noflex n f da db pos (.str ra) (.str rb) h,
          collectS_noflex n f da db (!pos) (.str ra) (.str rb) h]
        rfl
  theorem collectA_noflex (n : Nat) : ∀ (f da db : Nat) (pos : Bool) (x y : ASig2),
      (∀ j ∈ x.rowFv, j < da ∨ da + n ≤ j) → collectA n f da db pos x y = ([], [])
    | 0, _, _, _, _, _, _ => rfl
    | f + 1, da, db, pos, .ex ka sa, .ex kb sb, h => by
        simp only [collectA]
        refine collectS_noflex n f _ _ _ sa sb fun j hj => ?_
        by_cases hj' : j < ka.length
        · left; omega
        · have := h (j - ka.length) (by
            simp only [ASig2.rowFv]
            exact mem_unbind2_iff.mpr (by rw [Nat.sub_add_cancel (by omega)]; exact hj))
          omega
end

/-! ### Folds over fields -/

theorem foldl_lookup_mem {ra : Row2} {g : Sig2 → Sig2 → Bounds} :
    ∀ (l : List (Label × Sig2)) (init : Bounds) {e : Nat × Label × Sig2},
      e ∈ (l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init).1 →
      e ∈ init.1 ∨ ∃ p ∈ l, ∃ ca, ra.lookup p.1 = some ca ∧ e ∈ (g ca p.2).1
  | [], _, _, h => .inl h
  | p :: l, init, e, h => by
      simp only [List.foldl_cons] at h
      rcases foldl_lookup_mem l _ h with h | ⟨q, hq, ca, hl, he⟩
      · cases hl : ra.lookup p.1 with
        | none => rw [hl] at h; exact .inl h
        | some ca =>
          rw [hl] at h
          rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr ⟨p, List.mem_cons_self, ca, hl, h⟩
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, ca, hl, he⟩

theorem foldl_lookup_mem₂ {ra : Row2} {g : Sig2 → Sig2 → Bounds} :
    ∀ (l : List (Label × Sig2)) (init : Bounds) {e : Nat × Nat},
      e ∈ (l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init).2 →
      e ∈ init.2 ∨ ∃ p ∈ l, ∃ ca, ra.lookup p.1 = some ca ∧ e ∈ (g ca p.2).2
  | [], _, _, h => .inl h
  | p :: l, init, e, h => by
      simp only [List.foldl_cons] at h
      rcases foldl_lookup_mem₂ l _ h with h | ⟨q, hq, ca, hl, he⟩
      · cases hl : ra.lookup p.1 with
        | none => rw [hl] at h; exact .inl h
        | some ca =>
          rw [hl] at h
          rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr ⟨p, List.mem_cons_self, ca, hl, h⟩
      · exact .inr ⟨q, List.mem_cons_of_mem _ hq, ca, hl, he⟩

theorem foldl_lookup_init {ra : Row2} {g : Sig2 → Sig2 → Bounds} :
    ∀ (l : List (Label × Sig2)) (init : Bounds),
      (∀ e ∈ init.1, e ∈ (l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init).1) ∧
      (∀ e ∈ init.2, e ∈ (l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init).2)
  | [], _ => ⟨fun _ h => h, fun _ h => h⟩
  | p :: l, init => by
      simp only [List.foldl_cons]
      obtain ⟨a, b⟩ := foldl_lookup_init (ra := ra) (g := g) l (match ra.lookup p.1 with
        | some ca => (init.1 ++ (g ca p.2).1, init.2 ++ (g ca p.2).2)
        | none => init)
      refine ⟨fun e he => a e ?_, fun e he => b e ?_⟩
      · cases ra.lookup p.1 with
        | none => exact he
        | some ca => exact List.mem_append_left _ he
      · cases ra.lookup p.1 with
        | none => exact he
        | some ca => exact List.mem_append_left _ he

theorem foldl_lookup_comp {ra : Row2} {g : Sig2 → Sig2 → Bounds} :
    ∀ (l : List (Label × Sig2)) (init : Bounds) {p : Label × Sig2} {ca : Sig2}, p ∈ l →
      ra.lookup p.1 = some ca →
      (∀ e ∈ (g ca p.2).1, e ∈ (l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init).1) ∧
      (∀ e ∈ (g ca p.2).2, e ∈ (l.foldl (fun acc p => match ra.lookup p.1 with
        | some ca => (acc.1 ++ (g ca p.2).1, acc.2 ++ (g ca p.2).2)
        | none => acc) init).2)
  | [], _, _, _, h, _ => by simp at h
  | q :: l, init, p, ca, h, hl => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨a, b⟩ := foldl_lookup_init (ra := ra) (g := g) l (match ra.lookup p.1 with
          | some ca => (init.1 ++ (g ca p.2).1, init.2 ++ (g ca p.2).2)
          | none => init)
        refine ⟨fun e he => a e ?_, fun e he => b e ?_⟩
        · rw [hl]; exact List.mem_append_right _ he
        · rw [hl]; exact List.mem_append_right _ he
      · exact foldl_lookup_comp l _ h hl

/-! ### The domain contributes nothing -/

theorem Row2.RowFO_of_mem {k : Nat} : ∀ {r : Row2}, r.RowFO k → ∀ {p}, p ∈ r.fields → p.2.RowFO k
  | .nil, _, _, h => by simp [Row2.fields] at h
  | .cons _ s r, ⟨hs, hr⟩, _, h => by
      simp only [Row2.fields, List.mem_cons] at h
      rcases h with rfl | h
      · exact hs
      · exact Row2.RowFO_of_mem hr h
  | .tail (.var _), _, _, h => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), hr, _, h => Row2.RowFO_of_mem (r := r) hr h

theorem collectS_neg (k : Nat) : ∀ (f db : Nat) (a b : Sig2), a.RowFO k →
    collectS k f 0 db false a b = ([], [])
  | 0, _, _, _, _ => rfl
  | f + 1, db, a, b, h => by
    cases a <;> cases b <;> simp only [collectS]
    case fct.fct ka sa xa kb sb xb =>
      have := collectS_noflex k (f + 1) 0 db false (.fct ka sa xa) (.fct kb sb xb)
        (fun j hj => .inr (by have := h j hj; omega))
      simp only [collectS] at this; exact this
    case sig.sig xa xb =>
      have := collectS_noflex k (f + 1) 0 db false (.sig xa) (.sig xb)
        (fun j hj => .inr (by have := h j hj; omega))
      simp only [collectS] at this; exact this
    case rcomp.rcomp ra rb =>
      have := collectS_noflex k (f + 1) 0 db false (.rcomp ra) (.rcomp rb)
        (fun j hj => .inr (by have := h j hj; omega))
      simp only [collectS] at this; exact this
    case str.str ra rb =>
      refine (foldl_lookup_nil (g := fun ca b => collectS k f 0 db false ca b) _ _
        fun p _ ca hl => collectS_neg k f db ca p.2
          (Row2.RowFO_of_mem (r := ra) h (List.mem_of_lookup hl))).trans ?_
      cases ra.tailVar <;> simp

/-! ### The codomain: exactly the pairs' demands -/

theorem Sig2.unshift_zero (s : Sig2) : s.unshift? 0 = some s := by
  simp only [Sig2.unshift?, Nat.zero_le, decide_true, List.all_eq_true, implies_true, ite_true]
  congr 1
  rw [Sig2.rename_eq_subst]
  exact (Sig2.subst_ext ⟨fun i => by simp [Subst2.ofRen, Subst2.id],
    fun i => by simp [Subst2.ofRen, Subst2.id]⟩ s).trans (Sig2.subst_id s)

theorem collectS_pos_sound (k : Nat) : ∀ (f : Nat) (a b : Sig2), a.RowFO k →
    (∀ e ∈ (collectS k f 0 0 true a b).1, ∃ r r', Reach a b r r' ∧ r.tailVar = some e.1 ∧
      e.1 < k ∧ (e.2.1, e.2.2) ∈ r'.fields ∧ e.2.1 ∉ r.labels) ∧
    (∀ e ∈ (collectS k f 0 0 true a b).2, ∃ r r', Reach a b r r' ∧ r.tailVar = some e.1 ∧
      e.1 < k ∧ r'.tailVar = some e.2)
  | 0, _, _, _ => ⟨fun _ h => by simp [collectS] at h, fun _ h => by simp [collectS] at h⟩
  | f + 1, a, b, h => by
    have empty : collectS k (f + 1) 0 0 true a b = ([], []) →
        (∀ e ∈ (collectS k (f + 1) 0 0 true a b).1, ∃ r r', Reach a b r r' ∧
          r.tailVar = some e.1 ∧ e.1 < k ∧ (e.2.1, e.2.2) ∈ r'.fields ∧ e.2.1 ∉ r.labels) ∧
        (∀ e ∈ (collectS k (f + 1) 0 0 true a b).2, ∃ r r', Reach a b r r' ∧
          r.tailVar = some e.1 ∧ e.1 < k ∧ r'.tailVar = some e.2) := fun he => by
      rw [he]; exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    cases a with
    | str ra =>
      cases b with
      | str rb =>
        have hfo : ∀ ca l, ra.lookup l = some ca → ca.RowFO k := fun ca l hl =>
          Row2.RowFO_of_mem (r := ra) h (List.mem_of_lookup hl)
        simp only [collectS]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · rcases foldl_lookup_mem (g := fun ca b => collectS k f 0 0 true ca b) _ _ he with
            he | ⟨p, hp, ca, hl, he⟩
          · cases ht : ra.tailVar with
            | none => rw [ht] at he; cases he
            | some j =>
              rw [ht] at he
              by_cases hj : j < k
              · simp only [Bool.true_and, Nat.zero_le, decide_true, Nat.zero_add, hj,
                  ite_true] at he
                obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp he
                rw [Sig2.unshift_zero, Option.map_some, Option.some.injEq] at hq'
                subst hq'
                simp only [fieldsNotIn, List.mem_filter, decide_eq_true_eq] at hq
                exact ⟨ra, rb, .here, by simp [ht], by simpa using hj, hq.1, hq.2⟩
              · simp [hj] at he
          · obtain ⟨r, r', hr, h₁, h₂, h₃, h₄⟩ :=
              (collectS_pos_sound k f ca p.2 (hfo ca p.1 hl)).1 e he
            exact ⟨r, r', .field hl hp hr, h₁, h₂, h₃, h₄⟩
        · rcases foldl_lookup_mem₂ (g := fun ca b => collectS k f 0 0 true ca b) _ _ he with
            he | ⟨p, hp, ca, hl, he⟩
          · cases ht : ra.tailVar with
            | none => rw [ht] at he; cases he
            | some j =>
              rw [ht] at he
              by_cases hj : j < k
              · simp only [Bool.true_and, Nat.zero_le, decide_true, Nat.zero_add, hj,
                  ite_true] at he
                cases hπ : rb.tailVar with
                | none => rw [hπ] at he; cases he
                | some π =>
                  rw [hπ] at he
                  simp only [Nat.zero_le, ite_true, Nat.sub_zero, List.mem_singleton] at he
                  subst he
                  exact ⟨ra, rb, .here, ht, hj, hπ⟩
              · simp [hj] at he
          · obtain ⟨r, r', hr, h₁, h₂, h₃⟩ :=
              (collectS_pos_sound k f ca p.2 (hfo ca p.1 hl)).2 e he
            exact ⟨r, r', .field hl hp hr, h₁, h₂, h₃⟩
      | _ => exact empty (by simp [collectS])
    | fct ka sa xa =>
      cases b with
      | fct kb sb xb =>
        exact empty (collectS_noflex k (f + 1) 0 0 true _ _
          (fun j hj => .inr (by have := h j hj; omega)))
      | _ => exact empty (by simp [collectS])
    | sig xa =>
      cases b with
      | sig xb =>
        exact empty (collectS_noflex k (f + 1) 0 0 true _ _
          (fun j hj => .inr (by have := h j hj; omega)))
      | _ => exact empty (by simp [collectS])
    | rcomp ra =>
      cases b with
      | rcomp rb =>
        exact empty (collectS_noflex k (f + 1) 0 0 true _ _
          (fun j hj => .inr (by have := h j hj; omega)))
      | _ => exact empty (by simp [collectS])
    | val _ => exact empty (by cases b <;> simp [collectS])
    | typ _ => exact empty (by cases b <;> simp [collectS])

mutual
  /-- Depth of records (fuel the collection needs). -/
  def Sig2.recDepth : Sig2 → Nat
    | .str r => r.recDepth + 1
    | .val _ | .typ _ | .sig _ | .rcomp _ | .fct _ _ _ => 0
  def Row2.recDepth : Row2 → Nat
    | .nil => 0
    | .cons _ s r => max s.recDepth r.recDepth
    | .tail (.var _) => 0
    | .tail (.nest r) => r.recDepth
end

theorem Row2.recDepth_mem : ∀ {r : Row2} {p : Label × Sig2}, p ∈ r.fields →
    p.2.recDepth ≤ r.recDepth
  | .nil, _, h => by simp [Row2.fields] at h
  | .cons _ s r, _, h => by
      simp only [Row2.fields, List.mem_cons] at h
      simp only [Row2.recDepth]
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (Row2.recDepth_mem h) (Nat.le_max_right _ _)
  | .tail (.var _), _, h => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), _, h => Row2.recDepth_mem (r := r) h

theorem collectS_pos_complete (k : Nat) : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' →
    a.RowFO k → ∀ f, a.recDepth < f → ∀ j, r.tailVar = some j → j < k →
      (∀ p ∈ r'.fields, p.1 ∉ r.labels → (j, p.1, p.2) ∈ (collectS k f 0 0 true a b).1) ∧
      (∀ π, r'.tailVar = some π → (j, π) ∈ (collectS k f 0 0 true a b).2)
  | _, _, r, r', .here, _, f, hf, j, hj, hjk => by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Sig2.recDepth] at hf; omega⟩
      simp only [collectS]
      obtain ⟨a, b⟩ := foldl_lookup_init (ra := r) (g := fun ca b => collectS k f' 0 0 true ca b)
        r'.fields (match r.tailVar with
          | some j =>
            if (true && decide (0 ≤ j) && decide (j < 0 + k)) = true then
              ((fieldsNotIn r'.fields r.labels).filterMap fun p =>
                  (p.2.unshift? 0).map fun u => (j - 0, p.1, u),
               match r'.tailVar with
               | some k => if 0 ≤ k then [(j - 0, k - 0)] else []
               | none => [])
            else ([], [])
          | none => ([], []))
      refine ⟨fun p hp hn => a _ ?_, fun π hπ => b _ ?_⟩
      · rw [hj]
        simp only [Bool.true_and, Nat.zero_le, decide_true, Nat.zero_add, hjk, ite_true]
        refine List.mem_filterMap.mpr ⟨p, ?_, by simp [Sig2.unshift_zero]⟩
        simp only [fieldsNotIn, List.mem_filter, decide_eq_true_eq]
        exact ⟨hp, hn⟩
      · rw [hj, hπ]
        simp [hjk]
  | _, _, r, r', .field (r₀ := r₀) (r₀' := r₀') (l := l) (a := a) (b := b) hl hb hr, h, f, hf,
      j, hj, hjk => by
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Sig2.recDepth] at hf; omega⟩
      have hfa : a.RowFO k := Row2.RowFO_of_mem (r := r₀) h (List.mem_of_lookup hl)
      have hda : a.recDepth < f' := by
        have := Row2.recDepth_mem (r := r₀) (List.mem_of_lookup hl)
        simp only [Sig2.recDepth] at hf
        simp only at this
        omega
      obtain ⟨ih₁, ih₂⟩ := collectS_pos_complete k hr hfa f' hda j hj hjk
      simp only [collectS]
      obtain ⟨c₁, c₂⟩ := foldl_lookup_comp (ra := r₀)
        (g := fun ca b => collectS k f' 0 0 true ca b) r₀'.fields _ (p := (l, b)) hb hl
      exact ⟨fun p hp hn => c₁ _ (ih₁ p hp hn), fun π hπ => c₂ _ (ih₂ π hπ)⟩

/-! ## The given witnesses at the reached pairs -/

section Given

variable {Δ : Ctx2} {k : Nat} {ts : Nat → Ty} {rs : Nat → Tail2}

/-- A derivation of the codomain, walked to a reached pair. -/
theorem reach_sub : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' →
    Sub2 Δ (a.subst (Subst2.inst k 0 ts rs)) b → (a.subst (Subst2.inst k 0 ts rs)).WF Δ →
    Sub2 Δ (.str (r.subst (Subst2.inst k 0 ts rs))) (.str r')
  | _, _, _, _, .here, h, _ => h
  | _, _, r, r', .field (r₀ := r₀) (r₀' := r₀') (l := l) (a := a) (b := b) hl hb hr, ⟨n, h⟩,
      hw => by
      obtain ⟨m, g, -⟩ := SubH.str_inv h
      obtain ⟨c₀, hc₀, hsub⟩ := FSubH.mem g hb
      have hnd : (r₀.subst (Subst2.inst k 0 ts rs)).labels.Nodup := hw.1.1
      have hm : (l, a.subst (Subst2.inst k 0 ts rs)) ∈ (r₀.subst (Subst2.inst k 0 ts rs)).fields :=
        Row2.mem_subst_fields (List.mem_of_lookup hl)
      have e : c₀ = a.subst (Subst2.inst k 0 ts rs) := by
        have h₁ := Row2.lookup_of_mem hnd hc₀
        have h₂ := Row2.lookup_of_mem hnd hm
        simp only at h₁
        rw [h₁] at h₂; exact Option.some.inj h₂
      subst e
      exact reach_sub hr ⟨m, hsub⟩ (Row2.WF_of_fields hw.2.2 _ hm)

/-- At a reached pair whose source ends in row `j`, the given row has each demanded label, below
its bound, and the demanded tail. -/
theorem given_at_pair {r r' : Row2} {j : Nat} (hjk : j < k) (ht : r.tailVar = some j)
    (h : Sub2 Δ (.str (r.subst (Subst2.inst k 0 ts rs))) (.str r'))
    (hw : (Sig2.str (r.subst (Subst2.inst k 0 ts rs))).WF Δ) :
    (∀ p ∈ r'.fields, p.1 ∉ r.labels → ∃ c, (p.1, c) ∈ (rs j).fields ∧ Sub2 Δ c p.2) ∧
      ∀ π, r'.tailVar = some π → (rs j).tailVar = some π := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, g, htl⟩ := SubH.str_inv h
  refine ⟨fun p hp hn => ?_, fun π hπ => ?_⟩
  · obtain ⟨c₀, hc₀, hsub⟩ := FSubH.mem g hp
    rw [Row2.subst_fields, ht] at hc₀
    simp only [Subst2.inst, hjk, ite_true] at hc₀
    rcases List.mem_append.mp hc₀ with hc₀ | hc₀
    · obtain ⟨q, hq, e⟩ := List.mem_map.mp hc₀
      exact absurd (by rw [← congrArg Prod.fst e]; exact List.mem_map.mpr ⟨q, hq, rfl⟩) hn
    · exact ⟨c₀, hc₀, m, hsub⟩
  · rcases htl with e | e
    · rw [hπ] at e; cases e
    · rw [hπ, Row2.subst_tailVar, ht] at e
      simp only [Option.bind_some, Subst2.inst, hjk, ite_true] at e
      exact e.symm

end Given

/-! ## The solved row of one binder -/

theorem List.eraseDups_nodup' {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  suffices h : ∀ (as acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) as acc).Nodup from
    h l [] List.nodup_nil
  intro as
  induction as with
  | nil => intro acc h; simp only [List.eraseDupsBy.loop]; exact (List.reverse_perm acc).symm.nodup_iff.mp h
  | cons a as ih =>
    intro acc h
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc h
    · rename_i hn
      apply ih
      refine List.nodup_cons.mpr ⟨fun hm => ?_, h⟩
      have : (acc.any fun x2 => a == x2) = true := by
        simp only [List.any_eq_true, beq_iff_eq]; exact ⟨a, hm, rfl⟩
      rw [this] at hn; cases hn

theorem mapM_pairs {h : Label → Option Sig2} : ∀ (ls : List Label), (∀ l ∈ ls, ∃ G, h l = some G) →
    ∃ fs, ls.mapM (fun l => (h l).map (l, ·)) = some fs ∧ fs.map Prod.fst = ls ∧
      ∀ p ∈ fs, h p.1 = some p.2
  | [], _ => ⟨[], rfl, rfl, fun _ h => by simp at h⟩
  | l :: ls, hh => by
      obtain ⟨G, hG⟩ := hh l List.mem_cons_self
      obtain ⟨fs, h₁, h₂, h₃⟩ := mapM_pairs ls (fun l' hl' => hh l' (List.mem_cons_of_mem _ hl'))
      refine ⟨(l, G) :: fs, by simp [List.mapM_cons, hG, h₁], by simp [h₂], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hG
      · exact h₃ p hp

/-- The bounds of row `j` at label `l`. -/
def boundsOf (b : Bounds) (j : Nat) (l : Label) : List Sig2 :=
  ((b.1.filter (·.1 == j)).filter (·.2.1 == l)).map (·.2.2)

theorem mem_boundsOf {b : Bounds} {j : Nat} {l : Label} {U : Sig2} :
    U ∈ boundsOf b j l ↔ (j, l, U) ∈ b.1 := by
  simp only [boundsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨j', l', U'⟩, ⟨⟨h, rfl⟩, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(j, l, U), ⟨⟨h, rfl⟩, rfl⟩, rfl⟩

/-- **The semantic proviso** (user decision 2026-12-19): at every label of row `j`, the glb of its
bounds exists, is below each bound, and is greatest among the components below them all. -/
def GlbOk (f : Nat) (Δ : Ctx2) (b : Bounds) (j : Nat) : Prop :=
  ∀ l U, (j, l, U) ∈ b.1 → ∃ G, glbList f Δ (boundsOf b j l) = some G ∧
    (∀ U ∈ boundsOf b j l, Sub2 Δ G U) ∧ ∀ c, (∀ U ∈ boundsOf b j l, Sub2 Δ c U) → Sub2 Δ c G

theorem solveRow_spec {f : Nat} {Δ : Ctx2} {b : Bounds} {j : Nat} (hg : GlbOk f Δ b j)
    (htail : ∀ π π', (j, π) ∈ b.2 → (j, π') ∈ b.2 → π = π') :
    ∃ fs t, solveRow f Δ j b = some (.nest (Row2.ofFlat fs t)) ∧ (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ b.1) ∧ glbList f Δ (boundsOf b j p.1) = some p.2) ∧
      (∀ l U, (j, l, U) ∈ b.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ b.2) := by
  let mine := b.1.filter (·.1 == j)
  let labels := (mine.map (·.2.1)).eraseDups
  have hlab : ∀ l, l ∈ labels ↔ ∃ U, (j, l, U) ∈ b.1 := fun l => by
    simp only [labels, mine, List.mem_eraseDups, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨j', l', U⟩, ⟨h, rfl⟩, rfl⟩; exact ⟨U, h⟩
    · rintro ⟨U, h⟩; exact ⟨(j, l, U), ⟨h, rfl⟩, rfl⟩
  have hbo : ∀ l, (mine.filter (·.2.1 == l)).map (·.2.2) = boundsOf b j l := fun _ => rfl
  obtain ⟨fs, hfs, hkeys, hval⟩ := mapM_pairs (h := fun l => glbList f Δ (boundsOf b j l)) labels
    (fun l hl => by
      obtain ⟨U, hU⟩ := (hlab l).mp hl
      obtain ⟨G, hG, -⟩ := hg l U hU
      exact ⟨G, hG⟩)
  have hsolve0 : solveRow f Δ j b = (match ((b.2.filter (·.1 == j)).map (·.2)).eraseDups with
      | [] => some (.nest (Row2.ofFlat fs none))
      | [π] => some (.nest (Row2.ofFlat fs (some π)))
      | _ => none) := by
    simp only [solveRow, Option.bind_eq_bind]
    rw [show (labels.mapM fun l => (glbList f Δ ((mine.filter (·.2.1 == l)).map (·.2.2))).map
      (l, ·)) = some fs from hfs]
    rfl
  have htl₀ : ∀ π, π ∈ ((b.2.filter (·.1 == j)).map (·.2)).eraseDups ↔ (j, π) ∈ b.2 := fun π => by
    simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨j', π'⟩, ⟨h, rfl⟩, rfl⟩; exact h
    · intro h; exact ⟨(j, π), ⟨h, rfl⟩, rfl⟩
  have nd₀ := List.eraseDups_nodup' ((b.2.filter (·.1 == j)).map (·.2))
  generalize ((b.2.filter (·.1 == j)).map (·.2)).eraseDups = tails at hsolve0 htl₀ nd₀
  have common : (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ b.1) ∧ glbList f Δ (boundsOf b j p.1) = some p.2) ∧
      (∀ l U, (j, l, U) ∈ b.1 → ∃ G, (l, G) ∈ fs) := by
    refine ⟨by rw [hkeys]; exact List.eraseDups_nodup' _,
      fun p hp => ⟨(hlab p.1).mp ?_, hval p hp⟩, fun l U hU => ?_⟩
    · rw [← hkeys]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · have : l ∈ fs.map Prod.fst := by rw [hkeys]; exact (hlab l).mpr ⟨U, hU⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.mp this
      exact ⟨p.2, by rw [← e]; exact hp⟩
  cases tails with
  | nil =>
    refine ⟨fs, none, hsolve0, common.1, common.2.1, common.2.2, fun π => ?_⟩
    simp only [reduceCtorEq, false_iff]
    intro hπ; have := (htl₀ π).mpr hπ; simp at this
  | cons π rest =>
    cases rest with
    | nil =>
      refine ⟨fs, some π, hsolve0, common.1, common.2.1, common.2.2, fun π' => ?_⟩
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact (htl₀ π).mp (by simp)
      · intro hπ'; have := (htl₀ π').mpr hπ'; simpa [eq_comm] using this
    | cons π' rest' =>
      have h₁ := (htl₀ π).mp (by simp)
      have h₂ := (htl₀ π').mp (by simp)
      have e := htail π π' h₁ h₂
      subst e
      simp at nd₀

/-! ## The core of M4 -/

theorem reach_wf {Δ : Ctx2} {σ : Subst2} : ∀ {a b : Sig2} {r r' : Row2}, Reach a b r r' →
    (a.subst σ).WF Δ → (Sig2.str (r.subst σ)).WF Δ
  | _, _, _, _, .here, h => h
  | _, _, _, _, .field hl _ hr, h =>
      reach_wf hr (Row2.WF_of_fields h.2.2 _ (Row2.mem_subst_fields (List.mem_of_lookup hl)))

theorem RowGe.refl (Δ : Ctx2) (t : Tail2) : RowGe Δ t t :=
  ⟨fun p hp => ⟨p.2, hp, Sub2.refl _ _⟩, Or.inr rfl⟩

theorem reach_tail_mem : ∀ {a b : Sig2} {r r' : Row2} {j : Nat}, Reach a b r r' →
    r.tailVar = some j → j ∈ a.rowFv
  | _, _, r, _, _, .here, h => Row2.tailVar_rowFv r _ h
  | _, _, _, _, _, .field hl _ hr, h => by
      simp only [Sig2.rowFv]
      exact Row2.mem_rowFv_of_lookup hl _ (reach_tail_mem hr h)

theorem Tail2.mem_unique {t : Tail2} {l : Label} {c c' : Sig2} (hn : t.labels.Nodup)
    (h : (l, c) ∈ t.fields) (h' : (l, c') ∈ t.fields) : c = c' := by
  have a := List.lookup_of_mem_nodup hn h
  have b := List.lookup_of_mem_nodup hn h'
  rw [a] at b; exact Option.some.inj b

theorem Tail2.ofFlat_fields (fs : List (Label × Sig2)) (t : Option Nat) :
    (Tail2.nest (Row2.ofFlat fs t)).fields = fs := Row2.ofFlat_fields fs t

theorem Tail2.ofFlat_tailVar (fs : List (Label × Sig2)) (t : Option Nat) :
    (Tail2.nest (Row2.ofFlat fs t)).tailVar = t := Row2.ofFlat_tailVar fs t

section Core

variable {Δ : Ctx2} {ks : List Kind2} {s₁ C₁ s' C' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
  {f : Nat}

/-- **M4, first-order core**: if the witnesses `rs` pass the premises of (fct), in the shared
context, then so do the solved rows (kept as `rs` at type binders). -/
theorem m4_core (hok : (Subst2.inst ks.length 0 ts rs).Ok (ks ++ Δ) Δ)
    (hs₁k : s₁.WK (ks ++ Δ)) (hC₁k : C₁.WK (ks ++ Δ)) (hC₁w : C₁.WF (ks ++ Δ))
    (hfo₁ : s₁.RowFO ks.length) (hfoC : C₁.RowFO ks.length)
    (hd : Sub2 Δ s' (s₁.subst (Subst2.inst ks.length 0 ts rs)))
    (hc : Sub2 Δ (C₁.subst (Subst2.inst ks.length 0 ts rs)) C')
    (hf : C₁.recDepth < f)
    (fg : Nat) (hg : ∀ j (hj : j < ks.length) L, ks[j] = .row L →
      GlbOk fg Δ (collectS ks.length f 0 0 true C₁ C') j)
    (hlv : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∀ r,
      solveRow fg Δ j (collectS ks.length f 0 0 true C₁ C') = some r → r.LvLe Δ L.lv) :
    ∃ rs' : Nat → Tail2,
      (∀ j (hj : j < ks.length) L, ks[j] = .row L →
        solveRow fg Δ j (collectS ks.length f 0 0 true C₁ C') = some (rs' j)) ∧
      WitFits Δ ks rs' ∧
      Sub2 Δ s' (s₁.subst (Subst2.inst ks.length 0 ts rs')) ∧
      Sub2 Δ (C₁.subst (Subst2.inst ks.length 0 ts rs')) C' := by
  let k := ks.length
  let σ := Subst2.inst k 0 ts rs
  let B := collectS k f 0 0 true C₁ C'
  have hCw : (C₁.subst σ).WF Δ := Sig2.WF_subst hok C₁ hC₁k hC₁w
  have hfitR : ∀ j (hj : j < k) L, ks[j] = .row L → (rs j).Fits Δ L.lacks := fun j hj L hk => by
    have := (hok.2 j L (by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hk]))
    simp only [Subst2.inst, show j < ks.length from hj, ite_true] at this
    exact this.2.2
  -- every collected demand is met by the given rows, at a reached pair
  have atPair : ∀ r r' j, Reach C₁ C' r r' → r.tailVar = some j → j < k →
      (∀ p ∈ r'.fields, p.1 ∉ r.labels → ∃ c, (p.1, c) ∈ (rs j).fields ∧ Sub2 Δ c p.2) ∧
        ∀ π, r'.tailVar = some π → (rs j).tailVar = some π := fun r r' j hr ht hjk =>
    given_at_pair hjk ht (reach_sub hr hc hCw) (reach_wf hr hCw)
  have snd := collectS_pos_sound k f C₁ C' hfoC
  -- the solved rows
  have solved : ∀ j (hj : j < k) L, ks[j] = .row L → ∃ fs t,
      solveRow fg Δ j B = some (.nest (Row2.ofFlat fs t)) ∧ (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ B.1) ∧ glbList fg Δ (boundsOf B j p.1) = some p.2) ∧
      (∀ l U, (j, l, U) ∈ B.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ B.2) :=
    fun j hj L hk => solveRow_spec (hg j hj L hk) (fun π π' h₁ h₂ => by
      obtain ⟨r₁, r₁', hr₁, ht₁, hjk₁, hπ₁⟩ := snd.2 (j, π) h₁
      obtain ⟨r₂, r₂', hr₂, ht₂, hjk₂, hπ₂⟩ := snd.2 (j, π') h₂
      have a := (atPair r₁ r₁' j hr₁ ht₁ hjk₁).2 π hπ₁
      have b := (atPair r₂ r₂' j hr₂ ht₂ hjk₂).2 π' hπ₂
      rw [a] at b; exact Option.some.inj b)
  -- the witnesses: solved at row binders, given elsewhere
  let rs' : Nat → Tail2 := fun j => match ks[j]? with
    | some (.row _) => (solveRow fg Δ j B).getD (rs j)
    | _ => rs j
  have rs'_row : ∀ j (hj : j < k) L, ks[j] = .row L → ∀ fs t,
      solveRow fg Δ j B = some (.nest (Row2.ofFlat fs t)) → rs' j = .nest (Row2.ofFlat fs t) :=
    fun j hj L hk fs t h => by
      simp only [rs', List.getElem?_eq_getElem (show j < ks.length from hj), hk, h, Option.getD_some]
  have rs'_ty : ∀ j (hj : j < k), ks[j] = .ty → rs' j = rs j := fun j hj hk => by
    simp only [rs', List.getElem?_eq_getElem (show j < ks.length from hj), hk]
  -- each solved row is above the given one
  have hge : ∀ j < k, RowGe Δ (rs j) (rs' j) := by
    intro j hj
    cases hk : ks[j] with
    | ty => rw [rs'_ty j hj hk]; exact RowGe.refl Δ _
    | row L =>
      obtain ⟨fs, t, hsol, -, hfs, -, ht⟩ := solved j hj L hk
      rw [rs'_row j hj L hk fs t hsol]
      refine ⟨fun p hp => ?_, ?_⟩
      · rw [Tail2.ofFlat_fields] at hp
        obtain ⟨⟨U, hU⟩, hglb⟩ := hfs p hp
        obtain ⟨r, r', hr, hrt, hjk, hpU, hpn⟩ := snd.1 (j, p.1, U) hU
        obtain ⟨c, hc, -⟩ := (atPair r r' j hr hrt hjk).1 (p.1, U) hpU hpn
        have below : ∀ U' ∈ boundsOf B j p.1, Sub2 Δ c U' := fun U' hU' => by
          have hU'm := mem_boundsOf.mp hU'
          obtain ⟨r₂, r₂', hr₂, hrt₂, hjk₂, hpU₂, hpn₂⟩ := snd.1 (j, p.1, U') hU'm
          obtain ⟨c', hc', hsub⟩ := (atPair r₂ r₂' j hr₂ hrt₂ hjk₂).1 (p.1, U') hpU₂ hpn₂
          rw [Tail2.mem_unique (hfitR j hj L hk).1 hc hc']
          exact hsub
        obtain ⟨G, hG, -, greatest⟩ := hg j hj L hk p.1 U hU
        rw [hglb, Option.some.injEq] at hG
        exact ⟨c, hc, hG ▸ greatest c below⟩
      · rw [Tail2.ofFlat_tailVar]
        cases e : t with
        | none => exact Or.inl rfl
        | some π =>
          right
          obtain ⟨r, r', hr, hrt, hjk, hπ⟩ := snd.2 (j, π) ((ht π).mp e)
          exact ((atPair r r' j hr hrt hjk).2 π hπ).symm
  -- every codomain demand is met by the solved rows
  have hcod : ∀ r r', Reach C₁ C' r r' → ∀ j, r.tailVar = some j → j < k →
      CodOk Δ rs' j r r' := by
    intro r r' hr j hrt hjk
    obtain ⟨L, hL⟩ := (Sig2.WK_fv C₁ hC₁k).2 j (reach_tail_mem hr hrt)
    rw [List.getElem?_append_left hjk, List.getElem?_eq_getElem hjk, Option.some.injEq] at hL
    obtain ⟨fs, t, hsol, -, hfs, hlab, ht⟩ := solved j hjk L hL
    have cpl := collectS_pos_complete k hr hfoC f hf j hrt hjk
    unfold CodOk
    rw [rs'_row j hjk L hL fs t hsol]
    refine ⟨fun p hp hn => ?_, fun π hπ => ?_⟩
    · have hB := cpl.1 p hp hn
      obtain ⟨G, hG⟩ := hlab p.1 p.2 hB
      rw [Tail2.ofFlat_fields]
      refine ⟨G, hG, ?_⟩
      obtain ⟨-, hglb⟩ := hfs (p.1, G) hG
      obtain ⟨G', hG', lower, -⟩ := hg j hjk L hL p.1 p.2 hB
      rw [hglb, Option.some.injEq] at hG'
      have e : G = G' := hG'
      rw [e]; exact lower p.2 (mem_boundsOf.mpr hB)
    · rw [Tail2.ofFlat_tailVar]; exact (ht π).mpr (cpl.2 π hπ)
  refine ⟨rs', fun j hj L hk => ?_, ?_, ?_, ?_⟩
  · obtain ⟨fs, t, hsol, -⟩ := solved j hj L hk
    rw [rs'_row j hj L hk fs t hsol]; exact hsol
  · intro j hj L hk
    obtain ⟨fs, t, hsol, hnd, -, -, ht⟩ := solved j hj L hk
    have hR := hfitR j hj L hk
    have hgj := hge j hj
    rw [rs'_row j hj L hk fs t hsol] at hgj ⊢
    refine ⟨?_, hlv j hj L hk _ hsol⟩
    have sub : ∀ l ∈ (Tail2.nest (Row2.ofFlat fs t)).labels, l ∈ (rs j).labels := fun l hl => by
      simp only [Tail2.labels, Tail2.ofFlat_fields, List.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      obtain ⟨c, hc, -⟩ := hgj.1 p (by rw [Tail2.ofFlat_fields]; exact hp)
      exact List.mem_map.mpr ⟨_, hc, rfl⟩
    refine ⟨by simp only [Tail2.labels, Tail2.ofFlat_fields]; exact hnd,
      fun h => hR.2.1 (sub _ h), fun l hl => hR.2.2.1 l (sub l hl), fun π hπ => ?_⟩
    rw [Tail2.ofFlat_tailVar] at hπ
    rcases hgj.2 with e | e
    · rw [Tail2.ofFlat_tailVar, hπ] at e; cases e
    · rw [Tail2.ofFlat_tailVar, hπ] at e
      obtain ⟨h₁, h₂⟩ := hR.2.2.2 π e.symm
      exact ⟨h₁, h₂.mono sub⟩
  · exact Sub2.trans hd (Sig2.mono_FO hge s₁ hfo₁)
  · exact Sig2.cod_FO C₁ hfoC hCw C' hc hcod

end Core

/-! ## Type witnesses by lookup (P7) -/

theorem SubH.str_right {Γ : Ctx2} {n : Nat} {a : Sig2} {b : Row2} (h : SubH Γ n a (.str b)) :
    ∃ r, a = .str r := by
  cases h with
  | refl => exact ⟨b, rfl⟩
  | str _ _ => exact ⟨_, rfl⟩

theorem SubH.typ_right {Γ : Ctx2} {n : Nat} {a : Sig2} {t : Ty} (h : SubH Γ n a (.typ t)) :
    a = .typ t := by
  cases h; rfl

theorem SubH.rcomp_right {Γ : Ctx2} {n : Nat} {a : Sig2} {b : Row2} (h : SubH Γ n a (.rcomp b)) :
    ∃ r m, a = .rcomp r ∧ SubH Γ m (.str r) (.str b) := by
  cases h with
  | refl => exact ⟨b, 0, rfl, .refl⟩
  | rcomp h₁ _ => exact ⟨_, _, rfl, h₁⟩

/-- A path of the larger side is a path of the smaller (well-formed) one, below. -/
theorem SubH.path_wf {Γ Δ : Ctx2} : ∀ (p : List Label) {n : Nat} {a b u : Sig2}, SubH Γ n a b →
    a.WF Δ → b.lookupPath p = some u → ∃ m u', a.lookupPath p = some u' ∧ SubH Γ m u' u
  | [], n, a, b, u, h, _, hl => by
      simp only [Sig2.lookupPath, Option.some.injEq] at hl; subst hl
      exact ⟨n, a, rfl, h⟩
  | l :: q, n, a, .str r', u, h, hw, hl => by
      simp only [Sig2.lookupPath] at hl
      split at hl
      · rename_i c hc
        obtain ⟨r, rfl⟩ := SubH.str_right h
        obtain ⟨m, g, -⟩ := SubH.str_inv h
        obtain ⟨c₀, hc₀, hsub⟩ := FSubH.mem g (List.mem_of_lookup hc)
        have hlk : r.lookup l = some c₀ := Row2.lookup_of_mem hw.1.1 hc₀
        obtain ⟨m', u', hu', hsu⟩ := SubH.path_wf q hsub (Row2.WF_of_fields hw.2.2 _ hc₀) hl
        exact ⟨m', u', by simp [Sig2.lookupPath, hlk, hu'], hsu⟩
      · cases hl
  | _ :: _, _, _, .val _, _, _, _, hl | _ :: _, _, _, .typ _, _, _, _, hl
  | _ :: _, _, _, .sig _, _, _, _, hl | _ :: _, _, _, .rcomp _, _, _, _, hl
  | _ :: _, _, _, .fct _ _ _, _, _, _, hl => by simp [Sig2.lookupPath] at hl

/-- A rooted row variable of a well-formed signature has a root path. -/
theorem Sig2.rooted_path {Γ : Ctx2} {i : Nat} : ∀ (n : Nat) (s : Sig2), s.recDepth < n →
    s.WF Γ → s.Rooted i →
      ∃ p u, s.lookupPath p = some u ∧ (Sig2.isTailOf i u = true ∨ Sig2.isCompOf i u = true)
  | 0, _, h, _, _ => by omega
  | n + 1, .str r, hd, hw, hr => by
      rcases hr with ht | hr
      · exact ⟨[], .str r, rfl, .inl (by simp [Sig2.isTailOf, ht])⟩
      · obtain ⟨⟨l, c⟩, hm, hc⟩ := Row2.mem_of_RootedIn hr
        have hdc := Row2.recDepth_mem (r := r) hm
        simp only [Sig2.recDepth] at hd
        obtain ⟨p, u, hp, hu⟩ := Sig2.rooted_path n c (by simp only at hdc; omega)
          (Row2.WF_of_fields hw.2.2 _ hm) hc
        refine ⟨l :: p, u, ?_, hu⟩
        simp [Sig2.lookupPath, Row2.lookup_of_mem hw.1.1 hm, hp]
  | n + 1, .rcomp r, _, _, hr => ⟨[], .rcomp r, rfl, .inr (by
      have h : r.tailVar = some i := hr
      simp [Sig2.isCompOf, h])⟩
  | n + 1, .val _, _, _, hr | n + 1, .typ _, _, _, hr | n + 1, .sig _, _, _, hr
  | n + 1, .fct _ _ _, _, _, hr => hr.elim

theorem pathMin_isSome : ∀ {ps : List (List Label)}, ps ≠ [] → (pathMin ps).isSome
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem Sig2.rowRoot_isSome {Γ : Ctx2} {i : Nat} {s : Sig2} (hw : s.WF Γ) (hr : s.Rooted i) :
    (s.rowRoot i).isSome := by
  obtain ⟨p, u, hp, hu⟩ := Sig2.rooted_path (s.recDepth + 1) s (by omega) hw hr
  simp only [Sig2.rowRoot]
  rcases hu with hu | hu
  · have hm := Sig2.mem_pathsWhere p s u hp hu
    cases h : pathMin (s.pathsWhere (Sig2.isCompOf i)) with
    | some _ => rfl
    | none =>
      simp only [Option.orElse]
      exact pathMin_isSome (List.ne_nil_of_mem hm)
  · have hm := Sig2.mem_pathsWhere p s u hp hu
    have := pathMin_isSome (List.ne_nil_of_mem hm)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp this
    simp [hq]

theorem Sig2.rowRoot_lookup {Γ : Ctx2} {i : Nat} {s : Sig2} {p : List Label} (hw : s.WF Γ)
    (h : s.rowRoot i = some p) :
    ∃ u, s.lookupPath p = some u ∧ (Sig2.isTailOf i u = true ∨ Sig2.isCompOf i u = true) := by
  simp only [Sig2.rowRoot] at h
  cases hA : pathMin (s.pathsWhere (Sig2.isCompOf i)) with
  | some q =>
    rw [hA] at h
    simp only [Option.orElse, Option.some.injEq] at h
    subst h
    obtain ⟨u, hu, hP⟩ := Sig2.lookup_of_pathsWhere _ s hw (pathMin_mem hA)
    exact ⟨u, hu, .inr hP⟩
  | none =>
    rw [hA] at h
    simp only [Option.orElse] at h
    obtain ⟨u, hu, hP⟩ := Sig2.lookup_of_pathsWhere _ s hw (pathMin_mem h)
    exact ⟨u, hu, .inl hP⟩

/-- The labels of a record below a record's instance include the record's own labels. -/
theorem labels_of_fsub {Δ : Ctx2} {m : Nat} {ss rt : Row2} {σ : Subst2}
    (g : FSubH Δ m ss (rt.subst σ).fields) : ∀ l ∈ rt.labels, l ∈ ss.labels := by
  intro l hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c, hc, -⟩ := FSubH.mem g (Row2.mem_subst_fields (σ := σ) hp)
  exact List.mem_map.mpr ⟨_, hc, rfl⟩

/-- **P7**: lookup finds the given type witnesses, and every row binder has an exact remainder. -/
theorem wits_of_sub {Γt Δ : Ctx2} {ks : List Kind2} {s' s₁ : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {n m : Nat} (hw₁ : s₁.WF Γt) (hroot : s₁.RootsAll ks)
    (hty : TyRooted ks s₁) (hw' : s'.WF Δ)
    (hsub : SubH Δ n s' (s₁.subst (Subst2.inst ks.length m ts rs))) :
    ∃ ts₀ rs₀, wits ks s' s₁ = some (ts₀, rs₀) ∧
      ∀ i (hi : i < ks.length), ks[i] = .ty → ts₀ i = ts i := by
  let σ := Subst2.inst ks.length m ts rs
  have tyOk : ∀ i (hi : i < ks.length), ks[i] = .ty → tyWit s' s₁ i = some (ts i) := by
    intro i hi hk
    obtain ⟨p₀, hp₀⟩ := hty i hi hk
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Sig2.typeRoot_isSome hp₀)
    have hl := Sig2.typeRoot_lookup hw₁ hp
    have hl' := Sig2.lookupPath_subst σ p hl
    simp only [σ, Sig2.subst, Ty.subst, Subst2.inst, hi, ite_true] at hl'
    obtain ⟨m, u', hu', hsu⟩ := SubH.path_wf p hsub hw' hl'
    rw [SubH.typ_right hsu] at hu'
    simp only [tyWit, hp, hu']
  have rowOk : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rowWit s' s₁ i).isSome := by
    intro i hi L hk
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (Sig2.rowRoot_isSome hw₁ (hroot i hi (by rw [hk]; rfl)))
    obtain ⟨u, hu, hP⟩ := Sig2.rowRoot_lookup hw₁ hp
    have hl' := Sig2.lookupPath_subst σ p hu
    obtain ⟨m, u', hu', hsu⟩ := SubH.path_wf p hsub hw' hl'
    simp only [rowWit, hp, Option.bind_eq_bind, Option.bind_some, hu, hu']
    cases u with
    | str rt =>
      simp only [Sig2.subst] at hsu
      obtain ⟨ss, rfl⟩ := SubH.str_right hsu
      obtain ⟨m', g, -⟩ := SubH.str_inv hsu
      simp only [Row2.rem]
      rw [if_pos (List.all_eq_true.mpr fun l hl => by
        simpa using labels_of_fsub g l hl)]
      rfl
    | rcomp rt =>
      simp only [Sig2.subst] at hsu
      obtain ⟨ss, m', rfl, hs⟩ := SubH.rcomp_right hsu
      obtain ⟨m'', g, -⟩ := SubH.str_inv hs
      simp only [Row2.rem]
      rw [if_pos (List.all_eq_true.mpr fun l hl => by
        simpa using labels_of_fsub g l hl)]
      rfl
    | _ => simp [Sig2.isTailOf, Sig2.isCompOf] at hP
  obtain ⟨⟨ts₀, rs₀⟩, hw⟩ := Option.isSome_iff_exists.mp (wits_isSome (src := s') (tgt := s₁)
    (fun i hi hk => by rw [tyOk i hi hk]; rfl) rowOk)
  refine ⟨ts₀, rs₀, hw, fun i hi hk => ?_⟩
  have := wits_tys hw i hi hk
  rw [tyOk i hi hk] at this
  exact (Option.some.inj this).symm

/-! ## M4 for D8's solver, in the shared context -/

theorem mapM_rows {ks : List Kind2} {g : Nat → Option Tail2} {rs' : Nat → Tail2}
    (h : ∀ i (hi : i < ks.length) L, ks[i] = .row L → g i = some (rs' i)) :
    ∃ rsL, ((List.range ks.length).mapM fun i =>
        match (ks[i]? : Option Kind2) with
        | some (Kind2.row _) => g i
        | _ => some (.var 0)) = some rsL ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → rsL.getD i (.var 0) = rs' i := by
  obtain ⟨rsL, hL⟩ := Option.isSome_iff_exists.mp (List.mapM_isSome_of (l := List.range ks.length)
    (f := fun i => match (ks[i]? : Option Kind2) with
      | some (Kind2.row _) => g i
      | _ => some (.var 0)) (fun i hi => by
      have hi' := List.mem_range.mp hi
      simp only [List.getElem?_eq_getElem hi']
      cases hk : ks[i] with
      | ty => rfl
      | row L => rw [h i hi' L hk]; rfl))
  refine ⟨rsL, hL, fun i hi L hk => ?_⟩
  obtain ⟨hlen, hpt⟩ := List.mapM_option_spec _ _ _ hL
  obtain ⟨hi', e⟩ := hpt i (by simpa using hi)
  simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk, h i hi L hk,
    Option.some.injEq] at e
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, ← e]

/-- **M4, first-order, for D8's solver** (shared context `Δ`, the source moved under the target's
binders): if the witnesses `ts, rs` pass the premises of (fct), the solver returns witnesses that
do, provided its glbs are greatest (`GlbOk`). -/
theorem m4_shared {Δ : Ctx2} {ks : List Kind2} {s₁ C₁ s' C' : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {f : Nat}
    (hok : (Subst2.inst ks.length 0 ts rs).Ok (ks ++ Δ) Δ)
    (hs₁k : s₁.WK (ks ++ Δ)) (hs₁w : s₁.WF (ks ++ Δ)) (hC₁k : C₁.WK (ks ++ Δ))
    (hC₁w : C₁.WF (ks ++ Δ)) (hs'w : s'.WF Δ)
    (hroot : s₁.RootsAll ks) (hty : TyRooted ks s₁)
    (hfo₁ : s₁.RowFO ks.length) (hfoC : C₁.RowFO ks.length)
    (hd : Sub2 Δ s' (s₁.subst (Subst2.inst ks.length 0 ts rs)))
    (hc : Sub2 Δ (C₁.subst (Subst2.inst ks.length 0 ts rs)) C')
    (hf : C₁.recDepth < f)
    (hg : ∀ j (hj : j < ks.length) L, ks[j] = .row L →
      GlbOk (f + 1) Δ (collectS ks.length f 0 0 true C₁ C') j)
    (hlv : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∀ r,
      solveRow (f + 1) Δ j (collectS ks.length f 0 0 true C₁ C') = some r → r.LvLe Δ L.lv) :
    ∃ ts' rs', d8Solver (f + 1) Δ ks [(.ex [] C₁, .ex [] C', true), (.ex [] s₁, .ex [] s', false)]
        = some (ts', rs') ∧ WitFits Δ ks rs' ∧
      Sub2 Δ s' (s₁.subst (Subst2.inst ks.length 0 ts' rs')) ∧
      Sub2 Δ (C₁.subst (Subst2.inst ks.length 0 ts' rs')) C' := by
  obtain ⟨rsC, hsol, hfit, hd', hc'⟩ := m4_core hok hs₁k hC₁k hC₁w hfo₁ hfoC hd hc hf (f + 1) hg hlv
  obtain ⟨ts₀, rs₀, hw, hts⟩ := wits_of_sub hs₁w hroot hty hs'w hd.choose_spec
  have hneg := collectS_neg ks.length f 0 s₁ s' hfo₁
  obtain ⟨rsL, hL, hget⟩ := mapM_rows (ks := ks)
    (g := fun i => solveRow (f + 1) Δ i (collectS ks.length f 0 0 true C₁ C')) hsol
  have hsolver : d8Solver (f + 1) Δ ks [(.ex [] C₁, .ex [] C', true), (.ex [] s₁, .ex [] s', false)]
      = some (ts₀, fun i => rsL.getD i (.var 0)) := by
    simp only [d8Solver, List.foldl_cons, List.foldl_nil, collectA, List.length_nil,
      Nat.add_zero, hneg, List.nil_append, List.append_nil, hw, Option.map_some, Option.getD_some]
    rw [show ((collectS ks.length f 0 0 true C₁ C').1, (collectS ks.length f 0 0 true C₁ C').2)
      = collectS ks.length f 0 0 true C₁ C' from rfl]
    refine Option.map_eq_some_iff.mpr ⟨rsL, ?_, rfl⟩
    rw [← hL]
    congr 1
  -- the solver's witnesses agree with `ts, rsC` where it matters
  obtain ⟨e₁, -⟩ := inst_agree (Γ := Δ) (m := 0) (ks := ks) (ts := ts) (rs := rsC)
    (ts' := ts₀) (rs' := fun i => rsL.getD i (.var 0)) hts (fun i hi L hk => hget i hi L hk)
  refine ⟨ts₀, fun i => rsL.getD i (.var 0), hsolver, fun i hi L hk => ?_, ?_, ?_⟩
  · simp only; rw [hget i hi L hk]; exact hfit i hi L hk
  · rw [e₁ s₁ hs₁k]; exact hd'
  · rw [e₁ C₁ hC₁k]; exact hc'

/-! ## M4 in the form of rule (fct) -/

theorem renOk_shift (ks' Γ : Ctx2) : Ctx2.RenOk (· + ks'.length) Γ (ks' ++ Γ) := fun i k hi => by
  show (ks' ++ Γ)[i + ks'.length]? = some k
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi

theorem Sig2.rowFv_rename_ge {k m : Nat} {s : Sig2} (h : ∀ j ∈ s.rowFv, k ≤ j) :
    ∀ j ∈ (s.rename (Ren.lift (· + m) k)).rowFv, k ≤ j := fun j hj => by
  rw [Sig2.rename_eq_subst] at hj
  obtain ⟨i, hi, hj⟩ := Sig2.mem_rowFv_subst _ _ _ hj
  have := h i hi
  simp only [Subst2.ofRen, Tail2.rowFv, List.mem_singleton, Ren.lift] at hj
  split at hj <;> omega

mutual
  theorem Sig2.RowFO_rename {k m : Nat} : ∀ {s : Sig2}, s.RowFO k →
      (s.rename (Ren.lift (· + m) k)).RowFO k
    | .val _, _ | .typ _, _ => trivial
    | .str r, h => Row2.RowFO_rename (r := r) h
    | .sig x, h => Sig2.rowFv_rename_ge (s := .sig x) h
    | .rcomp r, h => Sig2.rowFv_rename_ge (s := .rcomp r) h
    | .fct ks s x, h => Sig2.rowFv_rename_ge (s := .fct ks s x) h
  theorem Row2.RowFO_rename {k m : Nat} : ∀ {r : Row2}, r.RowFO k →
      (r.rename (Ren.lift (· + m) k)).RowFO k
    | .nil, _ => trivial
    | .cons _ s r, ⟨hs, hr⟩ => ⟨Sig2.RowFO_rename hs, Row2.RowFO_rename hr⟩
    | .tail (.var _), _ => trivial
    | .tail (.nest r), h => Row2.RowFO_rename (r := r) h
end

mutual
  theorem Sig2.recDepth_rename (g : Nat → Nat) : ∀ s : Sig2, (s.rename g).recDepth = s.recDepth
    | .str r => by simp [Sig2.rename, Sig2.recDepth, Row2.recDepth_rename g r]
    | .val _ | .typ _ | .sig _ | .rcomp _ | .fct _ _ _ => rfl
  theorem Row2.recDepth_rename (g : Nat → Nat) : ∀ r : Row2, (r.rename g).recDepth = r.recDepth
    | .nil => rfl
    | .cons _ s r => by
        simp [Row2.rename, Row2.recDepth, Sig2.recDepth_rename g s, Row2.recDepth_rename g r]
    | .tail (.var _) => rfl
    | .tail (.nest r) => by simp [Row2.rename, Tail2.rename, Row2.recDepth, Row2.recDepth_rename g r]
end

theorem TyRooted.rename_lift {ks : List Kind2} {s : Sig2} (m : Nat) (h : TyRooted ks s) :
    TyRooted ks (s.rename (Ren.lift (· + m) ks.length)) := by
  intro i hi hk
  obtain ⟨p, hp⟩ := h i hi hk
  refine ⟨p, ?_⟩
  rw [Sig2.rename_eq_subst]
  have := Sig2.lookupPath_subst (Subst2.ofRen (Ren.lift (· + m) ks.length)) p hp
  simp only [Sig2.subst, Ty.subst, Subst2.ofRen, Ren.lift, hi, ite_true] at this
  exact this

theorem Ren.lift_zero_fun (g : Nat → Nat) : Ren.lift g 0 = g := by
  funext i; simp [Ren.lift]

/-- **M4, first-order** (spec §7, user decisions 2026-12-19; levels 2026-12-23): for
`∀ks. Σ → ∃[]. C ≤ ∀ks'. Σ' → ∃[]. C'`, if witnesses `ts, rs` pass the premises of (fct) and
D8's glbs are greatest (`GlbOk`), the witnesses D8's solver returns (on the problem `fctProbs`
builds) pass them too, if the solved rows respect the binders' levels (`hlv`). That is a real
proviso: a solved row lies above the given one and may have a higher level (`D8ProbeTests.lean`,
`LevelLimit`). First-order: the row binders occur in `Σ` and `C` only as record tails
reached through record fields; the type binders are rooted in `Σ`. -/
theorem m4 {Γ : Ctx2} {ks ks' : List Kind2} {s C s' C' : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {f : Nat}
    (fk : (Sig2.fct ks s (.ex [] C)).WK Γ) (fw : (Sig2.fct ks s (.ex [] C)).WF Γ)
    (gw : (Sig2.fct ks' s' (.ex [] C')).WF Γ)
    (hty : TyRooted ks s) (hfo : s.RowFO ks.length) (hfoC : C.RowFO ks.length)
    (hok : (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ))
    (hd : Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)))
    (hc : Sub2 (ks' ++ Γ) (C.subst (Subst2.inst ks.length ks'.length ts rs)) C')
    (hf : C.recDepth < f)
    (hg : ∀ j (hj : j < ks.length) L, ks[j] = .row L → GlbOk (f + 1) (ks' ++ Γ)
      (collectS ks.length f 0 0 true (C.rename (Ren.lift (· + ks'.length) ks.length)) C') j)
    (hlv : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∀ r, solveRow (f + 1) (ks' ++ Γ) j
      (collectS ks.length f 0 0 true (C.rename (Ren.lift (· + ks'.length) ks.length)) C') = some r →
        r.LvLe (ks' ++ Γ) L.lv) :
    ∃ ts' rs', d8Solver (f + 1) (ks' ++ Γ) ks (fctProbs ks ks' s (.ex [] C) s' (.ex [] C'))
        = some (ts', rs') ∧ WitFits (ks' ++ Γ) ks rs' ∧
      Sub2 (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts' rs')) ∧
      Sub2 (ks' ++ Γ) (C.subst (Subst2.inst ks.length ks'.length ts' rs')) C' := by
  let g := Ren.lift (· + ks'.length) ks.length
  have hR : Ctx2.RenOk g (ks ++ Γ) (ks ++ (ks' ++ Γ)) := (renOk_shift ks' Γ).lift ks
  -- the witnesses as a substitution into the shared context
  have hok' : (Subst2.inst ks.length 0 ts rs).Ok (ks ++ (ks' ++ Γ)) (ks' ++ Γ) := by
    have hwk : witWKB ([] ++ (ks' ++ Γ)) ks ts rs = true := witWKB_of
      (fun i hi hk => by
        have := hok.1 i (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])
        simpa [Subst2.inst, hi] using this)
      (fun i hi L hk => by
        have := hok.2 i L (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])
        simp only [Subst2.inst, hi, ite_true] at this
        exact this.1)
    have hfit : WitLacks ([] ++ (ks' ++ Γ)) ks rs := fun i hi L hk => by
      have := hok.2 i L (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])
      simp only [Subst2.inst, hi, ite_true] at this
      exact this.2.2
    exact Subst2.inst_okL (ks' := []) hwk hfit (fun i hi L hk => by
      have := hok.2 i L (by rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk])
      simp only [Subst2.inst, hi, ite_true] at this
      exact this.2.1)
  have hprobs : fctProbs ks ks' s (.ex [] C) s' (.ex [] C') =
      [(.ex [] (C.rename g), .ex [] C', true), (.ex [] (s.rename g), .ex [] s', false)] := by
    simp only [fctProbs, ASig2.rename, List.length_nil, Ren.lift_zero_fun]
    rfl
  have hroot : (s.rename g).RootsAll ks := fun i hi hr => by
    have := Sig2.Rooted_rename g i s (fw.1 i hi hr)
    simpa [g, Ren.lift, hi] using this
  obtain ⟨ts', rs', hsol, hfit, hd', hc'⟩ := m4_shared (Δ := ks' ++ Γ) hok'
    (Sig2.WK_rename hR s fk.1) (Sig2.WF_rename hR s fw.2.1) (Sig2.WK_rename hR C fk.2)
    (Sig2.WF_rename hR C fw.2.2.2) gw.2.1 hroot (hty.rename_lift _)
    (Sig2.RowFO_rename hfo) (Sig2.RowFO_rename hfoC)
    (by rw [Sig2.rename_lift_inst]; exact hd) (by rw [Sig2.rename_lift_inst]; exact hc)
    (by rw [Sig2.recDepth_rename]; exact hf) hg hlv
  refine ⟨ts', rs', by rw [hprobs]; exact hsol, hfit, ?_, ?_⟩
  · rw [← Sig2.rename_lift_inst]; exact hd'
  · rw [← Sig2.rename_lift_inst]; exact hc'

end RowModules
