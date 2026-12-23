import RowModules.InterpRow

/-!
# Rows inside functors: solving bounds from both directions (2026-12-23)

`rowI_core` (`InterpRow.lean`) solves for rows that occur only as tails of records reached through record fields.
Here they may occur anywhere in a signature without binders, also inside functors, where the direction of
subtyping changes. `rows_core`: given any number of problems `a[rows] ≤ b` or `b ≤ a[rows]`, with `b` known, if
some rows of the right levels solve them all, then the rows computed from the collected bounds do.
-/

namespace RowModules

/-- The records `r` of `a` met by records `r'` of `b` when the two are compared. The flag says whether the
direction has changed on the way. -/
inductive Rch : Sig2 → Sig2 → Bool → Row2 → Row2 → Prop
  | here {r r' : Row2} : Rch (.str r) (.str r') false r r'
  | field {r₀ r₀' r r' : Row2} {l : Label} {a b : Sig2} {e : Bool} : r₀.lookup l = some a →
      (l, b) ∈ r₀'.fields → Rch a b e r r' → Rch (.str r₀) (.str r₀') e r r'
  | dom {s t s' t' : Sig2} {e : Bool} {r r' : Row2} : Rch s s' e r r' →
      Rch (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t')) (!e) r r'
  | cod {s t s' t' : Sig2} {e : Bool} {r r' : Row2} : Rch t t' e r r' →
      Rch (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t')) e r r'

/-! ## What is collected -/

/-- An entry of the first list: `b` demands the field `l : U` of row `j`. -/
def Dem (n : Nat) (a b : Sig2) (e : Bool) (x : Nat × Label × Sig2) : Prop :=
  ∃ r r', Rch a b e r r' ∧ r.tailVar = some x.1 ∧ x.1 < n ∧ (x.2.1, x.2.2) ∈ r'.fields ∧ x.2.1 ∉ r.labels
/-- An entry of the second list: `b` has the tail `π` where `a` has row `j`. -/
def DemT (n : Nat) (a b : Sig2) (e : Bool) (x : Nat × Nat) : Prop :=
  ∃ r r', Rch a b e r r' ∧ r.tailVar = some x.1 ∧ x.1 < n ∧ r'.tailVar = some x.2

theorem collect_sound (n : Nat) : ∀ (f : Nat) (pos : Bool) (a b : Sig2), a.Mono → b.Mono →
    (∀ x ∈ (collectS n f 0 0 pos a b).1, Dem n a b (!pos) x) ∧
    (∀ x ∈ (collectS n f 0 0 pos a b).2, DemT n a b (!pos) x)
  | 0, _, _, _, _, _ => ⟨fun _ h => by simp [collectS] at h, fun _ h => by simp [collectS] at h⟩
  | f + 1, pos, a, b, ma, mb => by
    have empty : collectS n (f + 1) 0 0 pos a b = ([], []) →
        (∀ x ∈ (collectS n (f + 1) 0 0 pos a b).1, Dem n a b (!pos) x) ∧
        (∀ x ∈ (collectS n (f + 1) 0 0 pos a b).2, DemT n a b (!pos) x) := fun he => by
      rw [he]; exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    cases ma with
    | val => exact empty (by cases b <;> simp [collectS])
    | typ => exact empty (by cases b <;> simp [collectS])
    | @fct s t ms mt =>
      cases mb with
      | @fct s' t' ms' mt' =>
        have dn := collect_sound n f (!pos) s s' ms ms'
        have cd : (∀ x ∈ (collectA n f 0 0 pos (.ex [] t) (.ex [] t')).1, Dem n t t' (!pos) x) ∧
            (∀ x ∈ (collectA n f 0 0 pos (.ex [] t) (.ex [] t')).2, DemT n t t' (!pos) x) := by
          cases f with
          | zero => exact ⟨fun _ h => by simp [collectA] at h, fun _ h => by simp [collectA] at h⟩
          | succ f => simp only [collectA, List.length_nil, Nat.add_zero]; exact collect_sound n f pos t t' mt mt'
        simp only [collectS, List.length_nil, Nat.add_zero]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨r, r', hr, h⟩ := dn.1 x hx
            have := Rch.dom (t := t) (t' := t') hr
            rw [Bool.not_not] at this
            exact ⟨r, r', this, h⟩
          · obtain ⟨r, r', hr, h⟩ := cd.1 x hx; exact ⟨r, r', .cod hr, h⟩
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨r, r', hr, h⟩ := dn.2 x hx
            have := Rch.dom (t := t) (t' := t') hr
            rw [Bool.not_not] at this
            exact ⟨r, r', this, h⟩
          · obtain ⟨r, r', hr, h⟩ := cd.2 x hx; exact ⟨r, r', .cod hr, h⟩
      | _ => exact empty (by simp [collectS])
    | @str ra _ fa =>
      cases mb with
      | @str rb _ fb =>
        simp only [collectS]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · rcases foldl_lookup_mem (g := fun ca b => collectS n f 0 0 pos ca b) _ _ he with
            he | ⟨p, hp, ca, hl, he⟩
          · cases ht : ra.tailVar with
            | none => rw [ht] at he; cases he
            | some j =>
              rw [ht] at he
              by_cases hj : j < n
              · cases pos with
                | false => simp at he
                | true =>
                  simp only [Bool.true_and, Nat.zero_le, decide_true, Nat.zero_add, hj, ite_true] at he
                  obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.mp he
                  rw [Sig2.unshift_zero, Option.map_some, Option.some.injEq] at hq'
                  subst hq'
                  simp only [fieldsNotIn, List.mem_filter, decide_eq_true_eq] at hq
                  exact ⟨ra, rb, .here, by simp [ht], by simpa using hj, hq.1, hq.2⟩
              · simp [hj] at he
          · obtain ⟨r, r', hr, h⟩ :=
              (collect_sound n f pos ca p.2 (fa _ (List.mem_of_lookup hl)) (fb _ hp)).1 e he
            exact ⟨r, r', .field hl hp hr, h⟩
        · rcases foldl_lookup_mem₂ (g := fun ca b => collectS n f 0 0 pos ca b) _ _ he with
            he | ⟨p, hp, ca, hl, he⟩
          · cases ht : ra.tailVar with
            | none => rw [ht] at he; cases he
            | some j =>
              rw [ht] at he
              by_cases hj : j < n
              · cases pos with
                | false => simp at he
                | true =>
                  simp only [Bool.true_and, Nat.zero_le, decide_true, Nat.zero_add, hj, ite_true] at he
                  cases hπ : rb.tailVar with
                  | none => rw [hπ] at he; cases he
                  | some π =>
                    rw [hπ] at he
                    simp only [Nat.zero_le, ite_true, Nat.sub_zero, List.mem_singleton] at he
                    subst he
                    exact ⟨ra, rb, .here, ht, hj, hπ⟩
              · simp [hj] at he
          · obtain ⟨r, r', hr, h⟩ :=
              (collect_sound n f pos ca p.2 (fa _ (List.mem_of_lookup hl)) (fb _ hp)).2 e he
            exact ⟨r, r', .field hl hp hr, h⟩
      | _ => exact empty (by simp [collectS])

theorem collect_complete (n : Nat) : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' →
    ∀ f, a.ssz < f → ∀ j, r.tailVar = some j → j < n →
      (∀ p ∈ r'.fields, p.1 ∉ r.labels → (j, p.1, p.2) ∈ (collectS n f 0 0 (!e) a b).1) ∧
      (∀ π, r'.tailVar = some π → (j, π) ∈ (collectS n f 0 0 (!e) a b).2) := by
  intro a b e r r' hr
  induction hr with
  | @here r r' =>
    intro f hf j hj hjk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [collectS]
    obtain ⟨a, b⟩ := foldl_lookup_init (ra := r) (g := fun ca b => collectS n f' 0 0 (!false) ca b)
      r'.fields (match r.tailVar with
        | some j =>
          if ((!false) && decide (0 ≤ j) && decide (j < 0 + n)) = true then
            ((fieldsNotIn r'.fields r.labels).filterMap fun p =>
                (p.2.unshift? 0).map fun u => (j - 0, p.1, u),
             match r'.tailVar with
             | some k => if 0 ≤ k then [(j - 0, k - 0)] else []
             | none => [])
          else ([], [])
        | none => ([], []))
    refine ⟨fun p hp hn => a _ ?_, fun π hπ => b _ ?_⟩
    · rw [hj]
      simp only [Bool.not_false, Bool.true_and, Nat.zero_le, decide_true, Nat.zero_add, hjk, ite_true]
      refine List.mem_filterMap.mpr ⟨p, ?_, by simp [Sig2.unshift_zero]⟩
      simp only [fieldsNotIn, List.mem_filter, decide_eq_true_eq]
      exact ⟨hp, hn⟩
    · rw [hj, hπ]
      simp [hjk]
  | @field r₀ r₀' r r' l a b e hl hb hr ih =>
    intro f hf j hj hjk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hda : a.ssz < f' := by
      have := (Row2.fields_bound r₀ _ (List.mem_of_lookup hl)).2
      simp only [Sig2.ssz] at hf this
      omega
    obtain ⟨ih₁, ih₂⟩ := ih f' hda j hj hjk
    simp only [collectS]
    obtain ⟨c₁, c₂⟩ := foldl_lookup_comp (ra := r₀)
      (g := fun ca b => collectS n f' 0 0 (!e) ca b) r₀'.fields _ (p := (l, b)) hb hl
    exact ⟨fun p hp hn => c₁ _ (ih₁ p hp hn), fun π hπ => c₂ _ (ih₂ π hπ)⟩
  | @dom s t s' t' e r r' hr ih =>
    intro f hf j hj hjk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [Sig2.ssz] at hf
    obtain ⟨ih₁, ih₂⟩ := ih f' (by omega) j hj hjk
    simp only [collectS, List.length_nil, Nat.add_zero, Bool.not_not]
    exact ⟨fun p hp hn => List.mem_append_left _ (ih₁ p hp hn), fun π hπ => List.mem_append_left _ (ih₂ π hπ)⟩
  | @cod s t s' t' e r r' hr ih =>
    intro f hf j hj hjk
    simp only [Sig2.ssz, ASig2.ssz] at hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    obtain ⟨ih₁, ih₂⟩ := ih f' (by omega) j hj hjk
    simp only [collectS, collectA, List.length_nil, Nat.add_zero]
    exact ⟨fun p hp hn => List.mem_append_right _ (ih₁ p hp hn), fun π hπ => List.mem_append_right _ (ih₂ π hπ)⟩

/-- A list of problems without binders: `(a, b, true)` for `a ≤ b`, `(a, b, false)` for `b ≤ a`. -/
abbrev Con := Sig2 × Sig2 × Bool
def Con.prob (c : Con) : Prob := (.ex [] c.1, .ex [] c.2.1, c.2.2)

theorem mem_collectAll {n f : Nat} {flip : Bool} : ∀ (cs : List Con),
    (∀ x, x ∈ (collectAll n (f + 1) flip (cs.map Con.prob)).1 ↔
      ∃ c ∈ cs, x ∈ (collectS n f 0 0 (c.2.2 != flip) c.1 c.2.1).1) ∧
    (∀ x, x ∈ (collectAll n (f + 1) flip (cs.map Con.prob)).2 ↔
      ∃ c ∈ cs, x ∈ (collectS n f 0 0 (c.2.2 != flip) c.1 c.2.1).2) := by
  have go : ∀ (cs : List Con) (i : Bounds),
      (∀ x, x ∈ ((cs.map Con.prob).foldl (init := i) fun acc p =>
          let c := collectA n (f + 1) 0 0 (p.2.2 != flip) p.1 p.2.1; (acc.1 ++ c.1, acc.2 ++ c.2)).1 ↔
        x ∈ i.1 ∨ ∃ c ∈ cs, x ∈ (collectS n f 0 0 (c.2.2 != flip) c.1 c.2.1).1) ∧
      (∀ x, x ∈ ((cs.map Con.prob).foldl (init := i) fun acc p =>
          let c := collectA n (f + 1) 0 0 (p.2.2 != flip) p.1 p.2.1; (acc.1 ++ c.1, acc.2 ++ c.2)).2 ↔
        x ∈ i.2 ∨ ∃ c ∈ cs, x ∈ (collectS n f 0 0 (c.2.2 != flip) c.1 c.2.1).2) := by
    intro cs
    induction cs with
    | nil => intro i; simp
    | cons c cs ih =>
      intro i
      simp only [List.map_cons, List.foldl_cons]
      obtain ⟨h₁, h₂⟩ := ih _
      refine ⟨fun x => (h₁ x).trans ?_, fun x => (h₂ x).trans ?_⟩ <;>
        simp only [Con.prob, collectA, List.length_nil, Nat.add_zero, List.mem_append, List.mem_cons,
          exists_eq_or_imp, or_assoc]
  intro cs
  have := go cs ([], [])
  simp only [List.not_mem_nil, false_or] at this
  exact this

/-! ## The problems and their parts -/

/-- `a ≤ b`, or `b ≤ a`. -/
def RelP (Δ : Ctx2) (p : Bool) (a b : Sig2) : Prop := cond p (Sub2 Δ a b) (Sub2 Δ b a)

theorem lift_zero' (σ : Subst2) : (σ.lift 0).Eqv σ := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Subst2.lift, Subst.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero, Ty.shift, Nat.add_zero]
    rw [Ty.rename_eq_subst]; exact Ty.subst_var _
  · simp only [Subst2.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero, Tail2.shift, Nat.add_zero]
    rw [Tail2.rename_eq_subst]; exact Tail2.subst_id _

theorem fct_subst0 (s t : Sig2) (σ : Subst2) :
    (Sig2.fct [] s (.ex [] t)).subst σ = .fct [] (s.subst σ) (.ex [] (t.subst σ)) := by
  simp only [Sig2.subst, ASig2.subst, List.length_nil]
  rw [Sig2.subst_ext (lift_zero' σ), Sig2.subst_ext (lift_zero' (σ.lift 0)), Sig2.subst_ext (lift_zero' σ)]

theorem fct_inv0 {Δ : Ctx2} {s t s' t' : Sig2} (h : Sub2 Δ (.fct [] s (.ex [] t)) (.fct [] s' (.ex [] t'))) :
    Sub2 Δ s' s ∧ Sub2 Δ t t' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, _, -, d, c⟩ := h.fct_right
  rw [List.length_nil, Sig2.subst_inst00] at d
  rw [List.length_nil, ASig2.subst_inst00] at c
  refine ⟨d, ?_⟩
  obtain ⟨_, c⟩ := c
  cases c with
  | ex _ _ _ c => rw [List.length_nil, Sig2.subst_inst00] at c; exact ⟨_, c⟩

section Parts
variable {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs rs' : Nat → Tail2}


/-- A solved problem is solved at each pair of records met. -/
theorem rch_rel (hw : WitFits Δ ks rs) : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → b.Mono →
    a.WF (ks ++ Δ) → ∀ {p : Bool}, RelP Δ p (a.subst (Subst2.inst ks.length 0 ts rs)) b →
    RelP Δ (p != e) (.str (r.subst (Subst2.inst ks.length 0 ts rs))) (.str r') ∧ (Sig2.str r).WF (ks ++ Δ) := by
  intro a b e r r' hr
  induction hr with
  | here => intro _ w p h; exact ⟨by rw [show (p != false) = p by cases p <;> rfl]; exact h, w⟩
  | @field r₀ r₀' r r' l a b e hl hb _ ih =>
    intro mb w p h
    have hlc := List.mem_of_lookup hl
    cases mb with
    | str nb fb =>
    cases p with
    | true =>
      obtain ⟨-, f⟩ := Sub2.str_inv' (a := r₀.subst _) h
      obtain ⟨c₀, hc₀, d⟩ := f hb
      have nd := inst_nodup (ts := ts) hw w
      have e := Row2.lookup_of_mem nd hc₀
      rw [Row2.lookup_of_mem nd (Row2.mem_subst_fields hlc), Option.some.injEq] at e
      subst e
      exact ih (fb _ hb) (Row2.WF_of_fields w.2.2 _ hlc) (p := true) d
    | false =>
      obtain ⟨-, f⟩ := Sub2.str_inv' (b := r₀.subst _) h
      obtain ⟨c₀, hc₀, d⟩ := f (Row2.mem_subst_fields hlc)
      have e := lookup_of_mem_nodupL nb hc₀
      rw [lookup_of_mem_nodupL nb hb, Option.some.injEq] at e
      subst e
      exact ih (fb _ hb) (Row2.WF_of_fields w.2.2 _ hlc) (p := false) d
  | @dom s t s' t' e r r' _ ih =>
    intro mb w p h
    cases mb with
    | fct mb _ =>
    rw [fct_subst0] at h
    have : (p != !e) = ((!p) != e) := by cases p <;> cases e <;> rfl
    rw [this]
    refine ih mb w.2.1 (p := !p) ?_
    cases p with
    | true => exact (fct_inv0 h).1
    | false => exact (fct_inv0 h).1
  | @cod s t s' t' e r r' _ ih =>
    intro mb w p h
    cases mb with
    | fct _ mb =>
    rw [fct_subst0] at h
    refine ih mb w.2.2.2 (p := p) ?_
    cases p with
    | true => exact (fct_inv0 h).2
    | false => exact (fct_inv0 h).2

/-- What new rows must give where the direction is `q`. -/
def PartOk (Δ : Ctx2) (rs' : Nat → Tail2) (q : Bool) (j : Nat) (r r' : Row2) : Prop :=
  cond q (CodOk Δ rs' j r r') (DomOk Δ rs' j r r')

/-- **New rows solve a problem** if they are right at each pair of records met. -/
theorem rel_new (hw : WitFits Δ ks rs) {a : Sig2} (ma : a.Mono) : a.WF (ks ++ Δ) → ∀ {b : Sig2}, b.Mono →
    ∀ {p : Bool}, RelP Δ p (a.subst (Subst2.inst ks.length 0 ts rs)) b →
    (∀ e r r', Rch a b e r r' → ∀ j, r.tailVar = some j → j < ks.length → PartOk Δ rs' (p != e) j r r') →
    RelP Δ p (a.subst (Subst2.inst ks.length 0 ts rs')) b := by
  induction ma with
  | val => exact fun _ _ _ _ h _ => h
  | typ => exact fun _ _ _ _ h _ => h
  | @fct s t _ _ ih₁ ih₂ =>
    intro wf b mb p h hc
    rw [fct_subst0] at h ⊢
    have shape : ∃ s' t', b = .fct [] s' (.ex [] t') ∧ s'.Mono ∧ t'.Mono := by
      cases p with
      | true => exact Sub2.fct_mono_left mb h
      | false => exact Sub2.fct_mono_right mb h
    obtain ⟨s', t', rfl, ms', mt'⟩ := shape
    have h₁ : RelP Δ (!p) (s.subst (Subst2.inst ks.length 0 ts rs)) s' := by
      cases p with
      | true => exact (fct_inv0 h).1
      | false => exact (fct_inv0 h).1
    have h₂ : RelP Δ p (t.subst (Subst2.inst ks.length 0 ts rs)) t' := by
      cases p with
      | true => exact (fct_inv0 h).2
      | false => exact (fct_inv0 h).2
    have n₁ := ih₁ wf.2.1 ms' h₁ fun e r r' hr j ht hj => by
      have := hc _ r r' (.dom hr) j ht hj
      rwa [show (p != !e) = ((!p) != e) by cases p <;> cases e <;> rfl] at this
    have n₂ := ih₂ wf.2.2.2 mt' h₂ fun e r r' hr j ht hj => hc _ r r' (.cod hr) j ht hj
    cases p with
    | true => exact Sub2.mono_fct n₁ n₂
    | false => exact Sub2.mono_fct n₁ n₂
  | @str r hn _ ih =>
    intro wf b mb p h hc
    cases p with
    | true =>
      obtain ⟨r', rfl⟩ := SubH.str_left (a := r.subst _) h.choose_spec
      cases mb with
      | str nb fb =>
      obtain ⟨t, f⟩ := Sub2.str_inv' (a := r.subst _) h
      refine Sub2.of_fields (r := r.subst _) (fun p hp => ?_) ?_
      · obtain ⟨c₀, hc₀, d⟩ := f (l := p.1) (s₂ := p.2) hp
        by_cases hin : p.1 ∈ r.labels
        · obtain ⟨⟨l, c⟩, hlc, e⟩ := List.mem_map.mp hin
          simp only at e
          have hm := Row2.mem_subst_fields (σ := Subst2.inst ks.length 0 ts rs) hlc
          have nd := inst_nodup (ts := ts) hw wf
          have e₁ := Row2.lookup_of_mem nd (e ▸ hc₀)
          rw [Row2.lookup_of_mem nd hm, Option.some.injEq] at e₁
          subst e₁
          exact ⟨_, e ▸ Row2.mem_subst_fields hlc,
            ih _ hlc (Row2.WF_of_fields wf.2.2 _ hlc) (fb _ hp) (show RelP Δ true _ _ from d)
              fun e' r₁ r₁' hr => hc e' r₁ r₁' (.field (lookup_of_mem_nodupL hn hlc) (e ▸ hp) hr)⟩
        · rw [Row2.subst_fields] at hc₀
          rcases List.mem_append.mp hc₀ with hc₀ | hc₀
          · obtain ⟨q, hq, e⟩ := List.mem_map.mp hc₀
            exact absurd (List.mem_map.mpr ⟨q, hq, (congrArg Prod.fst e :)⟩) hin
          · cases ht : r.tailVar with
            | none => rw [ht] at hc₀; cases hc₀
            | some j =>
              rw [ht] at hc₀
              by_cases hj : j < ks.length
              · have hk : CodOk Δ rs' j r r' := hc false r r' .here j ht hj
                obtain ⟨G, hG, dG⟩ := hk.1 p hp hin
                refine ⟨G, ?_, dG⟩
                rw [Row2.subst_fields, ht]
                simp only [Subst2.inst, hj, ite_true]
                exact List.mem_append_right _ hG
              · simp [Subst2.inst, hj, Tail2.fields] at hc₀
      · unfold Row2.TailLe at t ⊢
        cases hπ : r'.tailVar with
        | none => exact .inl rfl
        | some π =>
          right
          rcases t with t | t
          · rw [hπ] at t; cases t
          rw [hπ, Row2.subst_tailVar] at t
          rw [Row2.subst_tailVar]
          cases ht : r.tailVar with
          | none => rw [ht] at t; cases t
          | some j =>
            rw [ht] at t
            by_cases hj : j < ks.length
            · have hk : CodOk Δ rs' j r r' := hc false r r' .here j ht hj
              simp only [Option.bind_some, Subst2.inst, hj, ite_true]
              exact (hk.2 π hπ).symm
            · simpa [Subst2.inst, hj] using t
    | false =>
      obtain ⟨r', rfl⟩ := SubH.str_right h.choose_spec
      cases mb with
      | str nb fb =>
      obtain ⟨t, f⟩ := Sub2.str_inv' (b := r.subst _) h
      refine Sub2.of_fields (r' := r.subst _) (fun p hp => ?_) ?_
      · rw [Row2.subst_fields] at hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨⟨l, c⟩, hlc, rfl⟩ := List.mem_map.mp hp
          obtain ⟨c₀, hc₀, d⟩ := f (Row2.mem_subst_fields hlc)
          exact ⟨c₀, hc₀, ih _ hlc (Row2.WF_of_fields wf.2.2 _ hlc) (fb _ hc₀) (show RelP Δ false _ _ from d) fun e' r₁ r₁' hr =>
            hc e' r₁ r₁' (.field (lookup_of_mem_nodupL hn hlc) hc₀ hr)⟩
        · cases ht : r.tailVar with
          | none => rw [ht] at hp; cases hp
          | some j =>
            rw [ht] at hp
            by_cases hj : j < ks.length
            · have hk : DomOk Δ rs' j r r' := hc false r r' .here j ht hj
              simp only [Subst2.inst, hj, ite_true] at hp
              exact hk.1 p hp
            · simp [Subst2.inst, hj, Tail2.fields] at hp
      · unfold Row2.TailLe at t ⊢
        rw [Row2.subst_tailVar] at t ⊢
        cases ht : r.tailVar with
        | none => exact .inl rfl
        | some j =>
          rw [ht] at t
          by_cases hj : j < ks.length
          · have hk : DomOk Δ rs' j r r' := hc false r r' .here j ht hj
            simpa [Subst2.inst, hj] using hk.2
          · simpa [Subst2.inst, hj] using t
end Parts

theorem rch_mono : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → b.Mono → (Sig2.str r').Mono := by
  intro a b e r r' h
  induction h with
  | here => exact id
  | field _ hb _ ih => intro h; cases h with | str _ f => exact ih (f _ hb)
  | dom _ ih => intro h; cases h with | fct h _ => exact ih h
  | cod _ ih => intro h; cases h with | fct _ h => exact ih h

theorem rch_fields {Γ : Ctx2} : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → b.WK Γ → b.WF Γ →
    ∀ p ∈ r'.fields, p.2.WK Γ ∧ p.2.WF Γ := by
  intro a b e r r' h
  induction h with
  | here => intro h w p hp; exact ⟨((Row2.WK_iff _ _).mp h).1 p hp, Row2.WF_of_fields w.2.2 p hp⟩
  | field _ hb _ ih => intro h w; exact ih (((Row2.WK_iff _ _).mp h).1 _ hb) (Row2.WF_of_fields w.2.2 _ hb)
  | dom _ ih => intro h w; exact ih h.1 w.2.1
  | cod _ ih => intro h w; exact ih h.2 w.2.2.2

theorem rch_free {d : Nat} : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → b.Free d →
    (Sig2.str r').Free d := by
  intro a b e r r' h
  induction h with
  | here => exact id
  | field _ hb _ ih => intro h; exact ih (Free_fields h _ hb)
  | dom _ ih => intro h; exact ih (Free_fct.mp h).1
  | cod _ ih => intro h; exact ih (Free_fct.mp h).2

/-- In a first-order signature a row is met only in the original direction. -/
theorem rch_FO {n : Nat} : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → a.RowFO n →
    ∀ {j}, r.tailVar = some j → j < n → e = false := by
  have out : ∀ {a b : Sig2} {e : Bool} {r r' : Row2}, Rch a b e r r' → ∀ {j}, r.tailVar = some j → j ∈ a.rowFv := by
    intro a b e r r' h
    induction h with
    | here => intro j h; simp only [Sig2.rowFv, Row2.rowFv_eq, List.mem_append]; right; rw [h]; simp
    | field hl _ _ ih =>
      intro j h
      simp only [Sig2.rowFv, Row2.rowFv_eq, List.mem_append, List.mem_flatMap]
      exact .inl ⟨_, List.mem_of_lookup hl, ih h⟩
    | dom _ ih => intro j h; simp [Sig2.rowFv, ASig2.rowFv, unbind2, ih h]
    | cod _ ih => intro j h; simp [Sig2.rowFv, ASig2.rowFv, unbind2, ih h]
  intro a b e r r' h
  induction h with
  | here => exact fun _ _ _ _ => rfl
  | field hl _ _ ih => exact fun fo _ ht hj => ih (Row2.RowFO_of_mem fo (List.mem_of_lookup hl)) ht hj
  | dom h _ => exact fun fo _ ht hj => absurd (fo _ (out (.dom (t' := .val .int) h) ht)) (by omega)
  | cod h _ => exact fun fo _ ht hj => absurd (fo _ (out (.cod (s' := .val .int) h) ht)) (by omega)

/-- A rooted row is met in the original direction. -/
theorem rch_root {Δ : Ctx2} {σ : Subst2} {i : Nat} {s : Sig2} (hs : s.Mono) (h : s.Rooted i) {s' : Sig2}
    (d : Sub2 Δ s' (s.subst σ)) : ∃ r r', Rch s s' false r r' ∧ r.tailVar = some i := by
  obtain ⟨r, r', hr, ht⟩ := reach_root hs h d
  refine ⟨r, r', ?_, ht⟩
  clear ht h d hs
  induction hr with
  | here => exact .here
  | field hl hb _ ih => exact .field hl hb ih

/-! ## The core -/

section Core
variable {Δ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2} {f : Nat} {cs : List Con}
  {h : Nat → Nat → Label → Option Sig2}

/-- A problem the rows `rs` solve. -/
structure ConOk (Δ : Ctx2) (ks : List Kind2) (ts : Nat → Ty) (rs : Nat → Tail2) (f : Nat) (c : Con) : Prop where
  ma : c.1.Mono
  mb : c.2.1.Mono
  wa : c.1.WF (ks ++ Δ)
  kb : c.2.1.WK Δ
  wb : c.2.1.WF Δ
  fuel : c.1.ssz < f
  rel : RelP Δ c.2.2 (c.1.subst (Subst2.inst ks.length 0 ts rs)) c.2.1

/-- **The core.** If rows `rs` that fit solve all problems, the rows computed from the collected bounds do.
Each row must be met with a lower bound (`root`). `h n j l` is the field interpolated for row `j` of level `n`. -/
theorem rows_core (hw : WitFits Δ ks rs) (H : ∀ c ∈ cs, ConOk Δ ks ts rs f c)
    (root : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∃ c ∈ cs, ∃ e r r', Rch c.1 c.2.1 e r r' ∧
      (c.2.2 != e) = false ∧ r.tailVar = some j)
    (hh : ∀ n j l, let As := boundsOf (collectAll ks.length (f + 1) true (cs.map Con.prob)) j l
      let Us := boundsOf (collectAll ks.length (f + 1) false (cs.map Con.prob)) j l
      As ≠ [] → Us ≠ [] → (∀ a ∈ As, a.Mono) → (∀ u ∈ Us, u.Mono) → (midL As Us).LvLe Δ n →
        h n j l = some (midL As Us)) :
    ∃ sol : ∀ j (hj : j < ks.length) L, ks[j] = .row L → ∃ w,
        rowOf (h L.lv j) j (collectAll ks.length (f + 1) false (cs.map Con.prob)) = some w,
      ∀ rs' : Nat → Tail2,
        (∀ j (hj : j < ks.length) L (hk : ks[j] = .row L), rs' j = (sol j hj L hk).choose) →
        WitFits Δ ks rs' ∧
          (∀ c ∈ cs, RelP Δ c.2.2 (c.1.subst (Subst2.inst ks.length 0 ts rs')) c.2.1) ∧
          (∀ d, (∀ c ∈ cs, c.2.1.Free d ∨ (c.2.2 = true ∧ c.1.RowFO ks.length)) →
            (∀ j < ks.length, ∀ π, (rs j).tailVar = some π → d ≤ π) →
            ∀ j (hj : j < ks.length) L, ks[j] = .row L → (rs' j).rename (fun i => i - d + d) = rs' j) ∧
          ∀ j (hj : j < ks.length) L, ks[j] = .row L →
            (rs' j).WK Δ ∧ (rs' j).WF Δ ∧ ∀ p ∈ (rs' j).fields, p.2.Mono := by
  let k := ks.length
  let B := collectAll k (f + 1) false (cs.map Con.prob)
  let Lo := collectAll k (f + 1) true (cs.map Con.prob)
  -- what is collected
  have sndB : (∀ x ∈ B.1, ∃ c ∈ cs, ∃ e, (c.2.2 != e) = true ∧ Dem k c.1 c.2.1 e x) ∧
      ∀ x ∈ B.2, ∃ c ∈ cs, ∃ e, (c.2.2 != e) = true ∧ DemT k c.1 c.2.1 e x := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨c, hc, hx⟩ := ((mem_collectAll cs).1 x).mp hx
      exact ⟨c, hc, _, by cases c.2.2 <;> rfl, (collect_sound k f _ _ _ (H c hc).ma (H c hc).mb).1 x hx⟩
    · obtain ⟨c, hc, hx⟩ := ((mem_collectAll cs).2 x).mp hx
      exact ⟨c, hc, _, by cases c.2.2 <;> rfl, (collect_sound k f _ _ _ (H c hc).ma (H c hc).mb).2 x hx⟩
  have sndL : ∀ x ∈ Lo.1, ∃ c ∈ cs, ∃ e, (c.2.2 != e) = false ∧ Dem k c.1 c.2.1 e x := fun x hx => by
    obtain ⟨c, hc, hx⟩ := ((mem_collectAll cs).1 x).mp hx
    exact ⟨c, hc, _, by cases c.2.2 <;> rfl, (collect_sound k f _ _ _ (H c hc).ma (H c hc).mb).1 x hx⟩
  have cplB : ∀ {c}, c ∈ cs → ∀ {e r r' j}, Rch c.1 c.2.1 e r r' → (c.2.2 != e) = true → r.tailVar = some j →
      j < k → (∀ p ∈ r'.fields, p.1 ∉ r.labels → (j, p.1, p.2) ∈ B.1) ∧
        ∀ π, r'.tailVar = some π → (j, π) ∈ B.2 := fun {c} hc {e r r' j} hr he ht hj => by
    have := collect_complete k hr f (H c hc).fuel j ht hj
    have e' : (!e) = (c.2.2 != false) := by revert he; cases c.2.2 <;> cases e <;> simp
    rw [e'] at this
    exact ⟨fun p hp hn => ((mem_collectAll cs).1 _).mpr ⟨c, hc, this.1 p hp hn⟩,
      fun π hπ => ((mem_collectAll cs).2 _).mpr ⟨c, hc, this.2 π hπ⟩⟩
  have cplL : ∀ {c}, c ∈ cs → ∀ {e r r' j}, Rch c.1 c.2.1 e r r' → (c.2.2 != e) = false → r.tailVar = some j →
      j < k → ∀ p ∈ r'.fields, p.1 ∉ r.labels → (j, p.1, p.2) ∈ Lo.1 := fun {c} hc {e r r' j} hr he ht hj => by
    have := collect_complete k hr f (H c hc).fuel j ht hj
    have e' : (!e) = (c.2.2 != true) := by revert he; cases c.2.2 <;> cases e <;> simp
    rw [e'] at this
    exact fun p hp hn => ((mem_collectAll cs).1 _).mpr ⟨c, hc, this.1 p hp hn⟩
  -- the given row where it is demanded from
  have atC : ∀ {c}, c ∈ cs → ∀ {e r r' j}, Rch c.1 c.2.1 e r r' → (c.2.2 != e) = true → r.tailVar = some j → j < k →
      (∀ p ∈ r'.fields, p.1 ∉ r.labels → ∃ c, (p.1, c) ∈ (rs j).fields ∧ Sub2 Δ c p.2) ∧
        ∀ π, r'.tailVar = some π → (rs j).tailVar = some π := fun {c} hc {e r r' j} hr he ht hj => by
    obtain ⟨d, w⟩ := rch_rel hw hr (H c hc).mb (H c hc).wa (H c hc).rel
    rw [he] at d
    obtain ⟨t, g⟩ := Sub2.str_inv' (a := r.subst _) d
    refine ⟨fun p hp hn => ?_, fun π hπ => ?_⟩
    · obtain ⟨c₀, hc₀, d⟩ := g (l := p.1) (s₂ := p.2) hp
      rw [Row2.subst_fields, ht] at hc₀
      simp only [Subst2.inst, show j < ks.length from hj, ite_true] at hc₀
      rcases List.mem_append.mp hc₀ with hc₀ | hc₀
      · obtain ⟨q, hq, e⟩ := List.mem_map.mp hc₀
        exact absurd (List.mem_map.mpr ⟨q, hq, (congrArg Prod.fst e :)⟩) hn
      · exact ⟨c₀, hc₀, d⟩
    · rcases t with e | e
      · rw [hπ] at e; cases e
      · rw [hπ, Row2.subst_tailVar, ht] at e
        simpa [Subst2.inst, show j < ks.length from hj] using e.symm
  -- and where it is filled from
  have atD : ∀ {c}, c ∈ cs → ∀ {e r r' j}, Rch c.1 c.2.1 e r r' → (c.2.2 != e) = false → r.tailVar = some j →
      (hj : j < k) → ∀ L, ks[j] = .row L →
      (∀ p ∈ (rs j).fields, p.1 ∉ r.labels ∧ ∃ A, (p.1, A) ∈ r'.fields ∧ Sub2 Δ A p.2) ∧
        ((rs j).tailVar = none ∨ (rs j).tailVar = r'.tailVar) := fun {c} hc {e r r' j} hr he ht hj L hk => by
    obtain ⟨d, w⟩ := rch_rel hw hr (H c hc).mb (H c hc).wa (H c hc).rel
    rw [he] at d
    obtain ⟨t, g⟩ := Sub2.str_inv' (b := r.subst _) d
    refine ⟨fun p hp => ⟨fun hin => ?_, g (l := p.1) (s₂ := p.2) ?_⟩, ?_⟩
    · obtain ⟨L', hL, hsub⟩ := w.2.1 j ht
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
      rw [hk] at hL; cases hL
      exact (hw j hj L hk).1.2.2.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩) (hsub _ hin)
    · rw [Row2.subst_fields, ht]
      simp only [Subst2.inst, show j < ks.length from hj, ite_true]
      exact List.mem_append_right _ hp
    · unfold Row2.TailLe at t
      rw [Row2.subst_tailVar, ht] at t
      simpa [Subst2.inst, show j < ks.length from hj] using t
  -- one field: the given one is above the lower bounds and below the upper ones
  have fld : ∀ j (hj : j < k) L, ks[j] = .row L → ∀ l U, (j, l, U) ∈ B.1 → ∃ c,
      (l, c) ∈ (rs j).fields ∧ boundsOf Lo j l ≠ [] ∧ boundsOf B j l ≠ [] ∧
        (∀ A ∈ boundsOf Lo j l, Sub2 Δ A c ∧ A.Mono ∧ A.WK Δ ∧ A.WF Δ) ∧
        (∀ U ∈ boundsOf B j l, Sub2 Δ c U ∧ U.Mono ∧ U.WK Δ ∧ U.WF Δ) := by
    intro j hj L hk l U hU
    obtain ⟨c₀, h₀, e₀, he₀, r, r', hr, ht, _, hm, hn⟩ := sndB.1 _ hU
    obtain ⟨c, hcm, -⟩ := (atC h₀ hr he₀ ht hj).1 (l, U) hm hn
    refine ⟨c, hcm, ?_, List.ne_nil_of_mem (mem_boundsOf.mpr hU), fun A hA => ?_, fun U' hU' => ?_⟩
    · obtain ⟨c₁, h₁, e₁, q, q', hq, he₁, ht'⟩ := root j hj L hk
      obtain ⟨hn', A, hA, -⟩ := (atD h₁ hq he₁ ht' hj L hk).1 _ hcm
      exact List.ne_nil_of_mem (mem_boundsOf.mpr (cplL h₁ hq he₁ ht' hj (l, A) hA hn'))
    · obtain ⟨c₁, h₁, e₁, he₁, q, q', hq, ht', _, hm', _⟩ := sndL _ (mem_boundsOf.mp hA)
      obtain ⟨_, A₂, hA₂, dA⟩ := (atD h₁ hq he₁ ht' hj L hk).1 _ hcm
      cases rch_mono hq (H c₁ h₁).mb with
      | str nq fq =>
        have e := lookup_of_mem_nodupL nq hA₂
        rw [lookup_of_mem_nodupL nq hm', Option.some.injEq] at e
        simp only at e
        subst e
        exact ⟨dA, fq _ hm', rch_fields hq (H c₁ h₁).kb (H c₁ h₁).wb _ hm'⟩
    · obtain ⟨c₁, h₁, e₁, he₁, q, q', hq, ht', _, hm', hn'⟩ := sndB.1 _ (mem_boundsOf.mp hU')
      obtain ⟨c', hc', d⟩ := (atC h₁ hq he₁ ht' hj).1 (l, U') hm' hn'
      rw [Tail2.mem_unique (hw j hj L hk).1.1 hcm hc']
      cases rch_mono hq (H c₁ h₁).mb with
      | str _ fq => exact ⟨d, fq _ hm', rch_fields hq (H c₁ h₁).kb (H c₁ h₁).wb _ hm'⟩
  -- the interpolant of its bounds
  have itp : ∀ j (hj : j < k) L, ks[j] = .row L → ∀ l U, (j, l, U) ∈ B.1 →
      h L.lv j l = some (midL (boundsOf Lo j l) (boundsOf B j l)) ∧
        MidOk Δ L.lv (boundsOf Lo j l) (boundsOf B j l) (midL (boundsOf Lo j l) (boundsOf B j l)) := by
    intro j hj L hk l U hU
    obtain ⟨c, hcm, nA, nU, hA, hU'⟩ := fld j hj L hk l U hU
    have lc := ((Tail2.LvLe_iff _).mp (hw j hj L hk).2).1 _ hcm
    have ok := midL_complete nA nU (fun a h => (hA a h).2.1) (fun u h => (hU' u h).2.1)
      (fun a h u h' => ⟨c, (hA a h).1, (hU' u h').1, lc⟩)
    exact ⟨hh L.lv j l nA nU (fun a h => (hA a h).2.1) (fun u h => (hU' u h).2.1) ok.2.2.2.1, ok⟩
  -- the solved rows
  have solved : ∀ j (hj : j < k) L, ks[j] = .row L → ∃ fs t,
      rowOf (h L.lv j) j B = some (.nest (Row2.ofFlat fs t)) ∧ (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ U, (j, p.1, U) ∈ B.1) ∧ h L.lv j p.1 = some p.2) ∧
      (∀ l U, (j, l, U) ∈ B.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ B.2) :=
    fun j hj L hk => rowOf_spec
      (fun l U hU => ⟨_, (itp j hj L hk l U hU).1⟩)
      (fun π π' h₁ h₂ => by
        obtain ⟨c₁, i₁, e₁, he₁, r₁, r₁', hr₁, ht₁, _, hπ₁⟩ := sndB.2 (j, π) h₁
        obtain ⟨c₂, i₂, e₂, he₂, r₂, r₂', hr₂, ht₂, _, hπ₂⟩ := sndB.2 (j, π') h₂
        have a := (atC i₁ hr₁ he₁ ht₁ hj).2 π hπ₁
        rw [(atC i₂ hr₂ he₂ ht₂ hj).2 π' hπ₂] at a; exact (Option.some.inj a).symm)
  refine ⟨fun j hj L hk => by obtain ⟨fs, t, e, -⟩ := solved j hj L hk; exact ⟨_, e⟩, ?_⟩
  intro rs' hrs'
  -- a solved field is the interpolant of its bounds
  have solved' : ∀ j (hj : j < k) L, ks[j] = .row L → ∃ fs t, rs' j = .nest (Row2.ofFlat fs t) ∧
      (fs.map Prod.fst).Nodup ∧
      (∀ p ∈ fs, (∃ c, (p.1, c) ∈ (rs j).fields) ∧ (∀ A ∈ boundsOf Lo j p.1, Sub2 Δ A p.2) ∧
        (∀ U ∈ boundsOf B j p.1, Sub2 Δ p.2 U) ∧ p.2.LvLe Δ L.lv ∧
        p.2.Mono ∧ (p.2.WK Δ ∧ p.2.WF Δ) ∧
        ∀ d, (∀ c ∈ cs, c.2.1.Free d ∨ (c.2.2 = true ∧ c.1.RowFO ks.length)) → p.2.Free d) ∧
      (∀ l U, (j, l, U) ∈ B.1 → ∃ G, (l, G) ∈ fs) ∧ (∀ π, t = some π ↔ (j, π) ∈ B.2) := by
    intro j hj L hk
    obtain ⟨fs, t, e, nd, hfs, hl, ht⟩ := solved j hj L hk
    refine ⟨fs, t, ?_, nd, fun p hp => ?_, hl, ht⟩
    · have hsp := Exists.choose_spec (p := fun w => rowOf (h L.lv j) j B = some w) ⟨_, e⟩
      rw [hrs' j hj L hk]
      exact Option.some.inj (hsp.symm.trans e)
    · obtain ⟨⟨U, hU⟩, e⟩ := hfs p hp
      obtain ⟨c, hcm, -, -, hA, hU'⟩ := fld j hj L hk p.1 U hU
      obtain ⟨e', fr, d₁, d₂, lm, m, ok⟩ := itp j hj L hk p.1 U hU
      rw [e', Option.some.injEq] at e
      rw [← e]
      exact ⟨⟨c, hcm⟩, d₁, d₂, lm, m, ok (fun a h => (hA a h).2.2) fun u h => (hU' u h).2.2,
        fun d hd => fr d (.inl fun A hA => by
          obtain ⟨c₁, h₁, e₁, he₁, q, q', hq, ht', hj', hm', -⟩ := sndL _ (mem_boundsOf.mp hA)
          rcases hd c₁ h₁ with hf | ⟨hp, fo⟩
          · exact Free_fields (rch_free hq hf) _ hm'
          · have := rch_FO hq fo ht' hj'
            rw [this, hp] at he₁; cases he₁)⟩
  have tailGiven : ∀ {j π}, j < k → (j, π) ∈ B.2 → (rs j).tailVar = some π := fun hj hπ => by
    obtain ⟨c, hc, e, he, r, r', hr, ht, _, e'⟩ := sndB.2 _ hπ
    exact (atC hc hr he ht hj).2 _ e'
  refine ⟨fun j hj L hk => ?_, fun c hc => rel_new hw (H c hc).ma (H c hc).wa (H c hc).mb (H c hc).rel ?_,
    fun d hd ht' j hj L hk => ?_, fun j hj L hk => ?_⟩
  · -- the new row fits
    obtain ⟨fs, t, e, nd, hfs, -, ht⟩ := solved' j hj L hk
    have hR := hw j hj L hk
    rw [e]
    have sub : ∀ l ∈ (Tail2.nest (Row2.ofFlat fs t)).labels, l ∈ (rs j).labels := fun l hl => by
      simp only [Tail2.labels, Tail2.ofFlat_fields, List.mem_map] at hl
      obtain ⟨p, hp, rfl⟩ := hl
      obtain ⟨⟨c, hcm⟩, -⟩ := hfs p hp
      exact List.mem_map.mpr ⟨_, hcm, rfl⟩
    refine ⟨⟨by simp only [Tail2.labels, Tail2.ofFlat_fields]; exact nd,
      fun h => hR.1.2.1 (sub _ h), fun l hl => hR.1.2.2.1 l (sub l hl), fun π hπ => ?_⟩,
      (Tail2.LvLe_iff _).mpr ⟨fun p hp => ?_, fun π hπ => ?_⟩⟩
    · rw [Tail2.ofFlat_tailVar] at hπ
      obtain ⟨h₁, h₂⟩ := hR.1.2.2.2 π (tailGiven hj ((ht π).mp hπ))
      exact ⟨h₁, h₂.mono sub⟩
    · rw [Tail2.ofFlat_fields] at hp
      obtain ⟨-, -, -, l, -⟩ := hfs p hp
      exact l
    · rw [Tail2.ofFlat_tailVar] at hπ
      exact ((Tail2.LvLe_iff _).mp hR.2).2 π (tailGiven hj ((ht π).mp hπ))
  · -- each problem, at each pair of records met
    intro e₀ r r' hr j ht hj
    obtain ⟨L, hL, -⟩ := (rch_rel hw hr (H c hc).mb (H c hc).wa (H c hc).rel).2.2.1 j ht
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.some.injEq] at hL
    obtain ⟨fs', t, e, -, hfs', hl, ht'⟩ := solved' j hj L hL
    cases hq : (c.2.2 != e₀) with
    | false =>
      show DomOk Δ rs' j r r'
      unfold DomOk
      rw [e, Tail2.ofFlat_fields, Tail2.ofFlat_tailVar]
      refine ⟨fun p hp => ?_, ?_⟩
      · obtain ⟨⟨c₂, hcm⟩, dA, -⟩ := hfs' p hp
        obtain ⟨hn, A₂, hA₂, -⟩ := (atD hc hr hq ht hj L hL).1 _ hcm
        exact ⟨_, hA₂, dA _ (mem_boundsOf.mpr (cplL hc hr hq ht hj (p.1, A₂) hA₂ hn))⟩
      · cases htt : t with
        | none => exact .inl rfl
        | some π =>
          right
          have hg := tailGiven hj ((ht' π).mp htt)
          rcases (atD hc hr hq ht hj L hL).2 with e' | e'
          · rw [hg] at e'; cases e'
          · rw [← e', hg]
    | true =>
      show CodOk Δ rs' j r r'
      have cpl := cplB hc hr hq ht hj
      unfold CodOk
      rw [e, Tail2.ofFlat_fields, Tail2.ofFlat_tailVar]
      refine ⟨fun p hp hn => ?_, fun π hπ => (ht' π).mpr (cpl.2 π hπ)⟩
      have hB := cpl.1 p hp hn
      obtain ⟨G, hG⟩ := hl _ _ hB
      exact ⟨G, hG, (hfs' _ hG).2.2.1 _ (mem_boundsOf.mpr hB)⟩
  · obtain ⟨fs, t, e, -, hfs, -, ht⟩ := solved' j hj L hk
    rw [e]
    simp only [Tail2.rename, Tail2.nest.injEq]
    exact Free_ofFlat (fun p hp => (hfs p hp).2.2.2.2.2.2 d hd) fun π hπ =>
      ht' j hj π (tailGiven hj ((ht π).mp hπ))
  · obtain ⟨fs, t, e, -, hfs, -, ht⟩ := solved' j hj L hk
    rw [e]
    refine ⟨Row2.WK_ofFlat (fun p hp => ?_) fun π hπ => ?_,
      (Row2.WF_iff _ _).mpr fun p hp => ?_, fun p hp => ?_⟩
    · exact (hfs p hp).2.2.2.2.2.1.1
    · obtain ⟨⟨K, hK, -⟩, -⟩ := (hw j hj L hk).1.2.2.2 π (tailGiven hj ((ht π).mp hπ))
      exact ⟨K, hK⟩
    · rw [Row2.ofFlat_fields] at hp
      exact (hfs p hp).2.2.2.2.2.1.2
    · rw [Tail2.ofFlat_fields] at hp
      exact (hfs p hp).2.2.2.2.1
end Core

/-! ## Finding types when rows occur inside functors

Types are looked up along record fields only. So the argument's own rows may stand for the rows chosen, although
the instance with them need not be a subtype when rows occur inside functors. -/

/-- `a` has what `b` has along record fields: the same types, and records with at least the same labels. -/
def PathLe (a b : Sig2) : Prop := ∀ p u, b.lookupPath p = some u → ∃ u', a.lookupPath p = some u' ∧
  (∀ t, u = .typ t → u' = .typ t) ∧
  (∀ r, u = .str r → ∃ r', u' = .str r' ∧ ∀ l ∈ r.labels, l ∈ r'.labels) ∧
  ∀ r, u = .rcomp r → ∃ r', u' = .rcomp r' ∧ ∀ l ∈ r.labels, l ∈ r'.labels

theorem labels_sub {Γ : Ctx2} {n : Nat} {r r' : Row2} (h : SubH Γ n (.str r) (.str r')) :
    ∀ l ∈ r'.labels, l ∈ r.labels := fun l hl => by
  obtain ⟨⟨l', c⟩, hm, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c₀, hc, -⟩ := (Sub2.str_inv' ⟨_, h⟩).2 hm
  exact List.mem_map.mpr ⟨_, hc, rfl⟩

theorem Sub2.pathLe {Γ Δ : Ctx2} {a b : Sig2} (h : Sub2 Γ a b) (w : a.WF Δ) : PathLe a b := fun p u hu => by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, u', hu', d⟩ := SubH.path_wf p h w hu
  refine ⟨u', hu', fun t e => ?_, fun r e => ?_, fun r e => ?_⟩ <;> subst e
  · exact SubH.typ_right d
  · obtain ⟨r', rfl⟩ := SubH.str_right d; exact ⟨r', rfl, labels_sub d⟩
  · obtain ⟨r', _, rfl, hs⟩ := SubH.rcomp_right d; exact ⟨r', rfl, labels_sub hs⟩

theorem PathLe.trans {a b c : Sig2} (h₁ : PathLe a b) (h₂ : PathLe b c) : PathLe a c := fun p u hu => by
  obtain ⟨v, hv, t, s, r⟩ := h₂ p u hu
  obtain ⟨w, hw, t', s', r'⟩ := h₁ p v hv
  refine ⟨w, hw, fun x e => t' _ (t x e), fun x e => ?_, fun x e => ?_⟩
  · obtain ⟨y, ey, hy⟩ := s x e
    obtain ⟨z, ez, hz⟩ := s' y ey
    exact ⟨z, ez, fun l hl => hz l (hy l hl)⟩
  · obtain ⟨y, ey, hy⟩ := r x e
    obtain ⟨z, ez, hz⟩ := r' y ey
    exact ⟨z, ez, fun l hl => hz l (hy l hl)⟩

/-- What is above an instance is found, along record fields, in the instance with greater rows, wherever else
the rows occur. -/
theorem inst_pathLe {Δ : Ctx2} {k : Nat} {ts : Nat → Ty} {rs rs' : Nat → Tail2}
    (ge : ∀ j < k, RowGe Δ (rs j) (rs' j)) : ∀ (p : List Label) {s T : Sig2}, s.Mono →
      (s.subst (Subst2.inst k 0 ts rs)).WF Δ → Sub2 Δ (s.subst (Subst2.inst k 0 ts rs')) T →
      ∀ u, T.lookupPath p = some u →
      ∃ u', (s.subst (Subst2.inst k 0 ts rs)).lookupPath p = some u' ∧ (∀ t, u = .typ t → u' = .typ t) ∧
        (∀ r, u = .str r → ∃ r', u' = .str r' ∧ ∀ l ∈ r.labels, l ∈ r'.labels) ∧
        ∀ r, u = .rcomp r → ∃ r', u' = .rcomp r' ∧ ∀ l ∈ r.labels, l ∈ r'.labels := by
  -- a field of the smaller instance, in the greater one
  have up : ∀ {r : Row2} {l : Label} {c : Sig2}, (l, c) ∈ (r.subst (Subst2.inst k 0 ts rs')).fields →
      (∃ c₀, (l, c₀) ∈ r.fields ∧ c = c₀.subst (Subst2.inst k 0 ts rs')) ∨
      ∃ c', (l, c') ∈ (r.subst (Subst2.inst k 0 ts rs)).fields ∧ Sub2 Δ c' c := by
    intro r l c hm
    rw [Row2.subst_fields] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨⟨l', c₀⟩, hq, e⟩ := List.mem_map.mp hm
      cases e; exact .inl ⟨c₀, hq, rfl⟩
    · cases ht : r.tailVar with
      | none => rw [ht] at hm; cases hm
      | some j =>
        rw [ht] at hm
        by_cases hj : j < k
        · simp only [Subst2.inst, hj, ite_true] at hm
          obtain ⟨c', hc', d⟩ := (ge j hj).1 _ hm
          refine .inr ⟨c', ?_, d⟩
          rw [Row2.subst_fields, ht]
          simp only [Subst2.inst, hj, ite_true]
          exact List.mem_append_right _ hc'
        · simp [Subst2.inst, hj, Tail2.fields] at hm
  intro p
  induction p with
  | nil =>
    intro s T ms w d u h
    simp only [Sig2.lookupPath, Option.some.injEq] at h ⊢
    subst h
    refine ⟨_, rfl, fun t e => ?_, fun r₁ e => ?_, fun r₁ e => ?_⟩ <;> subst e
    · have e := SubH.typ_right d.choose_spec
      cases ms <;> simp only [Sig2.subst, reduceCtorEq] at e ⊢
      exact e
    · obtain ⟨r₂, e⟩ := SubH.str_right d.choose_spec
      cases ms <;> simp only [Sig2.subst, reduceCtorEq] at e
      rename_i r _ _
      refine ⟨_, rfl, fun l hl => ?_⟩
      obtain ⟨⟨l', c⟩, hm, rfl⟩ := List.mem_map.mp hl
      obtain ⟨c₀, hc₀, -⟩ := (Sub2.str_inv' (a := r.subst _) d).2 hm
      rcases up hc₀ with ⟨c₁, h₁, -⟩ | ⟨c₁, h₁, -⟩
      · exact List.mem_map.mpr ⟨_, Row2.mem_subst_fields h₁, rfl⟩
      · exact List.mem_map.mpr ⟨_, h₁, rfl⟩
    · obtain ⟨r₂, _, e, -⟩ := SubH.rcomp_right d.choose_spec
      cases ms <;> simp only [Sig2.subst, reduceCtorEq] at e
  | cons l p ih =>
    intro s T ms w d u h
    cases T <;> simp only [Sig2.lookupPath, reduceCtorEq] at h
    rename_i rT
    split at h
    case h_2 => cases h
    rename_i c hc
    obtain ⟨r₂, e⟩ := SubH.str_right d.choose_spec
    cases ms <;> simp only [Sig2.subst, reduceCtorEq] at e
    rename_i r _ fr
    simp only [Sig2.subst] at w ⊢
    have nd : (r.subst (Subst2.inst k 0 ts rs)).labels.Nodup := w.1.1
    obtain ⟨c₀, hc₀, dc⟩ := (Sub2.str_inv' (a := r.subst _) d).2 (List.mem_of_lookup hc)
    rcases up hc₀ with ⟨c₁, h₁, rfl⟩ | ⟨c₁, h₁, d₁⟩
    · have hm' := Row2.mem_subst_fields (σ := Subst2.inst k 0 ts rs) h₁
      simp only [Sig2.lookupPath, Row2.lookup_of_mem nd hm']
      exact ih (fr _ h₁) (Row2.WF_of_fields w.2.2 _ hm') dc u h
    · simp only [Sig2.lookupPath, Row2.lookup_of_mem nd h₁]
      exact (d₁.trans dc).pathLe (Row2.WF_of_fields w.2.2 _ h₁) p u h

/-- `wits_of_sub`, from what it uses. -/
theorem wits_of_path {Γt : Ctx2} {ks : List Kind2} {s' s₁ : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {m : Nat} (hw₁ : s₁.WF Γt) (hroot : s₁.RootsAll ks) (hty : TyRooted ks s₁)
    (hsub : PathLe s' (s₁.subst (Subst2.inst ks.length m ts rs))) :
    ∃ ts₀ rs₀, wits ks s' s₁ = some (ts₀, rs₀) ∧
      ∀ i (hi : i < ks.length), ks[i] = .ty → ts₀ i = ts i := by
  let σ := Subst2.inst ks.length m ts rs
  have tyOk : ∀ i (hi : i < ks.length), ks[i] = .ty → tyWit s' s₁ i = some (ts i) := by
    intro i hi hk
    obtain ⟨p₀, hp₀⟩ := hty i hi hk
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Sig2.typeRoot_isSome hp₀)
    have hl' := Sig2.lookupPath_subst σ p (Sig2.typeRoot_lookup hw₁ hp)
    simp only [σ, Sig2.subst, Ty.subst, Subst2.inst, hi, ite_true] at hl'
    obtain ⟨u', hu', h, -⟩ := hsub p _ hl'
    rw [h _ rfl] at hu'
    simp only [tyWit, hp, hu']
  have rowOk : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rowWit s' s₁ i).isSome := by
    intro i hi L hk
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
      (Sig2.rowRoot_isSome hw₁ (hroot i hi (by rw [hk]; rfl)))
    obtain ⟨u, hu, hP⟩ := Sig2.rowRoot_lookup hw₁ hp
    obtain ⟨u', hu', -, hs, hr⟩ := hsub p _ (Sig2.lookupPath_subst σ p hu)
    have named : ∀ {rt : Row2}, ∀ l ∈ rt.labels, l ∈ (rt.subst σ).labels := fun {rt} l hl => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨_, Row2.mem_subst_fields hq, rfl⟩
    simp only [rowWit, hp, Option.bind_eq_bind, Option.bind_some, hu, hu']
    cases u with
    | str rt =>
      obtain ⟨ss, rfl, g⟩ := hs _ rfl
      simp only [Row2.rem]
      rw [if_pos (List.all_eq_true.mpr fun l hl => by simpa using g l (named l hl))]
      rfl
    | rcomp rt =>
      obtain ⟨ss, rfl, g⟩ := hr _ rfl
      simp only [Row2.rem]
      rw [if_pos (List.all_eq_true.mpr fun l hl => by simpa using g l (named l hl))]
      rfl
    | _ => simp [Sig2.isTailOf, Sig2.isCompOf] at hP
  obtain ⟨⟨ts₀, rs₀⟩, hw⟩ := Option.isSome_iff_exists.mp (wits_isSome (src := s') (tgt := s₁)
    (fun i hi hk => by rw [tyOk i hi hk]; rfl) rowOk)
  refine ⟨ts₀, rs₀, hw, fun i hi hk => ?_⟩
  have := wits_tys hw i hi hk
  rw [tyOk i hi hk] at this
  exact (Option.some.inj this).symm

end RowModules
