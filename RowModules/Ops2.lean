import RowModules.Match2Complete
import RowModules.NormalForm2Wf

/-!
# Operations on open records (spec §5.1) and W5

    remove(Ξ, p)            remove the component at p; every label on p is named (L5)
    diff({r₁}, {r₂})        {r₁ ∖ dom r₂}; t₂ must be ∅ or t₁, and then t₁ is removed too
    ext({r₁}, {r₂})         {F₁ ⊎ F₂, ..t}: disjoint labels, at most one tail, t # other labels
    override({r₁}, {r₂})    {F₁ ⊎ F₂|_{dom F₂ ∖ dom F₁}, ..t}: at most one tail;
                            t₁ # (labels r₂ contributes), t₂ # dom F₁

Generalizing Layer 1's `Rows.lean` (W1–W3 in `Layer1Facts.lean`). Prefixes combine as in Layer 1:
`∃ks₁. Σ₁` and `∃ks₂. Σ₂` give `∃(ks₂ ++ ks₁)`, with Σ₂'s variables first. Results are flat.
The lacks side conditions are decided in the combined context, so a tail bound by an `∃` is
checked against its packed constraint [2b].

**Rooting.** Removing fields can leave an `∃`-bound variable that no longer occurs, or a row
that still occurs but has lost its root. Removal, difference and override finish with
`ASig2.close`: binders that no longer occur are dropped (`ASig2.gc`, keeping the others in order,
so terms keep their field order), and then rooting is checked, so only the second case is an
error (C6). `close` gives an equivalent signature (`ASig2.close_spec`). Extension removes no
fields and needs neither.

**W5:** each operation returns a well-formed signature, and W1–W3 hold with tails: removal and
difference give supertypes, extension a subtype of both operands, override a subtype of its left
operand (`ASig2.*_sub`). Collecting renames through `canon2`, so the operands are also assumed
well-kinded.
-/

namespace RowModules

/-! ## Flat rows -/

theorem Row2.labels_ofFlat (fs : List (Label × Sig2)) (t : Option Nat) :
    (Row2.ofFlat fs t).labels = fs.map Prod.fst := by
  simp [Row2.labels, Row2.ofFlat_fields]

theorem Row2.WF_ofFlat {Γ : Ctx2} : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (∀ p ∈ fs, p.2.WF Γ) → (Row2.ofFlat fs t).WF Γ
  | [], none, _ => trivial
  | [], some _, _ => trivial
  | (l, s) :: fs, t, h =>
      ⟨h (l, s) (by simp), Row2.WF_ofFlat fs t (fun p hp => h p (by simp [hp]))⟩

theorem Row2.WF_of_fields {Γ : Ctx2} {r : Row2} (h : r.WF Γ) : ∀ p ∈ r.fields, p.2.WF Γ :=
  fun _ hp => Row2.WF_of_mem h hp

mutual
  theorem Row2.RootedIn_of_mem {i : Nat} : ∀ {r : Row2} {l : Label} {c : Sig2},
      (l, c) ∈ r.fields → c.Rooted i → r.RootedIn i
    | .nil, _, _, hm, _ => by simp [Row2.fields] at hm
    | .cons _ s r, _, _, hm, hc => by
        simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨-, rfl⟩ | hm
        · exact Or.inl hc
        · exact Or.inr (Row2.RootedIn_of_mem hm hc)
    | .tail t, _, _, hm, hc => Tail2.RootedIn_of_mem hm hc
  theorem Tail2.RootedIn_of_mem {i : Nat} : ∀ {t : Tail2} {l : Label} {c : Sig2},
      (l, c) ∈ t.fields → c.Rooted i → t.RootedIn i
    | .var _, _, _, hm, _ => by simp [Tail2.fields] at hm
    | .nest r, _, _, hm, hc => Row2.RootedIn_of_mem (r := r) hm hc
end

mutual
  theorem Row2.mem_of_RootedIn {i : Nat} : ∀ {r : Row2}, r.RootedIn i →
      ∃ p ∈ r.fields, p.2.Rooted i
    | .nil, h => h.elim
    | .cons l s r, h => by
        rcases h with h | h
        · exact ⟨(l, s), by simp [Row2.fields], h⟩
        · obtain ⟨p, hp, hr⟩ := Row2.mem_of_RootedIn h
          exact ⟨p, by simp [Row2.fields, hp], hr⟩
    | .tail t, h => Tail2.mem_of_RootedIn h
  theorem Tail2.mem_of_RootedIn {i : Nat} : ∀ {t : Tail2}, t.RootedIn i →
      ∃ p ∈ t.fields, p.2.Rooted i
    | .var _, h => h.elim
    | .nest r, h => Row2.mem_of_RootedIn (r := r) h
end

/-! ## Rooting, decidably -/

mutual
  def Sig2.rootedB (j : Nat) : Sig2 → Bool
    | .str r => r.tailVar == some j || r.rootedInB j
    | .rcomp r => r.tailVar == some j
    | _ => false
  def Row2.rootedInB (j : Nat) : Row2 → Bool
    | .nil => false
    | .cons _ s r => s.rootedB j || r.rootedInB j
    | .tail t => t.rootedInB j
  def Tail2.rootedInB (j : Nat) : Tail2 → Bool
    | .var _ => false
    | .nest r => r.rootedInB j
end

mutual
  theorem Sig2.rootedB_sound {j : Nat} : ∀ s : Sig2, s.rootedB j = true → s.Rooted j
    | .str r, h => by
        simp only [Sig2.rootedB, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Row2.rootedInB_sound r h)
    | .rcomp r, h => by simpa [Sig2.rootedB, Sig2.Rooted] using h
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => by simp [Sig2.rootedB] at h
  theorem Row2.rootedInB_sound {j : Nat} : ∀ r : Row2, r.rootedInB j = true → r.RootedIn j
    | .nil, h => by simp [Row2.rootedInB] at h
    | .cons _ s r, h => by
        simp only [Row2.rootedInB, Bool.or_eq_true] at h
        rcases h with h | h
        · exact Or.inl (Sig2.rootedB_sound s h)
        · exact Or.inr (Row2.rootedInB_sound r h)
    | .tail t, h => Tail2.rootedInB_sound t h
  theorem Tail2.rootedInB_sound {j : Nat} : ∀ t : Tail2, t.rootedInB j = true → t.RootedIn j
    | .var _, h => by simp [Tail2.rootedInB] at h
    | .nest r, h => Row2.rootedInB_sound r h
end

def Sig2.rootsAllB (ks : List Kind2) (s : Sig2) : Bool :=
  (List.range ks.length).all fun i => !(ks[i]?.map Kind2.isRow == some true) || s.rootedB i

theorem Sig2.rootsAllB_sound {ks : List Kind2} {s : Sig2} (h : s.rootsAllB ks = true) :
    s.RootsAll ks := by
  intro i hi hrow
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, Option.map_some, hrow, beq_self_eq_true,
    Bool.not_true, Bool.false_or] at this
  exact Sig2.rootedB_sound s this

/-! ## Collecting unused binders

An operation can leave an `∃`-bound variable that no longer occurs (removing the only field that
mentions it). `ASig2.gc` drops such binders, keeping the others in order and renaming the body
with `canon2` (as `nf` does, but without collapsing or reordering). `ASig2.close` then checks
rooting: a row binder that still occurs but has lost its root is an error (C6). -/

/-- The binders of `∃ks` that occur in Σ, in order; with `kt`, also every type binder (structures
keep unused type binders, as F-ing does, and drop only unused row binders, M1.4). -/
def gcOrder (ks : List Kind2) (s : Sig2) (kt : Bool := false) : List Nat :=
  (List.range ks.length).filter fun i =>
    (kt && ks[i]? == some .ty) || s.tyFv.contains i || s.rowFv.contains i

/-- Drop the binders that do not occur (with `kt`, only row binders). -/
def ASig2.gc (ks : List Kind2) (s : Sig2) (kt : Bool := false) : ASig2 :=
  if (gcOrder ks s kt).length = ks.length then .ex ks s
  else .ex (nfKinds ks (gcOrder ks s kt)) (s.subst (canon2 ks.length (gcOrder ks s kt)))

/-- Collect, then check rooting. -/
def ASig2.close (ks : List Kind2) (s : Sig2) (kt : Bool := false) : Option ASig2 :=
  match ASig2.gc ks s kt with
  | .ex ks' s' => if s'.rootsAllB ks' then some (.ex ks' s') else none

theorem mem_gcOrder {ks : List Kind2} {s : Sig2} {kt : Bool} {i : Nat} :
    i ∈ gcOrder ks s kt ↔ i < ks.length ∧
      ((kt = true ∧ ks[i]? = some .ty) ∨ i ∈ s.tyFv ∨ i ∈ s.rowFv) := by
  simp only [gcOrder, List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem, or_assoc]

theorem ASig2.gc_canon_eqv (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (kt : Bool := false) :
    AEqv2 Γ (.ex ks s)
      (.ex (nfKinds ks (gcOrder ks s kt)) (s.subst (canon2 ks.length (gcOrder ks s kt)))) := by
  generalize hord : gcOrder ks s kt = order
  have hn : ∀ i ∈ order, i < ks.length := fun i h => (mem_gcOrder.mp (hord ▸ h)).1
  have hcomp : (s.subst (canon2 ks.length order)).subst (canonInv ks.length order) = s := by
    rw [Sig2.subst_comp]
    conv => rhs; rw [← Sig2.subst_id s]
    apply Sig2.subst_ext_fv
    · intro i hi
      exact canon2_comp_ty (fun hl => hord ▸ mem_gcOrder.mpr ⟨hl, .inr (.inl hi)⟩)
    · intro i hi
      exact canon2_comp_row (fun hl => hord ▸ mem_gcOrder.mpr ⟨hl, .inr (.inr hi)⟩)
  refine ⟨ASub2.ex_of (fun k => .var (order.getD k 0)) (fun k => .var (order.getD k 0))
      (canonInv_witFits hn) ?_,
    ASub2.ex_of (canon2 ks.length order).ty (canon2 ks.length order).row canon2_witFits ?_⟩
  · rw [nfKinds_length]
    show Sub2 _ s ((s.subst (canon2 ks.length order)).subst (canonInv ks.length order))
    rw [hcomp]; exact Sub2.refl _ _
  · rw [nfKinds_length, Sig2.subst_ext (canon2_inst _ _)]
    exact Sub2.refl _ _

/-- Collecting gives an equivalent signature. -/
theorem ASig2.gc_eqv (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (kt : Bool := false) :
    AEqv2 Γ (.ex ks s) (ASig2.gc ks s kt) := by
  unfold ASig2.gc
  split
  · exact ⟨ASub2.refl _ _, ASub2.refl _ _⟩
  · exact ASig2.gc_canon_eqv Γ ks s kt

/-- Collecting keeps kinding and the body's well-formedness. -/
theorem ASig2.gc_wf {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {kt : Bool} (hk : s.WK (ks ++ Γ))
    (hw : s.WF (ks ++ Γ)) :
    (ASig2.gc ks s kt).WK Γ ∧ ∀ ks' s', ASig2.gc ks s kt = .ex ks' s' → s'.WF (ks' ++ Γ) := by
  unfold ASig2.gc
  split
  · exact ⟨hk, fun _ _ e => by cases e; exact hw⟩
  · exact ⟨Sig2.WK_subst canon2_ok s hk,
      fun _ _ e => by cases e; exact Sig2.WF_subst canon2_ok s hk hw⟩

/-- `close` gives a well-formed signature equivalent to its input. -/
theorem ASig2.close_spec {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {kt : Bool} {y : ASig2}
    (hk : s.WK (ks ++ Γ)) (hw : s.WF (ks ++ Γ)) (h : ASig2.close ks s kt = some y) :
    y.WK Γ ∧ y.WF Γ ∧ AEqv2 Γ (.ex ks s) y := by
  have he := ASig2.gc_eqv Γ ks s kt
  obtain ⟨hk', hw'⟩ := ASig2.gc_wf (kt := kt) hk hw
  unfold ASig2.close at h
  generalize ASig2.gc ks s kt = g at h he hk' hw'
  obtain ⟨ks', s'⟩ := g
  simp only at h
  split at h
  · rename_i hr
    cases h
    exact ⟨hk', ⟨Sig2.rootsAllB_sound hr, hw' _ _ rfl⟩, he⟩
  · cases h

/-! ## The operations -/

/-- Remove the component at a path. -/
def Sig2.removePath : List Label → Sig2 → Option Sig2
  | [l], .str r =>
      if l ∈ r.labels then some (.str (Row2.ofFlat (r.fields.filter (·.1 ≠ l)) r.tailVar))
      else none
  | l :: p@(_ :: _), .str r =>
      match r.lookup l with
      | some s => (s.removePath p).map fun s' =>
          .str (Row2.ofFlat (r.fields.map fun q => if q.1 = l then (l, s') else q) r.tailVar)
      | none => none
  | _, _ => none

namespace ASig2

def remove (p : List Label) : ASig2 → Option ASig2
  | .ex ks s => (s.removePath p).bind fun s' => ASig2.close ks s'

/-- `S₁ \\ S₂`. A tail of S₂ must be S₁'s (the same outer variable). -/
def diff : ASig2 → ASig2 → Option ASig2
  | .ex ks₁ (.str r₁), .ex ks₂ (.str r₂) =>
      let tl : Option (Option Nat) := match r₂.tailVar with
        | none => some r₁.tailVar
        | some t₂ =>
            if ks₂.length ≤ t₂ ∧ r₁.tailVar = some (t₂ - ks₂.length + ks₁.length) then some none
            else none
      tl.bind fun t =>
        ASig2.close ks₁ (.str (Row2.ofFlat (r₁.fields.filter (·.1 ∉ r₂.labels)) t))
  | _, _ => none

/-- The two operands in the combined context `ks₂ ++ ks₁ ++ Γ`. -/
def left (n₂ : Nat) (r₁ : Row2) : Row2 := r₁.rename (· + n₂)
def right (n₁ n₂ : Nat) (r₂ : Row2) : Row2 := r₂.rename (Ren.lift (· + n₁) n₂)

/-- `S₁ + S₂`. -/
def ext (Γ : Ctx2) : ASig2 → ASig2 → Option ASig2
  | .ex ks₁ (.str r₁), .ex ks₂ (.str r₂) =>
      let a := left ks₂.length r₁
      let b := right ks₁.length ks₂.length r₂
      let Γc := ks₂ ++ ks₁ ++ Γ
      let res := fun t => some (.ex (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ b.fields) t)))
      if r₁.labels.all (· ∉ r₂.labels) then
        match a.tailVar, b.tailVar with
        | none, none => res none
        | some t, none => if Ctx2.lacksB Γc t r₂.labels then res (some t) else none
        | none, some t => if Ctx2.lacksB Γc t r₁.labels then res (some t) else none
        | some _, some _ => none
      else none
  | _, _ => none

/-- `S₁ // S₂`: left-biased, with the result finished by `k` (`close` for `override`; the
elaborator uses the raw result to build its term). -/
def overrideWith (k : List Kind2 → Sig2 → Option ASig2) (Γ : Ctx2) : ASig2 → ASig2 → Option ASig2
  | .ex ks₁ (.str r₁), .ex ks₂ (.str r₂) =>
      let a := left ks₂.length r₁
      let b := right ks₁.length ks₂.length r₂
      let extra := b.fields.filter (·.1 ∉ r₁.labels)
      let Γc := ks₂ ++ ks₁ ++ Γ
      let res := fun t => k (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ extra) t))
      match a.tailVar, b.tailVar with
      | none, none => res none
      | some t, none => if Ctx2.lacksB Γc t (extra.map Prod.fst) then res (some t) else none
      | none, some t => if Ctx2.lacksB Γc t r₁.labels then res (some t) else none
      | some _, some _ => none
  | _, _ => none

/-- `S₁ // S₂`. -/
def override (Γ : Ctx2) : ASig2 → ASig2 → Option ASig2 := overrideWith ASig2.close Γ

end ASig2

/-! ## Subtyping helpers -/

/-- A record whose fields include another's, with a compatible tail, is a subtype. -/
theorem Sub2.str_of_subset {Γ : Ctx2} {r r' : Row2} (h : ∀ p ∈ r'.fields, p ∈ r.fields)
    (ht : r.TailLe r') : Sub2 Γ (.str r) (.str r') :=
  ⟨1, .str (FSubH.of_subset h) ht⟩

/-- Same prefix, related bodies. -/
theorem ASub2.of_body {Γ : Ctx2} {ks : List Kind2} {s s' : Sig2} (h : Sub2 (ks ++ Γ) s s') :
    ASub2 Γ (.ex ks s) (.ex ks s') := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, .ex Ty.var Tail2.var ?_ ?_⟩
  · intro i hi L hk
    refine Tail2.var_fitsK ?_
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hk]
  · rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact h

theorem FSubH.of_forall {Γ : Ctx2} {m : Nat} {r : Row2} :
    ∀ {gs : List (Label × Sig2)}, (∀ q ∈ gs, ∃ c₁, (q.1, c₁) ∈ r.fields ∧ SubH Γ m c₁ q.2) →
      FSubH Γ m r gs
  | [], _ => .nil
  | (l, c) :: gs, h =>
      let ⟨_, h₁, h₂⟩ := h (l, c) (by simp)
      .cons h₁ h₂ (FSubH.of_forall (fun q hq => h q (by simp [hq])))

/-! ## W5: removal -/

theorem Sig2.removePath_sub {Γ : Ctx2} : ∀ (p : List Label) (s s' : Sig2),
    s.removePath p = some s' → Sub2 Γ s s'
  | [l], .str r, s', h => by
      simp only [Sig2.removePath] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        refine Sub2.str_of_subset (fun q hq => ?_) (Or.inr (by simp [Row2.ofFlat_tailVar]))
        simp only [Row2.ofFlat_fields, List.mem_filter] at hq
        exact hq.1
      · simp at h
  | l :: k :: p, .str r, s', h => by
      simp only [Sig2.removePath] at h
      split at h
      · rename_i c hc
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨m, hm⟩ := Sig2.removePath_sub (Γ := Γ) (k :: p) c c' hc'
        refine ⟨m + 1, .str ?_ (Or.inr (by simp [Row2.ofFlat_tailVar]))⟩
        rw [Row2.ofFlat_fields]
        refine FSubH.of_forall fun q hq => ?_
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        by_cases e : q₀.1 = l
        · simp only [e, ite_true]
          exact ⟨c, List.mem_of_lookup hc, hm⟩
        · simp only [e, ite_false]
          exact ⟨q₀.2, hq₀, .refl⟩
      · simp at h
  | [], _, _, h | _ :: _, .val _, _, h | _ :: _, .typ _, _, h | _ :: _, .sig _, _, h
  | _ :: _, .rcomp _, _, h | _ :: _, .fct _ _ _, _, h => by simp [Sig2.removePath] at h

theorem Sig2.removePath_wf {Γ : Ctx2} : ∀ (p : List Label) (s s' : Sig2),
    s.WF Γ → s.removePath p = some s' → s'.WF Γ
  | [l], .str r, s', hw, h => by
      simp only [Sig2.removePath] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        obtain ⟨⟨hnd, hb⟩, hlk, hrw⟩ := hw
        have hlab : (Row2.ofFlat (r.fields.filter (·.1 ≠ l)) r.tailVar).labels.Sublist r.labels := by
          rw [Row2.labels_ofFlat]; exact List.filter_sublist.map _
        refine ⟨⟨hlab.nodup hnd, fun h' => hb (hlab.subset h')⟩, ?_, ?_⟩
        · intro j hj
          rw [Row2.ofFlat_tailVar] at hj
          exact (hlk j hj).mono (fun l' hl' => hlab.subset hl')
        · exact Row2.WF_ofFlat _ _ (fun q hq =>
            Row2.WF_of_fields hrw q (List.mem_filter.mp hq).1)
      · simp at h
  | l :: k :: p, .str r, s', hw, h => by
      simp only [Sig2.removePath] at h
      split at h
      · rename_i c hc
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨hnd, hb⟩, hlk, hrw⟩ := hw
        have hcw := Sig2.removePath_wf (k :: p) c c'
          (Row2.WF_of_fields hrw _ (List.mem_of_lookup hc)) hc'
        have hlab : (Row2.ofFlat (r.fields.map fun q => if q.1 = l then (l, c') else q)
            r.tailVar).labels = r.labels := by
          rw [Row2.labels_ofFlat, List.map_map, Row2.labels]
          congr 1; funext q; by_cases e : q.1 = l <;> simp [e]
        refine ⟨⟨hlab ▸ hnd, hlab ▸ hb⟩, ?_, ?_⟩
        · intro j hj
          rw [Row2.ofFlat_tailVar] at hj
          rw [hlab]; exact hlk j hj
        · refine Row2.WF_ofFlat _ _ (fun q hq => ?_)
          obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
          by_cases e : q₀.1 = l
          · simp only [e, ite_true]; exact hcw
          · simp only [e, ite_false]; exact Row2.WF_of_fields hrw q₀ hq₀
      · simp at h
  | [], _, _, _, h | _ :: _, .val _, _, _, h | _ :: _, .typ _, _, _, h | _ :: _, .sig _, _, _, h
  | _ :: _, .rcomp _, _, _, h | _ :: _, .fct _ _ _, _, _, h => by simp [Sig2.removePath] at h

theorem Sig2.removePath_wk {Γ : Ctx2} : ∀ (p : List Label) (s s' : Sig2),
    s.WK Γ → s.removePath p = some s' → s'.WK Γ
  | [l], .str r, s', hw, h => by
      simp only [Sig2.removePath] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        have hr := (Row2.WK_iff r Γ).mp hw
        exact Row2.wk_rebuild (fun q hq => hr.1 q (List.mem_filter.mp hq).1) hw
      · simp at h
  | l :: k :: p, .str r, s', hw, h => by
      simp only [Sig2.removePath] at h
      split at h
      · rename_i c hc
        obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp h
        have hr := (Row2.WK_iff r Γ).mp hw
        have hcw := Sig2.removePath_wk (k :: p) c c' (hr.1 _ (List.mem_of_lookup hc)) hc'
        refine Row2.wk_rebuild (fun q hq => ?_) hw
        obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        by_cases e : q₀.1 = l
        · simp only [e, ite_true]; exact hcw
        · simp only [e, ite_false]; exact hr.1 q₀ hq₀
      · simp at h
  | [], _, _, _, h | _ :: _, .val _, _, _, h | _ :: _, .typ _, _, _, h | _ :: _, .sig _, _, _, h
  | _ :: _, .rcomp _, _, _, h | _ :: _, .fct _ _ _, _, _, h => by simp [Sig2.removePath] at h

/-- **W5 (removal):** `S − p` is a well-formed supertype of S. -/
theorem ASig2.remove_sub {Γ : Ctx2} {x y : ASig2} (p : List Label) (hk : x.WK Γ)
    (hx : x.WF Γ) (h : x.remove p = some y) : y.WF Γ ∧ ASub2 Γ x y := by
  obtain ⟨ks, s⟩ := x
  simp only [ASig2.remove, Option.bind_eq_some_iff] at h
  obtain ⟨s', hs', h⟩ := h
  obtain ⟨-, hw, he⟩ := ASig2.close_spec (Sig2.removePath_wk p s s' hk hs')
    (Sig2.removePath_wf p s s' hx.2 hs') h
  exact ⟨hw, ASub2.trans (ASub2.of_body (Sig2.removePath_sub p s s' hs')) he.1⟩

/-! ## W5: difference -/

/-- **W5 (difference):** `S₁ \\ S₂` is a well-formed supertype of S₁. -/
theorem ASig2.diff_sub {Γ : Ctx2} {x y z : ASig2} (hk : x.WK Γ) (hx : x.WF Γ)
    (h : x.diff y = some z) : z.WF Γ ∧ ASub2 Γ x z := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.diff, reduceCtorEq, Option.bind_eq_some_iff] at h
  rename_i r₁ r₂
  obtain ⟨t, ht, h⟩ := h
  -- the tail is r₁'s or none
  have htl : t = none ∨ t = r₁.tailVar := by
    split at ht
    · simp at ht; exact Or.inr ht.symm
    · split at ht
      · simp at ht; exact Or.inl ht.symm
      · simp at ht
  obtain ⟨-, ⟨⟨hnd, hb⟩, hlk, hrw⟩⟩ := hx
  have hlab : (Row2.ofFlat (r₁.fields.filter (·.1 ∉ r₂.labels)) t).labels.Sublist r₁.labels := by
    rw [Row2.labels_ofFlat]; exact List.filter_sublist.map _
  have hw : (Sig2.str (Row2.ofFlat (r₁.fields.filter (·.1 ∉ r₂.labels)) t)).WF (ks₁ ++ Γ) := by
    refine ⟨⟨hlab.nodup hnd, fun h' => hb (hlab.subset h')⟩, ?_, ?_⟩
    · intro j hj
      rw [Row2.ofFlat_tailVar] at hj
      rcases htl with rfl | rfl
      · simp at hj
      · exact (hlk j hj).mono (fun l' hl' => hlab.subset hl')
    · exact Row2.WF_ofFlat _ _ (fun q hq => Row2.WF_of_fields hrw q (List.mem_filter.mp hq).1)
  have hkb : (Sig2.str (Row2.ofFlat (r₁.fields.filter (·.1 ∉ r₂.labels)) t)).WK (ks₁ ++ Γ) := by
    have hr := (Row2.WK_iff r₁ _).mp hk
    show Row2.WK _ _
    rw [Row2.WK_iff, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
    refine ⟨fun q hq => hr.1 q (List.mem_filter.mp hq).1, fun j hj => ?_⟩
    rcases htl with rfl | rfl
    · simp at hj
    · exact hr.2 j hj
  obtain ⟨-, hzw, he⟩ := ASig2.close_spec hkb hw h
  refine ⟨hzw, ASub2.trans (ASub2.of_body (Sub2.str_of_subset (fun q hq => ?_) ?_)) he.1⟩
  · simp only [Row2.ofFlat_fields, List.mem_filter] at hq; exact hq.1
  · rcases htl with rfl | rfl
    · exact Or.inl (by simp [Row2.ofFlat_tailVar])
    · exact Or.inr (by simp [Row2.ofFlat_tailVar])

/-! ## W5: extension and override -/

/-- Related bodies under a renaming that maps the right prefix into the left one (keeping
kinds) and the outer context to itself. -/
theorem ASub2.of_ren {Γ : Ctx2} {ks ks' : List Kind2} {s s' : Sig2} (f : Nat → Nat)
    (hk : ∀ i (hi : i < ks'.length), (ks ++ Γ)[f i]? = some ks'[i])
    (ho : ∀ i, ks'.length ≤ i → f i = i - ks'.length + ks.length)
    (h : Sub2 (ks ++ Γ) s (s'.rename f)) : ASub2 Γ (.ex ks s) (.ex ks' s') := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, .ex (fun i => .var (f i)) (fun i => .var (f i)) ?_ ?_⟩
  · intro i hi L hkL
    exact Tail2.var_fitsK (by rw [hk i hi, hkL])
  · have e : (Subst2.inst ks'.length ks.length (fun i => .var (f i)) (fun i => .var (f i))).Eqv
        (Subst2.ofRen f) := by
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      · simp only [Subst2.inst, Subst2.ofRen]
        split
        · rfl
        · rw [ho i (by omega)]
    rw [Sig2.subst_ext e, ← Sig2.rename_eq_subst]; exact h

theorem Sig2.Rooted_widen {i : Nat} {a r : Row2} (h : (Sig2.str a).Rooted i)
    (ht : a.tailVar = some i → r.tailVar = some i) (hf : ∀ p ∈ a.fields, p ∈ r.fields) :
    (Sig2.str r).Rooted i := by
  rcases h with h | h
  · exact Or.inl (ht h)
  · obtain ⟨p, hp, hr⟩ := Row2.mem_of_RootedIn h
    exact Or.inr (Row2.RootedIn_of_mem (hf p hp) hr)

/-- The left operand, renamed into the combined context, is well-formed there. -/
theorem ASig2.left_wf {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ : Row2}
    (h : (Sig2.str r₁).WF (ks₁ ++ Γ)) :
    (Sig2.str (ASig2.left ks₂.length r₁)).WF (ks₂ ++ ks₁ ++ Γ) := by
  have := Sig2.WF_rename (Ctx2.RenOk.shift (ks₁ ++ Γ) ks₂) (.str r₁) h
  rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.left, ASig2.right] using this

theorem ASig2.right_wf {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₂ : Row2}
    (h : (Sig2.str r₂).WF (ks₂ ++ Γ)) :
    (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).WF (ks₂ ++ ks₁ ++ Γ) := by
  have := Sig2.WF_rename ((Ctx2.RenOk.shift Γ ks₁).lift ks₂) (.str r₂) h
  rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.left, ASig2.right] using this

theorem ASig2.left_wk {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ : Row2}
    (h : (Sig2.str r₁).WK (ks₁ ++ Γ)) :
    (Sig2.str (ASig2.left ks₂.length r₁)).WK (ks₂ ++ ks₁ ++ Γ) := by
  have := Sig2.WK_rename (Ctx2.RenOk.shift (ks₁ ++ Γ) ks₂) (.str r₁) h
  rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.left, ASig2.right] using this

theorem ASig2.right_wk {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₂ : Row2}
    (h : (Sig2.str r₂).WK (ks₂ ++ Γ)) :
    (Sig2.str (ASig2.right ks₁.length ks₂.length r₂)).WK (ks₂ ++ ks₁ ++ Γ) := by
  have := Sig2.WK_rename ((Ctx2.RenOk.shift Γ ks₁).lift ks₂) (.str r₂) h
  rw [List.append_assoc]; simpa only [Sig2.rename, ASig2.left, ASig2.right] using this

theorem ASig2.left_kinds {Γ : Ctx2} (ks₁ ks₂ : List Kind2) :
    ∀ i (hi : i < ks₁.length), ((ks₂ ++ ks₁) ++ Γ)[i + ks₂.length]? = some ks₁[i] := by
  intro i hi
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem ASig2.right_kinds {Γ : Ctx2} (ks₁ ks₂ : List Kind2) :
    ∀ i (hi : i < ks₂.length), ((ks₂ ++ ks₁) ++ Γ)[Ren.lift (· + ks₁.length) ks₂.length i]? =
      some ks₂[i] := by
  intro i hi
  simp only [Ren.lift, hi, ite_true]
  rw [List.append_assoc, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

/-- **W5 (extension):** `S₁ + S₂` is well-formed and a subtype of both operands. -/
theorem ASig2.ext_sub {Γ : Ctx2} {x y z : ASig2} (hx : x.WF Γ) (hy : y.WF Γ)
    (h : ASig2.ext Γ x y = some z) : z.WF Γ ∧ ASub2 Γ z x ∧ ASub2 Γ z y := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.ext, reduceCtorEq] at h
  rename_i r₁ r₂
  obtain ⟨hr₁, hw₁⟩ := hx
  obtain ⟨hr₂, hw₂⟩ := hy
  have wa := ASig2.left_wf (ks₂ := ks₂) hw₁
  have wb := ASig2.right_wf (ks₁ := ks₁) hw₂
  have la : (ASig2.left ks₂.length r₁).labels = r₁.labels := Row2.rename_labels _ _
  have lb : (ASig2.right ks₁.length ks₂.length r₂).labels = r₂.labels := Row2.rename_labels _ _
  have ea : (Sig2.str r₁).rename (· + ks₂.length) = .str (ASig2.left ks₂.length r₁) := rfl
  have eb : (Sig2.str r₂).rename (Ren.lift (· + ks₁.length) ks₂.length) =
      .str (ASig2.right ks₁.length ks₂.length r₂) := rfl
  generalize ASig2.left ks₂.length r₁ = a at h wa la ea
  generalize ASig2.right ks₁.length ks₂.length r₂ = b at h wb lb eb
  obtain ⟨⟨nda, ba⟩, lka, fwa⟩ := wa
  obtain ⟨⟨ndb, bb⟩, lkb, fwb⟩ := wb
  split at h
  · rename_i hd
    have hdis : ∀ l ∈ r₁.labels, l ∉ r₂.labels := fun l hl => by
      simpa using List.all_eq_true.mp hd l hl
    -- the result, for whichever tail
    have main : ∀ t : Option Nat, (∀ j, t = some j → Ctx2.Lacks (ks₂ ++ ks₁ ++ Γ) j (a.labels ++ b.labels)) →
        (a.tailVar = none ∨ a.tailVar = t) → (b.tailVar = none ∨ b.tailVar = t) →
        (∀ i, a.tailVar = some i → t = some i) → (∀ i, b.tailVar = some i → t = some i) →
        (ASig2.ex (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ b.fields) t))).WF Γ ∧
        ASub2 Γ (.ex (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ b.fields) t))) (.ex ks₁ (.str r₁)) ∧
        ASub2 Γ (.ex (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ b.fields) t))) (.ex ks₂ (.str r₂)) := by
      intro t hlk ta tb ia ib
      have hlab : (Row2.ofFlat (a.fields ++ b.fields) t).labels = a.labels ++ b.labels := by
        rw [Row2.labels_ofFlat, List.map_append]; rfl
      have hsa : ∀ p ∈ a.fields, p ∈ (Row2.ofFlat (a.fields ++ b.fields) t).fields := by
        intro p hp; rw [Row2.ofFlat_fields]; exact List.mem_append_left _ hp
      have hsb : ∀ p ∈ b.fields, p ∈ (Row2.ofFlat (a.fields ++ b.fields) t).fields := by
        intro p hp; rw [Row2.ofFlat_fields]; exact List.mem_append_right _ hp
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · -- rooting
        intro i hi hrow
        simp only [List.length_append] at hi
        by_cases hi₂ : i < ks₂.length
        · have hk : (ks₂ ++ ks₁)[i] = ks₂[i] := List.getElem_append_left hi₂
          have := Sig2.Rooted_rename (Ren.lift (· + ks₁.length) ks₂.length) i _
            (hr₂ i hi₂ (hk ▸ hrow))
          rw [eb] at this
          simp only [Ren.lift, hi₂, ite_true] at this
          exact Sig2.Rooted_widen this (fun h' => ib i h' ▸ Row2.ofFlat_tailVar _ _) hsb
        · have hi₁ : i - ks₂.length < ks₁.length := by omega
          have hk : (ks₂ ++ ks₁)[i] = ks₁[i - ks₂.length] :=
            List.getElem_append_right (by omega)
          have := Sig2.Rooted_rename (· + ks₂.length) _ _ (hr₁ _ hi₁ (hk ▸ hrow))
          rw [ea] at this
          simp only [show i - ks₂.length + ks₂.length = i by omega] at this
          exact Sig2.Rooted_widen this (fun h' => ia i h' ▸ Row2.ofFlat_tailVar _ _) hsa
      · refine ⟨⟨?_, ?_⟩, ?_, Row2.WF_ofFlat _ _ (fun p hp => ?_)⟩
        · rw [hlab, List.nodup_append]
          exact ⟨nda, ndb, fun x hx y hy e => hdis x (la ▸ hx) (lb ▸ e ▸ hy)⟩
        · rw [hlab, List.mem_append]
          rintro (h' | h')
          · exact ba h'
          · exact bb h'
        · intro j hj; rw [Row2.ofFlat_tailVar] at hj; rw [hlab]; exact hlk j hj
        · rcases List.mem_append.mp hp with hp | hp
          · exact Row2.WF_of_fields fwa p hp
          · exact Row2.WF_of_fields fwb p hp
      · refine ASub2.of_ren (· + ks₂.length) (ASig2.left_kinds ks₁ ks₂) (fun i _ => by
          simp only [List.length_append]; omega) ?_
        rw [ea]
        exact Sub2.str_of_subset hsa (by
          rcases ta with ta | ta
          · exact Or.inl ta
          · exact Or.inr (by rw [ta, Row2.ofFlat_tailVar]))
      · refine ASub2.of_ren (Ren.lift (· + ks₁.length) ks₂.length) (ASig2.right_kinds ks₁ ks₂)
          (fun i hi => by simp only [Ren.lift, List.length_append]; split <;> omega) ?_
        rw [eb]
        exact Sub2.str_of_subset hsb (by
          rcases tb with tb | tb
          · exact Or.inl tb
          · exact Or.inr (by rw [tb, Row2.ofFlat_tailVar]))
    split at h
    · simp only [Option.some.injEq] at h; subst h
      rename_i ha' hb'
      exact main none (fun j hj => by simp at hj) (Or.inl ha') (Or.inl hb')
        (fun i h' => by simp [ha'] at h') (fun i h' => by simp [hb'] at h')
    · rename_i t ha' hb'
      split at h
      · rename_i hl
        simp only [Option.some.injEq] at h; subst h
        refine main (some t) (fun j hj => ?_) (Or.inr ha') (Or.inl hb')
          (fun i h' => by rw [ha'] at h'; exact h') (fun i h' => by simp [hb'] at h')
        cases hj
        exact (lka t ha').append (lb ▸ Ctx2.lacksB_sound hl)
      · simp at h
    · rename_i t ha' hb'
      split at h
      · rename_i hl
        simp only [Option.some.injEq] at h; subst h
        refine main (some t) (fun j hj => ?_) (Or.inl ha') (Or.inr hb')
          (fun i h' => by simp [ha'] at h') (fun i h' => by rw [hb'] at h'; exact h')
        cases hj
        exact (la ▸ Ctx2.lacksB_sound hl).append (lkb t hb')
      · simp at h
    · simp at h
  · simp at h

/-- **W5 (override):** `S₁ // S₂` is well-formed and a subtype of its left operand. -/
theorem ASig2.override_sub {Γ : Ctx2} {x y z : ASig2} (hkx : x.WK Γ) (hky : y.WK Γ)
    (hx : x.WF Γ) (hy : y.WF Γ)
    (h : ASig2.override Γ x y = some z) : z.WF Γ ∧ ASub2 Γ z x := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.override, ASig2.overrideWith, reduceCtorEq] at h
  rename_i r₁ r₂
  obtain ⟨-, hw₁⟩ := hx
  obtain ⟨-, hw₂⟩ := hy
  have wa := ASig2.left_wf (ks₂ := ks₂) hw₁
  have wb := ASig2.right_wf (ks₁ := ks₁) hw₂
  have ka := (Row2.WK_iff _ _).mp (ASig2.left_wk (ks₂ := ks₂) hkx)
  have kb := (Row2.WK_iff _ _).mp (ASig2.right_wk (ks₁ := ks₁) hky)
  have la : (ASig2.left ks₂.length r₁).labels = r₁.labels := Row2.rename_labels _ _
  have ea : (Sig2.str r₁).rename (· + ks₂.length) = .str (ASig2.left ks₂.length r₁) := rfl
  generalize ASig2.left ks₂.length r₁ = a at h wa la ea ka
  generalize ASig2.right ks₁.length ks₂.length r₂ = b at h wb kb
  obtain ⟨⟨nda, ba⟩, lka, fwa⟩ := wa
  obtain ⟨⟨ndb, bb⟩, lkb, fwb⟩ := wb
  have exl : ((b.fields.filter (·.1 ∉ r₁.labels)).map Prod.fst).Sublist b.labels :=
    List.filter_sublist.map _
  generalize hex : b.fields.filter (·.1 ∉ r₁.labels) = extra at h exl
  have main : ∀ t : Option Nat,
      (∀ j, t = some j → Ctx2.Lacks (ks₂ ++ ks₁ ++ Γ) j (a.labels ++ extra.map Prod.fst)) →
      (a.tailVar = none ∨ a.tailVar = t) →
      (∀ j, t = some j → ∃ L, (ks₂ ++ ks₁ ++ Γ)[j]? = some (.row L)) →
      ASig2.close (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ extra) t)) = some z →
      z.WF Γ ∧ ASub2 Γ z (.ex ks₁ (.str r₁)) := by
    intro t hlk ta tk hc
    have hlab : (Row2.ofFlat (a.fields ++ extra) t).labels = a.labels ++ extra.map Prod.fst := by
      rw [Row2.labels_ofFlat, List.map_append]; rfl
    have hkb : (Sig2.str (Row2.ofFlat (a.fields ++ extra) t)).WK (ks₂ ++ ks₁ ++ Γ) := by
      show Row2.WK _ _
      rw [Row2.WK_iff, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
      refine ⟨fun p hp => ?_, tk⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact ka.1 p hp
      · rw [← hex] at hp; exact kb.1 p (List.mem_filter.mp hp).1
    suffices hs : (Sig2.str (Row2.ofFlat (a.fields ++ extra) t)).WF (ks₂ ++ ks₁ ++ Γ) ∧
        ASub2 Γ (.ex (ks₂ ++ ks₁) (.str (Row2.ofFlat (a.fields ++ extra) t)))
          (.ex ks₁ (.str r₁)) by
      obtain ⟨-, hzw, he⟩ := ASig2.close_spec (Γ := Γ) hkb hs.1 hc
      exact ⟨hzw, ASub2.trans he.2 hs.2⟩
    refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_, Row2.WF_ofFlat _ _ (fun p hp => ?_)⟩
      · rw [hlab, List.nodup_append]
        refine ⟨nda, exl.nodup ndb, fun x hx y hy e => ?_⟩
        subst e
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        rw [← hex] at hq
        exact (by simpa using (List.mem_filter.mp hq).2 : q.1 ∉ r₁.labels) (la ▸ hx)
      · rw [hlab, List.mem_append]
        rintro (h' | h')
        · exact ba h'
        · exact bb (exl.subset h')
      · intro j hj; rw [Row2.ofFlat_tailVar] at hj; rw [hlab]; exact hlk j hj
      · rcases List.mem_append.mp hp with hp | hp
        · exact Row2.WF_of_fields fwa p hp
        · rw [← hex] at hp
          exact Row2.WF_of_fields fwb p (List.mem_filter.mp hp).1
    · refine ASub2.of_ren (· + ks₂.length) (ASig2.left_kinds ks₁ ks₂) (fun i _ => by
        simp only [List.length_append]; omega) ?_
      rw [ea]
      refine Sub2.str_of_subset (fun p hp => ?_) ?_
      · rw [Row2.ofFlat_fields]; exact List.mem_append_left _ hp
      · rcases ta with ta | ta
        · exact Or.inl ta
        · exact Or.inr (by rw [ta, Row2.ofFlat_tailVar])
  split at h
  · rename_i ha' hb'
    exact main none (fun j hj => by simp at hj) (Or.inl ha') (fun j hj => by simp at hj) h
  · rename_i t ha' hb'
    split at h
    · rename_i hl
      refine main (some t) (fun j hj => ?_) (Or.inr ha') (fun j hj => ?_) h
      · cases hj
        exact (lka t ha').append (Ctx2.lacksB_sound hl)
      · cases hj; exact ka.2 t ha'
    · simp at h
  · rename_i t ha' hb'
    split at h
    · rename_i hl
      refine main (some t) (fun j hj => ?_) (Or.inl ha') (fun j hj => ?_) h
      · cases hj
        exact (la ▸ Ctx2.lacksB_sound hl).append ((lkb t hb').mono (fun l hl' => exl.subset hl'))
      · cases hj; exact kb.2 t hb'
    · simp at h
  · simp at h

end RowModules
