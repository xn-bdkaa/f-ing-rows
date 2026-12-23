import RowModules.Match2

/-!
# M2: completeness of matching for the exact rule, on first-order targets

    If Σ ≤ Σ'[τ̄, r̄] with r̄ the exact remainders, and Γ ⊢ P[r̄/ρ̄], then matching succeeds.

**Fragment.** The target Σ' is *first-order* (`Sig2.FO`: values, type components and records;
no functors, `[= Ξ]` or row components), the source is well-formed, and the remainder fields
substituted into the target are copies of the source's fields where they land
(`Sig2.CopyOK`). The last condition holds by construction at a row's root, and so whenever each
row variable occurs once in the target (its root): the usual shape of a functor domain, which is
what application matches. `CopyOK_of_linear` discharges it for that case.

Why the fragment. When a row variable occurs twice, the second occurrence compares two parts of
the *source* with each other, possibly functors, and completeness there is D8's (M4), which the
spec leaves tested, not proved. Functor components in the target are the same. Layer 1's
`MatchGen` is complete for all well-formed signatures because without rows these comparisons
do not arise.
-/

namespace RowModules

/-! ## The fragment -/

mutual
  /-- First-order: values, type components and records of them. -/
  def Sig2.FO : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .str r => r.FO
    | _ => False
  def Row2.FO : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.FO ∧ r.FO
    | .tail t => t.FO
  def Tail2.FO : Tail2 → Prop
    | .var _ => True
    | .nest r => r.FO
end

mutual
  /-- Record nesting depth. -/
  def Sig2.depth : Sig2 → Nat
    | .str r => r.depth + 1
    | _ => 0
  def Row2.depth : Row2 → Nat
    | .nil => 0
    | .cons _ s r => max s.depth r.depth
    | .tail t => t.depth
  def Tail2.depth : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.depth
end

mutual
  /-- The fields that `σ` substitutes for a tail of the target are fields of the source record at
  the same place. `s` is the source, the target is the structural argument. -/
  def Sig2.CopyOK (σ : Subst2) (s : Sig2) : Sig2 → Prop
    | .str rt => match s with
      | .str rs => Row2.CopyOK σ rs rt ∧
          ∀ j, rt.tailVar = some j → ∀ p ∈ (σ.row j).fields, p ∈ rs.fields
      | _ => True
    | _ => True
  termination_by t => sizeOf t
  def Row2.CopyOK (σ : Subst2) (rs : Row2) : Row2 → Prop
    | .nil => True
    | .cons l c r => (∀ c₁, rs.lookup l = some c₁ → c₁.CopyOK σ c) ∧ Row2.CopyOK σ rs r
    | .tail t => t.CopyOK σ rs
  termination_by r => sizeOf r
  def Tail2.CopyOK (σ : Subst2) (rs : Row2) : Tail2 → Prop
    | .var _ => True
    | .nest r => Row2.CopyOK σ rs r
  termination_by t => sizeOf t
end

/-! ## Lookup on rows with distinct labels -/

theorem List.lookup_of_mem_nodup {β} {xs : List (Label × β)} {l : Label} {v : β}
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

theorem Row2.lookup_of_mem {r : Row2} {l : Label} {v : Sig2} (hnd : r.labels.Nodup)
    (hm : (l, v) ∈ r.fields) : r.lookup l = some v :=
  List.lookup_of_mem_nodup hnd hm

mutual
  theorem Row2.WF_of_mem {Γ : Ctx2} : ∀ {r : Row2} {l : Label} {c : Sig2}, r.WF Γ →
      (l, c) ∈ r.fields → c.WF Γ
    | .nil, _, _, _, hm => by simp [Row2.fields] at hm
    | .cons _ s r, _, _, hw, hm => by
        simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨-, rfl⟩ | hm
        · exact hw.1
        · exact Row2.WF_of_mem hw.2 hm
    | .tail t, _, _, hw, hm => Tail2.WF_of_mem hw hm
  theorem Tail2.WF_of_mem {Γ : Ctx2} : ∀ {t : Tail2} {l : Label} {c : Sig2}, t.WF Γ →
      (l, c) ∈ t.fields → c.WF Γ
    | .var _, _, _, _, hm => by simp [Tail2.fields] at hm
    | .nest r, _, _, hw, hm => Row2.WF_of_mem hw hm
end

/-! ## Completeness of the decidable checks -/

theorem Ctx2.lacksB_complete {Γ : Ctx2} {k : Nat} {L : List Label} (h : Γ.Lacks k L) :
    Γ.lacksB k L = true := by
  obtain ⟨L', hk, hsub⟩ := h
  simp only [Ctx2.lacksB, hk]
  exact List.all_eq_true.mpr fun l hl => by simpa using hsub l hl

theorem Tail2.fitsB_complete {Γ : Ctx2} {t : Tail2} {L : List Label} (h : t.Fits Γ L) :
    t.fitsB Γ L = true := by
  obtain ⟨hnd, hb, hdis, htl⟩ := h
  simp only [Tail2.fitsB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hnd, hb⟩, List.all_eq_true.mpr fun l hl => by simpa using hdis l hl⟩, ?_⟩
  cases hk : t.tailVar with
  | none => rfl
  | some k =>
      simp only [Bool.and_eq_true]
      exact ⟨Ctx2.lacksB_complete (htl k hk).1, Ctx2.lacksB_complete (htl k hk).2⟩

theorem Tail2.fitsKB_complete {Γ : Ctx2} {t : Tail2} {K : RowK} (h : t.FitsK Γ K) :
    t.fitsKB Γ K = true := by
  simp only [Tail2.fitsKB, Bool.and_eq_true]
  exact ⟨Tail2.fitsB_complete h.1, (Tail2.lvLeB_iff _).mpr h.2⟩

theorem witLacksB_complete {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2}
    (h : WitLacks Γ ks rs) : witLacksB Γ ks rs = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => rfl
  | row L => exact Tail2.fitsB_complete (h i hi' L hk)

theorem witFitsB_complete {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2}
    (h : WitFits Γ ks rs) : witFitsB Γ ks rs = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => rfl
  | row L => exact Tail2.fitsKB_complete (h i hi' L hk)

theorem Row2.tailLeB_complete {r₁ r₂ : Row2} (h : r₁.TailLe r₂) : r₁.tailLeB r₂ = true := by
  simp only [Row2.tailLeB, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq]
  exact h

/-! ## Completeness of the checker on first-order targets -/

theorem subA_refl (sv : Solver) {f : Nat} (hf : 0 < f) (Γ : Ctx2) (s : Sig2) :
    subA sv f Γ s s = true := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  unfold subA; simp

/-- A sublist of related fields is related. -/
theorem FSubH.of_all' {Γ : Ctx2} {m : Nat} {rs : Row2} {fs : List (Label × Sig2)}
    (g : FSubH Γ m rs fs) : ∀ {gs : List (Label × Sig2)}, (∀ p ∈ gs, p ∈ fs) → FSubH Γ m rs gs
  | [], _ => .nil
  | (l, c) :: gs, h =>
      let ⟨_, hm, h₁⟩ := FSubH.inv g (h (l, c) (by simp))
      .cons hm h₁ (FSubH.of_all' g (fun p hp => h p (by simp [hp])))

/-- Inverting `s ≤ {r}`: reflexivity, or a record with the fields. -/
theorem SubH.inv_str {Γ : Ctx2} {n : Nat} {s : Sig2} {r : Row2} (h : SubH Γ n s (.str r)) :
    s = .str r ∨ ∃ rs m, s = .str rs ∧ FSubH Γ m rs r.fields ∧ rs.TailLe r := by
  cases h with
  | refl => exact Or.inl rfl
  | str g ht => exact Or.inr ⟨_, _, rfl, g, ht⟩

mutual
  theorem subA_complete_FO (sv : Solver) (Γ Δ : Ctx2) (σ : Subst2) :
      ∀ (t s : Sig2) (f : Nat), t.FO → t.depth < f → s.WF Δ → s.CopyOK σ t →
        Sub2 Γ s (t.subst σ) → subA sv f Γ s (t.subst σ) = true
    | .val τ, s, f, _, hd, _, _, ⟨n, h⟩ => by
        simp only [Sig2.subst] at h ⊢
        cases h
        exact subA_refl sv (by simp [Sig2.depth] at hd; omega) Γ _
    | .typ τ, s, f, _, hd, _, _, ⟨n, h⟩ => by
        simp only [Sig2.subst] at h ⊢
        cases h
        exact subA_refl sv (by simp [Sig2.depth] at hd; omega) Γ _
    | .str rt, s, f, hfo, hd, hws, hc, ⟨n, h⟩ => by
        simp only [Sig2.subst] at h ⊢
        obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp [Sig2.depth] at hd; omega⟩
        rcases SubH.inv_str h with e | ⟨rs, m, rfl, g, ht⟩
        · subst e; simp [subA]
        · unfold subA
          by_cases e : Sig2.str rs = Sig2.str (rt.subst σ)
          · simp [e]
          · simp only [e, ite_false]
            simp only [Sig2.WF] at hws
            obtain ⟨hlab, -, hrw⟩ := hws
            simp only [Sig2.CopyOK] at hc
            obtain ⟨hcr, hcopy⟩ := hc
            have hd' : rt.depth < f := by simp [Sig2.depth] at hd; omega
            unfold recA
            simp only [Bool.and_eq_true]
            refine ⟨Row2.tailLeB_complete ht, List.all_eq_true.mpr ?_⟩
            rintro ⟨⟨l, c'⟩, hp⟩ -
            simp only
            rw [Row2.subst_fields] at hp
            rcases List.mem_append.mp hp with hp | hp
            · -- a named field of the target
              exact Row2.fields_complete_FO sv Γ Δ σ rs rt f hfo hd' hlab hrw hcr g hp
            · -- a field substituted for the tail: a copy of the source's field
              cases htv : rt.tailVar with
              | none => simp [htv] at hp
              | some j =>
                  simp only [htv] at hp
                  have hm := hcopy j htv _ hp
                  rw [Row2.lookup_of_mem hlab.1 hm]
                  exact subA_refl sv (by omega) Γ _
    | .sig _, _, _, hfo, _, _, _, _ => hfo.elim
    | .rcomp _, _, _, hfo, _, _, _, _ => hfo.elim
    | .fct _ _ _, _, _, hfo, _, _, _, _ => hfo.elim
  /-- The named fields of a first-order target row. -/
  theorem Row2.fields_complete_FO (sv : Solver) (Γ Δ : Ctx2) (σ : Subst2) (rs : Row2) :
      ∀ (rt : Row2) (f : Nat) {m : Nat} {l : Label} {c' : Sig2}, rt.FO → rt.depth < f →
        rs.LabelsOk → rs.WF Δ → Row2.CopyOK σ rs rt →
        FSubH Γ m rs (rt.subst σ).fields →
        (l, c') ∈ rt.fields.map (fun p => (p.1, p.2.subst σ)) →
        (match rs.lookup l with
          | some s₁ => subA sv f Γ s₁ c'
          | none => false) = true
    | .nil, _, _, _, _, _, _, _, _, _, _, hp => by simp [Row2.fields] at hp
    | .cons k c r, f, m, l, c', hfo, hd, hlab, hrw, hcr, g, hp => by
        rw [Row2.CopyOK] at hcr
        simp only [Row2.fields, List.map_cons, List.mem_cons, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | hp
        · -- the field itself
          have hmem : (l, c.subst σ) ∈ (Row2.cons l c r |>.subst σ).fields := by
            simp [Row2.subst, Row2.fields]
          obtain ⟨c₁, hm₁, h₁⟩ := FSubH.inv g hmem
          rw [Row2.lookup_of_mem hlab.1 hm₁]
          simp only [Row2.depth] at hd
          exact subA_complete_FO sv Γ Δ σ c c₁ f hfo.1 (by omega) (Row2.WF_of_mem hrw hm₁)
            (hcr.1 c₁ (Row2.lookup_of_mem hlab.1 hm₁)) ⟨m, h₁⟩
        · -- a later field: the same records, with the rest of the row
          have g' : FSubH Γ m rs (r.subst σ).fields := by
            refine FSubH.of_all' g (fun p hp' => ?_)
            simp only [Row2.subst, Row2.fields]
            exact List.mem_cons_of_mem _ hp'
          simp only [Row2.depth] at hd
          exact Row2.fields_complete_FO sv Γ Δ σ rs r f hfo.2 (by omega) hlab hrw hcr.2 g'
            (by simpa using hp)
    | .tail (.var _), _, _, _, _, _, _, _, _, _, _, hp => by
        simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), f, m, l, c', hfo, hd, hlab, hrw, hcr, g, hp => by
        have g' : FSubH Γ m rs (r.subst σ).fields := by
          refine FSubH.of_all' g (fun p hp' => ?_)
          simpa [Row2.subst, Tail2.subst, Row2.fields, Tail2.fields] using hp'
        exact Row2.fields_complete_FO sv Γ Δ σ rs r f (by simpa [Row2.FO, Tail2.FO] using hfo)
          (by simpa [Row2.depth, Tail2.depth] using hd) hlab hrw
          (by simpa [Row2.CopyOK, Tail2.CopyOK] using hcr) g' (by simpa [Row2.fields, Tail2.fields] using hp)
end

/-! ## Discharging `CopyOK` when each row variable occurs once -/

theorem List.mapM_option_spec {α β} (g : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM g = some ys →
      ys.length = xs.length ∧ ∀ k (hk : k < xs.length), ∃ hk' : k < ys.length, g xs[k] = some ys[k]
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, hy, ys', hys', rfl⟩ := h
      obtain ⟨hl, hk⟩ := List.mapM_option_spec g xs ys' hys'
      refine ⟨by simp [hl], fun k hk' => ?_⟩
      cases k with
      | zero => exact ⟨by simp, hy⟩
      | succ k =>
          obtain ⟨h1, h2⟩ := hk k (by simpa using hk')
          exact ⟨by simpa using h1, by simpa using h2⟩

/-- The row witnesses `wits` returns are the exact remainders. -/
theorem wits_rows {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : wits ks src tgt = some (ts, rs)) :
    ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit src tgt i = some (rs i) := by
  intro i hi L hk
  simp only [wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨tsL, -, rsL, hrs, -, rfl⟩ := h
  obtain ⟨-, hspec⟩ := List.mapM_option_spec _ _ _ hrs
  obtain ⟨hk', hg⟩ := hspec i (by simpa using hi)
  simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at hg
  rw [hg]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']

theorem pathMin_mem : ∀ {ps : List (List Label)} {p : List Label}, pathMin ps = some p → p ∈ ps
  | [], _, h => by simp [pathMin] at h
  | q :: qs, p, h => by
      simp only [pathMin, Option.some.injEq] at h
      subst h
      suffices ∀ (m : List Label), m ∈ q :: qs → ∀ (rest : List (List Label)),
          (∀ x ∈ rest, x ∈ q :: qs) →
          rest.foldl (fun m q => if pathLt q m then q else m) m ∈ q :: qs from
        this q (by simp) qs (fun x hx => by simp [hx])
      intro m hm rest hrest
      induction rest generalizing m with
      | nil => exact hm
      | cons x xs ih =>
          simp only [List.foldl_cons]
          refine ih _ ?_ (fun y hy => hrest y (by simp [hy]))
          split
          · exact hrest x (by simp)
          · exact hm

mutual
  /-- A path found by lookup is among the paths `pathsWhere` enumerates. -/
  theorem Sig2.mem_pathsWhere {P : Sig2 → Bool} : ∀ (p : List Label) (t u : Sig2),
      t.lookupPath p = some u → P u = true → p ∈ t.pathsWhere P
    | [], t, u, h, hp => by
        simp only [Sig2.lookupPath, Option.some.injEq] at h
        subst h
        cases t <;> simp [Sig2.pathsWhere, hp]
    | l :: q, .str r, u, h, hp => by
        simp only [Sig2.lookupPath] at h
        split at h
        · rename_i c hc
          have := Sig2.mem_pathsWhere q c u h hp
          simp only [Sig2.pathsWhere, List.mem_append]
          exact Or.inr (Row2.mem_pathsWhere r (List.mem_of_lookup hc) this)
        · simp at h
    | _ :: _, .val _, _, h, _ | _ :: _, .typ _, _, h, _ | _ :: _, .sig _, _, h, _
    | _ :: _, .rcomp _, _, h, _ | _ :: _, .fct _ _ _, _, h, _ => by simp [Sig2.lookupPath] at h
  theorem Row2.mem_pathsWhere {P : Sig2 → Bool} : ∀ (r : Row2) {l : Label} {c : Sig2}
      {q : List Label}, (l, c) ∈ r.fields → q ∈ c.pathsWhere P → (l :: q) ∈ r.pathsWhere P
    | .nil, _, _, _, hm, _ => by simp [Row2.fields] at hm
    | .cons k s r, l, c, q, hm, hq => by
        simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
        simp only [Row2.pathsWhere, List.mem_append, List.mem_map]
        rcases hm with ⟨rfl, rfl⟩ | hm
        · exact Or.inl ⟨q, hq, rfl⟩
        · exact Or.inr (Row2.mem_pathsWhere r hm hq)
    | .tail (.var _), _, _, _, hm, _ => by simp [Row2.fields, Tail2.fields] at hm
    | .tail (.nest r), _, _, _, hm, hq => by
        simp only [Row2.pathsWhere, Tail2.pathsWhere]
        exact Row2.mem_pathsWhere r (by simpa [Row2.fields, Tail2.fields] using hm) hq
end

mutual
  theorem Sig2.FO_no_comp {j : Nat} : ∀ t : Sig2, t.FO → t.pathsWhere (Sig2.isCompOf j) = []
    | .val _, _ => by simp [Sig2.pathsWhere, Sig2.isCompOf]
    | .typ _, _ => by simp [Sig2.pathsWhere, Sig2.isCompOf]
    | .str r, h => by simp [Sig2.pathsWhere, Sig2.isCompOf, Row2.FO_no_comp r h]
    | .sig _, h | .rcomp _, h | .fct _ _ _, h => h.elim
  theorem Row2.FO_no_comp {j : Nat} : ∀ r : Row2, r.FO → r.pathsWhere (Sig2.isCompOf j) = []
    | .nil, _ => rfl
    | .cons _ s r, h => by simp [Row2.pathsWhere, Sig2.FO_no_comp s h.1, Row2.FO_no_comp r h.2]
    | .tail (.var _), _ => rfl
    | .tail (.nest r), h => by
        simp only [Row2.pathsWhere, Tail2.pathsWhere]; exact Row2.FO_no_comp r h
end

/-- Each flexible row variable is the tail of at most one record of the target. -/
def Sig2.Linear (n : Nat) (t : Sig2) : Prop :=
  ∀ j < n, (t.pathsWhere (Sig2.isTailOf j)).length ≤ 1

theorem Row2.rem_fields {rs rt : Row2} {w : Tail2} (h : Row2.rem rs rt = some w) :
    ∀ p ∈ w.fields, p ∈ rs.fields := by
  unfold Row2.rem at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    intro p hp
    simp only [Tail2.fields, Row2.ofFlat_fields, List.mem_filter] at hp
    exact hp.1
  · simp at h

/-- Under linearity, the tail `..ρ_j` of a record of the target at path `p'` is at ρ_j's root,
where its witness was taken from the source. -/
theorem tail_witness_at {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hw : wits ks src tgt = some (ts, rs)) (hfo : tgt.FO) (hlin : tgt.Linear ks.length)
    {p' : List Label} {rt : Row2} {j : Nat} (hj : j < ks.length) {L : RowK}
    (hk : ks[j] = .row L) (ht : tgt.lookupPath p' = some (.str rt)) (htv : rt.tailVar = some j) :
    ∃ rs₀, src.lookupPath p' = some (.str rs₀) ∧ ∀ p ∈ (rs j).fields, p ∈ rs₀.fields := by
  have hrw := wits_rows hw j hj L hk
  unfold rowWit at hrw
  simp only [Sig2.rowRoot, Sig2.FO_no_comp tgt hfo, pathMin, Option.orElse_none,
    Option.bind_eq_bind, Option.bind_eq_some_iff] at hrw
  obtain ⟨p, hp, st, hst, ss, hss, hm⟩ := hrw
  -- p' is a tail path of j, and so is the root p; linearity makes them equal
  have hp'mem : p' ∈ tgt.pathsWhere (Sig2.isTailOf j) :=
    Sig2.mem_pathsWhere p' tgt _ ht (by simp [Sig2.isTailOf, htv])
  have hpmem : p ∈ tgt.pathsWhere (Sig2.isTailOf j) := pathMin_mem hp
  have hpp : p = p' := by
    have hlen := hlin j hj
    match hl : tgt.pathsWhere (Sig2.isTailOf j), hlen with
    | [x], _ => rw [hl] at hp'mem hpmem; simp at hp'mem hpmem; rw [hpmem, hp'mem]
    | [], _ => rw [hl] at hpmem; simp at hpmem
  subst hpp
  rw [ht] at hst
  cases hst
  cases ss with
  | str rs₀ => exact ⟨rs₀, hss, Row2.rem_fields hm⟩
  | _ => simp at hm

/-- The general copy condition from lookups. -/
def PathCopy (σ : Subst2) (n : Nat) (s t : Sig2) : Prop :=
  ∀ (p : List Label) (rt : Row2) (j : Nat), j < n → t.lookupPath p = some (.str rt) →
    rt.tailVar = some j → ∀ rs₀, s.lookupPath p = some (.str rs₀) →
      ∀ q ∈ (σ.row j).fields, q ∈ rs₀.fields

mutual
  theorem Sig2.CopyOK_of_path (σ : Subst2) (n : Nat) {Δ : Ctx2}
      (hσ : ∀ j, n ≤ j → (σ.row j).fields = []) :
      ∀ (t s : Sig2), t.FO → t.WF Δ → PathCopy σ n s t → s.CopyOK σ t
    | .val _, _, _, _, _ => by simp [Sig2.CopyOK]
    | .typ _, _, _, _, _ => by simp [Sig2.CopyOK]
    | .str rt, s, hfo, hwf, hpc => by
        cases s with
        | str rs =>
            rw [Sig2.CopyOK]
            obtain ⟨hlab, -, hrw⟩ := hwf
            refine ⟨Row2.CopyOK_of_path σ n hσ rt rs rt hfo hrw (fun _ h => h) hlab.1 hpc, ?_⟩
            intro j hj q hq
            by_cases hjn : j < n
            · exact hpc [] rt j hjn (by simp [Sig2.lookupPath]) hj rs
                (by simp [Sig2.lookupPath]) q hq
            · rw [hσ j (by omega)] at hq; simp at hq
        | _ => simp [Sig2.CopyOK]
    | .sig _, _, h, _, _ | .rcomp _, _, h, _, _ | .fct _ _ _, _, h, _, _ => h.elim
  theorem Row2.CopyOK_of_path (σ : Subst2) (n : Nat) {Δ : Ctx2}
      (hσ : ∀ j, n ≤ j → (σ.row j).fields = []) :
      ∀ (r rs rtop : Row2), r.FO → r.WF Δ → (∀ p ∈ r.fields, p ∈ rtop.fields) →
        rtop.labels.Nodup → PathCopy σ n (.str rs) (.str rtop) → Row2.CopyOK σ rs r
    | .nil, _, _, _, _, _, _, _ => by simp [Row2.CopyOK]
    | .cons l c r, rs, rtop, hfo, hwf, hsub, hnd, hpc => by
        rw [Row2.CopyOK]
        refine ⟨fun c₁ hc₁ => ?_, Row2.CopyOK_of_path σ n hσ r rs rtop hfo.2 hwf.2
          (fun p hp => hsub p (by simp [Row2.fields, hp])) hnd hpc⟩
        have hlc : rtop.lookup l = some c :=
          Row2.lookup_of_mem hnd (hsub (l, c) (by simp [Row2.fields]))
        refine Sig2.CopyOK_of_path σ n hσ c c₁ hfo.1 hwf.1 ?_
        intro p rt j hj ht htv rs₀ hs q hq
        exact hpc (l :: p) rt j hj (by simp [Sig2.lookupPath, hlc, ht]) htv rs₀
          (by simp [Sig2.lookupPath, hc₁, hs]) q hq
    | .tail (.var _), _, _, _, _, _, _, _ => by simp [Row2.CopyOK, Tail2.CopyOK]
    | .tail (.nest r), rs, rtop, hfo, hwf, hsub, hnd, hpc => by
        simp only [Row2.CopyOK, Tail2.CopyOK]
        exact Row2.CopyOK_of_path σ n hσ r rs rtop hfo hwf
          (fun p hp => hsub p (by simpa [Row2.fields, Tail2.fields] using hp)) hnd hpc
end

theorem wits_rows_ty {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : wits ks src tgt = some (ts, rs)) :
    ∀ i (hi : i < ks.length), ks[i] = .ty → rs i = .var 0 := by
  intro i hi hk
  simp only [wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨tsL, -, rsL, hrs, -, rfl⟩ := h
  obtain ⟨-, hspec⟩ := List.mapM_option_spec _ _ _ hrs
  obtain ⟨hk', hg⟩ := hspec i (by simpa using hi)
  simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk, Option.some.injEq] at hg
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', ← hg]

/-- **M2, completeness for the exact rule** (first-order, linear targets): if the argument is a
subtype of the domain instantiated with the exact-remainder witnesses, and they satisfy the
lacks constraints, then matching for application succeeds with them. -/
theorem matchApp_complete {sv : Solver} {f : Nat} {Γ Δ Δt : Ctx2} {s t : Sig2}
    {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hw : wits ks s t = some (ts, rs)) (hfo : t.FO) (hwt : t.WF Δt) (hlin : t.Linear ks.length)
    (hf : t.depth < f) (hs : s.WF Δ) (hfit : WitLacks Γ ks rs)
    (h : Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs))) :
    matchApp sv f Γ s ks t = some (ts, rs) := by
  let σ := Subst2.inst ks.length 0 ts rs
  have hσ : ∀ j, ks.length ≤ j → (σ.row j).fields = [] := by
    intro j hj
    simp [σ, Subst2.inst, show ¬ j < ks.length by omega, Tail2.fields]
  have hpc : PathCopy σ ks.length s t := by
    intro p rt j hj ht htv rs₀ hs' q hq
    have hrow : σ.row j = rs j := by simp [σ, Subst2.inst, hj]
    rw [hrow] at hq
    cases hk : ks[j] with
    | ty => rw [wits_rows_ty hw j hj hk] at hq; simp [Tail2.fields] at hq
    | row L =>
        obtain ⟨rs₀', hs₀, hsub⟩ := tail_witness_at hw hfo hlin hj hk ht htv
        rw [hs'] at hs₀
        cases hs₀
        exact hsub q hq
  have hc : s.CopyOK σ t := Sig2.CopyOK_of_path σ ks.length hσ t s hfo hwt hpc
  have hsub : subA sv f Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true :=
    subA_complete_FO sv Γ Δ σ t s f hfo hf hs hc h
  unfold matchApp
  simp [hw, witLacksB_complete hfit, hsub]

/-- **M2, exactness:** at the root, the target's labels together with the remainder's are exactly
the source's (no width subtyping inside ρ, C13). -/
theorem Row2.rem_exact {rs rt : Row2} {w : Tail2} (h : Row2.rem rs rt = some w) (l : Label) :
    (l ∈ rt.labels ∨ l ∈ w.labels) ↔ l ∈ rs.labels := by
  unfold Row2.rem at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    simp only [Tail2.labels, Tail2.fields, Row2.ofFlat_fields, List.mem_map, List.mem_filter]
    constructor
    · rintro (hl | ⟨p, ⟨hp, -⟩, rfl⟩)
      · simpa using List.all_eq_true.mp hall l hl
      · exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · intro hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      by_cases hin : p.1 ∈ rt.labels
      · exact Or.inl hin
      · exact Or.inr ⟨p, ⟨hp, by simpa using hin⟩, rfl⟩
  · simp at h

end RowModules
