import RowModules.ElabWF

/-!
# Completeness of elaboration for the rules (M1.3, step 4)

If the rules with exact subtyping give `C ⊢ M : Ξ`, the elaborator returns `Ξ` for all large
enough fuel. Assumed, as named hypotheses until step 3b proves them: the checker accepts exact
subtyping for all large fuel (`CheckerComplete`), and application through the matcher (a type
parameter not rooted in the domain) succeeds (`MatchAppUnrooted`). And `JoinFlexWF` (step 3).

## Fuel independence

Signatures do not use the fuel: only matching and coercions do.
-/

namespace RowModules

mutual
  theorem elabS2_fuel : ∀ (S : SigE2) (k : Ctx2) (n : List (Option String)) (e : Env2) (f : Nat),
      elabS2 ⟨k, n, e, f⟩ S = elabS2 ⟨k, n, e, 0⟩ S
    | .path _, _, _, _, _ => by simp only [elabS2]
    | .decls Ds _, k, n, e, f => by
        simp only [elabS2, Cx.tailIdx, Cx.rowIdx, elabDs2_fuel Ds k n e f]
    | .fct _ _ S₁ S₂, k, n, e, f => by
        simp only [elabS2, Cx.bind, Cx.push, elabS2_fuel S₁ _ _ _ f]
        split <;> try rfl
        simp only [elabS2_fuel S₂ _ _ _ f]
    | .ext S₁ S₂, k, n, e, f => by simp only [elabS2, elabS2_fuel S₁ k n e f, elabS2_fuel S₂ k n e f]
    | .remove S _, k, n, e, f => by simp only [elabS2, elabS2_fuel S k n e f]
    | .diff S₁ S₂, k, n, e, f => by simp only [elabS2, elabS2_fuel S₁ k n e f, elabS2_fuel S₂ k n e f]
    | .over S₁ S₂, k, n, e, f => by simp only [elabS2, elabS2_fuel S₁ k n e f, elabS2_fuel S₂ k n e f]
    | .with_ S Ds, k, n, e, f => by
        simp only [elabS2, elabS2_fuel S k n e f]
        split <;> try rfl
        simp only [elabDs2_fuel Ds k n e f]
    | .join S₁ S₂, k, n, e, f => by simp only [elabS2, elabS2_fuel S₁ k n e f, elabS2_fuel S₂ k n e f]
    | .whereRow S _ S', k, n, e, f => by
        simp only [elabS2, elabS2_fuel S k n e f, elabS2_fuel S' k n e f]
    | .whereType S _ _, k, n, e, f => by simp only [elabS2, elabS2_fuel S k n e f]
  theorem elabD2_fuel : ∀ (D : DeclE2) (k : Ctx2) (n : List (Option String)) (e : Env2) (f : Nat),
      elabD2 ⟨k, n, e, f⟩ D = elabD2 ⟨k, n, e, 0⟩ D
    | .val _ _, _, _, _, _ | .typ _, _, _, _, _ | .typEq _ _, _, _, _, _
    | .rowAbs _ _, _, _, _, _ => by simp only [elabD2]
    | .module _ S, k, n, e, f => by simp only [elabD2, elabS2_fuel S k n e f]
    | .sig _ S, k, n, e, f => by simp only [elabD2, elabS2_fuel S k n e f]
    | .include S, k, n, e, f => by simp only [elabD2, elabS2_fuel S k n e f]
    | .rowEq _ S, k, n, e, f => by simp only [elabD2, elabS2_fuel S k n e f]
  theorem elabDs2_fuel : ∀ (Ds : Decls2) (k : Ctx2) (n : List (Option String)) (e : Env2) (f : Nat)
      (ovr : Bool) (ks : List Kind2) (cur : Row2),
      elabDs2 ⟨k, n, e, f⟩ ovr ks cur Ds = elabDs2 ⟨k, n, e, 0⟩ ovr ks cur Ds
    | .nil, _, _, _, _, _, _, _ => by simp only [elabDs2]
    | .cons D Ds, k, n, e, f, ovr, ks, cur => by
        simp only [elabDs2, Cx.bind, Cx.push, elabD2_fuel D _ _ _ f]
        split <;> try rfl
        split <;> try rfl
        exact elabDs2_fuel Ds k n e f ovr _ _
end

/-! ## Records -/

/-- On a row with distinct labels and no reserved label, every field is found by access. -/
theorem Row2.access_of_mem {l : Label} {c : Sig2} : ∀ {r : Row2}, r.labels.Nodup →
    tailLabel ∉ r.labels → (l, c) ∈ r.fields → ∃ q, r.access l = some (q, c)
  | .nil, _, _, h => by simp [Row2.fields] at h
  | .cons k c' rest, hnd, hb, h => by
      simp only [Row2.labels, Row2.fields, List.map_cons, List.nodup_cons, List.mem_cons,
        not_or] at hnd hb h
      simp only [Row2.access]
      by_cases hk : k = l
      · subst hk
        rw [if_pos rfl]
        rcases h with h | h
        · simp only [Prod.mk.injEq] at h; rw [h.2]; exact ⟨_, rfl⟩
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hnd.1
      · rw [if_neg hk, if_neg (Ne.symm hb.1)]
        rcases h with h | h
        · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm hk
        · exact Row2.access_of_mem hnd.2 hb.2 h
  | .tail (.var _), _, _, h => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), hnd, hb, h => by
      have e : (Row2.tail (.nest r)).labels = r.labels := rfl
      rw [e] at hnd hb
      obtain ⟨q, hq⟩ := Row2.access_of_mem (r := r) hnd hb h
      exact ⟨tailLabel :: q, by simp [Row2.access, hq]⟩

/-- The flat view's tail variable is found by `tailAccess`. -/
theorem Row2.tailAccess_of {j : Nat} : ∀ {r : Row2}, tailLabel ∉ r.labels →
    r.tailVar = some j → ∃ q, r.tailAccess = some (q, j)
  | .nil, _, h => by simp [Row2.tailVar] at h
  | .cons k _ rest, hb, h => by
      simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons, not_or] at hb
      simp only [Row2.tailAccess, if_neg (Ne.symm hb.1)]
      exact Row2.tailAccess_of hb.2 h
  | .tail (.var k), _, h => by
      simp only [Row2.tailVar, Tail2.tailVar, Option.some.injEq] at h
      subst h; exact ⟨_, rfl⟩
  | .tail (.nest r), hb, h => by
      have e : (Row2.tail (.nest r)).labels = r.labels := rfl
      rw [e] at hb
      obtain ⟨q, hq⟩ := Row2.tailAccess_of (r := r) hb h
      exact ⟨tailLabel :: q, by simp [Row2.tailAccess, hq]⟩

theorem List.findSome?_isSome_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {a : α}, a ∈ l → (f a).isSome → (l.findSome? f).isSome
  | [], _, h, _ => by simp at h
  | x :: l, a, h, hf => by
      simp only [List.findSome?_cons]
      split
      · rfl
      · rename_i hx
        rcases List.mem_cons.mp h with rfl | h
        · rw [hx] at hf; cases hf
        · exact List.findSome?_isSome_of h hf

/-- **The record builder succeeds** when every field is given in `ovr` with its signature, or
found in some source, and the tail is found in some source. -/
theorem Tm.buildR_ofFlat {ovr : List (Label × Tm × Sig2)} {srcs : List (Tm × Row2)} :
    ∀ (fs : List (Label × Sig2)) (t : Option Nat),
      (∀ p ∈ fs, (∃ l' u, ovr.find? (·.1 = p.1) = some (l', u, p.2)) ∨
        (ovr.find? (·.1 = p.1) = none ∧ ∃ y r q, (y, r) ∈ srcs ∧ r.access p.1 = some (q, p.2))) →
      (∀ j, t = some j → ∃ y r q, (y, r) ∈ srcs ∧ r.tailAccess = some (q, j)) →
      (Tm.buildR ovr srcs (Row2.ofFlat fs t)).isSome
  | [], none, _, _ => by simp [Row2.ofFlat, Tm.buildR]
  | [], some j, _, ht => by
      obtain ⟨y, r, q, hm, hq⟩ := ht j rfl
      simp only [Row2.ofFlat, Tm.buildR]
      exact List.findSome?_isSome_of hm (by simp [hq])
  | (l, c) :: fs, t, hf, ht => by
      have hrest := Tm.buildR_ofFlat fs t (fun p hp => hf p (List.mem_cons_of_mem _ hp)) ht
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrest
      simp only [Row2.ofFlat, Tm.buildR, hb]
      rcases hf (l, c) List.mem_cons_self with ⟨l', u, hu⟩ | ⟨hn, y, r, q, hm, hq⟩
      · simp only at hu
        rw [hu]
        simp
      · simp only at hn hq
        rw [hn]
        have hfound : (srcs.findSome? fun x => match Row2.access l x.snd with
            | some (q, c') => if c' = c then some (x.fst.projs q) else none
            | none => none).isSome :=
          List.findSome?_isSome_of hm (by simp [hq])
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hfound
        split
        · rfl
        · rename_i hne
          exact absurd rfl (hne a b ha)

/-- Two sources with well-formed labels cover a record built from their fields and one of
their tails. -/
theorem Tm.buildR_two {y₁ y₂ : Tm} {a b : Row2} (ha : a.LabelsOk) (hb : b.LabelsOk)
    {fs : List (Label × Sig2)} {t : Option Nat}
    (hf : ∀ p ∈ fs, p ∈ a.fields ∨ p ∈ b.fields)
    (ht : t = none ∨ t = a.tailVar ∨ t = b.tailVar) :
    (Tm.buildR [] [(y₁, a), (y₂, b)] (Row2.ofFlat fs t)).isSome := by
  refine Tm.buildR_ofFlat fs t (fun p hp => .inr ⟨by simp, ?_⟩) (fun j hj => ?_)
  · rcases hf p hp with h | h
    · obtain ⟨q, hq⟩ := Row2.access_of_mem ha.1 ha.2 h
      exact ⟨y₁, a, q, by simp, hq⟩
    · obtain ⟨q, hq⟩ := Row2.access_of_mem hb.1 hb.2 h
      exact ⟨y₂, b, q, by simp, hq⟩
  · rcases ht with rfl | rfl | rfl
    · cases hj
    · obtain ⟨q, hq⟩ := Row2.tailAccess_of ha.2 hj
      exact ⟨y₁, a, q, by simp, hq⟩
    · obtain ⟨q, hq⟩ := Row2.tailAccess_of hb.2 hj
      exact ⟨y₂, b, q, by simp, hq⟩

/-! ## The shapes of combined records -/

theorem ASig2.ext_shape {Γ : Ctx2} {ks₁ ks₂ ks : List Kind2} {r₁ r₂ R : Row2}
    (h : ASig2.ext Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) = some (.ex ks (.str R))) :
    ks = ks₂ ++ ks₁ ∧ ∃ t, R = Row2.ofFlat ((ASig2.left ks₂.length r₁).fields ++
      (ASig2.right ks₁.length ks₂.length r₂).fields) t ∧
      (t = none ∨ t = (ASig2.left ks₂.length r₁).tailVar ∨
        t = (ASig2.right ks₁.length ks₂.length r₂).tailVar) := by
  simp only [ASig2.ext] at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, none, rfl, .inl rfl⟩
    · rename_i t ha _
      split at h
      · cases h; exact ⟨rfl, some t, rfl, .inr (.inl ha.symm)⟩
      · cases h
    · rename_i t _ hb
      split at h
      · cases h; exact ⟨rfl, some t, rfl, .inr (.inr hb.symm)⟩
      · cases h
    · cases h
  · cases h

theorem ASig2.overrideWith_shape {Γ : Ctx2} {ks₁ ks₂ ks : List Kind2} {r₁ r₂ R : Row2}
    (h : ASig2.overrideWith (fun ks s => some (.ex ks s)) Γ (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) =
      some (.ex ks (.str R))) :
    ks = ks₂ ++ ks₁ ∧ ∃ t, R = Row2.ofFlat ((ASig2.left ks₂.length r₁).fields ++
      ((ASig2.right ks₁.length ks₂.length r₂).fields.filter (·.1 ∉ r₁.labels))) t ∧
      (t = none ∨ t = (ASig2.left ks₂.length r₁).tailVar ∨
        t = (ASig2.right ks₁.length ks₂.length r₂).tailVar) := by
  simp only [ASig2.overrideWith] at h
  split at h
  · cases h; exact ⟨rfl, none, rfl, .inl rfl⟩
  · rename_i t ha _
    split at h
    · cases h; exact ⟨rfl, some t, rfl, .inr (.inl ha.symm)⟩
    · cases h
  · rename_i t _ hb
    split at h
    · cases h; exact ⟨rfl, some t, rfl, .inr (.inr hb.symm)⟩
    · cases h
  · cases h

theorem seqRow_shape {Γc : Ctx2} {ovr : Bool} {curS rB R : Row2}
    (h : seqRow Γc ovr curS rB = some R) :
    ∃ t, R = Row2.ofFlat (curS.fields.filter (·.1 ∉ rB.labels) ++ rB.fields) t ∧
      (t = none ∨ t = curS.tailVar ∨ t = rB.tailVar) := by
  simp only [seqRow] at h
  split at h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨t, rfl, ?_⟩
    split at ht
    · cases ht; exact .inl rfl
    · rename_i k hk _
      split at ht
      · cases ht; exact .inr (.inl hk.symm)
      · cases ht
    · rename_i k _ hk
      split at ht
      · cases ht; exact .inr (.inr hk.symm)
      · cases ht
    · cases ht
  · cases h

/-! ## Finishing and removal -/

/-- `finishM` succeeds whenever `close` does (on a well-kinded signature). -/
theorem finishM_complete {kt : Bool} {C : Cx} {ks : List Kind2} {s : Sig2} {y : ASig2} (e : Tm)
    (hk : s.WK (ks ++ C.kinds)) (hc : ASig2.close ks s kt = some y) :
    ∃ e', finishM kt C (.ex ks s) e = some (y, e') := by
  obtain ⟨ks', s'⟩ := y
  simp only [finishM, hc]
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; exact ⟨e, rfl⟩
  · rw [if_pos (ASig2.wkB_complete (Γ := C.kinds) (.ex ks s) hk)]; exact ⟨_, rfl⟩

theorem Row2.lookup_of_access {l : Label} {r : Row2} {q : List Label} {c : Sig2}
    (hnd : r.labels.Nodup) (hb : tailLabel ∉ r.labels) (h : r.access l = some (q, c)) :
    r.lookup l = some c := by
  have hm := Row2.access_mem h
  obtain ⟨c', hc'⟩ : ∃ c', r.lookup l = some c' := by
    cases e : r.lookup l with
    | none =>
        exfalso
        simp only [Row2.lookup] at e
        have := List.lookup_eq_none_iff.mp e _ hm
        simp at this
    | some c' => exact ⟨c', rfl⟩
  have hm' := List.mem_of_lookup hc'
  rw [hc', Row2.mem_unique hnd hm' hm]

/-- `Tm.removePath2` succeeds whenever `removePath` does, with the same signature. -/
theorem Tm.removePath2_complete {Γ : Ctx2} : ∀ (p : SPath) (s s' : Sig2) (y : Tm), s.WF Γ →
    s.removePath p = some s' → ∃ t, Tm.removePath2 p s y = some (t, s')
  | [], _, _, _, _, h => by simp [Sig2.removePath] at h
  | [l], .str r, s', y, hw, h => by
      simp only [Sig2.removePath] at h
      split at h
      · cases h
        obtain ⟨⟨nd, b⟩, -, -⟩ := hw
        have hb := Tm.buildR_ofFlat (ovr := []) (srcs := [(y, r)]) (r.fields.filter (·.1 ≠ l))
          r.tailVar (fun p hp => .inr ⟨by simp, by
            obtain ⟨q, hq⟩ := Row2.access_of_mem nd b (List.mem_filter.mp hp).1
            exact ⟨y, r, q, by simp, hq⟩⟩)
          (fun j hj => by
            obtain ⟨q, hq⟩ := Row2.tailAccess_of b hj
            exact ⟨y, r, q, by simp, hq⟩)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hb
        exact ⟨u, by simp only [Tm.removePath2, hu, Option.map_some]⟩
      · cases h
  | l :: l' :: p, .str r, s', y, hw, h => by
      simp only [Sig2.removePath] at h
      split at h
      · rename_i s₀ hl
        obtain ⟨s₀', hs₀, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨⟨nd, b⟩, -, fw⟩ := hw
        have hm := List.mem_of_lookup hl
        obtain ⟨q, hq⟩ := Row2.access_of_mem nd b hm
        obtain ⟨t, ht⟩ := Tm.removePath2_complete (l' :: p) s₀ s₀' (y.projs q) (Row2.WF_of_mem fw hm) hs₀
        let F := r.fields.map fun f => if f.1 = l then (l, s₀') else f
        have hb := Tm.buildR_ofFlat (ovr := [(l, t, s₀')]) (srcs := [(y, r)]) F r.tailVar
          (fun p hp => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hp
            by_cases hfl : f.1 = l
            · left; simp only [hfl, ite_true]; exact ⟨l, t, by simp⟩
            · right
              simp only [hfl, ite_false]
              refine ⟨by simp [Ne.symm hfl], ?_⟩
              obtain ⟨q', hq'⟩ := Row2.access_of_mem nd b hf
              exact ⟨y, r, q', by simp, hq'⟩)
          (fun j hj => by
            obtain ⟨q', hq'⟩ := Row2.tailAccess_of b hj
            exact ⟨y, r, q', by simp, hq'⟩)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hb
        exact ⟨u, by simp only [Tm.removePath2, hq, ht, F] at hu ⊢; simp only [hu, Option.map_some]⟩
      · cases h
  | _ :: _, .val _, _, _, _, h | _ :: _, .typ _, _, _, _, h | _ :: _, .sig _, _, _, _, h
  | _ :: _, .rcomp _, _, _, _, h | _ :: _, .fct _ _ _, _, _, _, h => by
      simp [Sig2.removePath] at h

/-! ## Rooting, decidably -/

mutual
  theorem Sig2.rootedB_complete (j : Nat) : ∀ s : Sig2, s.Rooted j → s.rootedB j = true
    | .str r, h => by
        simp only [Sig2.rootedB, Bool.or_eq_true, beq_iff_eq]
        exact h.imp id (Row2.rootedInB_complete j r)
    | .rcomp r, h => by simp only [Sig2.Rooted] at h; simp [Sig2.rootedB, h]
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => h.elim
  theorem Row2.rootedInB_complete (j : Nat) : ∀ r : Row2, r.RootedIn j → r.rootedInB j = true
    | .nil, h => h.elim
    | .cons _ s r, h => by
        simp only [Row2.rootedInB, Bool.or_eq_true]
        exact h.imp (Sig2.rootedB_complete j s) (Row2.rootedInB_complete j r)
    | .tail t, h => Tail2.rootedInB_complete j t h
  theorem Tail2.rootedInB_complete (j : Nat) : ∀ t : Tail2, t.RootedIn j → t.rootedInB j = true
    | .var _, h => h.elim
    | .nest r, h => Row2.rootedInB_complete j r h
end

theorem Sig2.rootsAllB_complete {ks : List Kind2} {s : Sig2} (h : s.RootsAll ks) :
    s.rootsAllB ks = true := by
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi', Option.map_some, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hr : ks[i].isRow = true
  · exact .inr (Sig2.rootedB_complete i s (h i hi' hr))
  · left; simp [hr]

/-! ## What step 3b will prove -/

/-- The checker accepts what `R`'s subtyping relates (well-kinded, well-formed signatures), for
all large enough fuel. -/
def CheckerCompleteFor (R : SubRel) : Prop :=
  ∀ (Γ : Ctx2) (x y : ASig2), x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ →
    R.asub Γ x y → ∃ f₀, ∀ f ≥ f₀, asubA genSolver f Γ x y = true

/-- Matching for application finds witnesses passing its checks, with the same codomain. -/
def MatchAppCompleteFor (R : SubRel) : Prop :=
  ∀ (Γ : Ctx2) (s₂ : Sig2) (ks : List Kind2) (s : Sig2) (x : ASig2) (ts : Nat → Ty)
    (rs : Nat → Tail2), s₂.WK Γ → s₂.WF Γ → (Sig2.fct ks s x).WK Γ → (Sig2.fct ks s x).WF Γ →
    R.app Γ (.fct ks s x) → AppWits R Γ s₂ ks s ts rs → AppDet ks s x →
    ∃ f₀, ∀ f ≥ f₀, ∃ ts' rs', matchApp genSolver f Γ s₂ ks s = some (ts', rs') ∧
      witWKB Γ ks ts' rs' = true ∧ exactRowsB s₂ s ks rs' = true ∧
      x.subst (Subst2.inst ks.length 0 ts' rs') = x.subst (Subst2.inst ks.length 0 ts rs)

/-- (Step 3b, for the exact rules) The checker accepts exact subtyping. -/
def CheckerComplete : Prop := CheckerCompleteFor exactRel

/-- (Step 3b, for the exact rules) Matching for application is complete. -/
def MatchAppComplete : Prop := MatchAppCompleteFor exactRel

/-! ## Contexts with another fuel -/

def Cx.withFuel (C : Cx) (f : Nat) : Cx := { C with fuel := f }

theorem elabS2_withFuel (C : Cx) (f : Nat) (S : SigE2) :
    elabS2 (C.withFuel f) S = elabS2 C S := by
  obtain ⟨k, n, e, f₀⟩ := C
  show elabS2 ⟨k, n, e, f⟩ S = elabS2 ⟨k, n, e, f₀⟩ S
  rw [elabS2_fuel, elabS2_fuel S k n e f₀]

/-- `matchApp`'s witnesses passed the checker. -/
theorem matchApp_check {sv : Solver} {f : Nat} {Γ : Ctx2} {s t : Sig2} {ks : List Kind2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : matchApp sv f Γ s ks t = some (ts, rs)) :
    subA sv f Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true := by
  unfold matchApp at h
  have key : ∀ ts₀ rs₀, (if witLacksB Γ ks rs₀ &&
      subA sv f Γ s (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then some (ts₀, rs₀) else none) =
      some (ts, rs) → subA sv f Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) = true := by
    intro ts₀ rs₀ h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact hc.2
    · cases h
  split at h
  · exact key _ _ h
  · split at h
    · exact key _ _ h
    · cases h

theorem Cx.bind_withFuel (C : Cx) (f : Nat) (ks : List Kind2) (ns : List (Option String)) :
    (C.withFuel f).bind ks ns = (C.bind ks ns).withFuel f := rfl

theorem Cx.push_withFuel (C : Cx) (f : Nat) (e : Entry2) :
    (C.withFuel f).push e = (C.push e).withFuel f := rfl

theorem CxOk.withFuel {C : Cx} (h : CxOk C) (f : Nat) : CxOk (C.withFuel f) := h

theorem ASig2.ext_str {Γ : Ctx2} {x₁ x₂ y : ASig2} (h : ASig2.ext Γ x₁ x₂ = some y) :
    ∃ ks₁ r₁ ks₂ r₂ ks R, x₁ = .ex ks₁ (.str r₁) ∧ x₂ = .ex ks₂ (.str r₂) ∧ y = .ex ks (.str R) := by
  obtain ⟨ks₁, s₁⟩ := x₁; obtain ⟨ks₂, s₂⟩ := x₂
  cases s₁ <;> cases s₂ <;> simp only [ASig2.ext, reduceCtorEq] at h
  rename_i r₁ r₂
  split at h
  · split at h
    · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
    · split at h
      · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
      · cases h
    · split at h
      · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem ASig2.overrideWith_str {Γ : Ctx2} {x₁ x₂ y : ASig2}
    (h : ASig2.overrideWith (fun ks s => some (.ex ks s)) Γ x₁ x₂ = some y) :
    ∃ ks₁ r₁ ks₂ r₂ ks R, x₁ = .ex ks₁ (.str r₁) ∧ x₂ = .ex ks₂ (.str r₂) ∧ y = .ex ks (.str R) := by
  obtain ⟨ks₁, s₁⟩ := x₁; obtain ⟨ks₂, s₂⟩ := x₂
  cases s₁ <;> cases s₂ <;> simp only [ASig2.overrideWith, reduceCtorEq] at h
  split at h
  · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
  · split at h
    · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨_, _, _, _, _, _, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-! ## The theorem -/

section Complete

variable {R : SubRel} (hj : JoinFlexWF) (H1 : CheckerCompleteFor R) (H2 : MatchAppCompleteFor R)
include hj H1 H2

mutual
  theorem elabM2_complete : ∀ {C : Cx} {M : ModE2} {x : ASig2}, DeclM R C M x → CxOk C →
      ∃ f₀, ∀ f ≥ f₀, ∃ e, elabM2 (C.withFuel f) M = some (x, e)
    | C, _, _, .path (p := p) (t := t) (s := s) hr, _ =>
        ⟨0, fun f _ => ⟨_, by simp only [elabM2]; show (C.env.resolve p).map _ = _; rw [hr]; rfl⟩⟩
    | C, _, _, .struct (Bs := Bs) (ks := ks) (s := s) (y := y) d hc, hC => by
        obtain ⟨f₀, hf⟩ := elabBs2_complete d hC trivial
          (Sig2.WF_str_ofFlat (fs := []) (t := none) (by simp) (by simp) (fun _ h => by cases h)
            (fun _ h => by cases h))
        refine ⟨f₀, fun f hf₀ => ?_⟩
        obtain ⟨e₀, he₀⟩ := hf f hf₀ (.pack [] .rnil .rnil)
        have hk := (elabBs2_ws (C.withFuel f) [] .nil _ Bs _ e₀ hC.1 trivial
          (pack0_ws (t := .rnil) (T := .rnil) trivial trivial) he₀).1
        obtain ⟨e', he'⟩ := finishM_complete (C := C.withFuel f) e₀ hk hc
        exact ⟨e', by simp only [elabM2, he₀, Option.bind_some]; exact he'⟩
    | C, _, _, .fct (rows := rows) (X := X) (S := S) (M := M) (ks := ks) (s := s) (x := x)
        hS d hr, hC => by
        have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
        have hsk := elabS2_wk _ S _ hC₁.1 hS
        have hsw := elabS2_wf hj _ S _ hC₁ hS
        have hC₂ : CxOk (C.fctBody rows ks X s) :=
          (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) hsk hsw.2
        obtain ⟨f₀, hf⟩ := elabM2_complete d hC₂
        refine ⟨f₀, fun f hf₀ => ?_⟩
        obtain ⟨e, he⟩ := hf f hf₀
        have hS' : elabS2 ((C.withFuel f).bind (rowKinds rows) (rows.map fun r => some r.1)) S =
            some (.ex ks s) := by rw [Cx.bind_withFuel, elabS2_withFuel, hS]
        have he' : elabM2 ((((C.withFuel f).bind (rowKinds rows) (rows.map fun r => some r.1)).bind
            ks (anon ks.length)).push { name := some X, sig := s }) M = some (x, e) := he
        simp only [elabM2, hS', he', Option.bind_some, Sig2.rootsAllB_complete hr, ite_true]
        exact ⟨_, rfl⟩
    | C, _, _, .app (P₁ := P₁) (P₂ := P₂) (t₁ := t₁) (t₂ := t₂) (ks := ks) (s := s) (x := x)
        (s₂ := s₂) ts rs h₁ h₂ hs₂k hsk hxk hR hw hd, hC => by
        have hf := Env2.resolve_wf hC.2 h₁
        have hs₂w := Env2.resolve_wf hC.2 h₂
        obtain ⟨f₀, hm⟩ := H2 C.kinds s₂ ks s x ts rs hs₂k hs₂w ⟨hsk, hxk⟩ hf hR hw hd
        refine ⟨f₀, fun f hf₀ => ?_⟩
        obtain ⟨ts', rs', hma, hwk, hex, hcod⟩ := hm f hf₀
        obtain ⟨hfit, -⟩ := matchApp_sound hma
        have hok : Subst2.WitOk C.kinds ks ts' rs' := by
          intro i hi
          split
          · rename_i hk; exact witWKB_ty hwk hi hk
          · rename_i L hk
            exact ⟨witWKB_row hwk hi hk,
              (rowWit_ok (exactRowsB_sound hex hi hk) hs₂k hs₂w).2, hfit i hi L hk⟩
        obtain ⟨hσw, hσk⟩ := Sig2.WF_inst hok hsk hf.2.1
        have hc := (coe2_complete_gen f).1 C.kinds s₂ _ hs₂k hs₂w hσk hσw (matchApp_check hma)
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
        have h₁' : (C.withFuel f).env.resolve P₁ = some (t₁, .fct ks s x) := h₁
        have h₂' : (C.withFuel f).env.resolve P₂ = some (t₂, s₂) := h₂
        have hma' : matchApp genSolver (C.withFuel f).fuel C.kinds s₂ ks s = some (ts', rs') := hma
        have hc' : coe2 genSolver (C.withFuel f).fuel C.kinds s₂
            (s.subst (Subst2.inst ks.length 0 ts' rs')) = some c := hc
        have hk : (C.withFuel f).kinds = C.kinds := rfl
        simp only [elabM2, h₁', h₂', hma', hk, Sig2.wkB_complete _ hs₂k, Sig2.wkB_complete _ hsk,
          ASig2.wkB_complete _ hxk, hwk, appDetB_iff.mpr hd, hex, Bool.and_self, ite_true, hc',
          Option.map_some, hcod]
        exact ⟨_, rfl⟩
    | C, _, _, .seal (M := M) (S := S) (x := x) (y := y) d hS hsub, hC => by
        obtain ⟨f₁, hf₁⟩ := elabM2_complete d hC
        have hyk := elabS2_wk C S y hC.1 hS
        have hyw := elabS2_wf hj C S y hC hS
        obtain ⟨e₁, he₁⟩ := hf₁ f₁ (Nat.le_refl _)
        have hxk : x.WK C.kinds := (elabM2_ws (C.withFuel f₁) M x e₁ hC.1 he₁).1
        have hxw : x.WF C.kinds := elabM2_wf hj (C.withFuel f₁) M x e₁ hC he₁
        obtain ⟨f₂, hf₂⟩ := H1 C.kinds x y hxk hxw hyk hyw hsub
        refine ⟨max f₁ f₂, fun f hf => ?_⟩
        obtain ⟨e, he⟩ := hf₁ f (Nat.le_trans (Nat.le_max_left _ _) hf)
        have hc := (coe2_complete_gen f).2 C.kinds x y hxk hxw hyk hyw
          (hf₂ f (Nat.le_trans (Nat.le_max_right _ _) hf))
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
        have hc' : coeA2 genSolver (C.withFuel f).fuel C.kinds x y = some c := hc
        have hk : (C.withFuel f).kinds = C.kinds := rfl
        simp only [elabM2, he, elabS2_withFuel, hS, hk, ASig2.wkB_complete _ hxk,
          ASig2.wkB_complete _ hyk, Bool.and_self, ite_true, hc', Option.map_some]
        exact ⟨_, rfl⟩
    | C, _, _, .ext (M₁ := M₁) (M₂ := M₂) (x₁ := x₁) (x₂ := x₂) (y := y) d₁ d₂ h, hC => by
        obtain ⟨f₁, hf₁⟩ := elabM2_complete d₁ hC
        obtain ⟨f₂, hf₂⟩ := elabM2_complete d₂ hC
        obtain ⟨ks₁, r₁, ks₂, r₂, ks, R, rfl, rfl, rfl⟩ := ASig2.ext_str h
        obtain ⟨rfl, t, rfl, ht⟩ := ASig2.ext_shape h
        refine ⟨max f₁ f₂, fun f hf => ?_⟩
        obtain ⟨e₁, he₁⟩ := hf₁ f (Nat.le_trans (Nat.le_max_left _ _) hf)
        obtain ⟨e₂, he₂⟩ := hf₂ f (Nat.le_trans (Nat.le_max_right _ _) hf)
        have hw₁ := elabM2_wf hj (C.withFuel f) _ _ e₁ hC he₁
        have hw₂ := elabM2_wf hj (C.withFuel f) _ _ e₂ hC he₂
        have la := (ASig2.left_wf (ks₂ := ks₂) hw₁.2).1
        have lb := (ASig2.right_wf (ks₁ := ks₁) hw₂.2).1
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
          (Tm.buildR_two (y₁ := .var 1) (y₂ := .var 0) la lb (fun p hp => List.mem_append.mp hp) ht)
        have hk : (C.withFuel f).kinds = C.kinds := rfl
        have hlen : (ks₂ ++ ks₁).length = ks₁.length + ks₂.length := by
          rw [List.length_append, Nat.add_comm]
        simp only [elabM2, he₁, he₂, hk, h, hlen, ite_true, hbody, Option.map_some]
        exact ⟨_, rfl⟩
    | C, _, _, .over (M₁ := M₁) (M₂ := M₂) (x₁ := x₁) (x₂ := x₂) (y := y) d₁ d₂ h, hC => by
        obtain ⟨f₁, hf₁⟩ := elabM2_complete d₁ hC
        obtain ⟨f₂, hf₂⟩ := elabM2_complete d₂ hC
        rw [ASig2.override, ASig2.overrideWith_eq] at h
        obtain ⟨raw, hraw, hcl⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ks₁, r₁, ks₂, r₂, ks, R, rfl, rfl, rfl⟩ := ASig2.overrideWith_str hraw
        obtain ⟨rfl, t, rfl, ht⟩ := ASig2.overrideWith_shape hraw
        refine ⟨max f₁ f₂, fun f hf => ?_⟩
        obtain ⟨e₁, he₁⟩ := hf₁ f (Nat.le_trans (Nat.le_max_left _ _) hf)
        obtain ⟨e₂, he₂⟩ := hf₂ f (Nat.le_trans (Nat.le_max_right _ _) hf)
        have hw₁ := elabM2_wf hj (C.withFuel f) _ _ e₁ hC he₁
        have hw₂ := elabM2_wf hj (C.withFuel f) _ _ e₂ hC he₂
        have hk₁ := (elabM2_ws (C.withFuel f) _ _ e₁ hC.1 he₁).1
        have hk₂ := (elabM2_ws (C.withFuel f) _ _ e₂ hC.1 he₂).1
        have la := (ASig2.left_wf (ks₂ := ks₂) hw₁.2).1
        have lb := (ASig2.right_wf (ks₁ := ks₁) hw₂.2).1
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
          (Tm.buildR_two (y₁ := .var 1) (y₂ := .var 0) la lb
            (fun p hp => (List.mem_append.mp hp).imp id (fun h => (List.mem_filter.mp h).1)) ht)
        have hrawk := ASig2.overrideWith_wk (k := fun ks s => some (.ex ks s))
          (fun _ _ _ hs hy => by cases hy; exact hs) hk₁ hk₂ hraw
        have hk : (C.withFuel f).kinds = C.kinds := rfl
        have hlen : (ks₂ ++ ks₁).length = ks₁.length + ks₂.length := by
          rw [List.length_append, Nat.add_comm]
        obtain ⟨e', he'⟩ := finishM_complete (C := C.withFuel f)
          (repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body _) hrawk hcl
        simp only [elabM2, he₁, he₂, hk, hraw, hlen, ite_true]
        exact ⟨e', Option.bind_eq_some_iff.mpr ⟨body, hbody, he'⟩⟩
    | C, _, _, .remove (M := M) (p := p) (x := x) (y := y) d h, hC => by
        obtain ⟨f₀, hf⟩ := elabM2_complete d hC
        obtain ⟨ks, s⟩ := x
        simp only [ASig2.remove, Option.bind_eq_some_iff] at h
        obtain ⟨s', hs', hcl⟩ := h
        refine ⟨f₀, fun f hf₀ => ?_⟩
        obtain ⟨e₀, he₀⟩ := hf f hf₀
        have hw := elabM2_wf hj (C.withFuel f) _ _ e₀ hC he₀
        have hsk := (elabM2_ws (C.withFuel f) _ _ e₀ hC.1 he₀).1
        obtain ⟨t, ht⟩ := Tm.removePath2_complete p s s' (.var 0) hw.2 hs'
        have hs'k := Sig2.removePath_wk p s s' hsk hs'
        obtain ⟨e', he'⟩ := finishM_complete (C := C.withFuel f)
          (repack1 ks.length e₀ t s'.tr) hs'k hcl
        simp only [elabM2, he₀, hs', ht, ite_true]
        exact ⟨e', he'⟩
    | C, _, _, .with_ (M := M) (Bs := Bs) (ks := ks) (r := r) (ks' := ks') (s' := s') (y := y)
        d b h, hC => by
        obtain ⟨f₁, hf₁⟩ := elabM2_complete d hC
        obtain ⟨e₁, he₁⟩ := hf₁ f₁ (Nat.le_refl _)
        have hw := elabM2_wf hj (C.withFuel f₁) _ _ e₁ hC he₁
        have hk := (elabM2_ws (C.withFuel f₁) _ _ e₁ hC.1 he₁).1
        obtain ⟨f₂, hf₂⟩ := elabBs2_complete b hC hk hw.2
        refine ⟨max f₁ f₂, fun f hf => ?_⟩
        obtain ⟨e₀, he₀⟩ := hf₁ f (Nat.le_trans (Nat.le_max_left _ _) hf)
        obtain ⟨e₂, he₂⟩ := hf₂ f (Nat.le_trans (Nat.le_max_right _ _) hf) e₀
        have hk₂ := (elabBs2_ws (C.withFuel f) ks r e₀ Bs _ e₂ hC.1 hk
          (elabM2_ws (C.withFuel f) _ _ e₀ hC.1 he₀).2 he₂).1
        obtain ⟨e', he'⟩ := finishM_complete (C := C.withFuel f) e₂ hk₂ h
        simp only [elabM2, he₀, he₂, Option.bind_some]
        exact ⟨e', he'⟩
  theorem elabB2_complete : ∀ {C : Cx} {B : BindE2} {x : ASig2}, DeclB R C B x → CxOk C →
      ∃ f₀, ∀ f ≥ f₀, ∃ e, elabB2 (C.withFuel f) B = some (x, e)
    | C, _, _, .val (E := E) (τ := τ) (t := t) h, _ => ⟨0, fun f _ => by
        have h' : elabE2 (C.withFuel f).env E = some (τ, t) := h
        simp only [elabB2, h', Option.map_some]; exact ⟨_, rfl⟩⟩
    | C, _, _, .typ (T := T) (τ := τ) h, _ => ⟨0, fun f _ => by
        have h' : elabTy2 (C.withFuel f).env T = some τ := h
        simp only [elabB2, h', Option.map_some]; exact ⟨_, rfl⟩⟩
    | C, _, _, .module (M := M) (ks := ks) (s := s) d ha, hC => by
        obtain ⟨f₀, hf⟩ := elabM2_complete d hC
        exact ⟨f₀, fun f hf₀ => by
          obtain ⟨e, he⟩ := hf f hf₀
          simp only [elabB2, he, ha, Bool.false_eq_true, if_false]; exact ⟨_, rfl⟩⟩
    | C, _, _, .sig (S := S) (x := x) h, _ => ⟨0, fun f _ => by
        simp only [elabB2, elabS2_withFuel, h, Option.map_some]; exact ⟨_, rfl⟩⟩
    | C, _, _, .include d, hC => by
        obtain ⟨f₀, hf⟩ := elabM2_complete d hC
        exact ⟨f₀, fun f hf₀ => by simpa only [elabB2] using hf f hf₀⟩
    | C, _, _, .row (S := S) (r := r) h, _ => ⟨0, fun f _ => by
        simp only [elabB2, elabS2_withFuel, h]; exact ⟨_, rfl⟩⟩
  theorem elabBs2_complete : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x : ASig2},
      DeclBs R C ks cur Bs x → CxOk C → (Sig2.str cur).WK (ks ++ C.kinds) →
      (Sig2.str cur).WF (ks ++ C.kinds) →
      ∃ f₀, ∀ f ≥ f₀, ∀ e₀, ∃ e, elabBs2 (C.withFuel f) ks cur e₀ Bs = some (x, e)
    | C, ks, cur, _, _, .nil, _, _, _ => ⟨0, fun f _ e₀ => ⟨e₀, by simp only [elabBs2]⟩⟩
    | C, ks, cur, _, _, .cons (B := B) (Bs := Bs) (kb := kb) (rB := rB) (cur' := R) (y := y)
        d hR b, hC, hk, hw => by
        have hC' : CxOk (C.seqCx ks cur) :=
          (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hk hw
        obtain ⟨f₁, hf₁⟩ := elabB2_complete d hC'
        obtain ⟨eB₁, heB₁⟩ := hf₁ f₁ (Nat.le_refl _)
        have hbk := (elabB2_ws ((C.seqCx ks cur).withFuel f₁) B _ _ hC'.1 heB₁).1
        have hbw := elabB2_wf hj ((C.seqCx ks cur).withFuel f₁) B _ _ hC' heB₁ kb rB rfl
          (seqRow_noTail hR)
        simp only [Cx.withFuel, Cx.seqCx, Cx.push, Cx.bind] at hbk hbw
        have hren := Ctx2.RenOk.shift (ks ++ C.kinds) kb
        have hcurk := Row2.WK_rename hren cur hk
        have hcurw := Sig2.WF_rename hren (.str cur) hw
        have h₁ := seqRow_wk (Γc := kb ++ ks ++ C.kinds)
          (by simpa [List.append_assoc] using hcurk)
          (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using hbk) hR
        have h₂ := seqRow_wf (Γc := kb ++ ks ++ C.kinds)
          (by simpa [Sig2.rename, List.append_assoc] using hcurw)
          (by simpa [ASig2.WF, List.append_assoc] using hbw.2) hR
        obtain ⟨f₂, hf₂⟩ := elabBs2_complete b hC h₁ (by simpa [List.append_assoc] using h₂)
        refine ⟨max f₁ f₂, fun f hf e₀ => ?_⟩
        obtain ⟨eB, heB⟩ := hf₁ f (Nat.le_trans (Nat.le_max_left _ _) hf)
        have heB' : elabB2 (((C.withFuel f).bind ks (anon ks.length)).push
            { name := none, sig := .str cur }) B = some (.ex kb (.str rB), eB) := heB
        have lb : rB.LabelsOk := by simpa [ASig2.WF] using hbw.2.1
        have lc : (cur.rename (· + kb.length)).LabelsOk := by
          simpa [Sig2.rename] using hcurw.1
        obtain ⟨t, rfl, ht⟩ := seqRow_shape hR
        obtain ⟨body, hbody⟩ := Option.isSome_iff_exists.mp
          (Tm.buildR_two (y₁ := .var 0) (y₂ := .var 1) lb lc
            (fs := (cur.rename (· + kb.length)).fields.filter (·.1 ∉ rB.labels) ++ rB.fields) (t := t)
            (fun p hp => (List.mem_append.mp hp).symm.imp id (fun h => (List.mem_filter.mp h).1))
            (by rcases ht with h | h | h
                · exact .inl h
                · exact .inr (.inr h)
                · exact .inr (.inl h)))
        obtain ⟨e, he⟩ := hf₂ f (Nat.le_trans (Nat.le_max_right _ _) hf)
          (repack2 ks.length kb.length e₀ eB body
            (Row2.ofFlat ((cur.rename (· + kb.length)).fields.filter (·.1 ∉ rB.labels) ++ rB.fields) t).tr)
        have hk' : (C.withFuel f).kinds = C.kinds := rfl
        refine ⟨e, ?_⟩
        simp only [elabBs2, heB', hk', hR]
        rw [hbody]
        exact he
end

end Complete

/-- **Completeness of elaboration (M1.3)**, for closed programs: if the rules with exact
subtyping give `M : Ξ`, the elaborator returns `Ξ` for all large enough fuel. Assumes what step
3b and the 2b join's WF will prove (`CheckerComplete`, `MatchAppComplete`, `JoinFlexWF`). With
`elabM2_decl`, the elaborator's result is then also the rules' with the spec's subtyping. -/
theorem elab_complete_of (hj : JoinFlexWF) (H1 : CheckerComplete) (H2 : MatchAppComplete)
    {f : Nat} {M : ModE2} {x : ASig2} (d : DeclM exactRel ⟨[], [], [], f⟩ M x) :
    ∃ f₀, ∀ f' ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f'⟩ M = some (x, e) :=
  elabM2_complete hj H1 H2 d (by constructor <;> intro _ h <;> cases h)

end RowModules
