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
theorem finishM_complete {C : Cx} {ks : List Kind2} {s : Sig2} {y : ASig2} (e : Tm)
    (hk : s.WK (ks ++ C.kinds)) (hc : ASig2.close ks s = some y) :
    ∃ e', finishM C (.ex ks s) e = some (y, e') := by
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

end RowModules
