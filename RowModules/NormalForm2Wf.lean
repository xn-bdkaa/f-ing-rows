import RowModules.NormalForm2Equiv

/-!
# N2, part 2: the normal form is well-formed

`Sig2.nf_wf`: if `Γ ⊢ Σ` is well-kinded and well-formed, so is `nf Σ` (likewise
`ASig2.nf_wf`, and `nf` keeps well-kindedness).

* Flattening and sorting rebuild a record from a permutation of its flat view's fields (up to
  the fields' own normalisation), keeping the tail: labels stay distinct and the tail still
  lacks them (`Row2.wf_rebuild`).
* At a binder, `canon2 n order` is a kind-respecting substitution from `ks ++ Γ` to
  `nfKinds ks order ++ Γ` (`canon2_ok`): a kept variable goes to its new position, whose kind
  is the old one with its label set sorted; a dropped row goes to `∅`; a dropped type variable
  to `int`. So W4 (`Sig2.WF_subst`) applies.
* Roots: every kept row binder was rooted in the input (it is not inert, so WF's `RootsAll`
  applies), roots survive `nf` of the body (they do not enter functors), the renaming moves
  the root to the new index (the order has no duplicates), and flattening keeps it.
-/

namespace RowModules

/-! ## Rows through their flat view -/

mutual
  theorem Row2.WF_iff : ∀ (r : Row2) (Γ : Ctx2), r.WF Γ ↔ ∀ p ∈ r.fields, p.2.WF Γ
    | .nil, _ => by simp [Row2.WF, Row2.fields]
    | .cons l s r, Γ => by simp [Row2.WF, Row2.fields, Row2.WF_iff r Γ]
    | .tail t, Γ => Tail2.WF_iff t Γ
  theorem Tail2.WF_iff : ∀ (t : Tail2) (Γ : Ctx2), t.WF Γ ↔ ∀ p ∈ t.fields, p.2.WF Γ
    | .var _, _ => by simp [Tail2.WF, Tail2.fields]
    | .nest r, Γ => Row2.WF_iff r Γ
end

mutual
  theorem Row2.WK_iff : ∀ (r : Row2) (Γ : Ctx2), r.WK Γ ↔
      (∀ p ∈ r.fields, p.2.WK Γ) ∧ ∀ j, r.tailVar = some j → ∃ L, Γ[j]? = some (.row L)
    | .nil, _ => by simp [Row2.WK, Row2.fields, Row2.tailVar]
    | .cons l s r, Γ => by simp [Row2.WK, Row2.fields, Row2.tailVar, Row2.WK_iff r Γ, and_assoc]
    | .tail t, Γ => Tail2.WK_iff t Γ
  theorem Tail2.WK_iff : ∀ (t : Tail2) (Γ : Ctx2), t.WK Γ ↔
      (∀ p ∈ t.fields, p.2.WK Γ) ∧ ∀ j, t.tailVar = some j → ∃ L, Γ[j]? = some (.row L)
    | .var j, _ => by simp [Tail2.WK, Tail2.fields, Tail2.tailVar]
    | .nest r, Γ => Row2.WK_iff r Γ
end

mutual
  theorem Row2.RootedIn_iff (j : Nat) : ∀ r : Row2, r.RootedIn j ↔ ∃ p ∈ r.fields, p.2.Rooted j
    | .nil => by simp [Row2.RootedIn, Row2.fields]
    | .cons l s r => by simp [Row2.RootedIn, Row2.fields, Row2.RootedIn_iff j r]
    | .tail t => Tail2.RootedIn_iff j t
  theorem Tail2.RootedIn_iff (j : Nat) : ∀ t : Tail2, t.RootedIn j ↔ ∃ p ∈ t.fields, p.2.Rooted j
    | .var _ => by simp [Tail2.RootedIn, Tail2.fields]
    | .nest r => Row2.RootedIn_iff j r
end

theorem Row2.ofFlat_labels (fs : List (Label × Sig2)) (t : Option Nat) :
    (Row2.ofFlat fs t).labels = fs.map Prod.fst := by
  simp [Row2.labels, Row2.ofFlat_fields]

/-- A record rebuilt from a permutation of its labels, keeping the tail, keeps the
record-level conditions of WF. -/
theorem Row2.wf_rebuild {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)}
    (hperm : (fs.map Prod.fst).Perm r.labels) (hf : ∀ p ∈ fs, p.2.WF Γ)
    (hlab : r.LabelsOk) (hlk : ∀ j, r.tailVar = some j → Γ.Lacks j r.labels) :
    (Row2.ofFlat fs r.tailVar).LabelsOk ∧
      (∀ j, (Row2.ofFlat fs r.tailVar).tailVar = some j →
        Γ.Lacks j (Row2.ofFlat fs r.tailVar).labels) ∧
      (Row2.ofFlat fs r.tailVar).WF Γ := by
  unfold Row2.LabelsOk
  rw [Row2.ofFlat_labels, Row2.ofFlat_tailVar]
  refine ⟨⟨hperm.nodup_iff.mpr hlab.1, fun h => hlab.2 (hperm.mem_iff.mp h)⟩,
    fun j hj => (hlk j hj).mono (fun l hl => hperm.mem_iff.mp hl), ?_⟩
  rw [Row2.WF_iff, Row2.ofFlat_fields]; exact hf

theorem Row2.wk_rebuild {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)}
    (hf : ∀ p ∈ fs, p.2.WK Γ) (h : r.WK Γ) : (Row2.ofFlat fs r.tailVar).WK Γ := by
  rw [Row2.WK_iff, Row2.ofFlat_fields, Row2.ofFlat_tailVar]
  exact ⟨hf, ((Row2.WK_iff r Γ).mp h).2⟩

theorem Sig2.rooted_rebuild {j : Nat} {r : Row2} {fs : List (Label × Sig2)}
    (hf : ∀ p ∈ r.fields, p.2.Rooted j → ∃ q ∈ fs, q.2.Rooted j) (h : (Sig2.str r).Rooted j) :
    (Sig2.str (Row2.ofFlat fs r.tailVar)).Rooted j := by
  rcases h with h | h
  · left; rw [Row2.ofFlat_tailVar]; exact h
  · right
    rw [Row2.RootedIn_iff, Row2.ofFlat_fields]
    obtain ⟨p, hp, hr⟩ := (Row2.RootedIn_iff j r).mp h
    exact hf p hp hr

-- Roots move with a substitution that sends the root variable to a tail ending in `k`.
mutual
  theorem Sig2.Rooted_subst' (τ : Subst2) {i k : Nat} (hτ : (τ.row i).tailVar = some k) :
      ∀ s : Sig2, s.Rooted i → (s.subst τ).Rooted k
    | .str r, hs => by
        simp only [Sig2.Rooted, Sig2.subst] at hs ⊢
        rcases hs with hs | hs
        · left; simp [Row2.subst_tailVar, hs, hτ]
        · right; exact Row2.RootedIn_subst' τ hτ r hs
    | .rcomp r, hs => by
        simp only [Sig2.Rooted, Sig2.subst] at hs ⊢
        simp [Row2.subst_tailVar, hs, hτ]
    | .val _, hs | .typ _, hs | .sig _, hs | .fct _ _ _, hs => by simp [Sig2.Rooted] at hs
  theorem Row2.RootedIn_subst' (τ : Subst2) {i k : Nat} (hτ : (τ.row i).tailVar = some k) :
      ∀ r : Row2, r.RootedIn i → (r.subst τ).RootedIn k
    | .nil, hs => hs.elim
    | .cons _ s r, hs => by
        rcases hs with hs | hs
        · exact Or.inl (Sig2.Rooted_subst' τ hτ s hs)
        · exact Or.inr (Row2.RootedIn_subst' τ hτ r hs)
    | .tail t, hs => Tail2.RootedIn_subst' τ hτ t hs
  theorem Tail2.RootedIn_subst' (τ : Subst2) {i k : Nat} (hτ : (τ.row i).tailVar = some k) :
      ∀ t : Tail2, t.RootedIn i → (t.subst τ).RootedIn k
    | .var _, hs => hs.elim
    | .nest r, hs => Row2.RootedIn_subst' τ hτ r hs
end

/-! ## Flattening -/

theorem Row2.flatFields_labels (r : Row2) : (r.flatFields.map Prod.fst).Perm r.labels := by
  rw [Row2.flatFields_eq, List.map_map]; exact List.Perm.refl _

theorem Row2.mem_flatFields {r : Row2} {q : Label × Sig2} (h : q ∈ r.flatFields) :
    ∃ p ∈ r.fields, q = (p.1, p.2.flatten) := by
  rw [Row2.flatFields_eq] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, rfl⟩

mutual
  theorem Sig2.Rooted_flatten (j : Nat) : ∀ s : Sig2, s.Rooted j → s.flatten.Rooted j
    | .str r, h => Sig2.rooted_rebuild (fun p hp hr => ⟨(p.1, p.2.flatten),
        by rw [Row2.flatFields_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩,
        Row2.Rooted_flatten j r p hp hr⟩) h
    | .rcomp r, h => by
        simp only [Sig2.flatten, Sig2.Rooted, Row2.ofFlat_tailVar] at h ⊢; exact h
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => by simp [Sig2.Rooted] at h
  theorem Row2.Rooted_flatten (j : Nat) : ∀ r : Row2, ∀ p ∈ r.fields, p.2.Rooted j →
      p.2.flatten.Rooted j
    | .nil, _, hp, _ => by simp [Row2.fields] at hp
    | .cons l s r, p, hp, hr => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.Rooted_flatten j s hr
        · exact Row2.Rooted_flatten j r p hp hr
    | .tail t, p, hp, hr => Tail2.Rooted_flatten j t p hp hr
  theorem Tail2.Rooted_flatten (j : Nat) : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.Rooted j →
      p.2.flatten.Rooted j
    | .var _, _, hp, _ => by simp [Tail2.fields] at hp
    | .nest r, p, hp, hr => Row2.Rooted_flatten j r p hp hr
end

mutual
  theorem Sig2.flatten_wk : ∀ (s : Sig2) (Γ : Ctx2), s.WK Γ → s.flatten.WK Γ
    | .val _, _, h => h
    | .typ _, _, h => h
    | .sig x, Γ, h => ASig2.flatten_wk x Γ h
    | .str r, Γ, h => Row2.wk_rebuild (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_flatFields hq
        exact Row2.flatten_wk r Γ p hp (((Row2.WK_iff r Γ).mp h).1 p hp)) h
    | .rcomp r, Γ, h => Row2.wk_rebuild (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_flatFields hq
        exact Row2.flatten_wk r Γ p hp (((Row2.WK_iff r Γ).mp h).1 p hp)) h
    | .fct _ s x, _, h => ⟨Sig2.flatten_wk s _ h.1, ASig2.flatten_wk x _ h.2⟩
  theorem ASig2.flatten_wk : ∀ (x : ASig2) (Γ : Ctx2), x.WK Γ → x.flatten.WK Γ
    | .ex _ s, _, h => Sig2.flatten_wk s _ h
  theorem Row2.flatten_wk : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, p.2.WK Γ →
      p.2.flatten.WK Γ
    | .nil, _, _, hp, _ => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp, h => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_wk s Γ h
        · exact Row2.flatten_wk r Γ p hp h
    | .tail t, Γ, p, hp, h => Tail2.flatten_wk t Γ p hp h
  theorem Tail2.flatten_wk : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, p.2.WK Γ →
      p.2.flatten.WK Γ
    | .var _, _, _, hp, _ => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp, h => Row2.flatten_wk r Γ p hp h
end

mutual
  theorem Sig2.flatten_wf : ∀ (s : Sig2) (Γ : Ctx2), s.WF Γ → s.flatten.WF Γ
    | .val _, _, h => h
    | .typ _, _, h => h
    | .sig x, Γ, h => ASig2.flatten_wf x Γ h
    | .str r, Γ, ⟨hlab, hlk, hw⟩ => Row2.wf_rebuild (Row2.flatFields_labels r) (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_flatFields hq
        exact Row2.flatten_wf r Γ p hp ((Row2.WF_iff r Γ).mp hw p hp)) hlab hlk
    | .rcomp r, Γ, ⟨hlab, hlk, hw⟩ => Row2.wf_rebuild (Row2.flatFields_labels r) (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_flatFields hq
        exact Row2.flatten_wf r Γ p hp ((Row2.WF_iff r Γ).mp hw p hp)) hlab hlk
    | .fct ks s x, Γ, ⟨hr, hs, hx⟩ =>
        ⟨fun i hi hk => Sig2.Rooted_flatten i s (hr i hi hk), Sig2.flatten_wf s _ hs,
          ASig2.flatten_wf x _ hx⟩
  theorem ASig2.flatten_wf : ∀ (x : ASig2) (Γ : Ctx2), x.WF Γ → x.flatten.WF Γ
    | .ex _ s, _, ⟨hr, hs⟩ =>
        ⟨fun i hi hk => Sig2.Rooted_flatten i s (hr i hi hk), Sig2.flatten_wf s _ hs⟩
  theorem Row2.flatten_wf : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, p.2.WF Γ →
      p.2.flatten.WF Γ
    | .nil, _, _, hp, _ => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp, h => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.flatten_wf s Γ h
        · exact Row2.flatten_wf r Γ p hp h
    | .tail t, Γ, p, hp, h => Tail2.flatten_wf t Γ p hp h
  theorem Tail2.flatten_wf : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, p.2.WF Γ →
      p.2.flatten.WF Γ
    | .var _, _, _, hp, _ => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp, h => Row2.flatten_wf r Γ p hp h
end

/-! ## The canonical renaming respects kinds -/

theorem nodup_dedupNat : ∀ l : List Nat, (dedupNat l).Nodup
  | [] => List.nodup_nil
  | x :: l => by
      simp only [dedupNat]
      exact List.nodup_cons.mpr ⟨by simp, (nodup_dedupNat l).filter _⟩

theorem idxOf?_getD_nodup : ∀ {l : List Nat} {k : Nat}, l.Nodup → k < l.length →
    l.idxOf? (l.getD k 0) = some k
  | [], _, _, h => by simp at h
  | x :: l, 0, _, _ => by simp [List.idxOf?_cons]
  | x :: l, k + 1, hnd, h => by
      rw [List.nodup_cons] at hnd
      have hk : k < l.length := by simpa using h
      have hm : l.getD k 0 ∈ l := by simp [List.getElem?_eq_getElem hk]
      have hne : x ≠ l.getD k 0 := fun e => hnd.1 (e ▸ hm)
      have ih := idxOf?_getD_nodup hnd.2 hk
      rw [List.getD_cons_succ, List.idxOf?_cons, ih]
      simp only [Option.map_some]
      simp
      simpa using hne

theorem canon2_ok {Γ : Ctx2} {ks : List Kind2} {order : List Nat} :
    (canon2 ks.length order).Ok (ks ++ Γ) (nfKinds ks order ++ Γ) := by
  constructor
  · intro i hi
    simp only [canon2]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      split
      · rename_i k e
        obtain ⟨hk, hg⟩ := idxOf?_spec e
        show (nfKinds ks order ++ Γ)[k]? = some .ty
        rw [List.getElem?_append_left (by rw [nfKinds_length]; exact hk), nfKinds_getElem? hk, hg]
        rw [List.getElem?_append_left hlt] at hi
        simp [List.getD_eq_getElem?_getD, hi, Kind2.norm]
      · trivial
    · simp only [hlt, ite_false]
      show (nfKinds ks order ++ Γ)[i - ks.length + order.length]? = some .ty
      rw [List.getElem?_append_right (by rw [nfKinds_length]; omega), nfKinds_length]
      rw [List.getElem?_append_right (by omega)] at hi
      simpa using hi
  · intro i L hi
    simp only [canon2]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
      split
      · rename_i k e
        obtain ⟨hk, hg⟩ := idxOf?_spec e
        have hj : (nfKinds ks order ++ Γ)[k]? = some (.row ⟨sortLabels L.lacks, L.lv⟩) := by
          rw [List.getElem?_append_left (by rw [nfKinds_length]; exact hk), nfKinds_getElem? hk,
            hg]
          rw [List.getElem?_append_left hlt] at hi
          simp [List.getD_eq_getElem?_getD, hi, Kind2.norm]
        exact ⟨⟨_, hj⟩, trivial, Tail2.var_fits_sub hj (fun l hl => mem_sortLabels.mpr hl)⟩
      · exact ⟨trivial, trivial, Tail2.nil_fits _ _⟩
    · simp only [hlt, ite_false]
      have hj : (nfKinds ks order ++ Γ)[i - ks.length + order.length]? = some (.row L) := by
        rw [List.getElem?_append_right (by rw [nfKinds_length]; omega), nfKinds_length]
        rw [List.getElem?_append_right (by omega)] at hi
        simpa using hi
      exact ⟨⟨_, hj⟩, trivial, Tail2.var_fits hj⟩

theorem Kind2.isRow_norm : ∀ k : Kind2, k.norm.isRow = k.isRow
  | .ty => rfl
  | .row _ => rfl

/-- Kept row binders are rooted in the renamed, flattened body. -/
theorem canon2_rootsAll {ks : List Kind2} {order : List Nat} {s : Sig2} (hnd : order.Nodup)
    (hn : ∀ i ∈ order, i < ks.length) (h : s.RootsAll ks) :
    ((s.subst (canon2 ks.length order)).flatten).RootsAll (nfKinds ks order) := by
  intro k hk hrow
  have hk' : k < order.length := by rw [nfKinds_length] at hk; exact hk
  have hm : order.getD k 0 ∈ order := by simp [List.getElem?_eq_getElem hk']
  have hlt := hn _ hm
  have e : (nfKinds ks order)[k]? = some (ks.getD (order.getD k 0) .ty).norm :=
    nfKinds_getElem? hk'
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e
  rw [e, Kind2.isRow_norm] at hrow
  have htv : ((canon2 ks.length order).row (order.getD k 0)).tailVar = some k := by
    simp only [canon2, hlt, ite_true, idxOf?_getD_nodup hnd hk', Tail2.tailVar]
  generalize order.getD k 0 = i at hlt hrow htv
  have hrow' : ks[i].isRow = true := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hrow
  exact Sig2.Rooted_flatten _ _ (Sig2.Rooted_subst' _ htv s (h _ hlt hrow'))

theorem nfOrder_nodup (n : Nat) (I tys rows : List Nat) : (nfOrder n I tys rows).Nodup :=
  nodup_dedupNat _

/-! ## One binder -/

theorem ASig2.nfEx_wk {Γ : Ctx2} {ks : List Kind2} {s : Sig2} (h : (ASig2.ex ks s).WK Γ) :
    (ASig2.nfEx ks s).WK Γ :=
  Sig2.flatten_wk _ _ (Sig2.WK_subst canon2_ok s h)

theorem ASig2.nfEx_wf {Γ : Ctx2} {ks : List Kind2} {s : Sig2} (hk : (ASig2.ex ks s).WK Γ)
    (h : (ASig2.ex ks s).WF Γ) : (ASig2.nfEx ks s).WF Γ :=
  ⟨canon2_rootsAll (nfOrder_nodup _ _ _ _) (fun _ hi => (mem_nfOrder.mp hi).2.1) h.1,
    Sig2.flatten_wf _ _ (Sig2.WF_subst canon2_ok s hk h.2)⟩

theorem Sig2.nfFct_wk {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2}
    (h : (Sig2.fct ks s x).WK Γ) : (Sig2.nfFct ks s x).WK Γ :=
  ⟨Sig2.flatten_wk _ _ (Sig2.WK_subst canon2_ok s h.1),
    ASig2.flatten_wk _ _ (ASig2.WK_subst canon2_ok x h.2)⟩

theorem Sig2.nfFct_wf {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {x : ASig2}
    (hk : (Sig2.fct ks s x).WK Γ) (h : (Sig2.fct ks s x).WF Γ) : (Sig2.nfFct ks s x).WF Γ :=
  ⟨canon2_rootsAll (nfOrder_nodup _ _ _ _) (fun _ hi => (mem_nfOrder.mp hi).2.1) h.1,
    Sig2.flatten_wf _ _ (Sig2.WF_subst canon2_ok s hk.1 h.2.1),
    ASig2.flatten_wf _ _ (ASig2.WF_subst canon2_ok x hk.2 h.2.2)⟩

/-! ## Sorting -/

theorem insertField_perm (l : Label) (s : Sig2) :
    ∀ fs : List (Label × Sig2), (insertField l s fs).Perm ((l, s) :: fs)
  | [] => List.Perm.refl _
  | (k, t) :: fs => by
      simp only [insertField]
      split
      · exact List.Perm.refl _
      · exact ((insertField_perm l s fs).cons (k, t)).trans (List.Perm.swap _ _ _)

mutual
  theorem Row2.nfFields_perm : ∀ r : Row2,
      r.nfFields.Perm (r.fields.map fun p => (p.1, p.2.nf))
    | .nil => List.Perm.refl _
    | .cons l s r => by
        simp only [Row2.nfFields, Row2.fields, List.map_cons]
        exact (insertField_perm _ _ _).trans ((Row2.nfFields_perm r).cons _)
    | .tail t => Tail2.nfFields_perm t
  theorem Tail2.nfFields_perm : ∀ t : Tail2,
      t.nfFields.Perm (t.fields.map fun p => (p.1, p.2.nf))
    | .var _ => List.Perm.refl _
    | .nest r => Row2.nfFields_perm r
end

theorem Row2.nfFields_labels (r : Row2) : (r.nfFields.map Prod.fst).Perm r.labels := by
  have := (Row2.nfFields_perm r).map Prod.fst
  rw [List.map_map] at this
  exact this

/-! ## N2: `nf` is well-formed -/

mutual
  theorem Sig2.Rooted_nf (j : Nat) : ∀ s : Sig2, s.Rooted j → s.nf.Rooted j
    | .str r, h => Sig2.rooted_rebuild (fun p hp hr => ⟨(p.1, p.2.nf),
        (Row2.mem_nfFields r _).mpr ⟨p.2, hp, rfl⟩, Row2.Rooted_nf j r p hp hr⟩) h
    | .rcomp r, h => by
        simp only [Sig2.nf, Sig2.Rooted, Row2.ofFlat_tailVar] at h ⊢; exact h
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => by simp [Sig2.Rooted] at h
  theorem Row2.Rooted_nf (j : Nat) : ∀ r : Row2, ∀ p ∈ r.fields, p.2.Rooted j →
      p.2.nf.Rooted j
    | .nil, _, hp, _ => by simp [Row2.fields] at hp
    | .cons l s r, p, hp, hr => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.Rooted_nf j s hr
        · exact Row2.Rooted_nf j r p hp hr
    | .tail t, p, hp, hr => Tail2.Rooted_nf j t p hp hr
  theorem Tail2.Rooted_nf (j : Nat) : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.Rooted j →
      p.2.nf.Rooted j
    | .var _, _, hp, _ => by simp [Tail2.fields] at hp
    | .nest r, p, hp, hr => Row2.Rooted_nf j r p hp hr
end

theorem Row2.mem_nfFields' {r : Row2} {q : Label × Sig2} (h : q ∈ r.nfFields) :
    ∃ p ∈ r.fields, q = (p.1, p.2.nf) := by
  obtain ⟨s, hs, e⟩ := (Row2.mem_nfFields r q).mp h
  exact ⟨(q.1, s), hs, by rw [← e]⟩

mutual
  theorem Sig2.nf_wk : ∀ (s : Sig2) (Γ : Ctx2), s.WK Γ → s.nf.WK Γ
    | .val _, _, h => h
    | .typ _, _, h => h
    | .sig x, Γ, h => ASig2.nf_wk x Γ h
    | .str r, Γ, h => Row2.wk_rebuild (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_nfFields' hq
        exact Row2.nf_wk r Γ p hp (((Row2.WK_iff r Γ).mp h).1 p hp)) h
    | .rcomp r, Γ, h => Row2.wk_rebuild (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_nfFields' hq
        exact Row2.nf_wk r Γ p hp (((Row2.WK_iff r Γ).mp h).1 p hp)) h
    | .fct ks s x, Γ, h => Sig2.nfFct_wk (s := s.nf) (x := x.nf)
        ⟨Sig2.nf_wk s _ h.1, ASig2.nf_wk x _ h.2⟩
  theorem ASig2.nf_wk : ∀ (x : ASig2) (Γ : Ctx2), x.WK Γ → x.nf.WK Γ
    | .ex _ s, _, h => ASig2.nfEx_wk (s := s.nf) (Sig2.nf_wk s _ h)
  theorem Row2.nf_wk : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, p.2.WK Γ → p.2.nf.WK Γ
    | .nil, _, _, hp, _ => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp, h => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.nf_wk s Γ h
        · exact Row2.nf_wk r Γ p hp h
    | .tail t, Γ, p, hp, h => Tail2.nf_wk t Γ p hp h
  theorem Tail2.nf_wk : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, p.2.WK Γ → p.2.nf.WK Γ
    | .var _, _, _, hp, _ => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp, h => Row2.nf_wk r Γ p hp h
end

mutual
  /-- **N2** (well-formedness). -/
  theorem Sig2.nf_wf : ∀ (s : Sig2) (Γ : Ctx2), s.WK Γ → s.WF Γ → s.nf.WF Γ
    | .val _, _, _, h => h
    | .typ _, _, _, h => h
    | .sig x, Γ, hk, h => ASig2.nf_wf x Γ hk h
    | .str r, Γ, hk, ⟨hlab, hlk, hw⟩ => Row2.wf_rebuild (Row2.nfFields_labels r) (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_nfFields' hq
        exact Row2.nf_wf r Γ p hp (((Row2.WK_iff r Γ).mp hk).1 p hp)
          ((Row2.WF_iff r Γ).mp hw p hp)) hlab hlk
    | .rcomp r, Γ, hk, ⟨hlab, hlk, hw⟩ => Row2.wf_rebuild (Row2.nfFields_labels r) (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := Row2.mem_nfFields' hq
        exact Row2.nf_wf r Γ p hp (((Row2.WK_iff r Γ).mp hk).1 p hp)
          ((Row2.WF_iff r Γ).mp hw p hp)) hlab hlk
    | .fct ks s x, Γ, hk, ⟨hr, hs, hx⟩ => Sig2.nfFct_wf (s := s.nf) (x := x.nf)
        ⟨Sig2.nf_wk s _ hk.1, ASig2.nf_wk x _ hk.2⟩
        ⟨fun i hi hrow => Sig2.Rooted_nf i s (hr i hi hrow), Sig2.nf_wf s _ hk.1 hs,
          ASig2.nf_wf x _ hk.2 hx⟩
  /-- **N2** (well-formedness), abstract signatures. -/
  theorem ASig2.nf_wf : ∀ (x : ASig2) (Γ : Ctx2), x.WK Γ → x.WF Γ → x.nf.WF Γ
    | .ex _ s, _, hk, ⟨hr, hs⟩ => ASig2.nfEx_wf (s := s.nf) (Sig2.nf_wk s _ hk)
        ⟨fun i hi hrow => Sig2.Rooted_nf i s (hr i hi hrow), Sig2.nf_wf s _ hk hs⟩
  theorem Row2.nf_wf : ∀ (r : Row2) (Γ : Ctx2), ∀ p ∈ r.fields, p.2.WK Γ → p.2.WF Γ →
      p.2.nf.WF Γ
    | .nil, _, _, hp, _, _ => by simp [Row2.fields] at hp
    | .cons l s r, Γ, p, hp, hk, h => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.nf_wf s Γ hk h
        · exact Row2.nf_wf r Γ p hp hk h
    | .tail t, Γ, p, hp, hk, h => Tail2.nf_wf t Γ p hp hk h
  theorem Tail2.nf_wf : ∀ (t : Tail2) (Γ : Ctx2), ∀ p ∈ t.fields, p.2.WK Γ → p.2.WF Γ →
      p.2.nf.WF Γ
    | .var _, _, _, hp, _, _ => by simp [Tail2.fields] at hp
    | .nest r, Γ, p, hp, hk, h => Row2.nf_wf r Γ p hp hk h
end

end RowModules
