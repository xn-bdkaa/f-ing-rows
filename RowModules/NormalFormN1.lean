import RowModules.NormalFormGen

/-!
# N1 for all signatures (step 5c)

**N1.** If `Ξ ≤ Ξ'` and `Ξ' ≤ Ξ` (both well-formed) then `nf Ξ = nf Ξ'`, for every signature of
the kind-Ω fragment, nested `[= Ξ]` and functor components included.

The proof is the first-order one (`NormalForm.lean`) with three changes:
* the witnesses are shown to be inverse renamings with `Sub.trans`, `Sub.subst` and `Sub.inj`
  instead of uniqueness of witnesses (which fails in contravariant positions);
* a `[= Ξ]` component recurses into N1;
* a functor component `∀n.Σ → Ξ` repeats the argument for its own binder: the domain is
  compared contravariantly and the codomain covariantly, and both give the same renaming.
-/

namespace RowModules

/-! ## Free variables of the normal form -/

theorem mem_fv_canon_binder {n j : Nat} {order : List Nat} {l : List Nat}
    (hord : ∀ i ∈ l, i < n → i ∈ order)
    (h : j + order.length ∈ l.flatMap fun i => (canon n order i).fv) : j + n ∈ l := by
  obtain ⟨i, hi, hj⟩ := List.mem_flatMap.mp h
  by_cases hn : i < n
  · obtain ⟨k, hk, hlt, _⟩ := canon_bound hn (hord i hi hn)
    rw [hk] at hj; simp [Ty.fv] at hj; omega
  · simp [canon, hn, Ty.fv] at hj
    rwa [show j + n = i by omega]

mutual
  theorem Sig.fv_sorted_sub : ∀ (s : Sig), ∀ i ∈ s.sorted.fv, i ∈ s.fv
    | .val _, _, h => h
    | .typ _, _, h => h
    | .sig x, i, h => ASig.fv_nf_sub x i h
    | .str r, i, h => Fields.fv_sorted_sub r i h
    | .fct n a y, i, h => by
        simp only [Sig.sorted, Sig.fv] at h ⊢
        rw [mem_fv_binder] at h ⊢
        rw [List.mem_append, Sig.fv_subst, ASig.fv_subst] at h
        have hord : ∀ i ∈ a.sorted.fv ++ y.nf.fv, i < n →
            i ∈ dedupNat ((a.sorted.roots ++ a.sorted.fv ++ y.nf.fv).filter (· < n)) := by
          intro i hi hn
          exact mem_order_of_fv (by rcases List.mem_append.mp hi with hi | hi <;> simp [hi]) hn
        rcases h with h | h
        · have := mem_fv_canon_binder (fun i hi => hord i (List.mem_append_left _ hi)) h
          exact List.mem_append_left _ (Sig.fv_sorted_sub a _ this)
        · have := mem_fv_canon_binder (fun i hi => hord i (List.mem_append_right _ hi)) h
          exact List.mem_append_right _ (ASig.fv_nf_sub y _ this)
  theorem ASig.fv_nf_sub : ∀ (x : ASig), ∀ i ∈ x.nf.fv, i ∈ x.fv
    | .ex n s, i, h => by
        simp only [ASig.nf, ASig.fv] at h ⊢
        rw [mem_fv_binder] at h ⊢
        rw [Sig.fv_subst] at h
        have := mem_fv_canon_binder (fun i hi hn => mem_order_of_fv (by simp [hi]) hn) h
        exact Sig.fv_sorted_sub s _ this
  theorem Fields.fv_sorted_sub : ∀ (r : Fields), ∀ i ∈ r.sorted.fv, i ∈ r.fv
    | .nil, _, h => h
    | .cons l s r, i, h => by
        simp only [Fields.sorted] at h
        rw [Fields.mem_fv_insertSorted] at h
        simp only [Fields.fv, List.mem_append]
        rcases h with h | h
        · exact .inl (Sig.fv_sorted_sub s i h)
        · exact .inr (Fields.fv_sorted_sub r i h)
end

/-! ## Renamings leave the order and the canonical body unchanged -/

/-- `ρ` renames the variables in `L` by `g`: injective, bound (`< n'`) to bound (`< n`), outer
to outer. -/
structure RenOn (L : List Nat) (n' n : Nat) (ρ : Subst) (g : Nat → Nat) : Prop where
  var : ∀ i ∈ L, ρ i = .var (g i)
  inj : ∀ i ∈ L, ∀ j ∈ L, g i = g j → i = j
  bound : ∀ i ∈ L, (g i < n ↔ i < n')
  outer : ∀ i ∈ L, n' ≤ i → g i = i - n' + n

theorem RenOn.mono {L L' : List Nat} {n' n : Nat} {ρ : Subst} {g : Nat → Nat}
    (h : RenOn L n' n ρ g) (sub : ∀ i ∈ L', i ∈ L) : RenOn L' n' n ρ g :=
  ⟨fun i hi => h.var i (sub i hi), fun i hi j hj => h.inj i (sub i hi) j (sub j hj),
    fun i hi => h.bound i (sub i hi), fun i hi => h.outer i (sub i hi)⟩

theorem flatMap_rename {ρ : Subst} {g : Nat → Nat} {L : List Nat} (F : Ty → List Nat)
    (hF : ∀ j, F (.var j) = [j]) (h : ∀ i ∈ L, ρ i = .var (g i)) :
    L.flatMap (fun i => F (ρ i)) = L.map g := by
  induction L with
  | nil => rfl
  | cons x L ih =>
      simp only [List.flatMap_cons, List.map_cons]
      rw [h x (by simp), hF, ih fun i hi => h i (by simp [hi])]; rfl

theorem order_rename {L : List Nat} {n' n : Nat} {ρ : Subst} {g : Nat → Nat}
    (hr : RenOn L n' n ρ g) :
    dedupNat ((L.map g).filter (· < n)) = (dedupNat (L.filter (· < n'))).map g := by
  rw [List.filter_map, List.filter_congr (q := (· < n')) fun x hx => by
    simp only [Function.comp, decide_eq_decide]; exact hr.bound x hx]
  apply dedupNat_map
  intro x hx y hy e
  exact hr.inj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 e

/-- The canonical renaming after `ρ` equals the canonical renaming before. -/
theorem canon_rename {L : List Nat} {n' n : Nat} {ρ : Subst} {g : Nat → Nat}
    (hr : RenOn L n' n ρ g) (order : List Nat) (hsub : ∀ i ∈ order, i ∈ L) (i : Nat) (hi : i ∈ L)
    (hin : i < n' → i ∈ order) :
    (ρ i).subst (canon n (order.map g)) = canon n' order i := by
  rw [hr.var i hi]
  simp only [Ty.subst, canon, List.length_map]
  by_cases hb : i < n'
  · rw [if_pos ((hr.bound i hi).mpr hb), if_pos hb,
      idxOf?_map fun x hx e => hr.inj x (hsub x hx) i hi e]
  · rw [if_neg (fun h => hb ((hr.bound i hi).mp h)), if_neg hb, hr.outer i hi (by omega)]
    congr 1; omega

/-! ## From an equivalence to a renaming -/

/-- Two witnesses, one per direction, whose compositions are the identity on the variables
used on each side, are inverse renamings. -/
theorem renaming_of_roundtrip {L : List Nat} {n' n : Nat} {ρ ρ' : Subst}
    (hρ : ∀ i, n' ≤ i → ρ i = .var (i - n' + n)) (hρ' : ∀ i, n ≤ i → ρ' i = .var (i - n + n'))
    (rt : ∀ i ∈ L, (ρ i).subst ρ' = .var i) :
    RenOn L n' n ρ (fun i => match ρ i with | .var j => j | _ => 0) := by
  have hvar : ∀ i ∈ L, ρ i = .var (match ρ i with | .var j => j | _ => 0) := by
    intro i hi
    obtain ⟨j, hj⟩ := Ty.eq_var_of_subst (rt i hi)
    simp only [hj]
  refine ⟨hvar, fun i hi j hj e => ?_, fun i hi => ?_, fun i hi hn => ?_⟩
  · have a := rt i hi
    have b := rt j hj
    rw [hvar i hi, e, ← hvar j hj, b] at a
    simp only [Ty.var.injEq] at a; exact a.symm
  · constructor
    · intro hg
      refine Classical.byContradiction fun hb => ?_
      have a := hρ i (by omega)
      rw [hvar i hi] at a; simp only [Ty.var.injEq] at a
      omega
    · intro hb
      refine Classical.byContradiction fun hg => ?_
      have a := rt i hi
      rw [hvar i hi] at a
      simp only [Ty.subst] at a
      rw [hρ' _ (by omega)] at a; simp only [Ty.var.injEq] at a; omega
  · have a := hρ i hn
    rw [hvar i hi] at a; simpa using a

theorem inst_outer (n m : Nat) (ts : Nat → Ty) (i : Nat) (h : n ≤ i) :
    Subst.inst n m ts i = .var (i - n + m) := by simp [Subst.inst, show ¬ i < n by omega]

/-- `s ≤ t[ρ]` and `t ≤ s[ρ']` give `ρ' ; ρ = id` on `fv s`. -/
theorem roundtrip' {s t : Sig} {ρ ρ' : Subst} (w : s.WF)
    (h : Sub s (t.subst ρ)) (h' : Sub t (s.subst ρ')) : ∀ i ∈ s.fv, (ρ' i).subst ρ = .var i := by
  have h₁ := Sub.subst _ _ ρ h'
  rw [Sig.subst_comp] at h₁
  have h₂ := Sub.trans _ _ _ h h₁
  have h₃ : Sub (s.subst Ty.var) (s.subst (ρ'.comp ρ)) := by rw [Sig.subst_var]; exact h₂
  intro i hi
  exact (Sub.inj s Ty.var (ρ'.comp ρ) w h₃ i hi).symm

/-- Codomain version: `x[ρ] ≤ y` and `y[ρ'] ≤ x` give `ρ ; ρ' = id` on `fv x`. -/
theorem roundtripA {x y : ASig} {ρ ρ' : Subst} (w : x.WF)
    (h : ASub (x.subst ρ) y) (h' : ASub (y.subst ρ') x) : ∀ i ∈ x.fv, (ρ i).subst ρ' = .var i := by
  have h₁ := ASub.subst _ _ ρ' h
  rw [ASig.subst_comp] at h₁
  have h₂ := ASub.trans _ _ _ h₁ h'
  intro i hi
  have := ASub.inj x (ρ.comp ρ') Ty.var w (by rw [ASig.subst_var]; exact h₂) i hi
  simpa [Subst.comp] using this

/-! ## N1 -/

mutual
  theorem Sig.sorted_canonical : ∀ (s t : Sig), s.WF → t.WF → Sub s t → Sub t s →
      s.sorted = t.sorted
    | .val _, t, _, _, h, _ => by rw [Sub.inv_val' h]
    | .typ _, t, _, _, h, _ => by rw [Sub.inv_typ' h]
    | .sig x, t, w, v, h, h' => by
        obtain ⟨y, ht, h₁, h₂⟩ := Sub.inv_sig h'
        subst ht
        have k₁ : ASub x y := by cases h; assumption
        simp only [Sig.sorted, Sig.sig.injEq]
        exact ASig.nf_canonical' x y w v k₁ h₁
    | .str r, t, w, v, h, h' => by
        obtain ⟨r', ht, k'⟩ := Sub.inv_str h'
        subst ht
        have k : FSub r r' := by cases h; assumption
        simp only [Sig.sorted, Sig.str.injEq]
        refine Fields.eq_of_lookup (Fields.pairwise_sorted r w.1) (Fields.pairwise_sorted r' v.1)
          fun l => ?_
        rw [Fields.lookup_sorted l r w.1, Fields.lookup_sorted l r' v.1]
        cases hx : r.lookup l with
        | none =>
            cases hy : r'.lookup l with
            | none => rfl
            | some y =>
                obtain ⟨x, hx', _⟩ := FSub.inv k (Fields.mem_of_lookup hy)
                rw [hx] at hx'; cases hx'
        | some x =>
            obtain ⟨y, hy, hyx⟩ := FSub.inv k' (Fields.mem_of_lookup hx)
            obtain ⟨x', hx', hxy⟩ := FSub.inv k (Fields.mem_of_lookup hy)
            rw [hx] at hx'; cases hx'
            rw [hy]
            simp only [Option.map_some, Option.some.injEq]
            exact Fields.sorted_canonical r r' w.2 v.2 l x hx y hy hxy hyx
    | .fct n a x, t, w, v, h, h' => by
        obtain ⟨m, b, y, ts', ht, d', c'⟩ := Sub.inv_fct h'
        subst ht
        obtain ⟨_, _, _, ts, e, d, c⟩ := Sub.inv_fct h
        simp only [Sig.fct.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        -- ρ : a-side variables → b-side context, ρ' back
        generalize hρ : Subst.inst n m ts = ρ at d c
        generalize hρ' : Subst.inst m n ts' = ρ' at d' c'
        have ρout : ∀ i, n ≤ i → ρ i = .var (i - n + m) := fun i hi => hρ ▸ inst_outer n m ts i hi
        have ρ'out : ∀ i, m ≤ i → ρ' i = .var (i - m + n) := fun i hi => hρ' ▸ inst_outer m n ts' i hi
        -- ρ ; ρ' is the identity on the a-side (domain contravariant, codomain covariant)
        have rta : ∀ i ∈ a.fv, (ρ i).subst ρ' = .var i := roundtrip' w.1 d' d
        have rtx : ∀ i ∈ x.fv, (ρ i).subst ρ' = .var i := roundtripA w.2 c c'
        have rtb : ∀ i ∈ b.fv, (ρ' i).subst ρ = .var i := roundtrip' v.1 d d'
        -- the b-side is the a-side renamed
        have hb : Sub (a.subst ρ) b := by
          have := Sub.subst _ _ ρ d'
          rwa [Sig.subst_comp, Sig.subst_ext_fv' (σ := ρ'.comp ρ) (τ := Ty.var) b rtb,
            Sig.subst_var] at this
        have hy : ASub y (x.subst ρ) := by
          have := ASub.subst _ _ ρ c'
          rw [ASig.subst_comp] at this
          have rty : ∀ i ∈ y.fv, (ρ' i).subst ρ = .var i := roundtripA v.2 c' c
          rwa [ASig.subst_ext_fv' (σ := ρ'.comp ρ) (τ := Ty.var) y rty, ASig.subst_var] at this
        have eb : b.sorted = a.sorted.subst ρ := by
          rw [Sig.sorted_canonical b (a.subst ρ) v.1 (Sig.WF_subst ρ a w.1) d hb,
            Sig.sorted_subst']
        have ey : y.nf = x.nf.subst ρ := by
          rw [ASig.nf_canonical' y (x.subst ρ) v.2 (ASig.WF_subst ρ x w.2) hy c, ASig.nf_subst]
        -- ρ is a renaming on the variables of the normalised a-side
        let L := a.sorted.roots ++ a.sorted.fv ++ x.nf.fv
        have hL : ∀ i ∈ L, (ρ i).subst ρ' = .var i := by
          intro i hi
          simp only [L, List.mem_append] at hi
          rcases hi with (hi | hi) | hi
          · exact rta i (Sig.fv_sorted_sub a i (Sig.roots_sub_fv' _ i hi))
          · exact rta i (Sig.fv_sorted_sub a i hi)
          · exact rtx i (ASig.fv_nf_sub x i hi)
        have hr := renaming_of_roundtrip ρout ρ'out hL
        have hmap : (a.sorted.subst ρ).roots ++ (a.sorted.subst ρ).fv ++ (x.nf.subst ρ).fv =
            L.map (fun i => match ρ i with | .var j => j | _ => 0) := by
          simp only [L, List.map_append]
          rw [Sig.roots_subst, Sig.fv_subst, ASig.fv_subst,
            flatMap_rename rootOf (fun _ => rfl) fun i hi => hr.var i (by simp [L, hi]),
            flatMap_rename Ty.fv (fun _ => rfl) fun i hi => hr.var i (by simp [L, hi]),
            flatMap_rename Ty.fv (fun _ => rfl) fun i hi => hr.var i (by simp [L, hi])]
        have hsub : ∀ i ∈ dedupNat (L.filter (· < n)), i ∈ L := fun i hi =>
          (List.mem_filter.mp (mem_dedupNat.mp hi)).1
        have hin : ∀ i ∈ L, i < n → i ∈ dedupNat (L.filter (· < n)) := fun i hi hn =>
          mem_dedupNat.mpr (List.mem_filter.mpr ⟨hi, by simp [hn]⟩)
        simp only [Sig.sorted]
        rw [eb, ey, hmap, order_rename hr]
        congr 1
        · simp only [List.length_map]; rfl
        · rw [Sig.subst_comp]
          symm; apply Sig.subst_ext_fv'; intro i hi
          have hiL : i ∈ L := by simp [L, hi]
          exact canon_rename hr _ hsub i hiL (hin i hiL)
        · rw [ASig.subst_comp]
          symm; apply ASig.subst_ext_fv'; intro i hi
          have hiL : i ∈ L := by simp [L, hi]
          exact canon_rename hr _ hsub i hiL (hin i hiL)
  termination_by s t => s.size + t.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega
  theorem ASig.nf_canonical' : ∀ (x y : ASig), x.WF → y.WF → ASub x y → ASub y x → x.nf = y.nf
    | .ex n s, .ex n' s', w, v, h, h' => by
        obtain ⟨ts, hs⟩ := ASub.inv h
        obtain ⟨ts', hs'⟩ := ASub.inv h'
        generalize hρ : Subst.inst n' n ts = ρ at hs
        generalize hρ' : Subst.inst n n' ts' = ρ' at hs'
        have ρout : ∀ i, n' ≤ i → ρ i = .var (i - n' + n) := fun i hi => hρ ▸ inst_outer n' n ts i hi
        have ρ'out : ∀ i, n ≤ i → ρ' i = .var (i - n + n') := fun i hi => hρ' ▸ inst_outer n n' ts' i hi
        have rt : ∀ i ∈ s.fv, (ρ' i).subst ρ = .var i := roundtrip' w hs hs'
        have rt' : ∀ i ∈ s'.fv, (ρ i).subst ρ' = .var i := roundtrip' v hs' hs
        have hback : Sub (s'.subst ρ) s := by
          have := Sub.subst _ _ ρ hs'
          rwa [Sig.subst_comp, Sig.subst_ext_fv' (σ := ρ'.comp ρ) (τ := Ty.var) s rt,
            Sig.subst_var] at this
        have es : s.sorted = s'.sorted.subst ρ := by
          rw [Sig.sorted_canonical s (s'.subst ρ) w (Sig.WF_subst ρ s' v) hs hback,
            Sig.sorted_subst']
        let L := s'.sorted.roots ++ s'.sorted.fv
        have hL : ∀ i ∈ L, (ρ i).subst ρ' = .var i := by
          intro i hi
          simp only [L, List.mem_append] at hi
          rcases hi with hi | hi
          · exact rt' i (Sig.fv_sorted_sub s' i (Sig.roots_sub_fv' _ i hi))
          · exact rt' i (Sig.fv_sorted_sub s' i hi)
        have hr := renaming_of_roundtrip ρout ρ'out hL
        have hmap : (s'.sorted.subst ρ).roots ++ (s'.sorted.subst ρ).fv = L.map (fun i => match ρ i with | .var j => j | _ => 0) := by
          simp only [L, List.map_append]
          rw [Sig.roots_subst, Sig.fv_subst,
            flatMap_rename rootOf (fun _ => rfl) fun i hi => hr.var i (by simp [L, hi]),
            flatMap_rename Ty.fv (fun _ => rfl) fun i hi => hr.var i (by simp [L, hi])]
        have hsub : ∀ i ∈ dedupNat (L.filter (· < n')), i ∈ L := fun i hi =>
          (List.mem_filter.mp (mem_dedupNat.mp hi)).1
        have hin : ∀ i ∈ L, i < n' → i ∈ dedupNat (L.filter (· < n')) := fun i hi hn =>
          mem_dedupNat.mpr (List.mem_filter.mpr ⟨hi, by simp [hn]⟩)
        simp only [ASig.nf]
        rw [es, hmap, order_rename hr]
        congr 1
        · simp only [List.length_map]; rfl
        rw [Sig.subst_comp]
        apply Sig.subst_ext_fv'; intro i hi
        have hiL : i ∈ L := by simp [L, hi]
        exact canon_rename hr _ hsub i hiL (hin i hiL)
  termination_by x y => x.size + y.size
  decreasing_by
    all_goals simp_wf
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega
  /-- Row version: components at the same label of two mutually-subtyped rows. -/
  theorem Fields.sorted_canonical : ∀ (r r' : Fields), r.WF → r'.WF → ∀ l x, r.lookup l = some x →
      ∀ y, r'.lookup l = some y → Sub x y → Sub y x → x.sorted = y.sorted
    | .nil, _, _, _, _, _, h, _, _, _, _ => by simp [Fields.lookup] at h
    | .cons k s r, r', w, v, l, x, h, y, hy, hxy, hyx => by
        have := Fields.size_lookup hy
        simp only [Fields.lookup] at h
        split at h
        · cases h
          exact Sig.sorted_canonical s y w.1 (Fields.WF_of_mem v (Fields.mem_of_lookup hy)) hxy hyx
        · exact Fields.sorted_canonical r r' w.2 v l x h y hy hxy hyx
  termination_by r r' => r.size + r'.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Fields.size]
    all_goals omega
end

/-- **N1** for the whole kind-Ω fragment. -/
theorem ASig.nf_unique {x y : ASig} (wx : x.WF) (wy : y.WF) (h : ASub x y) (h' : ASub y x) :
    x.nf = y.nf :=
  ASig.nf_canonical' x y wx wy h h'

/-- Conversely, equal normal forms mean equivalent signatures. -/
theorem ASig.equiv_of_nf {x y : ASig} (wx : x.WF) (wy : y.WF) (e : x.nf = y.nf) :
    ASub x y ∧ ASub y x := by
  obtain ⟨_, x₁, x₂⟩ := ASig.nf_good x wx
  obtain ⟨_, y₁, y₂⟩ := ASig.nf_good y wy
  rw [e] at x₁ x₂
  exact ⟨ASub.trans _ _ _ x₁ y₂, ASub.trans _ _ _ y₁ x₂⟩

end RowModules
