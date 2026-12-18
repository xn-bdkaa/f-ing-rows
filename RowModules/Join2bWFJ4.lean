import RowModules.Join2bFits
import RowModules.FingSound

/-!
# The 2b join's result is well-formed under J4's hypotheses (gap 1)

Plan in `notes.md` ("Plan: the J4 2b WF conjunct"). This file: subtyping reflects rootedness
(F3), so that variables rooted in an operand are rooted in the join's body, which is below the
operands under the join's substitution.
-/

namespace RowModules

mutual
  /-- **Subtyping reflects rootedness**: a row variable rooted in the larger signature is rooted
  in the smaller one (records keep the larger one's fields and its tail). -/
  theorem SubH.rooted : ∀ {Γ : Ctx2} {n : Nat} {a b : Sig2} {j : Nat}, SubH Γ n a b →
      b.Rooted j → a.Rooted j
    | _, _, _, _, _, .refl, h => h
    | _, _, _, _, _, .sig _ _, h => h.elim
    | _, _, .str r₁, .str r₂, j, .str g ht, h => by
        rcases h with h | h
        · left
          rcases ht with ht | ht
          · rw [ht] at h; cases h
          · rw [← ht]; exact h
        · right
          obtain ⟨⟨l, c⟩, hp, hr⟩ := Row2.mem_of_RootedIn h
          obtain ⟨s₁, hm, hs⟩ := FSubH.inv g hp
          exact Row2.RootedIn_of_mem hm (SubH.rooted hs hr)
    | _, _, .rcomp r₁, .rcomp r₂, j, .rcomp h₁ _, h => by
        simp only [Sig2.Rooted] at h ⊢
        cases h₁ with
        | refl => exact h
        | str _ ht =>
            rcases ht with ht | ht
            · rw [ht] at h; cases h
            · rw [← ht]; exact h
    | _, _, _, _, _, .fct _ _ _ _ _, h => h.elim
end

/-! ## F5: the meet's variables are the operands' or rooted in it -/

section MeetRooted

variable {Γ : Ctx2} {flex : Nat → Bool}

mutual
  theorem Sig2.meetB_rooted : ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
      Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') →
      ∀ j ∈ m.rowFv, j ∈ s₁.rowFv ∨ j ∈ s₂.rowFv ∨ m.Rooted j
    | c, .str r₁, .str r₂, m, o, c', h => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            intro j hj
            have hR : ∀ p ∈ fs ++ r₂.fields.filter (·.1 ∉ r₁.labels),
                p ∈ (Row2.ofFlat (fs ++ r₂.fields.filter (·.1 ∉ r₁.labels)) t).fields := by
              intro p hp; rw [Row2.ofFlat_fields]; exact hp
            rcases Row2.rowFv_ofFlat hj with ⟨p, hp, hj⟩ | hj
            · rcases List.mem_append.mp hp with hp' | hp'
              · rcases Row2.meetLB_rooted c r₁ r₂ fs o₀ c₁ hm p hp' j hj with h | h | h
                · exact .inl h
                · exact .inr (.inl h)
                · exact .inr (.inr (.inr (Row2.RootedIn_of_mem (hR p hp) h)))
              · exact .inr (.inl (Row2.rowFv_fields _ p (List.mem_filter.mp hp').1 j hj))
            · obtain ⟨hs, -⟩ := meetTail_shape ht
              rcases hs with e | e | e | ⟨-, e⟩
              · rw [e] at hj; cases hj
              · exact .inl (Row2.tailVar_mem_rowFv (by rw [← e, hj]))
              · exact .inr (.inl (Row2.tailVar_mem_rowFv (by rw [← e, hj])))
              · exact .inr (.inr (.inl (by rw [Row2.ofFlat_tailVar, hj])))
          · cases h
        · cases h
    | c, .val _, .val _, m, o, c', h | c, .typ _, .typ _, m, o, c', h
    | c, .sig _, .sig _, m, o, c', h | c, .rcomp _, .rcomp _, m, o, c', h
    | c, .fct _ _ _, .fct _ _ _, m, o, c', h => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro j hj; exact .inl hj
    | c, .val _, .typ _, _, _, _, h | c, .val _, .str _, _, _, _, h
    | c, .val _, .sig _, _, _, _, h | c, .val _, .rcomp _, _, _, _, h
    | c, .val _, .fct _ _ _, _, _, _, h | c, .typ _, .val _, _, _, _, h
    | c, .typ _, .str _, _, _, _, h | c, .typ _, .sig _, _, _, _, h
    | c, .typ _, .rcomp _, _, _, _, h | c, .typ _, .fct _ _ _, _, _, _, h
    | c, .str _, .val _, _, _, _, h | c, .str _, .typ _, _, _, _, h
    | c, .str _, .sig _, _, _, _, h | c, .str _, .rcomp _, _, _, _, h
    | c, .str _, .fct _ _ _, _, _, _, h | c, .sig _, .val _, _, _, _, h
    | c, .sig _, .typ _, _, _, _, h | c, .sig _, .str _, _, _, _, h
    | c, .sig _, .rcomp _, _, _, _, h | c, .sig _, .fct _ _ _, _, _, _, h
    | c, .rcomp _, .val _, _, _, _, h | c, .rcomp _, .typ _, _, _, _, h
    | c, .rcomp _, .str _, _, _, _, h | c, .rcomp _, .sig _, _, _, _, h
    | c, .rcomp _, .fct _ _ _, _, _, _, h
    | c, .fct _ _ _, .val _, _, _, _, h | c, .fct _ _ _, .typ _, _, _, _, h
    | c, .fct _ _ _, .str _, _, _, _, h | c, .fct _ _ _, .sig _, _, _, _, h
    | c, .fct _ _ _, .rcomp _, _, _, _, h => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_rooted : ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2))
      (o : MeetOut) (c' : Nat), Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
      ∀ p ∈ fs, ∀ j ∈ p.2.rowFv, j ∈ r₁.rowFv ∨ j ∈ r₂.rowFv ∨ p.2.Rooted j
    | c, .nil, _, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro p hp; simp at hp
    | c, .cons l s r, r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        have hsub : ∀ j ∈ r.rowFv, j ∈ (Row2.cons l s r).rowFv := fun j hj => by
          simp [Row2.rowFv, hj]
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            intro p hp j hj
            rcases List.mem_cons.mp hp with rfl | hp
            · exact .inl (by simp [Row2.rowFv, hj])
            · rcases Row2.meetLB_rooted c r r₂ m o₀ c₁ hr p hp j hj with h | h | h
              · exact .inl (hsub j h)
              · exact .inr (.inl h)
              · exact .inr (.inr h)
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              intro p hp j hj
              rcases List.mem_cons.mp hp with rfl | hp
              · rcases Sig2.meetB_rooted c₁ s s' ms o' c₂ hms j hj with h | h | h
                · exact .inl (by simp [Row2.rowFv, h])
                · exact .inr (.inl (Row2.rowFv_fields _ _ (List.mem_of_lookup hl) j h))
                · exact .inr (.inr h)
              · rcases Row2.meetLB_rooted c r r₂ m o₀ c₁ hr p hp j hj with h | h | h
                · exact .inl (hsub j h)
                · exact .inr (.inl h)
                · exact .inr (.inr h)
            · cases h
    | c, .tail (.var _), _, fs, o, c', h => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        intro p hp; simp at hp
    | c, .tail (.nest r), r₂, fs, o, c', h => by
        simp only [Row2.meetLB] at h
        intro p hp j hj
        rcases Row2.meetLB_rooted c r r₂ fs o c' h p hp j hj with h | h | h
        · exact .inl (by simpa [Row2.rowFv, Tail2.rowFv] using h)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
end

end MeetRooted

/-! ## F6: every result binder occurring in the body is rooted -/

/-- The join's substitution on a row: the fields of its resolution, then its resolved tail. -/
theorem joinSol_row {flex : Nat → Bool} {σ : Subst2} {φ : RBind} (hI : BindInv φ)
    (hk : ∀ x ∈ φ, flex x.1 = true) (hφ : Resp σ φ) (θ : Subst) (f : Nat → Nat) (v : Nat) :
    ((joinSol flex θ φ f).row v).fields =
        (φ.resolve [] (some v)).1.map (fun p => (p.1, p.2.subst (joinSol flex θ φ f))) ∧
      ((joinSol flex θ φ f).row v).tailVar = (φ.resolve [] (some v)).2.map f := by
  have e := joinSol_eqv flex θ φ f
  obtain ⟨a₁, a₂⟩ := flatI_eqv e ([], some v)
  obtain ⟨b₁, b₂⟩ := flatI_comp (σ := sol flex φ) (joinRen_rowRen θ f) ([], some v)
  obtain ⟨c₁, c₂⟩ := sol_tail (flex := flex) hI hk hφ (some v)
  refine ⟨?_, ?_⟩
  · have : flatI (joinSol flex θ φ f) ([], some v) = ((joinSol flex θ φ f).row v).fields := by
      simp [flatI_eq, tailF]
    rw [← this, a₁, b₁, flatI_eq]
    simp only [List.map_nil, List.nil_append, c₁, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, Sig2.subst_comp]
    rw [Sig2.subst_ext e]
  · have : tailI (joinSol flex θ φ f) ([], some v) = ((joinSol flex θ φ f).row v).tailVar := rfl
    rw [← this, a₂, b₂]
    simp only [tailI, Option.bind_some] at c₂ ⊢
    rw [show (sol flex φ).row v = (sol flex φ).row v from rfl] at c₂
    exact congrArg _ c₂

/-- A rigid row is renamed. -/
theorem joinSol_rigid {flex : Nat → Bool} {φ : RBind} (θ : Subst) (f : Nat → Nat) {v : Nat}
    (hv : flex v = false) : (joinSol flex θ φ f).row v = .var (f v) := by
  simp [joinSol, Subst2.postRen, rowsSubst, hv, Tail2.rename]

theorem joinKinds_isRow (base : List Kind2) (solved : List Nat) (sol : List (List Label × Tail2))
    (body : Sig2) (i : Nat) :
    ((joinKinds base solved sol body)[i]?).map Kind2.isRow = (base[i]?).map Kind2.isRow := by
  simp only [joinKinds, List.getElem?_mapIdx]
  cases base[i]? with
  | none => rfl
  | some k => cases k <;> simp only [Option.map_some] <;> (try split) <;> rfl

theorem resolve_unbound {φ : RBind} {v : Nat} (h : φ.lookup v = none) :
    φ.resolve [] (some v) = ([], some v) := by
  simp [RBind.resolve, resolveR, h]

/-- **F6: the join's body roots every result row it mentions**, when the operands root their row
binders. A result row in the body is the image of a variable of the meet's result: its tail is
rooted where that variable is (in the meet, or in an operand that the body is below), and its
fields come from operand fields, whose variables are again handled along the solver's ranking. -/
theorem joinBody_rootsOcc {Γ Γ₁ Γ₂ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {m : Sig2}
    {o : MeetOut} {c c' : Nat} {φ : RBind} {P : List (Sig2 × Sig2)} {θ : Subst} {σ : Subst2}
    {τ : Subst2} (B : Nat)
    (hτ : τ = joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ
      (joinOut (ks₂ ++ ks₁).length Γ.length B))
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hrt₁ : (Sig2.str r₁).RootsAll ks₁) (hrt₂ : (Sig2.str r₂).RootsAll ks₂)
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hsol : solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c'))
    (hI : BindInv φ) (hk : ∀ x ∈ φ, joinFlexOf (ks₂ ++ ks₁) Γ.length x.1 = true)
    (hφ : Resp σ φ)
    (low₁ : Sub2 Γ₁ (m.subst τ) (((Sig2.str r₁).rename (joinLeft ks₂.length)).subst τ))
    (low₂ : Sub2 Γ₂ (m.subst τ)
      (((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)).subst τ)) :
    (m.subst τ).RootsOcc (joinKs Γ (ks₂ ++ ks₁) φ τ B m) := by
  generalize hflex : joinFlexOf (ks₂ ++ ks₁) Γ.length = flex at *
  have hn : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
  have wk₁ := Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx
  have wk₂ := Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky
  have hlen : (ks₂ ++ ks₁ ++ Γ).length = (ks₂ ++ ks₁).length + Γ.length := by
    simp only [List.length_append]
  -- the solver's components use only the operands' variables
  have hQ : CompClosed (fun s : Sig2 => s.WK (ks₂ ++ ks₁ ++ Γ)) :=
    ⟨fun r p h hp => Row2.WK_fields h p hp, fun r h => h⟩
  obtain ⟨pe, pa⟩ := Sig2.meetB_parts hQ _ _ _ _ _ _ hm wk₁ wk₂
  have hQf : ∀ e ∈ o.roweqs, (∀ p ∈ e.1.fields, p.2.WK (ks₂ ++ ks₁ ++ Γ)) ∧
      ∀ p ∈ e.2.fields, p.2.WK (ks₂ ++ ks₁ ++ Γ) :=
    fun e he => ⟨Row2.WK_fields (pe e he).1, Row2.WK_fields (pe e he).2⟩
  have hAf : ∀ x ∈ o.absorb, ∀ p ∈ x.2.1, p.2.WK (ks₂ ++ ks₁ ++ Γ) := fun x hx p hp => by
    obtain ⟨r, hr, hpr⟩ := (pa x hx).2.2.1 p hp
    exact Row2.WK_fields hr p hpr
  obtain ⟨-, hφwk⟩ := solveRows_wk hQf hAf hsol
  have comp : ∀ v, ∀ q ∈ (φ.resolve [] (some v)).1, ∀ w ∈ q.2.rowFv,
      w < (ks₂ ++ ks₁).length + Γ.length := fun v q hq w hw => by
    rcases resolveR_fields _ _ _ q hq with h | ⟨x, hx, h⟩
    · simp at h
    · rw [← hlen]; exact (Sig2.fv_lt (hφwk x hx q h)).2 w hw
  have fv₁ := (Sig2.fv_lt wk₁).2
  have fv₂ := (Sig2.fv_lt wk₂).2
  rw [hlen] at fv₁ fv₂
  -- a variable rooted in an operand or in the meet roots its image's tail in the body
  have AR : ∀ v z, flex v = true → (v < (ks₂ ++ ks₁).length + Γ.length ∨ v ∈ m.rowFv) →
      (τ.row v).tailVar = some z → (m.subst τ).Rooted z := by
    intro v z hf hv ht
    by_cases hvn : v < (ks₂ ++ ks₁).length
    · have hk' : Kind2.isRowO (ks₂ ++ ks₁)[v]? = true := by
        rw [← hflex] at hf
        simp only [joinFlexOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
        rcases hf with ⟨-, h⟩ | h
        · exact h
        · omega
      by_cases h2 : v < ks₂.length
      · rw [List.getElem?_append_left h2, List.getElem?_eq_getElem h2] at hk'
        have hr : ks₂[v].isRow = true := by
          revert hk'; cases ks₂[v] <;> simp [Kind2.isRowO, Kind2.isRow]
        have := Sig2.Rooted_rename (joinRight ks₁.length ks₂.length) v _ (hrt₂ v h2 hr)
        rw [show joinRight ks₁.length ks₂.length v = v by simp [joinRight, h2]] at this
        obtain ⟨_, hs⟩ := low₂
        exact SubH.rooted hs (Sig2.Rooted_subst' τ ht _ this)
      · have h1 : v - ks₂.length < ks₁.length := by omega
        rw [List.getElem?_append_right (by omega), List.getElem?_eq_getElem h1] at hk'
        have hr : ks₁[v - ks₂.length].isRow = true := by
          revert hk'; cases ks₁[v - ks₂.length] <;> simp [Kind2.isRowO, Kind2.isRow]
        have := Sig2.Rooted_rename (joinLeft ks₂.length) (v - ks₂.length) _ (hrt₁ _ h1 hr)
        rw [show joinLeft ks₂.length (v - ks₂.length) = v by simp [joinLeft]; omega] at this
        obtain ⟨_, hs⟩ := low₁
        exact SubH.rooted hs (Sig2.Rooted_subst' τ ht _ this)
    · have hge : (ks₂ ++ ks₁).length + Γ.length ≤ v := by
        rw [← hflex] at hf
        simp only [joinFlexOf, hvn, decide_false, Bool.false_and, Bool.false_or,
          decide_eq_true_eq] at hf
        exact hf
      have hvm : v ∈ m.rowFv := hv.resolve_left (by omega)
      rcases Sig2.meetB_rooted _ _ _ _ _ _ hm v hvm with h | h | h
      · exact absurd (fv₁ v h) (by omega)
      · exact absurd (fv₂ v h) (by omega)
      · exact Sig2.Rooted_subst' τ ht m h
  -- the induction along the solver's ranking
  let rk : Nat → Nat := fun v => if (φ.lookup v).isSome then szRank σ φ v + 1 else 0
  have key : ∀ N v, rk v < N → (v < (ks₂ ++ ks₁).length + Γ.length ∨ v ∈ m.rowFv) →
      ∀ z ∈ (τ.row v).rowFv, z < B + (ks₂ ++ ks₁).length →
      (z < B ∨ Kind2.isRowO (ks₂ ++ ks₁)[z - B]? = true) → (m.subst τ).Rooted z := by
    intro N
    induction N with
    | zero => intro v h; omega
    | succ N ih =>
      intro v hrk hv z hz hzB hzK
      obtain ⟨eF, eT⟩ := joinSol_row (flex := flex) hI hk hφ θ (joinOut (ks₂ ++ ks₁).length Γ.length B) v
      rw [← hτ] at eF eT
      rw [Tail2.rowFv_eq, List.mem_append] at hz
      rcases hz with hz | hz
      · obtain ⟨p, hp, hzp⟩ := List.mem_flatMap.mp hz
        rw [eF] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        obtain ⟨w, hw, hzw⟩ := Sig2.mem_rowFv_subst q.2 τ z hzp
        refine ih w ?_ (.inl (comp v q hq w hw)) z hzw hzB hzK
        cases hlv : φ.lookup v with
        | none => rw [resolve_unbound hlv] at hq; simp at hq
        | some b =>
          have hres : w ∈ (φ.res₀ v).rowFv := Row2.mem_rowFv_ofFlat (.inl ⟨q, hq, hw⟩)
          have hrv : rk v = szRank σ φ v + 1 := by simp [rk, hlv]
          cases hlw : φ.lookup w with
          | none =>
            have : rk w = 0 := by simp [rk, hlw]
            omega
          | some b' =>
            have := szRank_edge (flex := flex) hI hφ v w (by simp [hlv]) hres
              (hk _ (mem_of_lookup_eq_some hlw)) (by simp [hlw])
            have hrw : rk w = szRank σ φ w + 1 := by simp [rk, hlw]
            omega
      · have ht : (τ.row v).tailVar = some z := by
          revert hz; cases (τ.row v).tailVar <;> simp [eq_comm]
        cases hf : flex v
        · rw [hτ, joinSol_rigid θ _ hf] at ht
          simp only [Tail2.tailVar, Option.some.injEq] at ht
          subst ht
          have hvg : v < (ks₂ ++ ks₁).length + Γ.length := by
            refine Nat.lt_of_not_le fun h => ?_
            rw [← hflex] at hf
            simp [joinFlexOf] at hf
            omega
          simp only [joinOut, hvg, ite_true] at hzB hzK
          by_cases hvn : v < (ks₂ ++ ks₁).length
          · rw [← hflex] at hf
            simp only [joinFlexOf, hvn, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hf
            rw [show v + B - B = v by omega] at hzK
            rcases hzK with h | h
            · omega
            · rw [hf.1] at h; cases h
          · omega
        · exact AR v z hf hv ht
  -- assemble
  intro i hi hrow hfv
  obtain ⟨y, hy, hzy⟩ := Sig2.mem_rowFv_subst m τ i hfv
  have hi' : i < B + (ks₂ ++ ks₁).length := by
    have := joinKs_length Γ (ks₂ ++ ks₁) φ τ B m
    omega
  have hK : i < B ∨ Kind2.isRowO (ks₂ ++ ks₁)[i - B]? = true := by
    by_cases hiB : i < B
    · exact .inl hiB
    · right
      have e := joinKinds_isRow (List.replicate B (.row []) ++ (ks₂ ++ ks₁))
        (φ.map fun e => joinOut (ks₂ ++ ks₁).length Γ.length B e.1)
        (φ.map fun e => (Kind2.rowLabels (ks₂ ++ ks₁)[e.1]?, τ.row e.1)) (m.subst τ) i
      have e' : (joinKs Γ (ks₂ ++ ks₁) φ τ B m)[i]? = some (joinKs Γ (ks₂ ++ ks₁) φ τ B m)[i] :=
        List.getElem?_eq_getElem hi
      simp only [joinKs] at e' hrow
      rw [e', Option.map_some, hrow, List.getElem?_append_right (by simp; omega),
        List.length_replicate] at e
      have hb : i - B < (ks₂ ++ ks₁).length := by omega
      rw [List.getElem?_eq_getElem hb] at e ⊢
      revert e; cases (ks₂ ++ ks₁)[i - B] <;> simp [Kind2.isRowO, Kind2.isRow]
  exact key _ y (Nat.lt_succ_self _) (.inr hy) i hzy hi' hK

/-! ## Reflecting well-formedness through an instantiation -/

mutual
  theorem Sig2.rooted_mem {i : Nat} : ∀ {s : Sig2}, s.Rooted i → i ∈ s.rowFv
    | .str r, h => by
        rcases h with h | h
        · exact Row2.tailVar_rowFv r i h
        · exact Row2.rootedIn_mem h
    | .rcomp r, h => Row2.tailVar_rowFv r i h
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => h.elim
  theorem Row2.rootedIn_mem {i : Nat} : ∀ {r : Row2}, r.RootedIn i → i ∈ r.rowFv
    | .nil, h => h.elim
    | .cons _ s r, h => by
        simp only [Row2.RootedIn] at h
        simp only [Row2.rowFv, List.mem_append]
        rcases h with h | h
        · exact .inl (Sig2.rooted_mem h)
        · exact .inr (Row2.rootedIn_mem h)
    | .tail (.var _), h => h.elim
    | .tail (.nest r), h => by
        simp only [Row2.RootedIn, Tail2.RootedIn] at h
        simpa [Row2.rowFv, Tail2.rowFv] using Row2.rootedIn_mem h
end

theorem Tail2.rootedIn_mem {i : Nat} : ∀ {t : Tail2}, t.RootedIn i → i ∈ t.rowFv
  | .var _, h => h.elim
  | .nest _, h => Row2.rootedIn_mem h

section Unsubst

variable {W : Subst2} {i : Nat}

mutual
  /-- Rootedness reflects through a substitution whose images do not mention `i`, except the
  variable `i` itself sent to itself. -/
  theorem Sig2.Rooted_unsubst (hW : ∀ j, i ∈ (W.row j).rowFv → j = i ∧ W.row j = .var i) :
      ∀ s : Sig2, (s.subst W).Rooted i → s.Rooted i
    | .str r, h => by
        simp only [Sig2.subst, Sig2.Rooted] at h ⊢
        rcases h with h | h
        · left
          rw [Row2.subst_tailVar] at h
          cases ht : r.tailVar with
          | none => rw [ht] at h; cases h
          | some j =>
            rw [ht] at h
            have hm : i ∈ (W.row j).rowFv := by
              rw [Tail2.rowFv_eq]; simp only [Option.bind_some] at h; simp [h]
            rw [(hW j hm).1]
        · exact .inr (Row2.RootedIn_unsubst hW r h)
    | .rcomp r, h => by
        simp only [Sig2.subst, Sig2.Rooted] at h ⊢
        rw [Row2.subst_tailVar] at h
        cases ht : r.tailVar with
        | none => rw [ht] at h; cases h
        | some j =>
          rw [ht] at h
          have hm : i ∈ (W.row j).rowFv := by
            rw [Tail2.rowFv_eq]; simp only [Option.bind_some] at h; simp [h]
          rw [(hW j hm).1]
    | .val _, h | .typ _, h | .sig _, h | .fct _ _ _, h => by
        simp [Sig2.subst, Sig2.Rooted] at h
  theorem Row2.RootedIn_unsubst (hW : ∀ j, i ∈ (W.row j).rowFv → j = i ∧ W.row j = .var i) :
      ∀ r : Row2, (r.subst W).RootedIn i → r.RootedIn i
    | .nil, h => h
    | .cons _ s r, h => by
        simp only [Row2.subst, Row2.RootedIn] at h ⊢
        rcases h with h | h
        · exact .inl (Sig2.Rooted_unsubst hW s h)
        · exact .inr (Row2.RootedIn_unsubst hW r h)
    | .tail (.var j), h => by
        simp only [Row2.subst, Tail2.subst, Row2.RootedIn] at h
        have e := (hW j (Tail2.rootedIn_mem h)).2
        rw [e] at h; exact h.elim
    | .tail (.nest r), h => by
        simp only [Row2.subst, Tail2.subst, Row2.RootedIn, Tail2.RootedIn] at h ⊢
        exact Row2.RootedIn_unsubst hW r h
end

end Unsubst

theorem lift_hW (W : Subst2) {k i : Nat} (hi : i < k) :
    ∀ j, i ∈ ((W.lift k).row j).rowFv → j = i ∧ (W.lift k).row j = .var i := by
  intro j h
  by_cases hj : j < k
  · simp only [Subst2.lift, hj, ite_true, Tail2.rowFv, List.mem_singleton] at h ⊢
    exact ⟨h.symm, by rw [h]⟩
  · simp only [Subst2.lift, hj, ite_false, Tail2.shift, Tail2.rename_eq_subst] at h
    obtain ⟨j₀, -, h⟩ := Tail2.mem_rowFv_subst _ _ i h
    simp only [Subst2.ofRen, Tail2.rowFv, List.mem_singleton] at h
    omega

theorem Sig2.RootsAll_unsubst {W : Subst2} {ks : List Kind2} {s : Sig2}
    (h : (s.subst (W.lift ks.length)).RootsAll ks) : s.RootsAll ks :=
  fun i hi hr => Sig2.Rooted_unsubst (lift_hW W hi) s (h i hi hr)

/-- `W` sends each variable either to a variable of the same kind in Θ, or the variable's
constraint covers the labels `A j` next to it. -/
def ReflOk (Δ Θ : Ctx2) (W : Subst2) (A : Nat → List Label) : Prop :=
  ∀ j, (∃ j', W.row j = .var j' ∧ Θ[j']? = Δ[j]?) ∨
    (∀ L, Δ[j]? = some (.row L) → ∀ l ∈ A j, l ∈ L)

theorem ReflOk.mono {Δ Θ : Ctx2} {W : Subst2} {A A' : Nat → List Label} (h : ReflOk Δ Θ W A)
    (hA : ∀ j, ∀ l ∈ A' j, l ∈ A j) : ReflOk Δ Θ W A' := fun j =>
  (h j).imp id fun h' L hL l hl => h' L hL l (hA j l hl)

theorem ReflOk.lift {Δ Θ : Ctx2} {W : Subst2} {A A' : Nat → List Label} (ks : List Kind2)
    (h : ReflOk Δ Θ W A) (hA : ∀ j, ∀ l ∈ A' (j + ks.length), l ∈ A j) :
    ReflOk (ks ++ Δ) (ks ++ Θ) (W.lift ks.length) A' := by
  intro j
  by_cases hj : j < ks.length
  · left
    refine ⟨j, by simp [Subst2.lift, hj], ?_⟩
    rw [List.getElem?_append_left hj, List.getElem?_append_left hj]
  · have e : j = (j - ks.length) + ks.length := by omega
    rcases h (j - ks.length) with ⟨j', hw, ek⟩ | h'
    · left
      refine ⟨j' + ks.length, ?_, ?_⟩
      · simp [Subst2.lift, hj, hw, Tail2.shift, Tail2.rename]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
          Nat.add_sub_cancel, ek]
    · right
      intro L hL l hl
      rw [List.getElem?_append_right (by omega)] at hL
      exact h' L hL l (hA _ l (by rw [← e]; exact hl))

mutual
  /-- **Well-formedness reflects through `W`** (`ReflOk`): labels and rootedness are kept by
  substitution, and each tail's lacks constraint comes from Θ's (for a renamed variable) or from
  its own constraint covering its neighbours. -/
  theorem Sig2.WF_unsubst : ∀ (s : Sig2) {Δ Θ : Ctx2} {W : Subst2}, s.WK Δ → (s.subst W).WF Θ →
      ReflOk Δ Θ W (fun j => s.adj j) → s.WF Δ
    | .val _, _, _, _, _, _, _ | .typ _, _, _, _, _, _, _ => trivial
    | .sig x, _, _, _, hk, hw, ok => ASig2.WF_unsubst x hk hw ok
    | .str r, Δ, Θ, W, hk, hw, ok => by
        obtain ⟨⟨hn, hl⟩, hlk, hrw⟩ := hw
        rw [Row2.subst_labels] at hn hl
        refine ⟨⟨(List.nodup_append.mp hn).1, fun h => hl (List.mem_append_left _ h)⟩,
          fun j hj => ?_, Row2.WF_unsubst r hk hrw (ok.mono fun j l h => ?_)⟩
        · rcases ok j with ⟨j', e, ek⟩ | h
          · have ht : (r.subst W).tailVar = some j' := by
              rw [Row2.subst_tailVar, hj]; simp [e, Tail2.tailVar]
            have hlab : (r.subst W).labels = r.labels := by
              rw [Row2.subst_labels, hj]; simp [e, Tail2.fields]
            obtain ⟨L', hL', hs⟩ := hlk j' ht
            rw [hlab] at hs
            exact ⟨L', ek ▸ hL', hs⟩
          · obtain ⟨L, hL⟩ := Row2.WK_tail hk j hj
            exact ⟨L, hL, fun l hl' => h L hL l (by simp [Sig2.adj, hj, hl'])⟩
        · simp only [Sig2.adj, List.mem_append]; exact .inr h
    | .rcomp r, Δ, Θ, W, hk, hw, ok => by
        obtain ⟨⟨hn, hl⟩, hlk, hrw⟩ := hw
        rw [Row2.subst_labels] at hn hl
        refine ⟨⟨(List.nodup_append.mp hn).1, fun h => hl (List.mem_append_left _ h)⟩,
          fun j hj => ?_, Row2.WF_unsubst r hk hrw (ok.mono fun j l h => ?_)⟩
        · rcases ok j with ⟨j', e, ek⟩ | h
          · have ht : (r.subst W).tailVar = some j' := by
              rw [Row2.subst_tailVar, hj]; simp [e, Tail2.tailVar]
            have hlab : (r.subst W).labels = r.labels := by
              rw [Row2.subst_labels, hj]; simp [e, Tail2.fields]
            obtain ⟨L', hL', hs⟩ := hlk j' ht
            rw [hlab] at hs
            exact ⟨L', ek ▸ hL', hs⟩
          · obtain ⟨L, hL⟩ := Row2.WK_tail hk j hj
            exact ⟨L, hL, fun l hl' => h L hL l (by simp [Sig2.adj, hj, hl'])⟩
        · simp only [Sig2.adj, List.mem_append]; exact .inr h
    | .fct ks s x, Δ, Θ, W, hk, hw, ok => by
        obtain ⟨hr, hs, hx⟩ := hw
        refine ⟨Sig2.RootsAll_unsubst hr, Sig2.WF_unsubst s hk.1 hs
          (ok.lift ks fun j l h => ?_), ASig2.WF_unsubst x hk.2 hx (ok.lift ks fun j l h => ?_)⟩
        · simp only [Sig2.adj, List.mem_append]; exact .inl h
        · simp only [Sig2.adj, List.mem_append]
          right; simpa [ASig2.adj] using h
  theorem ASig2.WF_unsubst : ∀ (x : ASig2) {Δ Θ : Ctx2} {W : Subst2}, x.WK Δ →
      (x.subst W).WF Θ → ReflOk Δ Θ W (fun j => x.adj j) → x.WF Δ
    | .ex ks s, Δ, Θ, W, hk, hw, ok => by
        obtain ⟨hr, hs⟩ := hw
        exact ⟨Sig2.RootsAll_unsubst hr, Sig2.WF_unsubst s hk hs
          (ok.lift ks fun j l h => by simpa [ASig2.adj] using h)⟩
  theorem Row2.WF_unsubst : ∀ (r : Row2) {Δ Θ : Ctx2} {W : Subst2}, r.WK Δ → (r.subst W).WF Θ →
      ReflOk Δ Θ W (fun j => r.adjF j) → r.WF Δ
    | .nil, _, _, _, _, _, _ => trivial
    | .cons _ s r, Δ, Θ, W, hk, hw, ok =>
        ⟨Sig2.WF_unsubst s hk.1 hw.1 (ok.mono fun j l h => by simp [Row2.adjF, h]),
          Row2.WF_unsubst r hk.2 hw.2 (ok.mono fun j l h => by simp [Row2.adjF, h])⟩
    | .tail (.var _), _, _, _, _, _, _ => trivial
    | .tail (.nest r), Δ, Θ, W, hk, hw, ok =>
        Row2.WF_unsubst r hk hw (ok.mono fun j l h => by simpa [Row2.adjF] using h)
end

end RowModules
