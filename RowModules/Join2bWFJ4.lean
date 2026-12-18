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

/-! ## The body's variables, labels and kinds -/

mutual
  theorem Sig2.adj_mem {j : Nat} {l : Label} : ∀ {s : Sig2}, l ∈ s.adj j → j ∈ s.rowFv
    | .val _, h | .typ _, h => by simp [Sig2.adj] at h
    | .sig x, h => ASig2.adj_mem h
    | .str r, h => by
        simp only [Sig2.adj, List.mem_append] at h
        rcases h with h | h
        · split at h
          · exact Row2.tailVar_rowFv r j (by assumption)
          · simp at h
        · exact Row2.adjF_mem h
    | .rcomp r, h => by
        simp only [Sig2.adj, List.mem_append] at h
        rcases h with h | h
        · split at h
          · exact Row2.tailVar_rowFv r j (by assumption)
          · simp at h
        · exact Row2.adjF_mem h
    | .fct ks s x, h => by
        simp only [Sig2.adj, List.mem_append] at h
        simp only [Sig2.rowFv]
        refine mem_unbind2_iff.mpr ?_
        rcases h with h | h
        · exact List.mem_append_left _ (Sig2.adj_mem h)
        · exact List.mem_append_right _ (ASig2.adj_mem h)
  theorem ASig2.adj_mem {j : Nat} {l : Label} : ∀ {x : ASig2}, l ∈ x.adj j → j ∈ x.rowFv
    | .ex ks s, h => by
        simp only [ASig2.adj] at h
        simp only [ASig2.rowFv]
        exact mem_unbind2_iff.mpr (Sig2.adj_mem h)
  theorem Row2.adjF_mem {j : Nat} {l : Label} : ∀ {r : Row2}, l ∈ r.adjF j → j ∈ r.rowFv
    | .nil, h => by simp [Row2.adjF] at h
    | .cons _ s r, h => by
        simp only [Row2.adjF, List.mem_append] at h
        simp only [Row2.rowFv, List.mem_append]
        rcases h with h | h
        · exact .inl (Sig2.adj_mem h)
        · exact .inr (Row2.adjF_mem h)
    | .tail (.var _), h => by simp [Row2.adjF] at h
    | .tail (.nest r), h => by
        simp only [Row2.adjF] at h
        simpa [Row2.rowFv, Tail2.rowFv] using Row2.adjF_mem h
end

/-- **Every variable of the join's image of a row** is the renaming of an unbound solver
variable below the counter. -/
theorem joinSol_vars {flex : Nat → Bool} {σ : Subst2} {φ : RBind} {c' : Nat} (hI : BindInv φ)
    (hk : ∀ x ∈ φ, flex x.1 = true) (hφ : Resp σ φ) (fφ : FreshB c' φ)
    (hcomp : ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < c') (θ : Subst) (f : Nat → Nat) :
    ∀ v, v < c' → ∀ z ∈ ((joinSol flex θ φ f).row v).rowFv,
      ∃ u, u < c' ∧ φ.lookup u = none ∧ z = f u := by
  let rk : Nat → Nat := fun v => if (φ.lookup v).isSome then szRank σ φ v + 1 else 0
  suffices key : ∀ N v, rk v < N → v < c' → ∀ z ∈ ((joinSol flex θ φ f).row v).rowFv,
      ∃ u, u < c' ∧ φ.lookup u = none ∧ z = f u from fun v => key _ v (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => intro v h; omega
  | succ N ih =>
    intro v hrk hv z hz
    obtain ⟨eF, eT⟩ := joinSol_row (flex := flex) hI hk hφ θ f v
    rw [Tail2.rowFv_eq, List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨p, hp, hzp⟩ := List.mem_flatMap.mp hz
      rw [eF] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w, hw, hzw⟩ := Sig2.mem_rowFv_subst q.2 _ z hzp
      have hwc : w < c' := by
        rcases resolveR_fields _ _ _ q hq with h | ⟨x, hx, h⟩
        · simp at h
        · exact hcomp x hx q h w hw
      refine ih w ?_ hwc z hzw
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
    · have ht : ((joinSol flex θ φ f).row v).tailVar = some z := by
        revert hz; cases ((joinSol flex θ φ f).row v).tailVar <;> simp [eq_comm]
      rw [eT] at ht
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht
      refine ⟨u, ?_, resolve_unb hI ([], some v) u hu, rfl⟩
      rcases resolveR_tail (φ := φ) (φ.length + 1) [] (some v) with e | ⟨x, hx, e⟩
      · have : (φ.resolve [] (some v)).2 = some v := e
        rw [this] at hu; cases hu; exact hv
      · have : (φ.resolve [] (some v)).2 = x.2.2 := e
        rw [this] at hu
        exact (fφ x hx).2.2 u hu

/-- The solver's components use only the operands' variables. -/
theorem joinComp_lt {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {m : Sig2} {o : MeetOut}
    {c c' : Nat} {φ : RBind} {P : List (Sig2 × Sig2)}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hsol : solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c')) :
    ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < (ks₂ ++ ks₁).length + Γ.length := by
  have wk₁ := Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx
  have wk₂ := Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky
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
  intro x hx q hq w hw
  have := (Sig2.fv_lt (hφwk x hx q hq)).2 w hw
  simp only [List.length_append] at this ⊢
  omega

/-- The join's body is well-kinded in the result's context (as in `ASig2.joinFlex_wk`). -/
theorem joinBody_wk {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {m : Sig2} {o : MeetOut}
    {c c' : Nat} {φ : RBind} {P : List (Sig2 × Sig2)} {θ : Subst}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hsol : solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c'))
    (hθ : unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ) :
    let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
    let τ := joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ (joinOut (ks₂ ++ ks₁).length Γ.length B)
    (m.subst τ).WK (joinKs Γ (ks₂ ++ ks₁) φ τ B m ++ Γ) := by
  intro B τ
  have hB : B = c' - ((ks₂ ++ ks₁).length + Γ.length) := rfl
  have hτ : τ = joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ
    (joinOut (ks₂ ++ ks₁).length Γ.length B) := rfl
  clear_value B τ
  have wa := Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) (.str r₁) hkx
  have wb := Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) (.str r₂) hky
  generalize hks : ks₂ ++ ks₁ = ks at *
  have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
  have hcc : c ≤ c' := by unfold solveRows at hsol; exact solveRowsB_mono _ _ _ _ _ _ _ _ _ _ hsol
  let Δ' := ks ++ Γ ++ List.replicate B (.row [])
  have hfr : ∀ j, ks.length + Γ.length ≤ j → j < c' → RowK Δ' j := fun j h₁ h₂ => by
    refine ⟨[], ?_⟩
    show (ks ++ Γ ++ List.replicate B (.row []))[j]? = _
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
    simp only [List.length_append]
    rw [if_pos (by omega)]
  have hle : KindLe (ks ++ Γ) Δ' := by
    have := KindLe.append (ks ++ Γ) (List.replicate B (.row []))
    simpa [Δ', List.append_assoc] using this
  have wa' := Sig2.WK_le hle _ wa
  have wb' := Sig2.WK_le hle _ wb
  have hmw := Sig2.meetB_wk _ _ _ m o c hm Δ' (fun j h₁ h₂ => hfr j h₁ (by omega)) wa' wb'
  have hQ : CompClosed (fun s : Sig2 => s.WK Δ') :=
    ⟨fun r p h hp => Row2.WK_fields h p hp, fun r h => h⟩
  obtain ⟨pe, pa⟩ := Sig2.meetB_parts hQ _ _ _ _ _ _ hm wa' wb'
  have hQf : ∀ e ∈ o.roweqs, (∀ p ∈ e.1.fields, p.2.WK Δ') ∧ ∀ p ∈ e.2.fields, p.2.WK Δ' :=
    fun e he => ⟨Row2.WK_fields (pe e he).1, Row2.WK_fields (pe e he).2⟩
  have hAf : ∀ x ∈ o.absorb, ∀ p ∈ x.2.1, p.2.WK Δ' := fun x hx p hp => by
    obtain ⟨r, hr, hpr⟩ := (pa x hx).2.2.1 p hp
    exact Row2.WK_fields hr p hpr
  obtain ⟨hPwk, hφwk⟩ := solveRows_wk hQf hAf hsol
  have hA : ∀ x ∈ o.absorb, RowK Δ' x.1 ∧ (∀ p ∈ x.2.1, p.2.WK Δ') ∧
      ∀ j, x.2.2 = some j → RowK Δ' j := fun x hx => by
    obtain ⟨-, ⟨r, hr, ht⟩, -, htl⟩ := pa x hx
    refine ⟨Row2.WK_tail hr _ ht, hAf x hx, fun j hj => ?_⟩
    rcases htl j hj with ⟨r', hr', ht'⟩ | ⟨h₁, h₂⟩
    · exact Row2.WK_tail hr' _ ht'
    · exact hfr j (by omega) (by omega)
  obtain ⟨hT, -⟩ := solveRows_tails (fun e he => pe e he) hA
    (fun j h₁ h₂ => hfr j (by omega) h₂) hsol
  have hE : EqK Δ' (o.eqs ++ pairEqs P) :=
    (Sig2.meetB_eqK _ _ _ _ _ _ hm wa' wb').append (pairEqs_eqK hPwk)
  have hθk := unifyD_wk hE hθ
  have hrows : ∀ e ∈ (φ.rows (joinFlexOf ks Γ.length)).map
      (fun x => (x.1, x.2.subst (Subst2.ofTy θ))), e.2.WK Δ' := by
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    exact Row2.WK_substK (ofTy_kok hθk) _ (RBind.rows_wk hφwk hT x hx)
  have hσ := (rowsSubst_kok (flex := joinFlexOf ks Γ.length) hθk hrows).postRen
    (joinOut_renOk ks Γ B)
  subst hτ
  exact Sig2.WK_le (joinKinds_le _ _ _ _ Γ) _ (Sig2.WK_substK hσ m hmw)

mutual
  theorem Sig2.wfB_complete {Γ : Ctx2} : ∀ s : Sig2, s.WF Γ → s.wfB Γ = true
    | .val _, _ | .typ _, _ => rfl
    | .sig x, h => ASig2.wfB_complete x h
    | .str r, h => by
        obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
        simp only [Sig2.wfB, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨h₁, h₂⟩, ?_⟩, Row2.wfB_complete r h₄⟩
        cases ht : r.tailVar with
        | none => rfl
        | some j => exact Ctx2.lacksB_complete (h₃ j ht)
    | .rcomp r, h => by
        obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
        simp only [Sig2.wfB, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨h₁, h₂⟩, ?_⟩, Row2.wfB_complete r h₄⟩
        cases ht : r.tailVar with
        | none => rfl
        | some j => exact Ctx2.lacksB_complete (h₃ j ht)
    | .fct ks s x, h => by
        simp only [Sig2.wfB, Bool.and_eq_true]
        exact ⟨⟨Sig2.rootsAllB_complete h.1, Sig2.wfB_complete s h.2.1⟩,
          ASig2.wfB_complete x h.2.2⟩
  theorem ASig2.wfB_complete {Γ : Ctx2} : ∀ x : ASig2, x.WF Γ → x.wfB Γ = true
    | .ex ks s, h => by
        simp only [ASig2.wfB, Bool.and_eq_true]
        exact ⟨Sig2.rootsAllB_complete h.1, Sig2.wfB_complete s h.2⟩
  theorem Row2.wfB_complete {Γ : Ctx2} : ∀ r : Row2, r.WF Γ → r.wfB Γ = true
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row2.wfB, Bool.and_eq_true]
        exact ⟨Sig2.wfB_complete s h.1, Row2.wfB_complete r h.2⟩
    | .tail (.var _), _ => rfl
    | .tail (.nest r), h => by
        simp only [Row2.wfB, Tail2.wfB]
        exact Row2.wfB_complete r h
end

/-! ## Assembly: the check always passes under J4's hypotheses -/

/-- **The join's result is well-formed** for a sharing lower bound (J4's hypotheses), once the
shared components agree: the body is well-kinded (`joinBody_wk`), it roots every result row it
mentions (`joinBody_rootsOcc`, given that the operands root their row binders), and it is
well-formed, reflected from its well-formed instance under the lower bound's witnesses
(`Sig2.WF_unsubst`; result rows' constraints cover their neighbours by `joinKinds`). -/
theorem joinResult_wfB {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2} {m : Sig2} {o : MeetOut} {c c' : Nat} {φ : RBind} {P : List (Sig2 × Sig2)}
    {θ : Subst}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (hrt₁ : (Sig2.str r₁).RootsAll ks₁) (hrt₂ : (Sig2.str r₂).RootsAll ks₂)
    (fz : Z.WF (kZ ++ Γ)) (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ)
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hS : MeetSat o σ)
    (hsol : solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c'))
    (hθ : unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ) :
    let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
    let τ := joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ (joinOut (ks₂ ++ ks₁).length Γ.length B)
    (∀ p ∈ o.checks ++ P, NfEq τ p) → (joinResult Γ ks₁ ks₂ φ τ m B).wfB Γ = true := by
  intro B τ hchk
  have hs := sharing_of_lower hkx hky hfx hfy hm hL hS
  obtain ⟨φ₂, P₂, c₂, θ₂, hsol₂, hθ₂, -, hobl⟩ :=
    joinFlex_sharing hs (Sig2.meetB_obls _ _ _ _ _ _ hm)
  rw [hsol] at hsol₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hsol₂
  obtain ⟨rfl, rfl, rfl⟩ := hsol₂
  rw [hθ, Option.some.injEq] at hθ₂
  subst hθ₂
  have ho := hobl (joinOut (ks₂ ++ ks₁).length Γ.length B) hchk
  let ks := ks₂ ++ ks₁
  let n := ks.length
  let g := Γ.length
  let Θ := kZ ++ Γ
  let f := joinOut n g B
  have wk₁ := Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx
  have wk₂ := Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky
  have w₁ := Sig2.WF_subst hL.ok _ wk₁ (Sig2.WF_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hfx)
  have w₂ := Sig2.WF_subst hL.ok _ wk₂ (Sig2.WF_rename (joinRight_renOk ks₁ ks₂ Γ) _ hfy)
  have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
  obtain ⟨σ', hb, hφ', fφ', hcc, hfs, htr, -⟩ :=
    body_below (Γ' := ks ++ Γ) (Θ := Θ) (by simp; omega) wk₁ wk₂
      (Sig2.lnd_of_wf _ w₁) (Sig2.lnd_of_wf _ w₂) hs (fun x hx => hS.reqs x hx)
      (fun j a b => hL.rowΓ j a b) hc0 hm fz hL.low₁ hL.low₂ hsol hθ
  have hmw : (m.subst σ).WF Θ := by
    refine Sig2.meetB_wf hs.rig.var (fun k j L hk hj hl => ?_) _ _ _ _ _ _ hm
      (fun x hx => hS.reqs x hx) w₁ w₂
    obtain ⟨L', hk', hs'⟩ := hl
    obtain ⟨k', hk'', e'⟩ := hL.rigidCtx.var k L' hk hk'
    rw [hj, Tail2.var.injEq] at hk''; subst hk''
    exact ⟨L', e'.trans hk', hs'⟩
  let Γ'' := ks ++ Γ ++ List.replicate (c - (n + g)) (Kind2.row [])
  have hΓ'' : Γ''.length = c := by
    have h' := hc0; simp only [List.length_append] at h'; simp [Γ'', ks, n, g]; omega
  have mwk : m.WK Γ'' := Sig2.meetB_wk _ _ _ _ _ _ hm Γ'' (fun j a b => ⟨[], by
      have a' : (ks ++ Γ).length ≤ j := by simp only [ks, List.length_append] at a ⊢; omega
      simp only [Γ'']
      rw [List.getElem?_append_right a', List.getElem?_replicate,
        if_pos (by simp only [ks, n, g, List.length_append] at a' b ⊢; omega)]⟩)
    (Sig2.WK_rename ((joinLeft_renOk ks₁ ks₂ Γ).ext _) _ hkx)
    (Sig2.WK_rename ((joinRight_renOk ks₁ ks₂ Γ).ext _) _ hky)
  have hbody := Sig2.WF_of_flatSort_eq
    (htr m (fun i hi => hΓ'' ▸ tyFv_lt_of_wk mwk i hi) (fun j hj => hΓ'' ▸ (Sig2.fv_lt mwk).2 j hj)
      (Sig2.lnd_of_wf _ hmw)) hmw
  obtain ⟨hI, hk⟩ := solveRows_bindInv hs.rig hs.fresh hs.roweqs hs.reqs hsol
  -- the meet is below both operands under τ
  have spec := unifyD_spec hθ
  have hu : DHolds τ.ty o.eqs := by
    have e := (DHolds.append.mp spec.sound).1
    intro x hx
    simp only [τ, joinSol]
    rw [Ty.subst_postRen_lift, Ty.subst_postRen_lift]
    exact congrArg _ (e x hx)
  have hc : Checks2 τ o.checks := fun p hp => hchk p (List.mem_append_left _ hp)
  have hob : ∀ x ∈ o.obls, OblOk τ x := fun x hx => oblB_sound (List.all_eq_true.mp ho x hx)
  have wb := Sig2.WF_rename (joinRight_renOk ks₁ ks₂ Γ) (.str r₂) hfy
  obtain ⟨low₁, low₂⟩ := Sig2.meetB_lower (Γ' := Γ) _ _ _ m o c wb hm hu hc hob
  have roots := joinBody_rootsOcc (σ := σ') B rfl hkx hky hrt₁ hrt₂ hm hsol hI hk hφ' low₁ low₂
  have hwk := joinBody_wk hkx hky hm hsol hθ
  -- the body's variables, and the result's kinds next to them
  have hcomp : ∀ x ∈ φ, ∀ q ∈ x.2.1, ∀ w ∈ q.2.rowFv, w < c' := fun x hx q hq w hw =>
    Nat.lt_of_lt_of_le (joinComp_lt hkx hky hm hsol x hx q hq w hw) (by omega)
  have finj : ∀ a b, a < c' → b < c' → f a = f b → a = b := by
    intro a b ha hb e
    simp only [f, joinOut, n, g, ks, B] at e
    split at e <;> split at e <;> omega
  have hlen := joinKs_length Γ ks φ τ B m
  have ok : ReflOk (joinKs Γ ks φ τ B m ++ Γ) Θ
      (Subst2.inst (B + n) kZ.length (fun p => σ'.ty (joinIn n g B p))
        (fun p => σ'.row (joinIn n g B p))) (fun j => (m.subst τ).adj j) := by
    intro j
    by_cases hj : j < B + n
    · right
      intro L hL l hl
      obtain ⟨y, hy, hjy⟩ := Sig2.mem_rowFv_subst m τ j (Sig2.adj_mem hl)
      have hyc : y < c' := by have := (Sig2.fv_lt mwk).2 y hy; omega
      obtain ⟨u, huc, hlu, rfl⟩ := joinSol_vars hI hk hφ' fφ' hcomp θ f y hyc _ hjy
      have hns : f u ∉ φ.map fun e => joinOut ks.length Γ.length B e.1 := by
        intro hmem
        obtain ⟨e, he, ee⟩ := List.mem_map.mp hmem
        have e1 : e.1 = u := finj e.1 u (fφ' e he).1 huc ee
        have : φ.lookup u = some e.2 := lookup_of_mem hI.nodup (by rw [← e1]; exact he)
        rw [this] at hlu; cases hlu
      rw [List.getElem?_append_left (by rw [hlen]; exact hj)] at hL
      simp only [joinKs] at hL
      rw [joinKinds_getElem?] at hL
      obtain ⟨k₀, -, hk₀'⟩ := Option.map_eq_some_iff.mp hL
      cases k₀ with
      | ty => cases hk₀'
      | row L₀ =>
        simp only at hk₀'
        rw [if_neg hns, Kind2.row.injEq] at hk₀'
        subst hk₀'
        exact List.mem_eraseDups.mpr (by simp [hl])
    · left
      refine ⟨j - (B + n) + kZ.length, by simp [Subst2.inst, hj], ?_⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        List.getElem?_append_right (by rw [hlen]; omega), hlen]
  have hwf := Sig2.WF_unsubst _ hwk hbody ok
  exact ASig2.wfB_complete _ (ASig2.nf_wf' hwk roots hwf)

/-- **J4 2b definedness** (spec J4): for well-formed operands whose row binders are rooted and a
sharing lower bound, the meet is defined, and the join is defined exactly when the shared
components agree by normal form. The join's well-formedness check (user decision 2026-12-17)
always passes here (`joinResult_wfB`). -/
theorem joinFlex_J4_defined {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (hrt₁ : (Sig2.str r₁).RootsAll ks₁) (hrt₂ : (Sig2.str r₂).RootsAll ks₂)
    (fz : Z.WF (kZ ++ Γ)) (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ) :
    ∃ m o c, Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
        ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
        ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c) ∧
      (MeetSat o σ →
        ∃ φ P c' θ, solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c') ∧
          unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ ∧
          let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
          let τ := joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ
            (joinOut (ks₂ ++ ks₁).length Γ.length B)
          ((ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂).isSome ↔ ∀ p ∈ o.checks ++ P, NfEq τ p)) := by
  obtain ⟨m, o, c, hm, h⟩ := joinFlex_J4_defined_wf hkx hky hfx hfy fz hL
  refine ⟨m, o, c, hm, fun hS => ?_⟩
  obtain ⟨φ, P, c', θ, hsol, hθ, hiff⟩ := h hS
  exact ⟨φ, P, c', θ, hsol, hθ, hiff.trans ⟨fun h => h.1, fun h =>
    ⟨h, joinResult_wfB hkx hky hfx hfy hrt₁ hrt₂ fz hL hm hS hsol hθ h⟩⟩⟩

end RowModules
