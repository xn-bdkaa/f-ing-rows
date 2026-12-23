import RowModules.Join2bFinal

/-!
# Definedness of the 2b join from a sharing substitution (J4 2b)

`Sharing` is the spec's "sharing σ" in the solver's terms: σ solves the meet's type equations,
its row equations and its requests (equal flat views, no repeated labels, fresh), keeps the
rigid rows as distinct row variables and moves Γ's type variables into place. From it, the
solver and the type unification succeed, and the tail obligations pass whenever the component
checks do (`joinFlex_sharing`).
-/

namespace RowModules

/-- A sharing substitution for the meet's output `o` (fresh rows from `c` on, `n` binders, the
lower bound's binders `k`). -/
structure Sharing (flex : Nat → Bool) (c n k : Nat) (o : MeetOut) (σ : Subst2) : Prop where
  rig : RigidOk flex σ
  fresh : ∀ j, c ≤ j → flex j = true
  eqs : DHolds σ.ty o.eqs
  tyrig : ∀ j, n ≤ j → σ.ty j = .var (j - n + k)
  roweqs : ∀ e ∈ o.roweqs, EqOk σ c e
  reqs : ∀ x ∈ o.absorb, ReqOk σ c x

theorem fr_ofFlat (fs : List (Label × Sig2)) (t : Option Nat) : fr (Row2.ofFlat fs t) = (fs, t) := by
  simp [fr, Row2.ofFlat_fields, Row2.ofFlat_tailVar]

/-- No repeated labels for every row of the solver's input, from a sharing σ. -/
theorem ndI_solverRows {σ : Subst2} {c : Nat} {Q : List (Row2 × Row2)}
    {A : List (Nat × List (Label × Sig2) × Option Nat)} (hQ : ∀ e ∈ Q, EqOk σ c e)
    (hA : ∀ x ∈ A, ReqOk σ c x) : ∀ r ∈ solverRows Q A, NdI σ (fr r) := by
  intro r hr
  simp only [solverRows, List.mem_append, List.mem_flatMap] at hr
  rcases hr with ⟨e, he, hr⟩ | ⟨x, hx, p, hp, hr⟩
  · rcases hr with hr | hr
    · exact Sig2.ndI_rowsIn (.str e.1) (Row2.lnd_of_ndI (hQ e he).2.1) r hr
    · exact Sig2.ndI_rowsIn (.str e.2) (Row2.lnd_of_ndI (hQ e he).2.2.1) r hr
  · exact Sig2.ndI_rowsIn p.2 ((hA x hx).2.2.1.2 _ (mem_flatI_explicit (t := x.2.2) hp)) r hr

/-- **The join's solver and unification succeed below a sharing σ, and the tail obligations
pass whenever the component checks do.** -/
theorem joinFlex_sharing {flex : Nat → Bool} {c n k : Nat} {o : MeetOut} {σ : Subst2}
    (hs : Sharing flex c n k o σ) (hcov : ∀ x ∈ o.obls, OblCovered flex o x) :
    ∃ φ P c' θ, solveRows flex c o.roweqs o.absorb = some (φ, P, c') ∧
      unifyD n (o.eqs ++ pairEqs P) = some θ ∧ c ≤ c' ∧
      ∀ f : Nat → Nat, (∀ p ∈ o.checks ++ P, NfEq (joinSol flex θ φ f) p) →
        o.obls.all (oblB (joinSol flex θ φ f)) = true := by
  obtain ⟨φ, P, c', hsol, hc, σ', hb, hφ, fφ, hP, -⟩ :=
    solveRows_complete hs.rig hs.fresh hs.roweqs hs.reqs
  have hty : σ'.ty = σ.ty := hb.1
  obtain ⟨θ, hθ, -⟩ := types_complete (N := n) (k := k) (σ := σ') (hty ▸ hs.eqs) hP
    (fun j hj => by rw [hty]; exact hs.tyrig j hj)
  refine ⟨φ, P, c', θ, hsol, hθ, hc, fun f hchk => ?_⟩
  obtain ⟨hI, hk⟩ := solveRows_bindInv hs.rig hs.fresh hs.roweqs hs.reqs hsol
  obtain ⟨J, hJ, hS, -, hAJ⟩ := solveRows_sound hsol
  -- σ' keeps everything σ knew
  have hQ' : ∀ e ∈ o.roweqs, EqOk σ' c' e := fun e he => (hs.roweqs e he).below hb hc
  have hA' : ∀ x ∈ o.absorb, ReqOk σ' c' x := fun x hx => (hs.reqs x hx).below hb hc
  have nd := ndI_solverRows hQ' hA'
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = joinSol flex θ φ f := ⟨_, rfl⟩
  rw [← hτ] at hchk ⊢
  have sat : Sat τ φ := hτ ▸ joinSol_sat hI hk hφ θ f
  have ndl : ∀ a : FRow, NdI σ' a → NdL τ a := fun a h => by
    have := ndL_joinSol (flex := flex) (r := Row2.ofFlat a.1 a.2) hφ (by rw [fr_ofFlat]; exact h) θ f
    rw [fr_ofFlat, ← hτ] at this
    exact this
  have hn : ∀ j ∈ J, NdL τ j.1 ∧ NdL τ j.2.1 := by
    intro j hj
    rcases hS j hj with ⟨r₁, r₂, h₁, h₂, e₁, e₂⟩ | ⟨x, hx, e₁, e₂⟩
    · rw [e₁, e₂]; exact ⟨ndl _ (nd r₁ h₁), ndl _ (nd r₂ h₂)⟩
    · rw [e₁, e₂]; exact ⟨ndl _ (hA' x hx).2.1, ndl _ (hA' x hx).2.2.1⟩
  have sound := hJ τ sat (fun q hq => hchk q (List.mem_append_right _ hq)) hn
  have hreq : ∀ y ∈ o.absorb, NViewEq τ ([], some y.1) y.2 := fun y hy => by
    obtain ⟨j, hj, e₁, e₂⟩ := hAJ y hy
    have := sound j hj
    rwa [e₁, e₂] at this
  have hrig : ∀ k, flex k = false → ∃ j, τ.row k = .var j := fun k hf =>
    ⟨f k, by simp [hτ, joinSol, Subst2.postRen, rowsSubst, hf, Tail2.rename]⟩
  exact List.all_eq_true.mpr fun x hx =>
    oblB_complete ((hcov x hx).ok hrig hreq)

/-- The lacks check of `joinFlex` (spec J4, step d), as a function of its pieces. -/
def joinLacksOk (Γ : Ctx2) (ks₁ ks₂ : List Kind2) (φ : RBind) (σ : Subst2) (m : Sig2) (B : Nat) :
    Bool :=
  let ks := ks₂ ++ ks₁
  let n := ks.length
  let g := Γ.length
  let ks' := joinKinds (List.replicate B (.row ⟨[], maxLv ks⟩) ++ ks) (φ.map fun e => joinOut n g B e.1)
    (φ.map fun e => (Kind2.rowLabels ks[e.1]?, σ.row e.1)) (joinLvs ks φ σ) (m.subst σ)
  witFitsB (ks' ++ Γ) ks₁ (fun i => σ.row (joinLeft ks₂.length i)) &&
    witFitsB (ks' ++ Γ) ks₂ (fun i => σ.row (joinRight ks₁.length ks₂.length i))

/-- The join's result before its well-formedness check. -/
def joinResult (Γ : Ctx2) (ks₁ ks₂ : List Kind2) (φ : RBind) (τ : Subst2) (m : Sig2) (B : Nat) :
    ASig2 :=
  (ASig2.ex (joinKinds (List.replicate B (.row ⟨[], maxLv (ks₂ ++ ks₁)⟩) ++ (ks₂ ++ ks₁))
    (φ.map fun e => joinOut (ks₂ ++ ks₁).length Γ.length B e.1)
    (φ.map fun e => (Kind2.rowLabels (ks₂ ++ ks₁)[e.1]?, τ.row e.1))
    (joinLvs (ks₂ ++ ks₁) φ τ) (m.subst τ))
    (m.subst τ)).nf

/-- **Definedness of the 2b join below a sharing σ** (spec J4, weakened as J3 in 2a): the meet,
the solver and the type unification succeed, and the join is defined exactly when the shared
components agree by normal form (the meet's checks and the solver's pairs) and the lacks check
passes. The tail obligations need no condition. -/
theorem joinFlex_defined {Γ : Ctx2} {ks₁ ks₂ : List Kind2} {r₁ r₂ : Row2} {m : Sig2} {o : MeetOut}
    {c k : Nat} {σ : Subst2}
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hs : Sharing (joinFlexOf (ks₂ ++ ks₁) Γ.length) c (ks₂ ++ ks₁).length k o σ) :
    ∃ φ P c' θ, solveRows (joinFlexOf (ks₂ ++ ks₁) Γ.length) c o.roweqs o.absorb = some (φ, P, c') ∧
      unifyD (ks₂ ++ ks₁).length (o.eqs ++ pairEqs P) = some θ ∧
      let B := c' - ((ks₂ ++ ks₁).length + Γ.length)
      let τ := joinSol (joinFlexOf (ks₂ ++ ks₁) Γ.length) θ φ (joinOut (ks₂ ++ ks₁).length Γ.length B)
      ((ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂).isSome ↔
        (∀ p ∈ o.checks ++ P, NfEq τ p) ∧ joinLacksOk Γ ks₁ ks₂ φ τ m B = true ∧
          (joinResult Γ ks₁ ks₂ φ τ m B).wfB Γ = true) := by
  obtain ⟨φ, P, c', θ, hsol, hθ, -, hobl⟩ := joinFlex_sharing hs (Sig2.meetB_obls _ _ _ _ _ _ hm)
  refine ⟨φ, P, c', θ, hsol, hθ, ?_⟩
  intro B τ
  have ho := hobl (joinOut (ks₂ ++ ks₁).length Γ.length B)
  have e : ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂ =
      if (o.checks ++ P).all (fun p => (p.1.subst τ).nf = (p.2.subst τ).nf) &&
          o.obls.all (oblB τ) then
        (if joinLacksOk Γ ks₁ ks₂ φ τ m B then
          (if (joinResult Γ ks₁ ks₂ φ τ m B).wfB Γ then some (joinResult Γ ks₁ ks₂ φ τ m B)
          else none)
        else none)
      else none := by
    simp only [ASig2.joinFlex]
    rw [show (fun k => (decide (k < (ks₂ ++ ks₁).length) && Kind2.isRowO (ks₂ ++ ks₁)[k]?) ||
        decide ((ks₂ ++ ks₁).length + Γ.length ≤ k)) = joinFlexOf (ks₂ ++ ks₁) Γ.length from rfl,
      hm]
    simp only [hsol, hθ]
    rfl
  rw [e]
  constructor
  · intro h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      refine ⟨fun p hp => hc.1 p hp, ?_⟩
      split at h
      · rename_i hl
        split at h
        · exact ⟨hl, by assumption⟩
        · simp at h
      · simp at h
    · simp at h
  · rintro ⟨hc, hl, hw⟩
    have hc' : (o.checks ++ P).all (fun p => (p.1.subst τ).nf = (p.2.subst τ).nf) = true :=
      List.all_eq_true.mpr fun p hp => by simpa [NfEq] using hc p hp
    have hb : ((o.checks ++ P).all (fun p => (p.1.subst τ).nf = (p.2.subst τ).nf) &&
        o.obls.all (oblB τ)) = true := by rw [hc', ho (fun p hp => hc p hp)]; rfl
    simp only [hb, hl, hw, ↓reduceIte, Option.isSome_some]

end RowModules
