import RowModules.Join2bGen

/-!
# Definedness of the 2b join, first part (J4 2b)

* **The meet** (`Sig2.meetB_defined`): if some `Z` is below both sides under a substitution `W`
  that renames the rigid rows injectively (keeping their kinds), the 2b meet succeeds. As in
  stage 2a (`Sig2.meet_defined`), only the tail rules can fail, and only at rigid tails: a
  flexible tail never makes `meetTail` fail. `W` is arbitrary on flexible rows.
* **Types, step c** (`types_complete`): if σ solves the meet's type equations, then the type
  unification of the join succeeds, and its θ is most general: σ absorbs it, which is the
  hypothesis of `Sig2.flatSort_solution`.
-/

namespace RowModules

/-! ## The meet -/

/-- Rigid row variables go to row variables with the same kind, injectively. (Only row
variables count: the row part of `W` at a type variable is irrelevant.) -/
structure RigidCtx (flex : Nat → Bool) (W : Subst2) (Δ Θ : Ctx2) : Prop where
  var : ∀ k L, flex k = false → Δ[k]? = some (.row L) → ∃ k', W.row k = .var k' ∧ Θ[k']? = Δ[k]?
  inj : ∀ k k' L L', flex k = false → flex k' = false → Δ[k]? = some (.row L) →
    Δ[k']? = some (.row L') → W.row k = W.row k' → k = k'

/-- The tail rules fail only at rigid tails. -/
theorem meetTail_defined {Γ : Ctx2} {flex : Nat → Bool} {c : Nat} {K₁ K₂ : List Label}
    {k₁ k₂ : List (Label × Sig2)} {t₁ t₂ : Option Nat}
    (h₁ : ∀ k, t₁ = some k → flex k = false → Γ.lacksB k K₂ = true)
    (h₂ : ∀ k, t₂ = some k → flex k = false → Γ.lacksB k K₁ = true)
    (h₁₂ : ∀ k k', t₁ = some k → t₂ = some k' → flex k = false → flex k' = false →
      k = k' ∧ Γ.lacksB k (K₁ ++ K₂) = true) :
    ∃ x, meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some x := by
  cases t₁ with
  | none =>
    cases t₂ with
    | none => exact ⟨_, rfl⟩
    | some k =>
      simp only [meetTail]
      cases hk : flex k
      · simp [h₂ k rfl hk]
      · simp
  | some k =>
    cases t₂ with
    | none =>
      simp only [meetTail]
      cases hk : flex k
      · simp [h₁ k rfl hk]
      · simp
    | some k' =>
      simp only [meetTail]
      cases hk : flex k <;> cases hk' : flex k'
      · obtain ⟨rfl, hl⟩ := h₁₂ k k' rfl rfl hk hk'
        simp [hl]
      · simp [h₁ k rfl hk]
      · simp [h₂ k' rfl hk']
      · simp

section Defined

variable {Δ Θ : Ctx2} {W : Subst2} {flex : Nat → Bool}

/-- A rigid tail of `r`: the lower bound's record ends in its image. -/
theorem rigid_tail (hR : RigidCtx flex W Δ Θ) {r ra : Row2} (w : r.WK Δ)
    (t : ra.TailLe (r.subst W)) {k : Nat} (hk : r.tailVar = some k) (hf : flex k = false) :
    ∃ k', W.row k = .var k' ∧ ra.tailVar = some k' ∧ Θ[k']? = Δ[k]? := by
  obtain ⟨L, hL⟩ := ((Row2.WK_iff r Δ).mp w).2 k hk
  obtain ⟨k', e, hc⟩ := hR.var k L hf hL
  have : (r.subst W).tailVar = some k' := by
    rw [Row2.subst_tailVar, hk]; simp [e, Tail2.tailVar]
  rcases t with t | t
  · rw [this] at t; cases t
  · rw [this] at t; exact ⟨k', e, t.symm, hc⟩

mutual
  /-- **The 2b meet is defined below a common lower bound.** -/
  theorem Sig2.meetB_defined (hR : RigidCtx flex W Δ Θ) :
      ∀ (c : Nat) (s₁ s₂ Z : Sig2), s₁.WK Δ → s₂.WK Δ → Z.WF Θ →
        Sub2 Θ Z (s₁.subst W) → Sub2 Θ Z (s₂.subst W) →
        ∃ m o c', Sig2.meetB Δ flex c s₁ s₂ = some (m, o, c')
    | c, s₁, s₂, Z, w₁, w₂, fz, z₁, z₂ => by
        have t₁ := (Sub2.tag_eq z₁).trans (Sig2.tag_subst W s₁)
        have t₂ := (Sub2.tag_eq z₂).trans (Sig2.tag_subst W s₂)
        cases s₁ <;> cases s₂ <;> simp only [Sig2.tag] at t₁ t₂ <;> (try omega) <;>
          (try exact ⟨_, _, _, rfl⟩)
        rename_i r₁ r₂
        simp only [Sig2.subst] at z₁ z₂
        obtain ⟨ra, rfl, g₁, tl₁⟩ := Sub2.inv_tgt_str z₁
        obtain ⟨ra', e, g₂, tl₂⟩ := Sub2.inv_tgt_str z₂
        simp only [Sig2.str.injEq] at e; subst e
        have kr₁ := (Row2.WK_iff r₁ Δ).mp w₁
        have kr₂ := (Row2.WK_iff r₂ Δ).mp w₂
        obtain ⟨fs, o, c₁, hm⟩ := Row2.meetLB_defined hR c r₁ r₂ ra kr₁.1 kr₂.1 fz.1.1
          ((Row2.WF_iff ra Θ).mp fz.2.2) g₁ g₂
        have s₁ := Row2.labels_sub_of_cover g₁
        have s₂ := Row2.labels_sub_of_cover g₂
        have lk : ∀ k L, (∃ k', ra.tailVar = some k' ∧ Θ[k']? = Δ[k]?) →
            (∀ l ∈ L, l ∈ ra.labels) → Δ.lacksB k L = true := by
          rintro k L ⟨k', hk', hc⟩ hL
          obtain ⟨L', h', hsub⟩ := fz.2.1 k' hk'
          exact Ctx2.lacksB_complete ⟨L', by rw [← hc]; exact h', fun l hl => hsub l (hL l hl)⟩
        obtain ⟨x, hx⟩ := meetTail_defined (Γ := Δ) (flex := flex) (c := c₁)
          (K₁ := r₁.labels.filter (· ∉ r₂.labels)) (K₂ := r₂.labels.filter (· ∉ r₁.labels))
          (k₁ := r₁.fields.filter (·.1 ∉ r₂.labels)) (k₂ := r₂.fields.filter (·.1 ∉ r₁.labels))
          (t₁ := r₁.tailVar) (t₂ := r₂.tailVar)
          (fun k hk hf => by
            obtain ⟨k', -, h', hc⟩ := rigid_tail hR w₁ tl₁ hk hf
            exact lk k _ ⟨k', h', hc⟩ (fun l hl => s₂ l (List.mem_filter.mp hl).1))
          (fun k hk hf => by
            obtain ⟨k', -, h', hc⟩ := rigid_tail hR w₂ tl₂ hk hf
            exact lk k _ ⟨k', h', hc⟩ (fun l hl => s₁ l (List.mem_filter.mp hl).1))
          (fun k k' hk hk' hf hf' => by
            obtain ⟨j, ej, hj, hc⟩ := rigid_tail hR w₁ tl₁ hk hf
            obtain ⟨j', ej', hj', -⟩ := rigid_tail hR w₂ tl₂ hk' hf'
            rw [hj] at hj'; cases hj'
            obtain ⟨L, hL⟩ := kr₁.2 k hk
            obtain ⟨L', hL'⟩ := kr₂.2 k' hk'
            have hkk := hR.inj k k' L L' hf hf' hL hL' (ej.trans ej'.symm)
            subst hkk
            refine ⟨rfl, lk k _ ⟨j, hj, hc⟩ fun l hl => ?_⟩
            rcases List.mem_append.mp hl with hl | hl
            · exact s₁ l (List.mem_filter.mp hl).1
            · exact s₂ l (List.mem_filter.mp hl).1)
        simp only [Sig2.meetB, hm, hx]
        exact ⟨_, _, _, rfl⟩
  theorem Row2.meetLB_defined (hR : RigidCtx flex W Δ Θ) :
      ∀ (c : Nat) (r₁ r₂ ra : Row2), (∀ p ∈ r₁.fields, p.2.WK Δ) → (∀ p ∈ r₂.fields, p.2.WK Δ) →
        ra.labels.Nodup → (∀ p ∈ ra.fields, p.2.WF Θ) →
        (∀ q ∈ (r₁.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        (∀ q ∈ (r₂.subst W).fields, ∃ c, (q.1, c) ∈ ra.fields ∧ Sub2 Θ c q.2) →
        ∃ fs o c', Row2.meetLB Δ flex c r₁ r₂ = some (fs, o, c')
    | _, .nil, _, _, _, _, _, _, _, _ => ⟨_, _, _, rfl⟩
    | c, .cons l s r, r₂, ra, k₁, k₂, ndz, fz, g₁, g₂ => by
        obtain ⟨m, o, c₁, hr⟩ := Row2.meetLB_defined hR c r r₂ ra
          (fun p hp => k₁ p (by simp [Row2.fields, hp])) k₂ ndz fz
          (fun q hq => g₁ q (by simp [Row2.subst, Row2.fields, hq])) g₂
        simp only [Row2.meetLB, hr]
        cases hl : r₂.lookup l with
        | none => exact ⟨_, _, _, rfl⟩
        | some s' =>
            obtain ⟨c₁', hc₁, s₁⟩ := g₁ (l, s.subst W) (by simp [Row2.subst, Row2.fields])
            have hs' : (l, s') ∈ r₂.fields := List.mem_of_lookup hl
            obtain ⟨c₂, hc₂, s₂⟩ := g₂ (l, s'.subst W) (Row2.mem_subst_fields hs')
            have e := Row2.mem_unique ndz hc₁ hc₂
            subst e
            obtain ⟨ms, o', c₂', hms⟩ := Sig2.meetB_defined hR c₁ s s' c₁'
              (k₁ (l, s) (by simp [Row2.fields])) (k₂ _ hs') (fz _ hc₁) s₁ s₂
            simp only [hms]
            exact ⟨_, _, _, rfl⟩
    | _, .tail (.var _), _, _, _, _, _, _, _, _ => ⟨_, _, _, rfl⟩
    | c, .tail (.nest r), r₂, ra, k₁, k₂, ndz, fz, g₁, g₂ => by
        simp only [Row2.meetLB]
        exact Row2.meetLB_defined hR c r r₂ ra k₁ k₂ ndz fz g₁ g₂
end

end Defined

/-! ## The combined witness of a common lower bound -/

/-- The join's flexible rows (as in `ASig2.joinFlex`): the operands' `∃`-bound rows and the
fresh rows above Γ. -/
def joinFlexOf (ks : List Kind2) (g : Nat) : Nat → Bool :=
  fun k => (decide (k < ks.length) && Kind2.isRowO ks[k]?) || decide (ks.length + g ≤ k)

/-- A rigid row variable of `ks ++ Γ` is one of Γ's. -/
theorem joinFlexOf_rigid {ks : List Kind2} {Γ : Ctx2} {k : Nat} {L : List Label}
    (hf : joinFlexOf ks Γ.length k = false) (hk : (ks ++ Γ)[k]? = some (.row L)) :
    ks.length ≤ k ∧ Γ[k - ks.length]? = some (.row L) := by
  have hle : ks.length ≤ k := by
    refine Nat.not_lt.mp fun hlt => ?_
    rw [List.getElem?_append_left hlt] at hk
    have e : ks[k] = .row L := by simpa [List.getElem?_eq_getElem hlt] using hk
    simp [joinFlexOf, hlt, e, Kind2.isRowO] at hf
  rw [List.getElem?_append_right hle] at hk
  exact ⟨hle, hk⟩

/-- The two lower-bound derivations combine into one witness `W` for the meet's operands, which
keeps the rigid rows (Γ's) as they are, shifted past the lower bound's binders. -/
theorem joinB_witness {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    (h₁ : ASub2 Γ (.ex kZ Z) (.ex ks₁ (.str r₁))) (h₂ : ASub2 Γ (.ex kZ Z) (.ex ks₂ (.str r₂))) :
    ∃ (ts : Nat → Ty) (rs : Nat → Tail2),
      RigidCtx (joinFlexOf (ks₂ ++ ks₁) Γ.length)
        (Subst2.inst (ks₂ ++ ks₁).length kZ.length ts rs) (ks₂ ++ ks₁ ++ Γ) (kZ ++ Γ) ∧
      Sub2 (kZ ++ Γ) Z (((Sig2.str r₁).rename (joinLeft ks₂.length)).subst
        (Subst2.inst (ks₂ ++ ks₁).length kZ.length ts rs)) ∧
      Sub2 (kZ ++ Γ) Z (((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)).subst
        (Subst2.inst (ks₂ ++ ks₁).length kZ.length ts rs)) := by
  obtain ⟨n₁, h₁⟩ := h₁
  obtain ⟨n₂, h₂⟩ := h₂
  obtain ⟨m₁, ts₁, rs₁, -, -, g₁⟩ := ASubH.inv_ex' h₁
  obtain ⟨m₂, ts₂, rs₂, -, -, g₂⟩ := ASubH.inv_ex' h₂
  have hN : (ks₂ ++ ks₁).length = ks₂.length + ks₁.length := List.length_append
  refine ⟨fun i => if i < ks₂.length then ts₂ i else ts₁ (i - ks₂.length),
    fun i => if i < ks₂.length then rs₂ i else rs₁ (i - ks₂.length), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k L hf hk
    obtain ⟨hle, hΓ⟩ := joinFlexOf_rigid hf hk
    refine ⟨k - (ks₂ ++ ks₁).length + kZ.length, ?_, ?_⟩
    · simp only [Subst2.inst, show ¬ k < (ks₂ ++ ks₁).length by omega, ite_false]
    · rw [hk, List.getElem?_append_right (by omega)]
      rw [show k - (ks₂ ++ ks₁).length + kZ.length - kZ.length = k - (ks₂ ++ ks₁).length by omega]
      exact hΓ
  · intro k k' L L' hf hf' hk hk' e
    have a := (joinFlexOf_rigid hf hk).1
    have b := (joinFlexOf_rigid hf' hk').1
    simp only [Subst2.inst, show ¬ k < (ks₂ ++ ks₁).length by omega,
      show ¬ k' < (ks₂ ++ ks₁).length by omega, ite_false, Tail2.var.injEq] at e
    omega
  · refine ⟨m₁, ?_⟩
    rw [Sig2.subst_rename, ← Sig2.subst_ext ?_ (Sig2.str r₁)]
    · exact g₁
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · simp only [Subst2.inst, Subst2.precomp, joinLeft, hN]
      by_cases hi : i < ks₁.length
      · simp [hi, show i + ks₂.length < ks₂.length + ks₁.length by omega,
          show ¬ i + ks₂.length < ks₂.length by omega]
      · simp [hi, show ¬ i + ks₂.length < ks₂.length + ks₁.length by omega]; omega
  · refine ⟨m₂, ?_⟩
    rw [Sig2.subst_rename, ← Sig2.subst_ext ?_ (Sig2.str r₂)]
    · exact g₂
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · simp only [Subst2.inst, Subst2.precomp, joinRight, hN]
      by_cases hi : i < ks₂.length
      · simp [hi, show i < ks₂.length + ks₁.length by omega]
      · simp [hi, show ¬ i + ks₁.length < ks₂.length + ks₁.length by omega,
          show ¬ i + ks₁.length < ks₂.length by omega]; omega

/-- **The 2b join's meet is defined below any common lower bound** (well-kinded operands,
well-formed lower bound). -/
theorem joinB_meet_defined {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (fz : (ASig2.ex kZ Z).WF Γ)
    (h₁ : ASub2 Γ (.ex kZ Z) (.ex ks₁ (.str r₁))) (h₂ : ASub2 Γ (.ex kZ Z) (.ex ks₂ (.str r₂))) :
    ∃ m o c, Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c) := by
  obtain ⟨ts, rs, hR, z₁, z₂⟩ := joinB_witness h₁ h₂
  exact Sig2.meetB_defined hR _ _ _ Z (Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx)
    (Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky) fz.2 z₁ z₂

/-! ## Types (step c) -/

/-- **Step c.** If σ solves the meet's type equations `Eo` and the solver's equations come from
component pairs with equal flat views under σ, the join's type unification succeeds and σ
absorbs its solution. `rig`: σ moves the outer type variables to the lower bound's context. -/
theorem types_complete {N k c : Nat} {σ : Subst2} {Eo : List DEqn} {P : List (Sig2 × Sig2)}
    (ho : DHolds σ.ty Eo) (hE : GenOk σ c P) (rig : ∀ j, N ≤ j → σ.ty j = .var (j - N + k)) :
    ∃ θ, unifyD N (Eo ++ pairEqs P) = some θ ∧ ∀ i, (θ i).subst σ.ty = σ.ty i := by
  have h : DHolds σ.ty (Eo ++ pairEqs P) := DHolds.append.mpr ⟨ho, hE.holds⟩
  obtain ⟨θ, hθ⟩ := unifyD_complete h rig
  exact ⟨θ, hθ, (unifyD_spec hθ).mgu σ.ty h⟩

end RowModules
