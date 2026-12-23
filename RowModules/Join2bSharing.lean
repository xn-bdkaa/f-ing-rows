import RowModules.Join2bLacks

/-!
# Sharing lower bounds (spec J4 2b) and the solver's `Sharing`

The spec's *sharing σ* for the meet's output: an instantiation of the operands' binders (and
the fresh rows) into the lower bound's context that keeps Γ in place, under which the lower bound
is below both operands, and which satisfies the meet's constraints: type equations, component
checks, and row equations and requests with equal flat views (equal flat-sorted forms). From
it, the solver-level `Sharing` and the fits `joinFlex_defined_full` needs follow.
-/

namespace RowModules

/-! ## Well-formed signatures have no repeated labels -/

mutual
  theorem Sig2.lnd_of_wf {Γ : Ctx2} : ∀ s : Sig2, s.WF Γ → LNd s
    | .val _, _ => fun _ h => by simp [Sig2.allRows] at h
    | .typ _, _ => fun _ h => by simp [Sig2.allRows] at h
    | .sig x, h => fun r hr => ASig2.lnd_of_wf x h r (by simpa [Sig2.allRows] using hr)
    | .str r, ⟨hl, _, hw⟩ => fun x hx => by
        simp only [Sig2.allRows, List.mem_cons, Row2.allRowsF_eq, List.mem_flatMap] at hx
        rcases hx with rfl | ⟨p, hp, hx⟩
        · exact hl.1
        · exact Row2.lnd_of_wf_fields r hw p hp x hx
    | .rcomp r, ⟨hl, _, hw⟩ => fun x hx => by
        simp only [Sig2.allRows, List.mem_cons, Row2.allRowsF_eq, List.mem_flatMap] at hx
        rcases hx with rfl | ⟨p, hp, hx⟩
        · exact hl.1
        · exact Row2.lnd_of_wf_fields r hw p hp x hx
    | .fct ks s x, ⟨_, hs, hx⟩ => fun r hr => by
        simp only [Sig2.allRows, List.mem_append] at hr
        exact hr.elim (Sig2.lnd_of_wf s hs r) (ASig2.lnd_of_wf x hx r)
  theorem ASig2.lnd_of_wf {Γ : Ctx2} : ∀ x : ASig2, x.WF Γ →
      ∀ r ∈ x.allRows, (r.fields.map Prod.fst).Nodup
    | .ex ks s, ⟨_, hs⟩ => fun r hr => Sig2.lnd_of_wf s hs r (by simpa [ASig2.allRows] using hr)
  theorem Row2.lnd_of_wf_fields {Γ : Ctx2} : ∀ r : Row2, r.WF Γ → ∀ p ∈ r.fields, LNd p.2
    | .nil, _, _, hp => by simp [Row2.fields] at hp
    | .cons l s r, ⟨hs, hr⟩, p, hp => by
        simp only [Row2.fields, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Sig2.lnd_of_wf s hs
        · exact Row2.lnd_of_wf_fields r hr p hp
    | .tail (.var _), _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), h, p, hp => by
        simp only [Row2.fields, Tail2.fields] at hp
        exact Row2.lnd_of_wf_fields r h p hp
end

/-! ## What the meet emits comes from its inputs -/

/-- A property of signatures closed under taking components and reading row components as
records. -/
structure CompClosed (Q : Sig2 → Prop) : Prop where
  field : ∀ r p, Q (.str r) → p ∈ r.fields → Q p.2
  rcomp : ∀ r, Q (.rcomp r) → Q (.str r)

theorem meetTail_parts {Γ : Ctx2} {flex : Nat → Bool} {Q : Sig2 → Prop} {c c' : Nat}
    {K₁ K₂ : List Label} {k₁ k₂ : List (Label × Sig2)} {t₁ t₂ t : Option Nat}
    {A : List (Nat × List (Label × Sig2) × Option Nat)}
    (h : meetTail Γ flex c K₁ K₂ k₁ k₂ t₁ t₂ = some (t, A, c'))
    (hk₁ : ∀ p ∈ k₁, ∃ r, Q (.str r) ∧ p ∈ r.fields) (hk₂ : ∀ p ∈ k₂, ∃ r, Q (.str r) ∧ p ∈ r.fields)
    (ht₁ : ∀ j, t₁ = some j → ∃ r, Q (.str r) ∧ r.tailVar = some j)
    (ht₂ : ∀ j, t₂ = some j → ∃ r, Q (.str r) ∧ r.tailVar = some j) :
    ∀ x ∈ A, flex x.1 = true ∧ (∃ r, Q (.str r) ∧ r.tailVar = some x.1) ∧
      (∀ p ∈ x.2.1, ∃ r, Q (.str r) ∧ p ∈ r.fields) ∧
      ∀ j, x.2.2 = some j → (∃ r, Q (.str r) ∧ r.tailVar = some j) ∨ (c ≤ j ∧ j < c') := by
  cases t₁ <;> cases t₂ <;> simp only [meetTail] at h <;> revert h <;> repeat' split
  all_goals intro h
  all_goals first
    | (cases h; done)
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl, rfl⟩ := h
       intro x hx
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
       try first
         | (obtain rfl := hx
            refine ⟨by assumption, ht₁ _ rfl, hk₂, fun j hj => ?_⟩
            first | (simp only [Option.some.injEq] at hj; omega) | exact .inl (ht₂ j hj))
         | (obtain rfl := hx
            refine ⟨by assumption, ht₂ _ rfl, hk₁, fun j hj => ?_⟩
            first | (simp only [Option.some.injEq] at hj; omega) | exact .inl (ht₁ j hj))
         | (rcases hx with rfl | rfl
            · refine ⟨by assumption, ht₁ _ rfl, hk₂, fun j hj => ?_⟩
              simp only [Option.some.injEq] at hj; omega
            · refine ⟨by assumption, ht₂ _ rfl, hk₁, fun j hj => ?_⟩
              simp only [Option.some.injEq] at hj; omega))

mutual
  /-- The meet's row equations and requests are made of the inputs' rows and fields, and of
  fresh rows it drew. -/
  theorem Sig2.meetB_parts {Γ : Ctx2} {flex : Nat → Bool} {Q : Sig2 → Prop} (hQ : CompClosed Q) :
      ∀ (c : Nat) (s₁ s₂ m : Sig2) (o : MeetOut) (c' : Nat),
        Sig2.meetB Γ flex c s₁ s₂ = some (m, o, c') → Q s₁ → Q s₂ →
        (∀ e ∈ o.roweqs, Q (.str e.1) ∧ Q (.str e.2)) ∧
        ∀ x ∈ o.absorb, flex x.1 = true ∧ (∃ r, Q (.str r) ∧ r.tailVar = some x.1) ∧
          (∀ p ∈ x.2.1, ∃ r, Q (.str r) ∧ p ∈ r.fields) ∧
          ∀ j, x.2.2 = some j → (∃ r, Q (.str r) ∧ r.tailVar = some j) ∨ (c ≤ j ∧ j < c')
    | c, .str r₁, .str r₂, m, o, c', h, q₁, q₂ => by
        simp only [Sig2.meetB] at h
        split at h
        · rename_i fs o₀ c₁ hm
          obtain ⟨ihe, iha⟩ := Row2.meetLB_parts hQ c r₁ r₂ fs o₀ c₁ hm (fun p hp => hQ.field _ p q₁ hp)
            (fun p hp => hQ.field _ p q₂ hp)
          have m₁ := Row2.meetLB_mono c r₁ r₂ fs o₀ c₁ hm
          split at h
          · rename_i t A c₂ ht
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have m₂ := meetTail_mono ht
            refine ⟨fun e he => by simpa [MeetOut.app] using ihe e (by simpa [MeetOut.app] using he),
              fun x hx => ?_⟩
            simp only [MeetOut.app, List.mem_append] at hx
            rcases hx with hx | hx
            · obtain ⟨a, b, d, e⟩ := iha x hx
              exact ⟨a, b, d, fun j hj => (e j hj).imp id fun h' => ⟨h'.1, by omega⟩⟩
            · obtain ⟨a, b, d, e⟩ := meetTail_parts ht
                (fun p hp => ⟨r₁, q₁, (List.mem_filter.mp hp).1⟩)
                (fun p hp => ⟨r₂, q₂, (List.mem_filter.mp hp).1⟩)
                (fun j hj => ⟨r₁, q₁, hj⟩) (fun j hj => ⟨r₂, q₂, hj⟩) x hx
              exact ⟨a, b, d, fun j hj => (e j hj).imp id fun h' => ⟨by omega, h'.2⟩⟩
          · cases h
        · cases h
    | c, .rcomp r₁, .rcomp r₂, m, o, c', h, q₁, q₂ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        refine ⟨fun e he => ?_, fun x hx => by simp at hx⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ⟨hQ.rcomp _ q₁, hQ.rcomp _ q₂⟩
    | c, .val _, .val _, m, o, c', h, _, _ | c, .typ _, .typ _, m, o, c', h, _, _
    | c, .sig _, .sig _, m, o, c', h, _, _ | c, .fct _ _ _, .fct _ _ _, m, o, c', h, _, _ => by
        simp only [Sig2.meetB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun e he => by simp at he, fun x hx => by simp at hx⟩
    | c, .val _, .typ _, _, _, _, h, _, _ | c, .val _, .str _, _, _, _, h, _, _
    | c, .val _, .sig _, _, _, _, h, _, _ | c, .val _, .rcomp _, _, _, _, h, _, _
    | c, .val _, .fct _ _ _, _, _, _, h, _, _ | c, .typ _, .val _, _, _, _, h, _, _
    | c, .typ _, .str _, _, _, _, h, _, _ | c, .typ _, .sig _, _, _, _, h, _, _
    | c, .typ _, .rcomp _, _, _, _, h, _, _ | c, .typ _, .fct _ _ _, _, _, _, h, _, _
    | c, .str _, .val _, _, _, _, h, _, _ | c, .str _, .typ _, _, _, _, h, _, _
    | c, .str _, .sig _, _, _, _, h, _, _ | c, .str _, .rcomp _, _, _, _, h, _, _
    | c, .str _, .fct _ _ _, _, _, _, h, _, _ | c, .sig _, .val _, _, _, _, h, _, _
    | c, .sig _, .typ _, _, _, _, h, _, _ | c, .sig _, .str _, _, _, _, h, _, _
    | c, .sig _, .rcomp _, _, _, _, h, _, _ | c, .sig _, .fct _ _ _, _, _, _, h, _, _
    | c, .rcomp _, .val _, _, _, _, h, _, _ | c, .rcomp _, .typ _, _, _, _, h, _, _
    | c, .rcomp _, .str _, _, _, _, h, _, _ | c, .rcomp _, .sig _, _, _, _, h, _, _
    | c, .rcomp _, .fct _ _ _, _, _, _, h, _, _ | c, .fct _ _ _, .val _, _, _, _, h, _, _
    | c, .fct _ _ _, .typ _, _, _, _, h, _, _ | c, .fct _ _ _, .str _, _, _, _, h, _, _
    | c, .fct _ _ _, .sig _, _, _, _, h, _, _
    | c, .fct _ _ _, .rcomp _, _, _, _, h, _, _ => by simp [Sig2.meetB] at h
  theorem Row2.meetLB_parts {Γ : Ctx2} {flex : Nat → Bool} {Q : Sig2 → Prop} (hQ : CompClosed Q) :
      ∀ (c : Nat) (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (o : MeetOut) (c' : Nat),
        Row2.meetLB Γ flex c r₁ r₂ = some (fs, o, c') →
        (∀ p ∈ r₁.fields, Q p.2) → (∀ p ∈ r₂.fields, Q p.2) →
        (∀ e ∈ o.roweqs, Q (.str e.1) ∧ Q (.str e.2)) ∧
        ∀ x ∈ o.absorb, flex x.1 = true ∧ (∃ r, Q (.str r) ∧ r.tailVar = some x.1) ∧
          (∀ p ∈ x.2.1, ∃ r, Q (.str r) ∧ p ∈ r.fields) ∧
          ∀ j, x.2.2 = some j → (∃ r, Q (.str r) ∧ r.tailVar = some j) ∨ (c ≤ j ∧ j < c')
    | c, .nil, _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun e he => by simp at he, fun x hx => by simp at hx⟩
    | c, .cons l s r, r₂, fs, o, c', h, q₁, q₂ => by
        simp only [Row2.meetLB] at h
        split at h
        · cases h
        · rename_i m o₀ c₁ hr
          obtain ⟨ihe, iha⟩ := Row2.meetLB_parts hQ c r r₂ m o₀ c₁ hr
            (fun p hp => q₁ p (by simp [Row2.fields, hp])) q₂
          have m₁ := Row2.meetLB_mono c r r₂ m o₀ c₁ hr
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, rfl⟩ := h
            exact ⟨ihe, iha⟩
          · rename_i s' hl
            split at h
            · rename_i ms o' c₂ hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, rfl⟩ := h
              obtain ⟨ihe', iha'⟩ := Sig2.meetB_parts hQ c₁ s s' ms o' c₂ hms
                (q₁ (l, s) (by simp [Row2.fields])) (q₂ (l, s') (List.mem_of_lookup hl))
              have m₂ := Sig2.meetB_mono c₁ s s' ms o' c₂ hms
              refine ⟨fun e he => ?_, fun x hx => ?_⟩
              · simp only [MeetOut.app, List.mem_append] at he
                exact he.elim (ihe' e) (ihe e)
              · simp only [MeetOut.app, List.mem_append] at hx
                rcases hx with hx | hx
                · obtain ⟨a, b, d, e⟩ := iha' x hx
                  exact ⟨a, b, d, fun j hj => (e j hj).imp id fun h' => ⟨by omega, by omega⟩⟩
                · obtain ⟨a, b, d, e⟩ := iha x hx
                  exact ⟨a, b, d, fun j hj => (e j hj).imp id fun h' => ⟨by omega, by omega⟩⟩
            · cases h
    | c, .tail (.var _), _, fs, o, c', h, _, _ => by
        simp only [Row2.meetLB, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact ⟨fun e he => by simp at he, fun x hx => by simp at hx⟩
    | c, .tail (.nest r), r₂, fs, o, c', h, q₁, q₂ => by
        simp only [Row2.meetLB] at h
        exact Row2.meetLB_parts hQ c r r₂ fs o c' h q₁ q₂
end

/-! ## Sharing lower bounds -/

section SharingLB

variable (Γ : Ctx2) (ks₁ ks₂ kZ : List Kind2) (r₁ r₂ : Row2) (Z : Sig2)

/-- σ instantiates the operands' binders into the lower bound's context `kZ ++ Γ`, keeping Γ in
place (and, by convention, sending the row part of a type binder and the type part of a fresh
row out of the way), and the lower bound's body `Z` is below both instantiated operands. -/
structure LowerUnder (σ : Subst2) : Prop where
  ok : σ.Ok (ks₂ ++ ks₁ ++ Γ) (kZ ++ Γ)
  /-- The operands' rows are instantiated within their levels. -/
  lv : ∀ v K, (ks₂ ++ ks₁)[v]? = some (.row K) → (σ.row v).LvLe (kZ ++ Γ) K.lv
  tyOut : ∀ j, (ks₂ ++ ks₁).length ≤ j → σ.ty j = .var (j - (ks₂ ++ ks₁).length + kZ.length)
  rowΓ : ∀ j, (ks₂ ++ ks₁).length ≤ j → j < (ks₂ ++ ks₁).length + Γ.length →
    σ.row j = .var (j - (ks₂ ++ ks₁).length + kZ.length)
  rowTy : ∀ j, (ks₂ ++ ks₁)[j]? = some .ty → σ.row j = .var (kZ.length + Γ.length + j)
  low₁ : Sub2 (kZ ++ Γ) Z (((Sig2.str r₁).rename (joinLeft ks₂.length)).subst σ)
  low₂ : Sub2 (kZ ++ Γ) Z (((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)).subst σ)

end SharingLB

/-- σ satisfies the meet's constraints: type equations, component checks, and row equations
and requests with equal flat views. -/
structure MeetSat (o : MeetOut) (σ : Subst2) : Prop where
  eqs : DHolds σ.ty o.eqs
  checks : ∀ p ∈ o.checks, (p.1.subst σ).nf = (p.2.subst σ).nf
  roweqs : ∀ e ∈ o.roweqs, (Sig2.str (e.1.subst σ)).flatSort = (Sig2.str (e.2.subst σ)).flatSort
  reqs : ∀ x ∈ o.absorb, (Sig2.str ((Row2.tail (.var x.1)).subst σ)).flatSort =
    (Sig2.str ((Row2.ofFlat x.2.1 x.2.2).subst σ)).flatSort

section Bridge

variable {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2} {σ : Subst2}

theorem joinFlexOf_rigid' {ks : List Kind2} {g u : Nat} (h : joinFlexOf ks g u = false) :
    (u < ks.length ∧ ks[u]? = some .ty) ∨ (ks.length ≤ u ∧ u < ks.length + g) := by
  by_cases hu : u < ks.length
  · refine .inl ⟨hu, ?_⟩
    simp only [joinFlexOf, hu, decide_true, Bool.true_and, Bool.or_eq_false_iff] at h
    rw [List.getElem?_eq_getElem hu] at h ⊢
    cases hk : ks[u] with
    | ty => rfl
    | row L => rw [hk] at h; simp [Kind2.isRowO] at h
  · refine .inr ⟨by omega, ?_⟩
    simp only [joinFlexOf, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    omega

/-- The lower bound's context keeps rigid rows apart. -/
theorem LowerUnder.rigidOk (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ) :
    RigidOk (joinFlexOf (ks₂ ++ ks₁) Γ.length) σ := by
  have img : ∀ u, joinFlexOf (ks₂ ++ ks₁) Γ.length u = false →
      (u < (ks₂ ++ ks₁).length ∧ σ.row u = .var (kZ.length + Γ.length + u)) ∨
      ((ks₂ ++ ks₁).length ≤ u ∧ u < (ks₂ ++ ks₁).length + Γ.length ∧
        σ.row u = .var (u - (ks₂ ++ ks₁).length + kZ.length)) := fun u hu => by
    rcases joinFlexOf_rigid' hu with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨a, hL.rowTy u b⟩
    · exact .inr ⟨a, b, hL.rowΓ u a b⟩
  refine ⟨fun k hk => ?_, fun k k' hk hk' e => ?_⟩
  · rcases img k hk with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact ⟨_, h⟩
  · rcases img k hk with ⟨a, h⟩ | ⟨a, b, h⟩ <;> rcases img k' hk' with ⟨a', h'⟩ | ⟨a', b', h'⟩ <;>
      rw [h, h'] at e <;> simp only [Tail2.var.injEq] at e <;> omega

/-- A sharing σ in the spec's sense is one in the solver's: the meet's row equations and
requests have equal flat views without repeated labels, over rows below the fresh counter. -/
theorem sharing_of_lower {m : Sig2} {o : MeetOut} {c : Nat}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
    (hm : Sig2.meetB (ks₂ ++ ks₁ ++ Γ) (joinFlexOf (ks₂ ++ ks₁) Γ.length)
      ((ks₂ ++ ks₁).length + Γ.length) ((Sig2.str r₁).rename (joinLeft ks₂.length))
      ((Sig2.str r₂).rename (joinRight ks₁.length ks₂.length)) = some (m, o, c))
    (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ) (hS : MeetSat o σ) :
    Sharing (joinFlexOf (ks₂ ++ ks₁) Γ.length) c (ks₂ ++ ks₁).length kZ.length o σ := by
  have hc0 := Sig2.meetB_mono _ _ _ _ _ _ hm
  let N := (ks₂ ++ ks₁).length + Γ.length
  -- the property the meet's rows inherit from the operands
  let Q : Sig2 → Prop := fun s => LNd (s.subst σ) ∧ ∀ j ∈ s.rowFv, j < N
  have hQ : CompClosed Q := by
    refine ⟨fun r p ⟨h₁, h₂⟩ hp => ⟨h₁.str_field (Row2.subst_mem σ hp), fun j hj =>
      h₂ j (Row2.rowFv_fields r p hp j hj)⟩, fun r ⟨h₁, h₂⟩ => ⟨LNd.rcomp_str h₁, h₂⟩⟩
  have qop : ∀ {ks : List Kind2} {f : Nat → Nat} {r : Row2}, Ctx2.RenOk f (ks ++ Γ) (ks₂ ++ ks₁ ++ Γ) →
      (Sig2.str r).WK (ks ++ Γ) → (Sig2.str r).WF (ks ++ Γ) → Q ((Sig2.str r).rename f) := by
    intro ks f r hr hk hw
    have wk := Sig2.WK_rename hr _ hk
    refine ⟨Sig2.lnd_of_wf _ (Sig2.WF_subst hL.ok _ wk (Sig2.WF_rename hr _ hw)), fun j hj => ?_⟩
    have := (Sig2.fv_lt wk).2 j hj
    simpa [N, List.length_append, Nat.add_assoc] using this
  obtain ⟨pe, pa⟩ := Sig2.meetB_parts hQ _ _ _ _ _ _ hm (qop (joinLeft_renOk ks₁ ks₂ Γ) hkx hfx)
    (qop (joinRight_renOk ks₁ ks₂ Γ) hky hfy)
  refine ⟨hL.rigidOk, fun j hj => ?_, hS.eqs, hL.tyOut, fun e he => ?_, fun x hx => ?_⟩
  · simp only [joinFlexOf, Bool.or_eq_true, decide_eq_true_eq]; exact .inr (by omega)
  · obtain ⟨⟨l₁, f₁⟩, ⟨l₂, f₂⟩⟩ := pe e he
    have ev := hS.roweqs e he
    simp only [Sig2.flatSort_str, Sig2.str.injEq] at ev
    exact ⟨Row2.viewEq_of_flatSort ev, Row2.ndI_of_lnd l₁, Row2.ndI_of_lnd l₂,
      Row2.freshR fun j hj => by have := f₁ j hj; omega,
      Row2.freshR fun j hj => by have := f₂ j hj; omega⟩
  · obtain ⟨hfl, ⟨r, ⟨-, fr⟩, hr⟩, hK, ht⟩ := pa x hx
    have x1 : x.1 < N := fr _ (Row2.tailVar_rowFv r _ hr)
    -- the requested row is an operand's row binder
    have hx1 : x.1 < (ks₂ ++ ks₁).length := by
      refine Nat.lt_of_not_le fun hge => ?_
      simp only [joinFlexOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfl
      rcases hfl with ⟨h, -⟩ | h <;> omega
    obtain ⟨L, hL1⟩ : ∃ L, (ks₂ ++ ks₁ ++ Γ)[x.1]? = some (.row L) := by
      simp only [joinFlexOf, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfl
      rcases hfl with ⟨-, h⟩ | h
      · rw [List.getElem?_append_left hx1]
        cases hk : (ks₂ ++ ks₁)[x.1]? with
        | none => rw [hk] at h; simp [Kind2.isRowO] at h
        | some k => cases k with
          | ty => rw [hk] at h; simp [Kind2.isRowO] at h
          | row L => exact ⟨L, rfl⟩
      · omega
    obtain ⟨-, wf, fits⟩ := hL.ok.2 x.1 L hL1
    have nd₁ : NdI σ ([], some x.1) := by
      refine ⟨by rw [flatI_var]; exact fits.1, fun p hp => ?_⟩
      rw [flatI_var] at hp
      exact Sig2.lnd_of_wf _ ((Tail2.WF_iff _ _).mp wf p hp)
    have ev := hS.reqs x hx
    have nd₂ : NdI σ x.2 := by
      have l₁ : LNd (Sig2.str ((Row2.tail (.var x.1)).subst σ)) := Row2.lnd_of_ndI nd₁
      have := Row2.ndI_of_lnd (LNd.of_flatSort_eq l₁ ev)
      simp only [Row2.ofFlat_fields, Row2.ofFlat_tailVar] at this
      exact this
    simp only [Sig2.flatSort_str, Sig2.str.injEq] at ev
    have ve := Row2.viewEq_of_flatSort ev
    simp only [Row2.ofFlat_fields, Row2.ofFlat_tailVar] at ve
    refine ⟨ve, nd₁, nd₂, ⟨fun _ h => by simp at h, fun j hj => by
      simp only [Option.mem_def, Option.some.injEq] at hj; omega⟩, fun p hp j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨r', ⟨-, fr'⟩, hp'⟩ := hK p hp
      have := fr' j (Row2.rowFv_fields r' p hp' j hj); omega
    · rcases ht j hj with ⟨r', ⟨-, fr'⟩, hr'⟩ | ⟨-, h⟩
      · have := fr' j (Row2.tailVar_rowFv r' j hr'); omega
      · exact h

/-- The fits `joinFlex_defined_full` needs, from the spec's sharing σ. -/
theorem LowerUnder.fits (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ) :
    (∀ v L, (ks₂ ++ ks₁)[v]? = some (.row L) → (σ.row v).Fits (kZ ++ Γ) L.lacks) ∧
    ∀ u u' L, joinFlexOf (ks₂ ++ ks₁) Γ.length u = false → σ.row u = .var u' →
      (kZ ++ Γ)[u']? = some (.row L) → (kZ ++ Γ)[u']? = (ks₂ ++ ks₁ ++ Γ)[u]? := by
  refine ⟨fun v L hv => (hL.ok.2 v L (by
    rw [List.getElem?_append_left (lt_of_getElem?_eq_some hv)]; exact hv)).2.2, ?_⟩
  intro u u' L hu e h
  rcases joinFlexOf_rigid' hu with ⟨a, b⟩ | ⟨a, b⟩
  · rw [hL.rowTy u b] at e
    simp only [Tail2.var.injEq] at e
    subst e
    rw [List.getElem?_eq_none (by simp only [List.length_append]; omega)] at h; cases h
  · rw [hL.rowΓ u a b] at e
    simp only [Tail2.var.injEq] at e
    subst e
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right a]
    congr 1; omega

end Bridge

/-! ## J4 2b definedness, in the spec's terms -/

theorem LowerUnder.rigidCtx {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2} (hL : LowerUnder Γ ks₁ ks₂ kZ r₁ r₂ Z σ) :
    RigidCtx (joinFlexOf (ks₂ ++ ks₁) Γ.length) σ (ks₂ ++ ks₁ ++ Γ) (kZ ++ Γ) := by
  refine ⟨fun k L hk hkL => ?_, fun k k' _ _ hk hk' _ _ e => hL.rigidOk.inj k k' hk hk' e⟩
  rcases joinFlexOf_rigid' hk with ⟨a, b⟩ | ⟨a, b⟩
  · rw [List.getElem?_append_left a, b] at hkL; cases hkL
  · refine ⟨_, hL.rowΓ k a b, ?_⟩
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right a]
    congr 1; omega

/-- **J4 2b, definedness** (weakened as J3 in stage 2a, decided 2026-12-16). Let the operands be
well-kinded and well-formed, and let σ instantiate them so that the well-formed `Z` is below
both (`LowerUnder`). Then the meet is defined; and if σ also satisfies the meet's constraints
(`MeetSat`: σ is *sharing*), the solver and the type unification succeed, and the join is
defined exactly when the shared components (the meet's checks and the solver's pairs) agree by
normal form under the join's substitution. -/
theorem joinFlex_J4_defined_wf {Γ : Ctx2} {ks₁ ks₂ kZ : List Kind2} {r₁ r₂ : Row2} {Z : Sig2}
    {σ : Subst2}
    (hkx : (Sig2.str r₁).WK (ks₁ ++ Γ)) (hky : (Sig2.str r₂).WK (ks₂ ++ Γ))
    (hfx : (Sig2.str r₁).WF (ks₁ ++ Γ)) (hfy : (Sig2.str r₂).WF (ks₂ ++ Γ))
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
          ((ASig2.joinFlex Γ ks₁ ks₂ r₁ r₂).isSome ↔ (∀ p ∈ o.checks ++ P, NfEq τ p) ∧
            JoinLvOk Γ (ks₂ ++ ks₁) φ τ B m ∧ (joinResult Γ ks₁ ks₂ φ τ m B).wfB Γ = true)) := by
  obtain ⟨m, o, c, hm⟩ := Sig2.meetB_defined hL.rigidCtx _ _ _ Z
    (Sig2.WK_rename (joinLeft_renOk ks₁ ks₂ Γ) _ hkx)
    (Sig2.WK_rename (joinRight_renOk ks₁ ks₂ Γ) _ hky) fz hL.low₁ hL.low₂
  refine ⟨m, o, c, hm, fun hS => ?_⟩
  obtain ⟨hfit, hrigK⟩ := hL.fits
  exact joinFlex_defined_full hm (sharing_of_lower hkx hky hfx hfy hm hL hS) hfit hrigK

end RowModules
