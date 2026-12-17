import RowModules.OpsWK
import RowModules.UnifyFv
import RowModules.Match2GenSound

/-!
# The joins keep signatures well-kinded (M1.2)

* The meet of well-kinded operands is well-kinded, and the free variables of its type equations
  are type variables (`Sig2.meet_wk`).
* So the unifier's solution maps type variables to well-kinded types (`unifyD_fv`), and the
  stage 2a join is well-kinded (`ASig2.join_wk`).
-/

namespace RowModules

/-- The free variables of equations under binders are type variables of Δ. -/
def EqK (Δ : Ctx2) (E : List DEqn) : Prop :=
  ∀ e ∈ E, ∀ i, i ∈ e.1.fvs ∨ i ∈ e.2.1.fvs → UnderP (fun v => Δ[v]? = some .ty) e.2.2 i

theorem EqK.append {Δ : Ctx2} {E E' : List DEqn} (h : EqK Δ E) (h' : EqK Δ E') : EqK Δ (E ++ E') :=
  fun e he => (List.mem_append.mp he).elim (h e) (h' e)

theorem EqK.single {Δ : Ctx2} {a b : Ty} (ha : a.WK Δ) (hb : b.WK Δ) : EqK Δ [(a, b, 0)] := by
  intro e he i hi
  simp only [List.mem_singleton] at he; subst he
  right
  simp only [Nat.sub_zero]
  rcases hi with hi | hi
  · exact Ty.WK_fvs a ha i hi
  · exact Ty.WK_fvs b hb i hi

theorem EqK.structEqs {Δ : Ctx2} {s t : Sig2} {E : List DEqn} (hs : s.WK Δ) (ht : t.WK Δ)
    (h : Sig2.structEqs 0 s.nf t.nf = some E) : EqK Δ E := by
  intro e he i hi
  obtain ⟨k, hk, hu⟩ := Sig2.structEqs_mem (fun v => Δ[v]? = some .ty) 0 _ _ E h
    (fun v hv => (Sig2.WK_fv s hs).1 v ((Sig2.fv_nf s).1 v hv))
    (fun v hv => (Sig2.WK_fv t ht).1 v ((Sig2.fv_nf t).1 v hv)) e he
  rw [hk, Nat.zero_add]; exact hu i hi

theorem Row2.lookup_wk {Δ : Ctx2} {r : Row2} {l : Label} {s : Sig2} (hr : r.WK Δ)
    (h : r.lookup l = some s) : s.WK Δ :=
  Row2.WK_fields hr (l, s) (List.mem_of_lookup h)

/-! ## The stage 2a meet -/

mutual
  theorem Sig2.meet_wk {Γ Δ : Ctx2} : ∀ (s₁ s₂ m : Sig2) (E : List DEqn) (C : List (Sig2 × Sig2)),
      Sig2.meet Γ s₁ s₂ = some (m, E, C) → s₁.WK Δ → s₂.WK Δ → m.WK Δ ∧ EqK Δ E
    | .val a, .val b, m, E, C, h, h₁, h₂ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨h₁, EqK.single h₁ h₂⟩
    | .typ a, .typ b, m, E, C, h, h₁, h₂ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨h₁, EqK.single h₁ h₂⟩
    | .sig x, .sig y, m, E, C, h, h₁, h₂ => by
        simp only [Sig2.meet] at h
        obtain ⟨E', hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨h₁, EqK.structEqs (s := .sig x) (t := .sig y) h₁ h₂ hE⟩
    | .rcomp r, .rcomp r', m, E, C, h, h₁, h₂ => by
        simp only [Sig2.meet] at h
        obtain ⟨E', hE, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨h₁, EqK.structEqs (s := .rcomp r) (t := .rcomp r') h₁ h₂ hE⟩
    | .fct _ _ _, .fct _ _ _, m, E, C, h, h₁, _ => by
        simp only [Sig2.meet, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨h₁, fun _ he => by simp at he⟩
    | .str r₁, .str r₂, m, E, C, h, h₁, h₂ => by
        simp only [Sig2.meet] at h
        split at h
        · rename_i fs E₀ C₀ hm
          obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          obtain ⟨hfs, hE⟩ := Row2.meetL_wk r₁ r₂ fs E₀ C₀ hm h₁ h₂
          refine ⟨Row2.WK_ofFlat (fun p hp => ?_) (fun j hj => ?_), hE⟩
          · rcases List.mem_append.mp hp with hp | hp
            · exact hfs p hp
            · exact Row2.WK_fields h₂ p (List.mem_filter.mp hp).1
          · subst hj
            split at ht
            · cases ht
            · rename_i k k' hk hk'
              split at ht
              · cases ht; exact Row2.WK_tail h₁ _ hk
              · cases ht
            · rename_i k hk _
              split at ht
              · cases ht; exact Row2.WK_tail h₁ _ hk
              · cases ht
            · rename_i k _ hk
              split at ht
              · cases ht; exact Row2.WK_tail h₂ _ hk
              · cases ht
        · cases h
    | .val _, .typ _, _, _, _, h, _, _ | .val _, .sig _, _, _, _, h, _, _
    | .val _, .str _, _, _, _, h, _, _ | .val _, .rcomp _, _, _, _, h, _, _
    | .val _, .fct _ _ _, _, _, _, h, _, _ | .typ _, .val _, _, _, _, h, _, _
    | .typ _, .sig _, _, _, _, h, _, _ | .typ _, .str _, _, _, _, h, _, _
    | .typ _, .rcomp _, _, _, _, h, _, _ | .typ _, .fct _ _ _, _, _, _, h, _, _
    | .sig _, .val _, _, _, _, h, _, _ | .sig _, .typ _, _, _, _, h, _, _
    | .sig _, .str _, _, _, _, h, _, _ | .sig _, .rcomp _, _, _, _, h, _, _
    | .sig _, .fct _ _ _, _, _, _, h, _, _ | .str _, .val _, _, _, _, h, _, _
    | .str _, .typ _, _, _, _, h, _, _ | .str _, .sig _, _, _, _, h, _, _
    | .str _, .rcomp _, _, _, _, h, _, _ | .str _, .fct _ _ _, _, _, _, h, _, _
    | .rcomp _, .val _, _, _, _, h, _, _ | .rcomp _, .typ _, _, _, _, h, _, _
    | .rcomp _, .sig _, _, _, _, h, _, _ | .rcomp _, .str _, _, _, _, h, _, _
    | .rcomp _, .fct _ _ _, _, _, _, h, _, _ | .fct _ _ _, .val _, _, _, _, h, _, _
    | .fct _ _ _, .typ _, _, _, _, h, _, _ | .fct _ _ _, .sig _, _, _, _, h, _, _
    | .fct _ _ _, .str _, _, _, _, h, _, _ | .fct _ _ _, .rcomp _, _, _, _, h, _, _ => by
        simp [Sig2.meet] at h
  theorem Row2.meetL_wk {Γ Δ : Ctx2} : ∀ (r₁ r₂ : Row2) (fs : List (Label × Sig2)) (E : List DEqn)
      (C : List (Sig2 × Sig2)), Row2.meetL Γ r₁ r₂ = some (fs, E, C) → r₁.WK Δ → r₂.WK Δ →
      (∀ p ∈ fs, p.2.WK Δ) ∧ EqK Δ E
    | .nil, _, fs, E, C, h, _, _ => by
        simp only [Row2.meetL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨fun _ hp => by simp at hp, fun _ he => by simp at he⟩
    | .cons l s r, r₂, fs, E, C, h, h₁, h₂ => by
        simp only [Row2.meetL] at h
        split at h
        · cases h
        · rename_i m E₀ C₀ hm
          obtain ⟨ihf, ihE⟩ := Row2.meetL_wk r r₂ m E₀ C₀ hm h₁.2 h₂
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, -⟩ := h
            refine ⟨fun p hp => ?_, ihE⟩
            rcases List.mem_cons.mp hp with rfl | hp
            · exact h₁.1
            · exact ihf p hp
          · rename_i s' hl
            split at h
            · rename_i ms E' C' hms
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              obtain ⟨hmw, hE'⟩ := Sig2.meet_wk s s' ms E' C' hms h₁.1 (Row2.lookup_wk h₂ hl)
              refine ⟨fun p hp => ?_, hE'.append ihE⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hmw
              · exact ihf p hp
            · cases h
    | .tail (.var _), _, fs, E, C, h, _, _ => by
        simp only [Row2.meetL, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨fun _ hp => by simp at hp, fun _ he => by simp at he⟩
    | .tail (.nest r), r₂, fs, E, C, h, h₁, h₂ => by
        simp only [Row2.meetL] at h
        exact Row2.meetL_wk r r₂ fs E C h h₁ h₂
end

/-! ## Solutions of well-kinded equations -/

/-- The solution of equations whose free variables are type variables of Δ maps each type
variable of Δ to a well-kinded type. -/
theorem unifyD_wk {Δ : Ctx2} {N : Nat} {E : List DEqn} {θ : Subst} (hE : EqK Δ E)
    (h : unifyD N E = some θ) : ∀ i, Δ[i]? = some .ty → (θ i).WK Δ := by
  intro i hi
  refine Ty.WK_of_fvs _ fun v hv => ?_
  rw [← Ty.fv_eq_fvs] at hv
  rcases unifyD_fv h i v hv with rfl | ⟨e, he, j, hj, hd, rfl⟩
  · exact hi
  · rw [Ty.fv_eq_fvs, Ty.fv_eq_fvs] at hj
    rcases hE e he j hj with hj | hj
    · omega
    · exact hj

theorem ofTy_kok {Δ : Ctx2} {θ : Subst} (h : ∀ i, Δ[i]? = some .ty → (θ i).WK Δ) :
    (Subst2.ofTy θ).KOk Δ Δ :=
  ⟨h, fun i L hi => ⟨L, hi⟩⟩

/-! ## The stage 2a join -/

theorem ASig2.join_wk {Γ : Ctx2} {x y z : ASig2} (hx : x.WK Γ) (hy : y.WK Γ)
    (h : ASig2.join Γ x y = some z) : z.WK Γ := by
  obtain ⟨ks₁, s₁⟩ := x; obtain ⟨ks₂, s₂⟩ := y
  cases s₁ <;> cases s₂ <;> simp only [ASig2.join, reduceCtorEq] at h
  rename_i r₁ r₂
  split at h
  · split at h
    · rename_i m E C hm
      split at h
      · rename_i θ hθ
        split at h
        · cases h
          have a := ASig2.left_wk (ks₂ := ks₂) hx
          have b := ASig2.right_wk (ks₁ := ks₁) hy
          obtain ⟨hmw, hE⟩ := Sig2.meet_wk _ _ m E C hm a b
          refine ASig2.nf_wk _ Γ ?_
          exact Sig2.WK_substK (ofTy_kok (unifyD_wk hE hθ)) m hmw
        · cases h
      · cases h
    · cases h
  · cases h

end RowModules
