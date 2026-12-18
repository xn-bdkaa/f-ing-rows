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

end RowModules
