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

/-- **The record builder succeeds** when every field and the tail are found in some source. -/
theorem Tm.buildR_ofFlat {srcs : List (Tm × Row2)} :
    ∀ (fs : List (Label × Sig2)) (t : Option Nat),
      (∀ p ∈ fs, ∃ y r q, (y, r) ∈ srcs ∧ r.access p.1 = some (q, p.2)) →
      (∀ j, t = some j → ∃ y r q, (y, r) ∈ srcs ∧ r.tailAccess = some (q, j)) →
      (Tm.buildR [] srcs (Row2.ofFlat fs t)).isSome
  | [], none, _, _ => by simp [Row2.ofFlat, Tm.buildR]
  | [], some j, _, ht => by
      obtain ⟨y, r, q, hm, hq⟩ := ht j rfl
      simp only [Row2.ofFlat, Tm.buildR]
      rw [Option.isSome_iff_exists]
      have : (srcs.findSome? fun x => match x.snd.tailAccess with
          | some (q, j') => if j' = j then some (Tm.rcons tailLabel (x.fst.projs q) .rnil) else none
          | none => none).isSome := by
        exact List.findSome?_isSome_of hm (by simp [hq])
      exact Option.isSome_iff_exists.mp this
  | (l, c) :: fs, t, hf, ht => by
      have hrest := Tm.buildR_ofFlat fs t (fun p hp => hf p (List.mem_cons_of_mem _ hp)) ht
      obtain ⟨y, r, q, hm, hq⟩ := hf (l, c) List.mem_cons_self
      have hfound : (srcs.findSome? fun x => match Row2.access l x.snd with
          | some (q, c') => if c' = c then some (x.fst.projs q) else none
          | none => none).isSome := by
        exact List.findSome?_isSome_of hm (by simp [hq])
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hfound
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrest
      simp only [Row2.ofFlat, Tm.buildR, List.find?_nil, hb]
      split
      · rfl
      · rename_i hne
        exact absurd rfl (hne a b ha)

end RowModules
