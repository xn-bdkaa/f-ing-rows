import OneML.Rules

/-!
# OneML: filling in a type or a rest keeps subtyping (theorem 4 of `docs/1ml.md`)

`Sub.subst`: if `Σ ≤ Σ'` with some variables unknown, then also once they are filled in, with anything
valid: small types for type variables, plain rests without the forbidden labels for row variables.

This is what the two notions of size are for. A choice made inside a derivation must stay valid when an
outer variable is filled in (`Wits.Valid.subst`): a small type stays small because it mentions no rest,
and a plain rest stays plain because no row binder can come in.
-/

namespace OneML

open RowModules (Label)

/-! ## Reflexivity -/

/-- Enough for `r ≤ r'`: `r` has every field of `r'`, and the same final variable if any. -/
theorem SubR.of_fields {Γ : KCtx} {r : Row} : ∀ (r' : Row),
    (∀ f ∈ r'.fields, (∃ p, r.access f.1 = some (p, f.2)) ∧ Sub Γ f.2 f.2) →
      (∀ j, r'.rest = some j → r.rest = some j) → SubR Γ r r'
  | .nil, _, _ => .nil
  | .cons l s r₂, h, ht => by
      obtain ⟨⟨p, hp⟩, hs⟩ := h (l, s) (List.mem_cons_self ..)
      exact .cons hp hs (SubR.of_fields r₂ (fun f hf => h f (List.mem_cons_of_mem _ hf)) ht)
  | .tail (.var j), _, ht => .rest (ht j rfl)
  | .tail (.nest r''), h, ht => .nest (SubR.of_fields r'' h ht)

theorem Wits.self_valid (Γ : KCtx) (ks : List Kind) : Wits.self.Valid (ks ++ Γ) ks where
  ty i hi := by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨rfl, by simp only [Wits.self, STy.WK]; rw [List.getElem?_append_left hlt]; exact hi, trivial⟩
  row i L hi := by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    exact Tail.var_fits (by rw [List.getElem?_append_left hlt]; exact hi)

theorem STy.self_inst (n : Nat) (s : STy) : s.subst (Wits.self.inst n n) = s := by
  rw [STy.subst_ext s (Wits.self_inst n), STy.subst_id]
theorem ATy.self_inst (n : Nat) (x : ATy) : x.subst (Wits.self.inst n n) = x := by
  rw [ATy.subst_ext x (Wits.self_inst n), ATy.subst_id]

mutual
  /-- Every well-formed type is a subtype of itself. -/
  theorem Sub.refl : ∀ {Γ : KCtx} (s : STy), s.WF Γ → Sub Γ s s
    | _, .var _, _ => .var
    | _, .int, _ => .int
    | _, .bool, _ => .bool
    | _, .typ x, h => .typ (SubA.refl x h) (SubA.refl x h)
    | _, .str r, h => .str (.of_fields r
        (fun f hf => ⟨Row.access_of_mem h.1.1 h.1.2.1 hf, Row.refl_fields r h.2 f hf⟩) (fun _ hj => hj))
    | Γ, .fn ks s x, h => by
        have h₁ := Sub.refl s h.1
        have h₂ := SubA.refl x h.2
        exact .fn .self (Wits.self_valid Γ ks) (by rw [STy.self_inst]; exact h₁) (by rw [ATy.self_inst]; exact h₂)
  theorem SubA.refl : ∀ {Γ : KCtx} (x : ATy), x.WF Γ → SubA Γ x x
    | Γ, .ex ks s, h => by
        have h₁ := Sub.refl s h
        exact .ex .self (Wits.self_valid Γ ks) (by rw [STy.self_inst]; exact h₁)
  theorem Row.refl_fields : ∀ {Γ : KCtx} (r : Row), r.WF Γ → ∀ f ∈ r.fields, Sub Γ f.2 f.2
    | _, .nil, _, f, hf => by simp [Row.fields] at hf
    | _, .cons l s r, h, f, hf => by
        have h₁ := Sub.refl s h.1
        have h₂ := Row.refl_fields r h.2
        simp only [Row.fields, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact h₁
        · exact h₂ f hf
    | _, .tail t, h, f, hf => Tail.refl_fields t h f hf
  theorem Tail.refl_fields : ∀ {Γ : KCtx} (t : Tail), t.WF Γ → ∀ f ∈ t.fields, Sub Γ f.2 f.2
    | _, .var _, _, f, hf => by simp [Tail.fields] at hf
    | _, .nest r, h, f, hf => Row.refl_fields r h f hf
end

/-! ## Stability -/

mutual
  theorem Row.access_subst (σ : Subst) {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → (r.subst σ).access l = some (p, s.subst σ)
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access, Row.subst] at h ⊢
        split at h
        · cases h
        · rename_i hk
          simp only [hk, ite_false]
          split at h
          · rename_i e; cases h; simp [e]
          · rename_i e; simp only [e, ite_false]; exact Row.access_subst σ h
    | .tail t, _, _, h => by
        have := Tail.access_subst σ (t := t) (by simpa [Row.access] using h)
        simpa [Row.access, Row.subst] using this
  theorem Tail.access_subst (σ : Subst) {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → (t.subst σ).access l = some (p, s.subst σ)
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        simp [Tail.access, Tail.subst, Row.access_subst σ hq]
end

/-- A record ending in `ρ` has, once `ρ` is filled in, everything `ρ` stands for. -/
theorem SubR.filled {σ : Subst} {Γ Δ : KCtx} (hσ : σ.Valid Γ Δ) {r : Row} {j : Nat}
    (hr : (STy.str r).Fine Γ) (hj : r.rest = some j) : SubR Δ (r.subst σ) (.tail (σ.row j)) := by
  have hf := STy.Fine.subst hσ hr
  have hf' : (STy.str (r.subst σ)).WF Δ := hf.2
  refine .of_fields _ (fun f hm => ?_) (fun i hi => ?_)
  · have hm' : f ∈ (r.subst σ).fields := by
      rw [Row.subst_fields, hj]; exact List.mem_append_right _ hm
    exact ⟨Row.access_of_mem hf'.1.1 hf'.1.2.1 hm', Row.refl_fields _ hf'.2 f hm'⟩
  · rw [Row.subst_rest, hj]; exact hi

mutual
  theorem Sub.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {s t : STy}, Sub Γ s t → σ.Valid Γ Δ → s.Fine Γ →
      t.Fine Γ → Sub Δ (s.subst σ) (t.subst σ)
    | _, _, _, _, _, .var, hσ, hs, _ => .refl _ (STy.Fine.subst hσ hs).2
    | _, _, _, _, _, .int, _, _, _ => .int
    | _, _, _, _, _, .bool, _, _, _ => .bool
    | _, _, _, _, _, .typ h₁ h₂, hσ, hs, ht => .typ (SubA.subst h₁ hσ hs ht) (SubA.subst h₂ hσ ht hs)
    | _, _, _, _, _, .str h, hσ, hs, ht => .str (SubR.subst h hσ hs ht.1 ht.2.2)
    | _, Δ, σ, _, _, .fn (ks := ks) (s := s) (x := x) (ks' := ks') w hw h₁ h₂, hσ, hs, ht => by
        have hσ' := hσ.lift ks'
        have k₁ := Sub.subst h₁ hσ' ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst hw.inst ⟨hs.1.1, hs.2.1⟩)
        have k₂ := SubA.subst h₂ hσ' (ATy.Fine.subst hw.inst ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩
        rw [STy.inst_subst] at k₁
        rw [ATy.inst_subst] at k₂
        exact .fn _ (hw.subst hσ') k₁ k₂
  theorem SubA.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {x y : ATy}, SubA Γ x y → σ.Valid Γ Δ → x.Fine Γ →
      y.Fine Γ → SubA Δ (x.subst σ) (y.subst σ)
    | _, _, _, _, _, .ex (ks := ks) w hw h, hσ, hx, hy => by
        have hσ' := hσ.lift ks
        have k := Sub.subst h hσ' hx (STy.Fine.subst hw.inst hy)
        rw [STy.inst_subst] at k
        exact .ex _ (hw.subst hσ') k
  theorem SubR.subst : ∀ {Γ Δ : KCtx} {σ : Subst} {r r' : Row}, SubR Γ r r' → σ.Valid Γ Δ →
      (STy.str r).Fine Γ → r'.WK Γ → r'.WF Γ → SubR Δ (r.subst σ) (r'.subst σ)
    | _, _, _, _, _, .nil, _, _, _, _ => .nil
    | _, _, σ, _, _, .cons hac h h', hσ, hr, hk, hw =>
        .cons (Row.access_subst σ hac)
          (Sub.subst h hσ ⟨Row.access_wk hr.1 hac, (Row.wf_iff _ _).mp hr.2.2 _ (Row.access_mem hac)⟩
            ⟨hk.1, hw.1⟩)
          (SubR.subst h' hσ hr hk.2 hw.2)
    | _, _, _, _, _, .rest hj, hσ, hr, _, _ => .filled hσ hr hj
    | _, _, _, _, _, .nest h, hσ, hr, hk, hw => .nest (SubR.subst h hσ hr hk hw)
end

end OneML
