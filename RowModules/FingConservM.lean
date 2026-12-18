import RowModules.FingConserv

/-!
# Conservativity over F-ing: modules (M1.4)

Invariants of F-ing's derivations on row-free sources (row-free outputs; signatures rooted in
both polarities, modules as sources), then `fingM_iff`: F-ing's module rules and our row-free
rules (`rfRel`) give the same signatures.
-/

namespace RowModules

/-! ## Module signatures are row-free -/

mutual
  theorem FingM.rf : ∀ {C : Cx} {M : ModE2} {x : ASig2}, FingM C M x → EnvRF C → x.RF
    | _, _, _, .path h, hE => ⟨rfl, Env2.resolve_rf hE h⟩
    | _, _, _, .struct d, hE => FingBs.rf d hE rfl trivial
    | _, _, _, .fct d₁ d₂, hE => by
        have h₁ := FingS.rf d₁ (hE.bind _ _)
        have h₂ := FingM.rf d₂ (((hE.bind _ _).bind _ _).push (e := { name := some _, sig := _ })
          h₁.2)
        exact ⟨rfl, by simpa using h₁.1, h₁.2, h₂⟩
    | _, _, _, .app _ h₁ _ _ _, hE => by
        have := Env2.resolve_rf hE h₁
        exact ASig2.RF_subst _ _ this.2.2
    | _, _, _, .seal _ d _, hE => FingS.rf d hE
  theorem FingB.rf : ∀ {C : Cx} {B : BindE2} {x : ASig2}, FingB C B x → EnvRF C → x.RF
    | _, _, _, .val _, _ => ⟨rfl, closedRec_rf trivial⟩
    | _, _, _, .typ _, _ => ⟨rfl, closedRec_rf trivial⟩
    | _, _, _, .module d, hE => by
        have := FingM.rf d hE; exact ⟨this.1, closedRec_rf this.2⟩
    | _, _, _, .sig d, hE => ⟨rfl, closedRec_rf (FingS.rf d hE)⟩
    | _, _, _, .include d, hE => FingM.rf d hE
  theorem FingBs.rf : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Bs : Binds2} {x : ASig2},
      FingBs C ks cur Bs x → EnvRF C → Kind2.allTy ks = true → (Sig2.str cur).RF → x.RF
    | _, _, _, _, _, .nil, _, hk, hc => ⟨hk, hc⟩
    | _, _, _, _, _, .cons d _ ds, hE, hk, hc => by
        have h₁ := FingB.rf d (hE.seqCx hc)
        refine FingBs.rf ds hE (Kind2.allTy_append h₁.1 hk) (Row2.RF_ofFlat _ (fun p hp => ?_))
        rcases List.mem_append.mp hp with hp | hp
        · exact Row2.RF_of_mem (Row2.RF_rename _ _ hc) (List.mem_filter.mp hp).1
        · exact Row2.RF_of_mem h₁.2 hp
end

/-! ## Roots in combined records -/

theorem List.lookup_append_left {α β : Type} [BEq α] {l : α} {v : β} :
    ∀ {A B : List (α × β)}, A.lookup l = some v → (A ++ B).lookup l = some v
  | (a, b) :: A, B, h => by
      simp only [List.lookup_cons] at h
      simp only [List.cons_append, List.lookup_cons]
      cases e : (l == a)
      · rw [e] at h; simp only [Bool.false_eq_true, ite_false] at h ⊢
        exact List.lookup_append_left h
      · rw [e] at h; simp only [ite_true] at h ⊢; exact h

theorem List.lookup_append_right {α β : Type} [BEq α] [LawfulBEq α] {l : α} :
    ∀ {A B : List (α × β)}, (∀ p ∈ A, p.1 ≠ l) → (A ++ B).lookup l = B.lookup l
  | [], _, _ => rfl
  | (a, b) :: A, B, h => by
      have ha : (l == a) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => h (a, b) (by simp) e.symm
      simp only [List.cons_append, List.lookup_cons, ha]
      exact List.lookup_append_right (fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem lookupPath_ofFlat_left {A B : List (Label × Sig2)} {l : Label} {c : Sig2}
    {p : List Label} {u : Sig2} (hl : A.lookup l = some c) (hp : c.lookupPath p = some u) :
    (Sig2.str (Row2.ofFlat (A ++ B) none)).lookupPath (l :: p) = some u := by
  simp only [Sig2.lookupPath, Row2.lookup, Row2.ofFlat_fields, List.lookup_append_left hl, hp]

theorem lookupPath_ofFlat_right {A B : List (Label × Sig2)} {l : Label} {c : Sig2}
    {p : List Label} {u : Sig2} (hA : ∀ q ∈ A, q.1 ≠ l) (hl : B.lookup l = some c)
    (hp : c.lookupPath p = some u) :
    (Sig2.str (Row2.ofFlat (A ++ B) none)).lookupPath (l :: p) = some u := by
  simp only [Sig2.lookupPath, Row2.lookup, Row2.ofFlat_fields, List.lookup_append_right hA, hl, hp]

/-- A rooted type binder of a record is rooted at a path through one of its fields. -/
theorem root_str {r : Row2} {p : List Label} {u : Sig2}
    (h : (Sig2.str r).lookupPath p = some u) (hu : ∀ r', u ≠ .str r') :
    ∃ l q c, p = l :: q ∧ r.lookup l = some c ∧ c.lookupPath q = some u := by
  cases p with
  | nil =>
      simp only [Sig2.lookupPath, Option.some.injEq] at h
      exact absurd h.symm (hu r)
  | cons l q =>
      simp only [Sig2.lookupPath] at h
      split at h
      · rename_i c hc; exact ⟨l, q, c, rfl, hc, h⟩
      · cases h

/-! ## Rooted binders through the signature constructions -/

theorem tyRooted_closedRec {ks : List Kind2} {s : Sig2} {l : Label} (h : TyRooted ks s) :
    TyRooted ks (closedRec [(l, s)]) := by
  intro i hi hk
  obtain ⟨p, hp⟩ := h i hi hk
  exact ⟨l :: p, by simp [closedRec, Sig2.lookupPath, Row2.lookup, Row2.ofFlat_fields, hp]⟩

theorem tyRooted_typDecl (l : Label) : TyRooted [.ty] (closedRec [(l, .typ (.var 0))]) := by
  intro i hi _
  simp at hi; subst hi
  exact ⟨[l], by simp [closedRec, Sig2.lookupPath, Row2.lookup, Row2.ofFlat_fields]⟩

theorem typ_ne_str {i : Nat} : ∀ r', Sig2.typ (.var i) ≠ .str r' := fun _ h => by cases h

theorem tyRooted_seq {ks kd : List Kind2} {cur rD : Row2} (hc : TyRooted ks (.str cur))
    (hd : TyRooted kd (.str rD)) (hdis : ∀ l ∈ rD.labels, l ∉ cur.labels) :
    TyRooted (kd ++ ks)
      (.str (Row2.ofFlat ((cur.rename (· + kd.length)).fields ++ rD.fields) none)) := by
  intro i hi hk
  by_cases hik : i < kd.length
  · rw [List.getElem_append_left hik] at hk
    obtain ⟨p, hp⟩ := hd i hik hk
    obtain ⟨l, q, c, rfl, hl, hq⟩ := root_str hp typ_ne_str
    refine ⟨l :: q, lookupPath_ofFlat_right (fun p' hp' e => ?_) hl hq⟩
    have hlD : l ∈ rD.labels := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_lookup hl)
    have : l ∈ (cur.rename (· + kd.length)).labels := e ▸ List.mem_map_of_mem hp'
    rw [Row2.rename_labels] at this
    exact hdis l hlD this
  · have hi' : i - kd.length < ks.length := by simp at hi; omega
    rw [List.getElem_append_right (by omega)] at hk
    obtain ⟨p, hp⟩ := hc _ hi' hk
    have hp' := Sig2.lookupPath_subst (Subst2.ofRen (· + kd.length)) p hp
    have e : (Sig2.typ (.var (i - kd.length))).subst (Subst2.ofRen (· + kd.length)) =
        .typ (.var i) := by
      simp only [Sig2.subst, Ty.subst, Subst2.ofRen, Sig2.typ.injEq, Ty.var.injEq]; omega
    rw [e, ← Sig2.rename_eq_subst] at hp'
    change (Sig2.str (cur.rename (· + kd.length))).lookupPath p = _ at hp'
    obtain ⟨l, q, c, rfl, hl, hq⟩ := root_str hp' typ_ne_str
    exact ⟨l :: q, lookupPath_ofFlat_left hl hq⟩

/-- `where type` drops the substituted binder and keeps the others rooted. -/
theorem tyRooted_where {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {k : Nat} {τ' : Ty}
    {ks'' : List Kind2} {body : Sig2} (hr : TyRooted ks s) (hwk : s.WK (ks ++ Γ))
    (hk : ks[k]? = some .ty) (hτ : ∀ i ∈ τ'.fvs, ks.length ≤ i)
    (hc : ASig2.close ks (s.subst (tyAt k τ')) = some (.ex ks'' body)) : TyRooted ks'' body := by
  have hklt : k < ks.length := (List.getElem?_eq_some_iff.mp hk).1
  generalize hs' : s.subst (tyAt k τ') = s' at hc
  -- `k` no longer occurs
  have hnt : k ∉ s'.tyFv := by
    intro h; rw [← hs'] at h
    rcases Sig2.mem_tyFv_subst _ _ _ h with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
    · simp only [tyAt] at hj
      split at hj
      · have := hτ k hj; omega
      · simp only [Ty.fvs, List.mem_singleton] at hj; rename_i hne; exact hne hj.symm
    · simp [tyAt, Tail2.tyFv] at hj
  have hnr : k ∉ s'.rowFv := by
    intro h; rw [← hs'] at h
    obtain ⟨j, hj, hjk⟩ := Sig2.mem_rowFv_subst _ _ _ h
    simp only [tyAt, Tail2.rowFv, List.mem_singleton] at hjk
    subst hjk
    obtain ⟨L, hL⟩ := (Sig2.WK_fv s hwk).2 k hj
    rw [List.getElem?_append_left hklt, hk] at hL; cases hL
  have hko : k ∉ gcOrder ks s' := fun h => by
    rcases (mem_gcOrder.mp h).2 with ⟨h', _⟩ | h' | h'
    · cases h'
    · exact hnt h'
    · exact hnr h'
  unfold ASig2.close ASig2.gc at hc
  by_cases hlen : (gcOrder ks s').length = ks.length
  · exfalso
    have : ∀ i ∈ List.range ks.length, i ∈ gcOrder ks s' := by
      have hlen' : ((List.range ks.length).filter (fun i =>
          (false && ks[i]? == some .ty) || s'.tyFv.contains i || s'.rowFv.contains i)).length =
          (List.range ks.length).length := by rw [List.length_range]; exact hlen
      have hf := List.length_filter_eq_length_iff.mp hlen'
      intro i hi
      simp only [gcOrder]
      exact List.mem_filter.mpr ⟨hi, hf i hi⟩
    exact hko (this k (List.mem_range.mpr hklt))
  · rw [if_neg hlen] at hc
    simp only at hc
    split at hc
    · simp only [Option.some.injEq, ASig2.ex.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      have hnd : (gcOrder ks s').Nodup := (List.nodup_range).filter _
      intro j hj hkj
      rw [nfKinds_length] at hj
      have hm : (gcOrder ks s').getD j 0 ∈ gcOrder ks s' := by
        simp [List.getElem?_eq_getElem hj]
      generalize hi : (gcOrder ks s').getD j 0 = i at hm
      have hilt := (mem_gcOrder.mp hm).1
      have hik : i ≠ k := fun e => hko (e ▸ hm)
      have hkd := nfKinds_getElem? (ks := ks) hj
      rw [List.getElem?_eq_getElem (by rw [nfKinds_length]; exact hj), hkj, hi,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
        Option.some.injEq] at hkd
      have hity : ks[i] = .ty := by
        cases h : ks[i] with
        | ty => rfl
        | row L => rw [h] at hkd; cases hkd
      obtain ⟨p, hp⟩ := hr i hilt hity
      have h₁ := Sig2.lookupPath_subst (tyAt k τ') p hp
      have e₁ : (Sig2.typ (.var i)).subst (tyAt k τ') = .typ (.var i) := by
        simp [Sig2.subst, Ty.subst, tyAt, hik]
      rw [e₁, hs'] at h₁
      have h₂ := Sig2.lookupPath_subst (canon2 ks.length (gcOrder ks s')) p h₁
      have e : (Sig2.typ (.var i)).subst (canon2 ks.length (gcOrder ks s')) = .typ (.var j) := by
        rw [← hi] at hilt ⊢
        simp only [Sig2.subst, Ty.subst, canon2, hilt, ite_true, idxOf?_getD_nodup hnd hj]
      rw [e] at h₂
      exact ⟨p, h₂⟩
    · cases hc

end RowModules
