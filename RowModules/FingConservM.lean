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

/-! ## Rootedness invariants of F-ing's derivations -/

theorem Ty.fvs_rename_ge (n : Nat) : ∀ (t : Ty), ∀ i ∈ (t.rename (· + n)).fvs, n ≤ i
  | .var j, i, h => by simp [Ty.rename, Ty.fvs] at h; omega
  | .int, i, h => by simp [Ty.rename, Ty.fvs] at h
  | .base _, i, h => by simp [Ty.rename, Ty.fvs] at h
  | .arr a b, i, h => by
      simp only [Ty.rename, Ty.fvs, List.mem_append] at h
      rcases h with h | h
      · exact Ty.fvs_rename_ge n a i h
      · exact Ty.fvs_rename_ge n b i h

theorem Sig2.RtP_rename (f : Nat → Nat) (s : Sig2) (hf : s.RF) (h : s.RtP) : (s.rename f).RtP := by
  rw [Sig2.rename_eq_subst]; exact Sig2.RtP_subst _ s hf h

theorem Row2.RtP_ofFlat : ∀ (fs : List (Label × Sig2)), (∀ p ∈ fs, p.2.RtP) →
    (Row2.ofFlat fs none).RtP
  | [], _ => trivial
  | (l, c) :: fs, h => ⟨h (l, c) (by simp), Row2.RtP_ofFlat fs (fun p hp => h p (by simp [hp]))⟩

theorem Row2.RtN_ofFlat : ∀ (fs : List (Label × Sig2)), (∀ p ∈ fs, p.2.RtN) →
    (Row2.ofFlat fs none).RtN
  | [], _ => trivial
  | (l, c) :: fs, h => ⟨h (l, c) (by simp), Row2.RtN_ofFlat fs (fun p hp => h p (by simp [hp]))⟩

theorem closedRec_RtP {l : Label} {s : Sig2} (h : s.RtP) : (closedRec [(l, s)]).RtP :=
  Row2.RtP_ofFlat _ (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h)

theorem closedRec_RtN {l : Label} {s : Sig2} (h : s.RtN) : (closedRec [(l, s)]).RtN :=
  Row2.RtN_ofFlat _ (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h)

/-- The invariant of contexts for F-ing derivations. -/
def FInv (C : Cx) : Prop := CxWK C ∧ EnvRF C ∧ ∀ e ∈ C.env, e.sig.RtP

theorem FInv.bind {C : Cx} (h : FInv C) (ks : List Kind2) (ns : List (Option String)) :
    FInv (C.bind ks ns) := by
  refine ⟨h.1.bind ks ns, h.2.1.bind ks ns, fun e he => ?_⟩
  simp only [Cx.bind, Env2.shift, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact Sig2.RtP_rename _ _ (h.2.1 e₀ he₀) (h.2.2 e₀ he₀)

theorem FInv.push {C : Cx} (h : FInv C) {e : Entry2} (hk : e.sig.WK C.kinds)
    (hf : e.sig.RF) (hr : e.sig.RtP) : FInv (C.push e) := by
  refine ⟨h.1.push hk, h.2.1.push hf, fun e' he' => ?_⟩
  simp only [Cx.push, List.mem_cons] at he'
  rcases he' with rfl | he'
  · exact hr
  · exact h.2.2 e' he'

theorem Row2.RtP_of_access {l : Label} {r : Row2} {q : List Label} {c : Sig2} (hf : r.RF)
    (hr : r.RtP) (h : r.access l = some (q, c)) : c.RtP :=
  Row2.RtP_of_mem hf hr (Row2.access_mem h)

theorem walkPath2_rtp : ∀ (p : SPath) (t : Tm) (s : Sig2) (t' : Tm) (s' : Sig2),
    s.RF → s.RtP → walkPath2 p (t, s) = some (t', s') → s'.RtP
  | [], t, s, t', s', _, hs, h => by
      simp only [walkPath2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact hs
  | l :: p, t, .str r, t', s', hf, hs, h => by
      simp only [walkPath2] at h
      split at h
      · rename_i q c hac
        exact walkPath2_rtp p _ c t' s' (Row2.RF_of_access hf hac) (Row2.RtP_of_access hf hs hac) h
      · cases h
  | _ :: _, _, .val _, _, _, _, _, h | _ :: _, _, .typ _, _, _, _, _, h
  | _ :: _, _, .sig _, _, _, _, _, h | _ :: _, _, .rcomp _, _, _, _, _, h
  | _ :: _, _, .fct _ _ _, _, _, _, _, h => by simp [walkPath2] at h

theorem Env2.find_rtp (x : String) : ∀ (E : Env2) (k : Nat) (t : Tm) (s : Sig2),
    (∀ e ∈ E, e.sig.RF) → (∀ e ∈ E, e.sig.RtP) → E.find x k = some (t, s) → s.RtP
  | [], _, _, _, _, _, h => by simp [Env2.find] at h
  | e :: E, k, t, s, hE, hR, h => by
      have hrec : Env2.find x E (k + 1) = some (t, s) → s.RtP := fun h' =>
        Env2.find_rtp x E (k + 1) t s (fun e' he' => hE e' (List.mem_cons_of_mem _ he'))
          (fun e' he' => hR e' (List.mem_cons_of_mem _ he')) h'
      have he := hE e List.mem_cons_self
      have hr := hR e List.mem_cons_self
      simp only [Env2.find] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; exact hr
        · exact hrec h
      · split at h
        · rename_i r hrr
          split at h
          · rename_i q c hac
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            rw [hrr] at he hr
            exact Row2.RtP_of_access he hr hac
          · exact hrec h
        · exact hrec h

theorem Env2.resolve_rtp {C : Cx} (hC : FInv C) {p : SPath} {t : Tm} {s : Sig2}
    (h : C.env.resolve p = some (t, s)) : s.RtP := by
  cases p with
  | nil => simp [Env2.resolve] at h
  | cons x p =>
      simp only [Env2.resolve, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t₀, s₀⟩, hf, h⟩ := h
      exact walkPath2_rtp p t₀ s₀ t s (Env2.find_rf x _ 0 t₀ s₀ hC.2.1 hf)
        (Env2.find_rtp x _ 0 t₀ s₀ hC.2.1 hC.2.2 hf) h

mutual
  theorem FingS.rt : ∀ {C : Cx} {S : SigE2} {x : ASig2}, FingS C S x → FInv C → x.RtP ∧ x.RtN
    | _, _, _, .path h, hC => Env2.resolve_rtp hC h
    | _, _, _, .decls d, hC => FingDs.rt d hC trivial rfl trivial trivial trivial
        (fun i hi => by simp at hi)
    | C, _, _, .fct (X := X) (ks := ks) (s := s) d₁ d₂, hC => by
        have hC₁ := hC.bind [] []
        have r₁ := FingS.rf d₁ hC₁.2.1
        have t₁ := FingS.rt d₁ hC₁
        have k₁ := elabS2_wk _ _ _ hC₁.1 (FingS.elab d₁ hC₁.2.1)
        have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) k₁ r₁.2
          t₁.1
        have t₂ := FingS.rt d₂ hC₂
        refine ⟨⟨by simpa using t₁.2.1, t₁.2.2, t₂.1⟩, fun i hi => by simp at hi, t₁.1, t₂.2⟩
    | C, _, _, .whereType (ks := ks) (s := s) (k := k) (τ := τ) (y := y) d hl hk hT hc, hC => by
        have r₁ := FingS.rf d hC.2.1
        have t₁ := FingS.rt d hC
        have k₁ := elabS2_wk _ _ _ hC.1 (FingS.elab d hC.2.1)
        obtain ⟨ks'', body⟩ := y
        have hroot := tyRooted_where (Γ := C.kinds) t₁.2.1 k₁ hk
          (Ty.fvs_rename_ge ks.length τ) hc
        have hsr : (s.subst (tyAt k (τ.rename (· + ks.length)))).RF := Sig2.RF_subst _ s r₁.2
        rcases close_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Sig2.RtP_subst _ s r₁.2 t₁.1, hroot, Sig2.RtN_subst _ s r₁.2 t₁.2.2⟩
        · exact ⟨Sig2.RtP_subst _ _ hsr (Sig2.RtP_subst _ s r₁.2 t₁.1), hroot,
            Sig2.RtN_subst _ _ hsr (Sig2.RtN_subst _ s r₁.2 t₁.2.2)⟩
  theorem FingD.rt : ∀ {C : Cx} {D : DeclE2} {x : ASig2}, FingD C D x → FInv C →
      x.RtP ∧ x.RtN
    | _, _, _, .val _, _ => ⟨closedRec_RtP trivial, fun i hi => by simp at hi, closedRec_RtN trivial⟩
    | _, _, _, .typ (l := l), _ =>
        ⟨closedRec_RtP trivial, tyRooted_typDecl l, closedRec_RtN trivial⟩
    | _, _, _, .typEq _, _ => ⟨closedRec_RtP trivial, fun i hi => by simp at hi, closedRec_RtN trivial⟩
    | _, _, _, .module d, hC => by
        have t := FingS.rt d hC
        exact ⟨closedRec_RtP t.1, tyRooted_closedRec t.2.1, closedRec_RtN t.2.2⟩
    | _, _, _, .sig d, hC => by
        have t := FingS.rt d hC
        exact ⟨closedRec_RtP (s := .sig _) t, fun i hi => by simp at hi, closedRec_RtN (s := .sig _) t⟩
    | _, _, _, .include d, hC => FingS.rt d hC
  theorem FingDs.rt : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Ds : Decls2} {x : ASig2},
      FingDs C ks cur Ds x → FInv C → (Sig2.str cur).WK (ks ++ C.kinds) → Kind2.allTy ks = true →
      (Sig2.str cur).RF → (Sig2.str cur).RtP → (Sig2.str cur).RtN → TyRooted ks (.str cur) →
      x.RtP ∧ x.RtN
    | _, _, _, _, _, .nil, _, _, _, _, hp, hn, ht => ⟨hp, ht, hn⟩
    | C, ks, cur, _, _, .cons (D := D) (kd := kd) (rD := rD) d hd hn ds, hC, hk, ha, hf, hp, hN, ht =>
        by
        have hC' : FInv (C.seqCx ks cur) :=
          (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hk hf hp
        have r₁ := FingD.rf d hC'.2.1
        have t₁ := FingD.rt d hC'
        have k₁ := elabD2_wk _ _ _ hC'.1 (FingD.elab d hC'.2.1)
        simp only [Cx.seqCx, Cx.push, Cx.bind] at k₁
        have hcS : (cur.rename (· + kd.length)).RF := Row2.RF_rename _ _ hf
        have e₂ := (seqRow_false_rf (Γc := kd ++ ks ++ C.kinds) hcS r₁.2).mpr
          ⟨fun l hl => by rw [Row2.rename_labels]; exact hd l hl, hn, rfl⟩
        have hcurk := Row2.WK_rename (Ctx2.RenOk.shift (ks ++ C.kinds) kd) cur hk
        have hRk := seqRow_wk (Γc := kd ++ ks ++ C.kinds)
          (by simpa [List.append_assoc] using hcurk)
          (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using k₁) e₂
        have hcP : (Sig2.str (cur.rename (· + kd.length))).RtP := Sig2.RtP_rename _ (.str cur) hf hp
        have hcN : (Sig2.str (cur.rename (· + kd.length))).RtN := by
          rw [show Sig2.str (cur.rename (· + kd.length)) = (Sig2.str cur).rename (· + kd.length)
            from rfl, Sig2.rename_eq_subst]
          exact Sig2.RtN_subst _ _ hf hN
        refine FingDs.rt ds hC hRk
          (Kind2.allTy_append r₁.1 ha) (Row2.RF_ofFlat _ (fun p hp' => ?_))
          (Row2.RtP_ofFlat _ (fun p hp' => ?_)) (Row2.RtN_ofFlat _ (fun p hp' => ?_))
          (tyRooted_seq ht t₁.2.1 hd)
        · rcases List.mem_append.mp hp' with hp' | hp'
          · exact Row2.RF_of_mem hcS hp'
          · exact Row2.RF_of_mem r₁.2 hp'
        · rcases List.mem_append.mp hp' with hp' | hp'
          · exact Row2.RtP_of_mem hcS hcP hp'
          · exact Row2.RtP_of_mem r₁.2 t₁.1 hp'
        · rcases List.mem_append.mp hp' with hp' | hp'
          · exact Row2.RtN_of_mem hcS hcN hp'
          · exact Row2.RtN_of_mem r₁.2 t₁.2.2 hp'
end

/-! ## Helpers for the module theorem -/

theorem close_true_allTy {ks : List Kind2} (s : Sig2) (h : Kind2.allTy ks = true) :
    ASig2.close ks s true = some (.ex ks s) := by
  have hord : gcOrder ks s true = List.range ks.length := by
    simp only [gcOrder]
    refine List.filter_eq_self.mpr (fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp [List.getElem?_eq_getElem hi', Kind2.allTy_spec h i hi']
  simp only [ASig2.close, ASig2.gc, hord, List.length_range, ite_true,
    rootsAllB_allTy h s]

theorem Row2.detVars_of_lookup {l : Label} {c : Sig2} :
    ∀ {r : Row2}, r.RF → r.lookup l = some c → ∀ i ∈ c.detVars, i ∈ r.detVars
  | .nil, _, h => by simp [Row2.lookup, Row2.fields] at h
  | .cons k c' rest, ⟨_, hf⟩, h => by
      intro i hi
      simp only [Row2.lookup, Row2.fields, List.lookup_cons] at h
      simp only [Row2.detVars, List.mem_append]
      split at h
      · cases h; exact .inl hi
      · exact .inr (Row2.detVars_of_lookup hf h i hi)
  | .tail _, hf, _ => hf.elim

theorem Sig2.detVars_of_lookupPath : ∀ (p : List Label) {s : Sig2} {i : Nat}, s.RF →
    s.lookupPath p = some (.typ (.var i)) → i ∈ s.detVars
  | [], s, i, _, h => by
      simp only [Sig2.lookupPath, Option.some.injEq] at h; subst h; simp [Sig2.detVars, Ty.fvs]
  | l :: p, .str r, i, hf, h => by
      simp only [Sig2.lookupPath] at h
      split at h
      · rename_i c hc
        exact Row2.detVars_of_lookup hf hc i
          (Sig2.detVars_of_lookupPath p (Row2.RF_of_mem hf (List.mem_of_lookup hc)) h)
      · cases h
  | _ :: _, .val _, _, _, h | _ :: _, .typ _, _, _, h | _ :: _, .sig _, _, _, h
  | _ :: _, .rcomp _, _, _, h | _ :: _, .fct _ _ _, _, _, h => by simp [Sig2.lookupPath] at h

theorem appDet_of_rooted {ks : List Kind2} {s : Sig2} {x : ASig2} (hs : s.RF)
    (h : TyRooted ks s) (ha : Kind2.allTy ks = true) : AppDet ks s x := by
  intro i _ hi
  obtain ⟨p, hp⟩ := h i hi (Kind2.allTy_spec ha i hi)
  exact Sig2.detVars_of_lookupPath p hs hp

/-- Signatures our row-free rules give are well-kinded and well-formed. -/
theorem declM_ok {C : Cx} {M : ModE2} {x : ASig2} (d : DeclM rfRel C M x) (hC : CxOk C) :
    x.WK C.kinds ∧ x.WF C.kinds := by
  obtain ⟨f₀, hf⟩ := elabM2_complete joinFlexWF checkerComplete_rf matchAppComplete_rf d hC
  obtain ⟨e, he⟩ := hf f₀ (Nat.le_refl _)
  exact ⟨(elabM2_ws (C.withFuel f₀) _ _ _ hC.1 he).1, elabM2_wf joinFlexWF (C.withFuel f₀) _ _ _ hC he⟩

theorem declB_ok {C : Cx} {B : BindE2} {kb : List Kind2} {rB : Row2}
    (d : DeclB rfRel C B (.ex kb (.str rB))) (hC : CxOk C) (hn : tailLabel ∉ rB.labels) :
    (ASig2.ex kb (.str rB)).WK C.kinds ∧ (ASig2.ex kb (.str rB)).WF C.kinds := by
  obtain ⟨f₀, hf⟩ := elabB2_complete joinFlexWF checkerComplete_rf matchAppComplete_rf d hC
  obtain ⟨e, he⟩ := hf f₀ (Nat.le_refl _)
  exact ⟨(elabB2_ws (C.withFuel f₀) _ _ _ hC.1 he).1,
    elabB2_wf joinFlexWF (C.withFuel f₀) _ _ _ hC he kb rB rfl hn⟩

end RowModules
