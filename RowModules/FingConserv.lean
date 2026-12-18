import RowModules.FingRules

/-!
# Conservativity over F-ing (M1.4)

On row-free sources in a row-free context, F-ing's rules (`FingRules.lean`) and ours give the
same signatures: for signatures, F-ing's rules and our signature elaboration agree
(`fingS_iff`); for modules, F-ing's rules and our row-free rules (`rfRel`) do
(`fingM_iff`). With the completeness of elaboration for the row-free rules
(`elab_complete_rf`), the elaborator accepts exactly F-ing's row-free programs, with F-ing's
signatures.
-/

namespace RowModules

/-! ## Row-free contexts and records -/

def EnvRF (C : Cx) : Prop := ∀ e ∈ C.env, e.sig.RF

theorem Sig2.RF_rename (f : Nat → Nat) (s : Sig2) (h : s.RF) : (s.rename f).RF := by
  rw [Sig2.rename_eq_subst]; exact Sig2.RF_subst _ s h

theorem EnvRF.bind {C : Cx} (h : EnvRF C) (ks : List Kind2) (ns : List (Option String)) :
    EnvRF (C.bind ks ns) := by
  intro e he
  simp only [Cx.bind, Env2.shift, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact Sig2.RF_rename _ _ (h e₀ he₀)

theorem EnvRF.push {C : Cx} (h : EnvRF C) {e : Entry2} (he : e.sig.RF) : EnvRF (C.push e) := by
  intro e' he'
  simp only [Cx.push, List.mem_cons] at he'
  rcases he' with rfl | he'
  · exact he
  · exact h e' he'

theorem Row2.RF_of_access {l : Label} {r : Row2} {q : List Label} {c : Sig2} (hr : r.RF)
    (h : r.access l = some (q, c)) : c.RF := Row2.RF_of_mem hr (Row2.access_mem h)

theorem walkPath2_rf : ∀ (p : SPath) (t : Tm) (s : Sig2) (t' : Tm) (s' : Sig2),
    s.RF → walkPath2 p (t, s) = some (t', s') → s'.RF
  | [], t, s, t', s', hs, h => by
      simp only [walkPath2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact hs
  | l :: p, t, .str r, t', s', hs, h => by
      simp only [walkPath2] at h
      split at h
      · rename_i q c hac
        exact walkPath2_rf p _ c t' s' (Row2.RF_of_access hs hac) h
      · cases h
  | _ :: _, _, .val _, _, _, _, h | _ :: _, _, .typ _, _, _, _, h
  | _ :: _, _, .sig _, _, _, _, h | _ :: _, _, .rcomp _, _, _, _, h
  | _ :: _, _, .fct _ _ _, _, _, _, h => by simp [walkPath2] at h

theorem Env2.find_rf (x : String) : ∀ (E : Env2) (k : Nat) (t : Tm) (s : Sig2),
    (∀ e ∈ E, e.sig.RF) → E.find x k = some (t, s) → s.RF
  | [], _, _, _, _, h => by simp [Env2.find] at h
  | e :: E, k, t, s, hE, h => by
      have hrec : Env2.find x E (k + 1) = some (t, s) → s.RF := fun h' =>
        Env2.find_rf x E (k + 1) t s (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) h'
      have he := hE e List.mem_cons_self
      simp only [Env2.find] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h; exact he
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i q c hac
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            rw [hr] at he
            exact Row2.RF_of_access he hac
          · exact hrec h
        · exact hrec h

theorem Env2.resolve_rf {C : Cx} (hE : EnvRF C) {p : SPath} {t : Tm} {s : Sig2}
    (h : C.env.resolve p = some (t, s)) : s.RF := by
  cases p with
  | nil => simp [Env2.resolve] at h
  | cons x p =>
      simp only [Env2.resolve, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t₀, s₀⟩, hf, h⟩ := h
      exact walkPath2_rf p t₀ s₀ t s (Env2.find_rf x _ 0 t₀ s₀ hE hf) h

theorem Row2.RF_ofFlat : ∀ (fs : List (Label × Sig2)), (∀ p ∈ fs, p.2.RF) →
    (Row2.ofFlat fs none).RF
  | [], _ => trivial
  | (l, c) :: fs, h => ⟨h (l, c) (by simp), Row2.RF_ofFlat fs (fun p hp => h p (by simp [hp]))⟩

theorem Row2.RF_rename (f : Nat → Nat) (r : Row2) (h : r.RF) : (r.rename f).RF :=
  Sig2.RF_rename f (.str r) h

theorem closedRec_rf {l : Label} {s : Sig2} (h : s.RF) : (closedRec [(l, s)]).RF :=
  Row2.RF_ofFlat _ (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h)

theorem rootsAllB_allTy {ks : List Kind2} (h : Kind2.allTy ks = true) (s : Sig2) :
    s.rootsAllB ks = true := by
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  simp [List.getElem?_eq_getElem hi', Kind2.allTy_spec h i hi', Kind2.isRow]

/-- On row-free records, sequencing without shadowing is concatenation with disjoint labels. -/
theorem seqRow_false_rf {Γc : Ctx2} {curS rB R : Row2} (hc : curS.RF) (hb : rB.RF) :
    seqRow Γc false curS rB = some R ↔
      ((∀ l ∈ rB.labels, l ∉ curS.labels) ∧ tailLabel ∉ rB.labels ∧
        R = Row2.ofFlat (curS.fields ++ rB.fields) none) := by
  have tc := Row2.tailVar_RF hc
  have tb := Row2.tailVar_RF hb
  have hall : (curS.fields.filter (·.1 ∉ rB.labels)).length = curS.fields.length ↔
      ∀ l ∈ rB.labels, l ∉ curS.labels := by
    rw [List.length_filter_eq_length_iff]
    constructor
    · intro h l hl hc'
      obtain ⟨⟨l', c⟩, hm, rfl⟩ := List.mem_map.mp hc'
      have := h _ hm
      simp only [decide_eq_true_eq] at this
      exact this hl
    · intro h p hp
      simp only [decide_eq_true_eq]
      exact fun hl => h _ hl (List.mem_map_of_mem hp)
  simp only [seqRow, Bool.false_or, tc, tb]
  constructor
  · intro h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      simp only [Option.map_some, Option.some.injEq] at h
      have hd := hall.mp hcond.1
      refine ⟨hd, by simpa using hcond.2, ?_⟩
      rw [← h, List.filter_eq_self.mpr]
      intro p hp; simp only [decide_eq_true_eq]
      exact fun hl => hd _ hl (List.mem_map_of_mem hp)
    · cases h
  · rintro ⟨hd, hn, rfl⟩
    have hcond : (decide ((curS.fields.filter (·.1 ∉ rB.labels)).length = curS.fields.length) &&
        !rB.labels.contains tailLabel) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨hall.mpr hd, by simpa using hn⟩
    rw [if_pos hcond]
    simp only [Option.map_some, Option.some.injEq]
    rw [List.filter_eq_self.mpr]
    intro p hp; simp only [decide_eq_true_eq]
    exact fun hl => hd _ hl (List.mem_map_of_mem hp)

/-- On row-free records, sequencing with shadowing drops the shadowed fields. -/
theorem seqRow_true_rf {Γc : Ctx2} {curS rB R : Row2} (hc : curS.RF) (hb : rB.RF) :
    seqRow Γc true curS rB = some R ↔
      (tailLabel ∉ rB.labels ∧
        R = Row2.ofFlat (curS.fields.filter (·.1 ∉ rB.labels) ++ rB.fields) none) := by
  have tc := Row2.tailVar_RF hc
  have tb := Row2.tailVar_RF hb
  simp only [seqRow, Bool.true_or, Bool.true_and, tc, tb]
  constructor
  · intro h
    split at h
    · rename_i hcond
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨by simpa using hcond, h.symm⟩
    · cases h
  · rintro ⟨hn, rfl⟩
    rw [if_pos (by simpa using hn)]
    rfl

theorem nfKinds_allTy {ks : List Kind2} (h : Kind2.allTy ks = true) (order : List Nat) :
    Kind2.allTy (nfKinds ks order) = true := by
  simp only [Kind2.allTy, nfKinds, List.all_map, List.all_eq_true]
  intro i _
  simp only [Function.comp_apply, beq_iff_eq]
  by_cases hi : i < ks.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Kind2.allTy_spec h i hi,
      Kind2.norm]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Kind2.norm]

theorem close_rf {ks : List Kind2} {s : Sig2} {kt : Bool} {y : ASig2} (hk : Kind2.allTy ks = true)
    (hs : s.RF) (h : ASig2.close ks s kt = some y) : y.RF := by
  obtain ⟨ks', s'⟩ := y
  rcases close_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hk, hs⟩
  · exact ⟨nfKinds_allTy hk _, Sig2.RF_subst _ s hs⟩

/-! ## F-ing's signatures are row-free -/

mutual
  theorem FingS.rf : ∀ {C : Cx} {S : SigE2} {x : ASig2}, FingS C S x → EnvRF C → x.RF
    | _, _, _, .path h, hE => Env2.resolve_rf hE h
    | _, _, _, .decls d, hE => FingDs.rf d hE rfl trivial
    | _, _, _, .fct d₁ d₂, hE => by
        have h₁ := FingS.rf d₁ (hE.bind _ _)
        have h₂ := FingS.rf d₂ (((hE.bind _ _).bind _ _).push (e := { name := some _, sig := _ })
          h₁.2)
        exact ⟨rfl, by simpa using h₁.1, h₁.2, h₂⟩
    | _, _, _, .whereType d _ _ _ hc, hE => by
        have h₁ := FingS.rf d hE
        exact close_rf h₁.1 (Sig2.RF_subst _ _ h₁.2) hc
  theorem FingD.rf : ∀ {C : Cx} {D : DeclE2} {x : ASig2}, FingD C D x → EnvRF C → x.RF
    | _, _, _, .val _, _ => ⟨rfl, closedRec_rf trivial⟩
    | _, _, _, .typ, _ => ⟨rfl, closedRec_rf trivial⟩
    | _, _, _, .typEq _, _ => ⟨rfl, closedRec_rf trivial⟩
    | _, _, _, .module d, hE => by
        have := FingS.rf d hE; exact ⟨this.1, closedRec_rf this.2⟩
    | _, _, _, .sig d, hE => ⟨rfl, closedRec_rf (FingS.rf d hE)⟩
    | _, _, _, .include d, hE => FingS.rf d hE
  theorem FingDs.rf : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Ds : Decls2} {x : ASig2},
      FingDs C ks cur Ds x → EnvRF C → Kind2.allTy ks = true → (Sig2.str cur).RF → x.RF
    | _, _, _, _, _, .nil, _, hk, hc => ⟨hk, hc⟩
    | _, _, _, _, _, .cons d _ _ ds, hE, hk, hc => by
        have h₁ := FingD.rf d ((hE.bind _ _).push (e := { name := none, sig := _ }) hc)
        refine FingDs.rf ds hE (Kind2.allTy_append h₁.1 hk) (Row2.RF_ofFlat _ (fun p hp => ?_))
        rcases List.mem_append.mp hp with hp | hp
        · exact Row2.RF_of_mem (Row2.RF_rename _ _ hc) hp
        · exact Row2.RF_of_mem h₁.2 hp
end

/-! ## Signatures: F-ing's rules are our signature elaboration -/

theorem EnvRF.seqCx {C : Cx} (h : EnvRF C) {ks : List Kind2} {cur : Row2}
    (hc : (Sig2.str cur).RF) : EnvRF (C.seqCx ks cur) :=
  (h.bind _ _).push (e := { name := none, sig := .str cur }) hc

mutual
  theorem FingS.elab : ∀ {C : Cx} {S : SigE2} {x : ASig2}, FingS C S x → EnvRF C →
      elabS2 C S = some x
    | _, _, _, .path h, _ => by simp only [elabS2, h]
    | _, _, _, .decls d, hE => by simp only [elabS2, FingDs.elab d hE rfl trivial]
    | C, _, _, .fct (X := X) (S₁ := S₁) (S₂ := S₂) (ks := ks) (s := s) (x := x) d₁ d₂, hE => by
        have r₁ := FingS.rf d₁ (hE.bind _ _)
        have e₁ : elabS2 (C.bind (rowKinds []) (([] : List (String × List Label)).map
            fun r => some r.1)) S₁ = some (.ex ks s) := FingS.elab d₁ (hE.bind _ _)
        have e₂ : elabS2 (((C.bind (rowKinds []) (([] : List (String × List Label)).map
            fun r => some r.1)).bind ks (anon ks.length)).push { name := some X, sig := s }) S₂ =
            some x := FingS.elab d₂ (((hE.bind _ _).bind _ _).push
              (e := { name := some _, sig := _ }) r₁.2)
        simp only [elabS2, e₁, e₂, Option.bind_some]
        rw [if_pos (rootsAllB_allTy (by simpa [rowKinds] using r₁.1) _)]
        rfl
    | _, _, _, .whereType d hl hk hT hc, hE => by
        simp only [elabS2, FingS.elab d hE, hT, hl, hk, hc]
  theorem FingD.elab : ∀ {C : Cx} {D : DeclE2} {x : ASig2}, FingD C D x → EnvRF C →
      elabD2 C D = some x
    | _, _, _, .val h, _ => by simp [elabD2, h]
    | _, _, _, .typ, _ => by simp [elabD2]
    | _, _, _, .typEq h, _ => by simp [elabD2, h]
    | _, _, _, .module d, hE => by simp [elabD2, FingS.elab d hE]
    | _, _, _, .sig d, hE => by simp [elabD2, FingS.elab d hE]
    | _, _, _, .include d, hE => by simp [elabD2, FingS.elab d hE]
  theorem FingDs.elab : ∀ {C : Cx} {ks : List Kind2} {cur : Row2} {Ds : Decls2} {x : ASig2},
      FingDs C ks cur Ds x → EnvRF C → Kind2.allTy ks = true → (Sig2.str cur).RF →
      elabDs2 C false ks cur Ds = some x
    | _, _, _, _, _, .nil, _, _, _ => by simp [elabDs2]
    | C, ks, cur, _, _, .cons (D := D) (Ds := Ds) (kd := kd) (rD := rD) d hd hn ds, hE, hk, hc => by
        have r₁ := FingD.rf d (hE.seqCx hc)
        have e₁ : elabD2 ((C.bind ks (anon ks.length)).push { name := none, sig := .str cur }) D =
            some (.ex kd (.str rD)) := FingD.elab d (hE.seqCx hc)
        have hcS : (cur.rename (· + kd.length)).RF := Row2.RF_rename _ _ hc
        have e₂ := (seqRow_false_rf (Γc := kd ++ ks ++ C.kinds) hcS r₁.2).mpr
          ⟨fun l hl => by rw [Row2.rename_labels]; exact hd l hl, hn, rfl⟩
        have hR : (Sig2.str (Row2.ofFlat ((cur.rename (· + kd.length)).fields ++ rD.fields)
            none)).RF := Row2.RF_ofFlat _ (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact Row2.RF_of_mem hcS hp
          · exact Row2.RF_of_mem r₁.2 hp)
        simp only [elabDs2, e₁, e₂]
        exact FingDs.elab ds hE (Kind2.allTy_append r₁.1 hk) hR
end

mutual
  theorem elabS2_fing : ∀ (C : Cx) (S : SigE2) (x : ASig2), SigE2.RF S → EnvRF C →
      elabS2 C S = some x → FingS C S x
    | C, .path p, x, _, _, h => by
        simp only [elabS2] at h
        split at h
        · rename_i t x' hr; cases h; exact .path hr
        · cases h
    | C, .decls Ds tl, x, ⟨htl, hDs⟩, hE, h => by
        subst htl
        simp only [elabS2] at h
        split at h
        · rename_i ks r hd
          cases h
          exact .decls (elabDs2_fing C [] .nil Ds _ hDs hE rfl trivial hd)
        · cases h
    | C, .fct rows X S₁ S₂, x, ⟨hrows, h₁, h₂⟩, hE, h => by
        subst hrows
        simp only [elabS2] at h
        split at h
        · rename_i ks s hs
          obtain ⟨x₀, hx₀, h⟩ := Option.bind_eq_some_iff.mp h
          split at h
          · cases h
            have d₁ := elabS2_fing _ S₁ _ h₁ (hE.bind _ _) hs
            have r₁ := FingS.rf d₁ (hE.bind _ _)
            exact .fct d₁ (elabS2_fing _ S₂ _ h₂ (((hE.bind _ _).bind _ _).push
              (e := { name := some X, sig := s }) r₁.2) hx₀)
          · cases h
        · cases h
    | C, .whereType S p T, x, hS, hE, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s τ hs hT
          split at h
          · rename_i k hl
            split at h
            · rename_i hk
              exact .whereType (elabS2_fing C S _ hS hE hs) hl hk hT h
            · cases h
          · cases h
        · cases h
    | _, .ext _ _, _, hS, _, _ | _, .remove _ _, _, hS, _, _ | _, .diff _ _, _, hS, _, _
    | _, .over _ _, _, hS, _, _ | _, .with_ _ _, _, hS, _, _ | _, .join _ _, _, hS, _, _
    | _, .whereRow _ _ _, _, hS, _, _ => hS.elim
  theorem elabD2_fing : ∀ (C : Cx) (D : DeclE2) (x : ASig2), DeclE2.RF D → EnvRF C →
      elabD2 C D = some x → FingD C D x
    | C, .val l T, x, _, _, h => by
        simp only [elabD2] at h
        obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .val hτ
    | C, .typ l, x, _, _, h => by
        simp only [elabD2, Option.some.injEq] at h; subst h; exact .typ
    | C, .typEq l T, x, _, _, h => by
        simp only [elabD2] at h
        obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .typEq hτ
    | C, .module l S, x, hS, hE, h => by
        simp only [elabD2] at h
        obtain ⟨⟨ks, s⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .module (elabS2_fing C S _ hS hE hy)
    | C, .sig l S, x, hS, hE, h => by
        simp only [elabD2] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .sig (elabS2_fing C S _ hS hE hy)
    | C, .include S, x, hS, hE, h => by
        simp only [elabD2] at h
        exact .include (elabS2_fing C S _ hS hE h)
    | _, .rowAbs _ _, _, hD, _, _ | _, .rowEq _ _, _, hD, _, _ => hD.elim
  theorem elabDs2_fing : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (Ds : Decls2) (x : ASig2),
      Decls2.RF Ds → EnvRF C → Kind2.allTy ks = true → (Sig2.str cur).RF →
      elabDs2 C false ks cur Ds = some x → FingDs C ks cur Ds x
    | C, ks, cur, .nil, x, _, _, _, _, h => by
        simp only [elabDs2, Option.some.injEq] at h; subst h; exact .nil
    | C, ks, cur, .cons D Ds, x, ⟨hD, hDs⟩, hE, hk, hc, h => by
        simp only [elabDs2] at h
        split at h
        · rename_i kd rD hd
          have d := elabD2_fing _ D _ hD (hE.seqCx hc) hd
          have r₁ := FingD.rf d (hE.seqCx hc)
          split at h
          · rename_i cur' hs
            have hcS : (cur.rename (· + kd.length)).RF := Row2.RF_rename _ _ hc
            obtain ⟨hdis, hn, rfl⟩ := (seqRow_false_rf hcS r₁.2).mp hs
            have hR : (Sig2.str (Row2.ofFlat ((cur.rename (· + kd.length)).fields ++ rD.fields)
                none)).RF := Row2.RF_ofFlat _ (fun p hp => by
              rcases List.mem_append.mp hp with hp | hp
              · exact Row2.RF_of_mem hcS hp
              · exact Row2.RF_of_mem r₁.2 hp)
            exact .cons d (fun l hl => by have := hdis l hl; rwa [Row2.rename_labels] at this) hn
              (elabDs2_fing C _ _ Ds x hDs hE (Kind2.allTy_append r₁.1 hk) hR h)
          · cases h
        · cases h
end

/-- **Conservativity for signatures**: on a row-free signature in a row-free context, F-ing's
rules give `Ξ` exactly when our elaboration does. -/
theorem fingS_iff {C : Cx} {S : SigE2} {x : ASig2} (hS : SigE2.RF S) (hE : EnvRF C) :
    FingS C S x ↔ elabS2 C S = some x :=
  ⟨fun d => FingS.elab d hE, elabS2_fing C S x hS hE⟩

end RowModules
