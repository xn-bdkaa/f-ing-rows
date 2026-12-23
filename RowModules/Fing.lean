import RowModules.FingChecker

/-!
# F-ing's rules for the row-free fragment, and conservativity (M1.4)

F-ing (Rossberg, Russo, Dreyer, JFP 2014), for the fragment the user chose (2026-12-17): paths,
structures (`val`, `type`, `module`, `signature`, `include` bindings), generative functors,
application to paths, sealing; signatures with `val`, `type`, `type =`, `module`, `signature`,
`include`, functor signatures and `where type`. Semantic signatures are the row-free part of
`Sig2` (`RF`), represented as ours (binder and field order as declared).

## Subtyping (Fig. 13)

F-ing's subtyping relates `[τ] ≤ [τ]`, `[= τ] ≤ [= τ]`, `[= Ξ] ≤ [= Ξ']` when Ξ and Ξ' are
subtypes of each other, records field by field (by label), functors with witnesses for the
left functor's binders (contravariant domain, covariant codomain), and `∃`-signatures with
witnesses for the right one's binders. Witnesses are well-kinded types.
-/

namespace RowModules

/-- Placeholder rows for type binders (F-ing has none). -/
def noRows : Nat → Tail2 := fun _ => .nest .nil

mutual
  /-- `Γ ⊢ Σ ≤ Σ'` (F-ing, Fig. 13). -/
  inductive FSub : Ctx2 → Sig2 → Sig2 → Prop
    | val {Γ τ} : FSub Γ (.val τ) (.val τ)
    | typ {Γ τ} : FSub Γ (.typ τ) (.typ τ)
    | sig {Γ x y} : FASub Γ x y → FASub Γ y x → FSub Γ (.sig x) (.sig y)
    | str {Γ r r'} : FFields Γ r r'.fields → FSub Γ (.str r) (.str r')
    | fct {Γ ks s x ks' s' x'} (ts : Nat → Ty) :
        (∀ i (hi : i < ks.length), (ts i).WK (ks' ++ Γ)) →
        FSub (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts noRows)) →
        FASub (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts noRows)) x' →
        FSub Γ (.fct ks s x) (.fct ks' s' x')
  /-- `Γ ⊢ Ξ ≤ Ξ'`. -/
  inductive FASub : Ctx2 → ASig2 → ASig2 → Prop
    | ex {Γ ks s ks' s'} (ts : Nat → Ty) :
        (∀ i (hi : i < ks'.length), (ts i).WK (ks ++ Γ)) →
        FSub (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts noRows)) →
        FASub Γ (.ex ks s) (.ex ks' s')
  /-- Each listed field is found in the record with a subtype. -/
  inductive FFields : Ctx2 → Row2 → List (Label × Sig2) → Prop
    | nil {Γ r} : FFields Γ r []
    | cons {Γ r l s₁ s₂ fs} : r.lookup l = some s₁ → FSub Γ s₁ s₂ → FFields Γ r fs →
        FFields Γ r ((l, s₂) :: fs)
end

/-! ## Heights of exact derivations are upper bounds -/

mutual
  theorem SubXH.mono : ∀ {Δ : Ctx2} {n m : Nat} {a b : Sig2}, SubXH Δ n a b → n ≤ m →
      SubXH Δ m a b
    | _, _, m + 1, _, _, .val, _ => .val
    | _, _, m + 1, _, _, .typ, _ => .typ
    | _, _, m + 1, _, _, .str ht g, h => .str ht (FSubXH.mono g (by omega))
    | _, _, m + 1, _, _, .rcomp h₁ h₂, h => .rcomp (SubXH.mono h₁ (by omega)) (SubXH.mono h₂ (by omega))
    | _, _, m + 1, _, _, .sig h₁ h₂, h =>
        .sig (ASubXH.mono h₁ (by omega)) (ASubXH.mono h₂ (by omega))
    | _, _, m + 1, _, _, .fct ts rs hw d c, h =>
        .fct ts rs hw (SubXH.mono d (by omega)) (ASubXH.mono c (by omega))
    | _, _, 0, _, _, .val, h | _, _, 0, _, _, .typ, h | _, _, 0, _, _, .str _ _, h
    | _, _, 0, _, _, .rcomp _ _, h | _, _, 0, _, _, .sig _ _, h
    | _, _, 0, _, _, .fct _ _ _ _ _, h => by omega
  theorem ASubXH.mono : ∀ {Δ : Ctx2} {n m : Nat} {x y : ASig2}, ASubXH Δ n x y → n ≤ m →
      ASubXH Δ m x y
    | _, _, m + 1, _, _, .ex ts rs hw d, h => .ex ts rs hw (SubXH.mono d (by omega))
    | _, _, 0, _, _, .ex _ _ _ _, h => by omega
  theorem FSubXH.mono : ∀ {Δ : Ctx2} {n m : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Δ n r fs → n ≤ m → FSubXH Δ m r fs
    | _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, _, .cons hl h g, hle => .cons hl (SubXH.mono h hle) (FSubXH.mono g hle)
end

/-! ## F-ing's subtyping is exact subtyping on row-free signatures -/

theorem noRows_inst {ks : List Kind2} {m : Nat} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : Kind2.allTy ks = true) (hr : ∀ i (hi : i < ks.length), rs i = .nest .nil) :
    (Subst2.inst ks.length m ts rs).Eqv (Subst2.inst ks.length m ts noRows) := by
  refine ⟨fun i => rfl, fun i => ?_⟩
  simp only [Subst2.inst]
  split
  · rename_i hi; rw [hr i hi]; rfl
  · rfl

mutual
  /-- Exact subtyping between row-free signatures is F-ing's. -/
  theorem SubXH.fing : ∀ {Γ : Ctx2} {n : Nat} {s t : Sig2}, SubXH Γ n s t → s.RF → t.RF →
      FSub Γ s t
    | _, _, _, _, .val, _, _ => .val
    | _, _, _, _, .typ, _, _ => .typ
    | _, _, .str r, .str r', .str _ g, sf, tf =>
        .str (FSubXH.fing g sf (fun p hp => Row2.RF_of_mem tf hp))
    | _, _, .rcomp _, _, .rcomp _ _, sf, _ => sf.elim
    | _, _, .sig _, .sig _, .sig h₁ h₂, sf, tf => .sig (ASubXH.fing h₁ sf tf) (ASubXH.fing h₂ tf sf)
    | _, _, .fct ks s x, .fct ks' s' x', .fct ts rs he d c, ⟨ka, sf, xf⟩, ⟨_, s'f, x'f⟩ => by
        have hr : ∀ i (hi : i < ks.length), rs i = .nest .nil := fun i hi => by
          have := he.wits i hi; rw [Kind2.allTy_spec ka i hi] at this; exact this.2
        have e := noRows_inst (m := ks'.length) (ts := ts) ka hr
        have d' := SubXH.fing d s'f (Sig2.RF_subst _ s sf)
        have c' := ASubXH.fing c (ASig2.RF_subst _ x xf) x'f
        rw [Sig2.subst_ext e] at d'
        rw [ASig2.subst_ext e] at c'
        refine .fct ts (fun i hi => ?_) d' c'
        have := he.wits i hi; rw [Kind2.allTy_spec ka i hi] at this; exact this.1
  theorem ASubXH.fing : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubXH Γ n x y → x.RF → y.RF →
      FASub Γ x y
    | _, _, .ex ks s, .ex ks' s', .ex ts rs he d, ⟨_, sf⟩, ⟨ka, s'f⟩ => by
        have hr : ∀ i (hi : i < ks'.length), rs i = .nest .nil := fun i hi => by
          have := he.wits i hi; rw [Kind2.allTy_spec ka i hi] at this; exact this.2
        have e := noRows_inst (m := ks.length) (ts := ts) ka hr
        have d' := SubXH.fing d sf (Sig2.RF_subst _ s' s'f)
        rw [Sig2.subst_ext e] at d'
        refine .ex ts (fun i hi => ?_) d'
        have := he.wits i hi; rw [Kind2.allTy_spec ka i hi] at this; exact this.1
  theorem FSubXH.fing : ∀ {Γ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Γ n r fs → (Sig2.str r).RF → (∀ p ∈ fs, p.2.RF) → FFields Γ r fs
    | _, _, _, _, .nil, _, _ => .nil
    | _, _, _, _, .cons hl h g, rf, hfs =>
        .cons hl (SubXH.fing h (Row2.RF_of_mem rf (List.mem_of_lookup hl)) (hfs _ List.mem_cons_self))
          (FSubXH.fing g rf (fun q hq => hfs q (List.mem_cons_of_mem _ hq)))
end

/-- Instantiating a row-free prefix with well-kinded types. -/
theorem inst_ok_ty {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} (ka : Kind2.allTy ks = true)
    (hw : ∀ i (hi : i < ks.length), (ts i).WK (ks' ++ Γ)) :
    (Subst2.inst ks.length ks'.length ts noRows).Ok (ks ++ Γ) (ks' ++ Γ) :=
  Subst2.inst_ok' (witWKB_of (fun i hi _ => hw i hi) (fun i hi L hk => (noRow ka i hi L hk).elim))
    (witFitsB_complete (fun i hi L hk => (noRow ka i hi L hk).elim))
    (fun i hi L hk => (noRow ka i hi L hk).elim)

/-- Without row binders the level condition is empty. -/
theorem witLv_ty {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2} (h : Kind2.allTy ks = true) :
    WitLv Γ ks rs := fun i hi K hk => by rw [Kind2.allTy_spec h i hi] at hk; cases hk

theorem exactWits_ty {Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    (ka : Kind2.allTy ks = true) (hw : ∀ i (hi : i < ks.length), (ts i).WK Δ) :
    ExactWits Δ ks src tgt ts noRows := by
  intro i hi
  rw [Kind2.allTy_spec ka i hi]
  exact ⟨hw i hi, rfl⟩

def RecFields (Γ : Ctx2) (fs : List (Label × Sig2)) : Prop :=
  ∀ p ∈ fs, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.RF

theorem recFields_of {Γ : Ctx2} {r : Row2} (hk : (Sig2.str r).WK Γ) (hw : (Sig2.str r).WF Γ)
    (hf : (Sig2.str r).RF) : RecFields Γ r.fields :=
  fun p hp => ⟨((Row2.WK_iff r Γ).mp hk).1 p hp, Row2.WF_of_fields hw.2.2 p hp, Row2.RF_of_mem hf hp⟩

mutual
  /-- F-ing's subtyping between well-formed row-free signatures is exact subtyping. -/
  theorem FSub.exact : ∀ {Γ : Ctx2} {s t : Sig2}, FSub Γ s t → s.WK Γ → s.WF Γ → s.RF →
      t.WK Γ → t.WF Γ → t.RF → ∃ n, SubXH Γ n s t
    | _, _, _, .val, _, _, _, _, _, _ => ⟨1, .val⟩
    | _, _, _, .typ, _, _, _, _, _, _ => ⟨1, .typ⟩
    | Γ, .str r, .str r', .str g, sk, sw, sf, tk, tw, tf => by
        obtain ⟨n, g'⟩ := FFields.exact g (recFields_of sk sw sf) (recFields_of tk tw tf)
        have ht : r.tailLeB r' = true := by simp [Row2.tailLeB, Row2.tailVar_RF tf]
        exact ⟨n + 1, .str ht g'⟩
    | Γ, .sig x, .sig y, .sig h₁ h₂, sk, sw, sf, tk, tw, tf => by
        obtain ⟨n₁, a⟩ := FASub.exact h₁ sk sw sf tk tw tf
        obtain ⟨n₂, b⟩ := FASub.exact h₂ tk tw tf sk sw sf
        exact ⟨max n₁ n₂ + 1, .sig (ASubXH.mono a (Nat.le_max_left _ _))
          (ASubXH.mono b (Nat.le_max_right _ _))⟩
    | Γ, .fct ks s x, .fct ks' s' x', .fct ts hw d c, sk, sw, sf, tk, tw, tf => by
        have hok := inst_ok_ty (Γ := Γ) (ks' := ks') sf.1 hw
        obtain ⟨n₁, a⟩ := FSub.exact d tk.1 tw.2.1 tf.2.1 (Sig2.WK_subst hok s sk.1)
          (Sig2.WF_subst hok s sk.1 sw.2.1) (Sig2.RF_subst _ s sf.2.1)
        obtain ⟨n₂, b⟩ := FASub.exact c (ASig2.WK_subst hok x sk.2)
          (ASig2.WF_subst hok x sk.2 sw.2.2) (ASig2.RF_subst _ x sf.2.2) tk.2 tw.2.2 tf.2.2
        exact ⟨max n₁ n₂ + 1, .fct ts noRows ⟨exactWits_ty sf.1 hw, witLv_ty sf.1⟩
          (SubXH.mono a (Nat.le_max_left _ _)) (ASubXH.mono b (Nat.le_max_right _ _))⟩
  theorem FASub.exact : ∀ {Γ : Ctx2} {x y : ASig2}, FASub Γ x y → x.WK Γ → x.WF Γ → x.RF →
      y.WK Γ → y.WF Γ → y.RF → ∃ n, ASubXH Γ n x y
    | Γ, .ex ks s, .ex ks' s', .ex ts hw d, xk, xw, xf, yk, yw, yf => by
        have hok := inst_ok_ty (Γ := Γ) (ks' := ks) yf.1 hw
        obtain ⟨n, a⟩ := FSub.exact d xk xw.2 xf.2 (Sig2.WK_subst hok s' yk)
          (Sig2.WF_subst hok s' yk yw.2) (Sig2.RF_subst _ s' yf.2)
        exact ⟨n + 1, .ex ts noRows ⟨exactWits_ty yf.1 hw, witLv_ty yf.1⟩ a⟩
  theorem FFields.exact : ∀ {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)}, FFields Γ r fs →
      RecFields Γ r.fields → RecFields Γ fs → ∃ n, FSubXH Γ n r fs
    | _, _, _, .nil, _, _ => ⟨0, .nil⟩
    | _, _, _, .cons hl h g, hr, hfs => by
        have o₁ := hr _ (List.mem_of_lookup hl)
        have o₂ := hfs _ List.mem_cons_self
        obtain ⟨n₁, a⟩ := FSub.exact h o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2
        obtain ⟨n₂, b⟩ := FFields.exact g hr (fun q hq => hfs q (List.mem_cons_of_mem _ hq))
        exact ⟨max n₁ n₂, .cons hl (SubXH.mono a (Nat.le_max_left _ _))
          (FSubXH.mono b (Nat.le_max_right _ _))⟩
end

end RowModules
