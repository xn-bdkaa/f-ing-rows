import RowModules.Sub2

/-!
# Levelled subtyping (`docs/levels.md`), step 1

`SubL` is `Sub2` with one more premise: a row that instantiates a binder of level `i` has level at
most `i` (`Tail2.LvLe`). The level of a row covers everything in it: a free row variable counts
with the level of its kind, and a functor or `∃` binding a row of level `i` counts as `i + 1`.

`kl` gives the level of a row kind. It is a parameter: the results hold for any assignment of
levels to kinds.

Main results:
* `Sig2.LvLe_subst`: a substitution that respects levels does not raise them.
* `SubL.subst`: levelled subtyping is stable under such substitutions.
* `SubL.trans`: **levelled subtyping is transitive.** Subtyping stratified by the number of
  binders is not (`ElabDTests.lean`).
* `SubL.sub`: it is contained in the specification's `Sub2`.
-/

namespace RowModules

/-! ## Levels -/

section
variable (kl : Kind2 → Nat)

/-- Every row binder in `ks` has level below `n`. -/
def KindsLt (ks : List Kind2) (n : Nat) : Prop := ∀ k ∈ ks, k.isRow = true → kl k < n

mutual
  /-- `Γ ⊢ Σ` has level at most `n`. -/
  def Sig2.LvLe (Γ : Ctx2) (n : Nat) : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.LvLe Γ n
    | .str r => r.LvLe Γ n
    | .rcomp r => r.LvLe Γ n
    | .fct ks s x => KindsLt kl ks n ∧ s.LvLe (ks ++ Γ) n ∧ x.LvLe (ks ++ Γ) n
  def ASig2.LvLe (Γ : Ctx2) (n : Nat) : ASig2 → Prop
    | .ex ks s => KindsLt kl ks n ∧ s.LvLe (ks ++ Γ) n
  def Row2.LvLe (Γ : Ctx2) (n : Nat) : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.LvLe Γ n ∧ r.LvLe Γ n
    | .tail t => t.LvLe Γ n
  def Tail2.LvLe (Γ : Ctx2) (n : Nat) : Tail2 → Prop
    | .var j => ∃ k, Γ[j]? = some k ∧ k.isRow = true ∧ kl k ≤ n
    | .nest r => r.LvLe Γ n
end

variable {kl}

theorem KindsLt.mono {ks : List Kind2} {n m : Nat} (h : KindsLt kl ks n) (hle : n ≤ m) :
    KindsLt kl ks m := fun k hk hr => Nat.lt_of_lt_of_le (h k hk hr) hle

mutual
  theorem Sig2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (s : Sig2), s.LvLe kl Γ n → s.LvLe kl Γ m
    | _, .val _, _ => trivial
    | _, .typ _, _ => trivial
    | _, .sig x, h => ASig2.LvLe.mono hle x h
    | _, .str r, h => Row2.LvLe.mono hle r h
    | _, .rcomp r, h => Row2.LvLe.mono hle r h
    | _, .fct _ s x, h => ⟨h.1.mono hle, Sig2.LvLe.mono hle s h.2.1, ASig2.LvLe.mono hle x h.2.2⟩
  theorem ASig2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (x : ASig2), x.LvLe kl Γ n → x.LvLe kl Γ m
    | _, .ex _ s, h => ⟨h.1.mono hle, Sig2.LvLe.mono hle s h.2⟩
  theorem Row2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (r : Row2), r.LvLe kl Γ n → r.LvLe kl Γ m
    | _, .nil, _ => trivial
    | _, .cons _ s r, h => ⟨Sig2.LvLe.mono hle s h.1, Row2.LvLe.mono hle r h.2⟩
    | _, .tail t, h => Tail2.LvLe.mono hle t h
  theorem Tail2.LvLe.mono {n m : Nat} (hle : n ≤ m) :
      ∀ {Γ : Ctx2} (t : Tail2), t.LvLe kl Γ n → t.LvLe kl Γ m
    | _, .var _, ⟨k, h₁, h₂, h₃⟩ => ⟨k, h₁, h₂, Nat.le_trans h₃ hle⟩
    | _, .nest r, h => Row2.LvLe.mono hle r h
end

mutual
  theorem Sig2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ s : Sig2, s.LvLe kl Δ n → (s.rename f).LvLe kl Γ n
    | _, _, _, _, .val _, _ => trivial
    | _, _, _, _, .typ _, _ => trivial
    | _, _, _, h, .sig x, hs => ASig2.LvLe_rename h x hs
    | _, _, _, h, .str r, hs => Row2.LvLe_rename h r hs
    | _, _, _, h, .rcomp r, hs => Row2.LvLe_rename h r hs
    | _, _, _, h, .fct ks s x, hs =>
        ⟨hs.1, Sig2.LvLe_rename (h.lift ks) s hs.2.1, ASig2.LvLe_rename (h.lift ks) x hs.2.2⟩
  theorem ASig2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ x : ASig2, x.LvLe kl Δ n → (x.rename f).LvLe kl Γ n
    | _, _, _, h, .ex ks s, hs => ⟨hs.1, Sig2.LvLe_rename (h.lift ks) s hs.2⟩
  theorem Row2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ r : Row2, r.LvLe kl Δ n → (r.rename f).LvLe kl Γ n
    | _, _, _, _, .nil, _ => trivial
    | _, _, _, h, .cons _ s r, hs => ⟨Sig2.LvLe_rename h s hs.1, Row2.LvLe_rename h r hs.2⟩
    | _, _, _, h, .tail t, hs => Tail2.LvLe_rename h t hs
  theorem Tail2.LvLe_rename {n : Nat} : ∀ {f : Nat → Nat} {Δ Γ : Ctx2}, Ctx2.RenOk f Δ Γ →
      ∀ t : Tail2, t.LvLe kl Δ n → (t.rename f).LvLe kl Γ n
    | _, _, _, h, .var _, ⟨k, h₁, h₂⟩ => ⟨k, h _ _ h₁, h₂⟩
    | _, _, _, h, .nest r, hs => Row2.LvLe_rename h r hs
end

/-! ## Substitutions that respect levels -/

variable (kl) in
/-- `σ` maps each row variable of level `i` to a tail of level at most `i`. -/
def Subst2.LvOk (σ : Subst2) (Δ Γ : Ctx2) : Prop :=
  ∀ j k, Δ[j]? = some k → k.isRow = true → (σ.row j).LvLe kl Γ (kl k)

theorem Subst2.LvOk.lift {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LvOk kl Δ Γ) (ks : List Kind2) :
    (σ.lift ks.length).LvOk kl (ks ++ Δ) (ks ++ Γ) := by
  intro i k hi hr
  simp only [Subst2.lift]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    rw [List.getElem?_append_left hlt] at hi
    exact ⟨k, by rw [List.getElem?_append_left hlt]; exact hi, hr, Nat.le_refl _⟩
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    exact Tail2.LvLe_rename (Ctx2.RenOk.shift Γ ks) _ (h _ _ hi hr)

mutual
  /-- **A substitution that respects levels does not raise them.** -/
  theorem Sig2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk kl Δ Γ →
      ∀ s : Sig2, s.LvLe kl Δ n → (s.subst σ).LvLe kl Γ n
    | _, _, _, _, .val _, _ => trivial
    | _, _, _, _, .typ _, _ => trivial
    | _, _, _, h, .sig x, hs => ASig2.LvLe_subst h x hs
    | _, _, _, h, .str r, hs => Row2.LvLe_subst h r hs
    | _, _, _, h, .rcomp r, hs => Row2.LvLe_subst h r hs
    | _, _, _, h, .fct ks s x, hs =>
        ⟨hs.1, Sig2.LvLe_subst (h.lift ks) s hs.2.1, ASig2.LvLe_subst (h.lift ks) x hs.2.2⟩
  theorem ASig2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk kl Δ Γ →
      ∀ x : ASig2, x.LvLe kl Δ n → (x.subst σ).LvLe kl Γ n
    | _, _, _, h, .ex ks s, hs => ⟨hs.1, Sig2.LvLe_subst (h.lift ks) s hs.2⟩
  theorem Row2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk kl Δ Γ →
      ∀ r : Row2, r.LvLe kl Δ n → (r.subst σ).LvLe kl Γ n
    | _, _, _, _, .nil, _ => trivial
    | _, _, _, h, .cons _ s r, hs => ⟨Sig2.LvLe_subst h s hs.1, Row2.LvLe_subst h r hs.2⟩
    | _, _, _, h, .tail t, hs => Tail2.LvLe_subst h t hs
  theorem Tail2.LvLe_subst {n : Nat} : ∀ {σ : Subst2} {Δ Γ : Ctx2}, σ.LvOk kl Δ Γ →
      ∀ t : Tail2, t.LvLe kl Δ n → (t.subst σ).LvLe kl Γ n
    | _, _, _, h, .var _, ⟨k, h₁, h₂, h₃⟩ => Tail2.LvLe.mono h₃ _ (h _ _ h₁ h₂)
    | _, _, _, h, .nest r, hs => Row2.LvLe_subst h r hs
end

variable (kl) in
/-- Row witnesses respect the levels of the binders `ks` under Γ. -/
def WitLv (Γ : Ctx2) (ks : List Kind2) (rs : Nat → Tail2) : Prop :=
  ∀ i (hi : i < ks.length), ks[i].isRow = true → (rs i).LvLe kl Γ (kl ks[i])

theorem WitLv.subst {σ : Subst2} {Δ Γ : Ctx2} (h : σ.LvOk kl Δ Γ) {ks : List Kind2}
    {rs : Nat → Tail2} (hw : WitLv kl Δ ks rs) : WitLv kl Γ ks (fun j => (rs j).subst σ) :=
  fun i hi hr => Tail2.LvLe_subst h _ (hw i hi hr)

theorem Subst2.inst_lvok {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hw : WitLv kl (ks' ++ Γ) ks rs) :
    (Subst2.inst ks.length ks'.length ts rs).LvOk kl (ks ++ Γ) (ks' ++ Γ) := by
  intro i k hi hr
  simp only [Subst2.inst]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hi
    cases Option.some.inj hi
    exact hw i hlt hr
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    refine ⟨k, ?_, hr, Nat.le_refl _⟩
    rw [List.getElem?_append_right (by omega)]
    simpa using hi
end

/-! ## The relation -/

mutual
  /-- `Γ ⊢ Σ ≤ Σ'`, levelled, with a derivation of height at most `n`. -/
  inductive SubLH (kl : Kind2 → Nat) : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | refl {Γ n s} : SubLH kl Γ n s s
    | sig {Γ n x y} : ASubLH kl Γ n x y → ASubLH kl Γ n y x → SubLH kl Γ (n + 1) (.sig x) (.sig y)
    | str {Γ n r₁ r₂} : FSubLH kl Γ n r₁ r₂.fields → r₁.TailLe r₂ →
        SubLH kl Γ (n + 1) (.str r₁) (.str r₂)
    | rcomp {Γ n r₁ r₂} : SubLH kl Γ n (.str r₁) (.str r₂) → SubLH kl Γ n (.str r₂) (.str r₁) →
        SubLH kl Γ (n + 1) (.rcomp r₁) (.rcomp r₂)
    | fct {Γ n ks ks' s x s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        WitFits (ks' ++ Γ) ks rs → WitLv kl (ks' ++ Γ) ks rs →
        SubLH kl (ks' ++ Γ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubLH kl (ks' ++ Γ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubLH kl Γ (n + 1) (.fct ks s x) (.fct ks' s' x')
  inductive ASubLH (kl : Kind2 → Nat) : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Γ n ks ks' s s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        WitFits (ks ++ Γ) ks' rs → WitLv kl (ks ++ Γ) ks' rs →
        SubLH kl (ks ++ Γ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubLH kl Γ (n + 1) (.ex ks s) (.ex ks' s')
  inductive FSubLH (kl : Kind2 → Nat) : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Γ n r} : FSubLH kl Γ n r []
    | cons {Γ n r l s₁ s₂ fs} : (l, s₁) ∈ r.fields → SubLH kl Γ n s₁ s₂ → FSubLH kl Γ n r fs →
        FSubLH kl Γ n r ((l, s₂) :: fs)
end

/-- `Γ ⊢ Σ ≤ Σ'`, levelled. -/
def SubL (kl : Kind2 → Nat) (Γ : Ctx2) (a b : Sig2) : Prop := ∃ n, SubLH kl Γ n a b

/-- `Γ ⊢ Ξ ≤ Ξ'`, levelled. -/
def ASubL (kl : Kind2 → Nat) (Γ : Ctx2) (x y : ASig2) : Prop := ∃ n, ASubLH kl Γ n x y

variable {kl : Kind2 → Nat}

mutual
  theorem SubLH.mono {Γ : Ctx2} {a b : Sig2} :
      ∀ {n m : Nat}, SubLH kl Γ n a b → n ≤ m → SubLH kl Γ m a b
    | _, _, .refl, _ => .refl
    | _, m + 1, .sig h₁ h₂, hle => .sig (ASubLH.mono h₁ (by omega)) (ASubLH.mono h₂ (by omega))
    | _, m + 1, .str g ht, hle => .str (FSubLH.mono g (by omega)) ht
    | _, m + 1, .rcomp h₁ h₂, hle => .rcomp (SubLH.mono h₁ (by omega)) (SubLH.mono h₂ (by omega))
    | _, m + 1, .fct ts rs hw hv d c, hle =>
        .fct ts rs hw hv (SubLH.mono d (by omega)) (ASubLH.mono c (by omega))
    | _, 0, .sig _ _, hle | _, 0, .str _ _, hle | _, 0, .rcomp _ _, hle
    | _, 0, .fct _ _ _ _ _ _, hle => by omega
  theorem ASubLH.mono {Γ : Ctx2} {x y : ASig2} :
      ∀ {n m : Nat}, ASubLH kl Γ n x y → n ≤ m → ASubLH kl Γ m x y
    | _, m + 1, .ex ts rs hw hv h, hle => .ex ts rs hw hv (SubLH.mono h (by omega))
    | _, 0, .ex _ _ _ _ _, hle => by omega
  theorem FSubLH.mono {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)} :
      ∀ {n m : Nat}, FSubLH kl Γ n r fs → n ≤ m → FSubLH kl Γ m r fs
    | _, _, .nil, _ => .nil
    | _, _, .cons hm h g, hle => .cons hm (SubLH.mono h hle) (FSubLH.mono g hle)
end

mutual
  /-- Levelled subtyping is contained in the specification's. -/
  theorem SubLH.sub : ∀ {Γ : Ctx2} {n : Nat} {a b : Sig2}, SubLH kl Γ n a b → SubH Γ n a b
    | _, _, _, _, .refl => .refl
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubLH.sub h₁) (ASubLH.sub h₂)
    | _, _, _, _, .str g ht => .str (FSubLH.sub g) ht
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubLH.sub h₁) (SubLH.sub h₂)
    | _, _, _, _, .fct ts rs hw _ d c => .fct ts rs hw (SubLH.sub d) (ASubLH.sub c)
  theorem ASubLH.sub : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubLH kl Γ n x y → ASubH Γ n x y
    | _, _, _, _, .ex ts rs hw _ h => .ex ts rs hw (SubLH.sub h)
  theorem FSubLH.sub : ∀ {Γ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubLH kl Γ n r fs → FSubH Γ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hm h g => .cons hm (SubLH.sub h) (FSubLH.sub g)
end

/-! ## Records -/

theorem FSubLH.append {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs gs : List (Label × Sig2)}, FSubLH kl Γ n r fs → FSubLH kl Γ n r gs →
      FSubLH kl Γ n r (fs ++ gs)
  | _, _, .nil, g => g
  | _, _, .cons hm h g₁, g₂ => .cons hm h (FSubLH.append g₁ g₂)

theorem FSubLH.of_subset {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {gs : List (Label × Sig2)}, (∀ p ∈ gs, p ∈ r.fields) → FSubLH kl Γ n r gs
  | [], _ => .nil
  | (l, s) :: gs, h => .cons (h _ (by simp)) .refl (FSubLH.of_subset (fun p hp => h p (by simp [hp])))

theorem FSubLH.inv {Γ : Ctx2} {n : Nat} {r : Row2} :
    ∀ {fs : List (Label × Sig2)}, FSubLH kl Γ n r fs → ∀ {l s₂}, (l, s₂) ∈ fs →
      ∃ s₁, (l, s₁) ∈ r.fields ∧ SubLH kl Γ n s₁ s₂
  | _, .nil, _, _, hm => by simp at hm
  | _, .cons hm h g, _, _, hp => by
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp; exact ⟨_, hm, h⟩
      · exact FSubLH.inv g hp

/-! ## Stability under substitution -/

mutual
  theorem SubLH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) (hv : σ.LvOk kl Δ Γ) :
      ∀ {n : Nat} {a b : Sig2}, SubLH kl Δ n a b → SubLH kl Γ n (a.subst σ) (b.subst σ)
    | _, _, _, .refl => .refl
    | _, _, _, .sig h₁ h₂ => .sig (ASubLH.subst hσ hv h₁) (ASubLH.subst hσ hv h₂)
    | _, _, _, .rcomp h₁ h₂ => .rcomp (SubLH.subst hσ hv h₁) (SubLH.subst hσ hv h₂)
    | _, _, _, @SubLH.str _ _ _ r₁ r₂ g ht => by
        refine .str ?_ ?_
        · rw [Row2.subst_fields σ r₂]
          refine FSubLH.append (FSubLH.subst hσ hv g) (FSubLH.of_subset ?_)
          intro p hp
          rcases ht with ht | ht
          · simp [ht] at hp
          · rw [ht] at hp
            rw [Row2.subst_fields]
            cases h₁ : r₁.tailVar with
            | none => simp [h₁] at hp
            | some j => simp only [h₁] at hp ⊢; exact List.mem_append_right _ hp
        · rcases ht with ht | ht
          · left; simp [Row2.subst_tailVar, ht]
          · right; simp [Row2.subst_tailVar, ht]
    | _, _, _, @SubLH.fct _ _ _ ks ks' s x s' x' ts rs hw hl d c => by
        simp only [Sig2.subst]
        refine .fct ((σ.lift ks'.length).instSubst ts rs).1 ((σ.lift ks'.length).instSubst ts rs).2
          (WitFits.subst (hσ.lift ks') hw) (WitLv.subst (hv.lift ks') hl) ?_ ?_
        · rw [Sig2.subst_lift_inst]; exact SubLH.subst (hσ.lift ks') (hv.lift ks') d
        · rw [ASig2.subst_lift_inst]; exact ASubLH.subst (hσ.lift ks') (hv.lift ks') c
  theorem ASubLH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) (hv : σ.LvOk kl Δ Γ) :
      ∀ {n : Nat} {x y : ASig2}, ASubLH kl Δ n x y → ASubLH kl Γ n (x.subst σ) (y.subst σ)
    | _, _, _, @ASubLH.ex _ _ _ ks ks' s s' ts rs hw hl h => by
        simp only [ASig2.subst]
        refine .ex ((σ.lift ks.length).instSubst ts rs).1 ((σ.lift ks.length).instSubst ts rs).2
          (WitFits.subst (hσ.lift ks) hw) (WitLv.subst (hv.lift ks) hl) ?_
        rw [Sig2.subst_lift_inst]; exact SubLH.subst (hσ.lift ks) (hv.lift ks) h
  theorem FSubLH.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) (hv : σ.LvOk kl Δ Γ) :
      ∀ {n : Nat} {r : Row2} {fs : List (Label × Sig2)}, FSubLH kl Δ n r fs →
        FSubLH kl Γ n (r.subst σ) (fs.map (fun p => (p.1, p.2.subst σ)))
    | _, _, _, .nil => .nil
    | _, _, _, .cons hm h g =>
        .cons (Row2.mem_subst_fields hm) (SubLH.subst hσ hv h) (FSubLH.subst hσ hv g)
end

theorem SubL.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) (hv : σ.LvOk kl Δ Γ) {a b : Sig2}
    (h : SubL kl Δ a b) : SubL kl Γ (a.subst σ) (b.subst σ) :=
  let ⟨n, h⟩ := h; ⟨n, SubLH.subst hσ hv h⟩

theorem ASubL.subst {Δ Γ : Ctx2} {σ : Subst2} (hσ : σ.LOk Δ Γ) (hv : σ.LvOk kl Δ Γ) {x y : ASig2}
    (h : ASubL kl Δ x y) : ASubL kl Γ (x.subst σ) (y.subst σ) :=
  let ⟨n, h⟩ := h; ⟨n, ASubLH.subst hσ hv h⟩

/-! ## Transitivity -/

theorem FSubLH.trans_with {Γ : Ctx2} {n₁ n₂ : Nat} {ra rb : Row2}
    (ih : ∀ {sa sb sc}, SubLH kl Γ n₁ sa sb → SubLH kl Γ n₂ sb sc → SubLH kl Γ (n₁ + n₂) sa sc)
    (g₁ : FSubLH kl Γ n₁ ra rb.fields) :
    ∀ {fs : List (Label × Sig2)}, FSubLH kl Γ n₂ rb fs → FSubLH kl Γ (n₁ + n₂) ra fs
  | _, .nil => .nil
  | _, .cons hm h g =>
      let ⟨_, hma, ha⟩ := FSubLH.inv g₁ hm
      .cons hma (ih ha h) (FSubLH.trans_with ih g₁ g)

mutual
  theorem SubLH.trans {Γ : Ctx2} : ∀ (n₁ n₂ : Nat) {a b c : Sig2},
      SubLH kl Γ n₁ a b → SubLH kl Γ n₂ b c → SubLH kl Γ (n₁ + n₂) a c
    | n₁, n₂, _, _, _, h₁, .refl => SubLH.mono h₁ (by omega)
    | n₁, n₂, _, _, _, .refl, h₂ => SubLH.mono h₂ (by omega)
    | _, _, _, _, _, .sig j₁ j₂, .sig k₁ k₂ => by
        refine SubLH.mono (.sig (ASubLH.trans _ _ j₁ k₁) ?_) (by omega)
        exact ASubLH.mono (ASubLH.trans _ _ k₂ j₂) (by omega)
    | _, _, _, _, _, .str g₁ t₁, .str g₂ t₂ =>
        SubLH.mono (.str (FSubLH.trans_with (fun h h' => SubLH.trans _ _ h h') g₁ g₂) (t₁.trans t₂))
          (by omega)
    | _, _, _, _, _, .rcomp h₁ h₂, .rcomp k₁ k₂ => by
        refine SubLH.mono (.rcomp (SubLH.trans _ _ h₁ k₁) ?_) (by omega)
        exact SubLH.mono (SubLH.trans _ _ k₂ h₂) (by omega)
    | _, _, _, _, _, @SubLH.fct _ _ n₁ ka kb s x s' x' ts₁ rs₁ hw₁ hv₁ d₁ c₁,
        @SubLH.fct _ _ n₂ _ kc _ _ s'' x'' ts₂ rs₂ hw₂ hv₂ d₂ c₂ => by
        have hl := Subst2.inst_lok (ts := ts₂) hw₂
        have hv := Subst2.inst_lvok (ts := ts₂) hv₂
        have e := SubLH.subst hl hv d₁
        have c' := ASubLH.subst hl hv c₁
        rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts₁ rs₁ ts₂ rs₂)] at e
        rw [ASig2.subst_comp, ASig2.subst_ext (Subst2.inst_comp _ _ _ ts₁ rs₁ ts₂ rs₂)] at c'
        refine SubLH.mono (.fct _ _ (WitFits.subst hl hw₁) (WitLv.subst hv hv₁)
          (SubLH.trans _ _ d₂ e) ?_) (n := n₂ + n₁ + 1) (by omega)
        exact ASubLH.mono (ASubLH.trans _ _ c' c₂) (by omega)
  termination_by n₁ n₂ => n₁ + n₂
  theorem ASubLH.trans {Γ : Ctx2} : ∀ (n₁ n₂ : Nat) {x y z : ASig2},
      ASubLH kl Γ n₁ x y → ASubLH kl Γ n₂ y z → ASubLH kl Γ (n₁ + n₂) x z
    | _, _, _, _, _, @ASubLH.ex _ _ n₁ ka kb s s' ts₁ rs₁ hw₁ hv₁ h₁,
        @ASubLH.ex _ _ n₂ _ kc _ s'' ts₂ rs₂ hw₂ hv₂ h₂ => by
        have hl := Subst2.inst_lok (ts := ts₁) hw₁
        have hv := Subst2.inst_lvok (ts := ts₁) hv₁
        have e := SubLH.subst hl hv h₂
        rw [Sig2.subst_comp, Sig2.subst_ext (Subst2.inst_comp _ _ _ ts₂ rs₂ ts₁ rs₁)] at e
        exact ASubLH.mono (.ex _ _ (WitFits.subst hl hw₂) (WitLv.subst hv hv₂)
          (SubLH.trans _ _ h₁ e)) (by omega)
  termination_by n₁ n₂ => n₁ + n₂
end

theorem SubL.refl (Γ : Ctx2) (s : Sig2) : SubL kl Γ s s := ⟨0, .refl⟩

/-- **Levelled subtyping is transitive.** -/
theorem SubL.trans {Γ : Ctx2} {a b c : Sig2} (h₁ : SubL kl Γ a b) (h₂ : SubL kl Γ b c) :
    SubL kl Γ a c :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; ⟨_, SubLH.trans _ _ h₁ h₂⟩

theorem ASubL.trans {Γ : Ctx2} {x y z : ASig2} (h₁ : ASubL kl Γ x y) (h₂ : ASubL kl Γ y z) :
    ASubL kl Γ x z :=
  let ⟨_, h₁⟩ := h₁; let ⟨_, h₂⟩ := h₂; ⟨_, ASubLH.trans _ _ h₁ h₂⟩

theorem ASubL.refl (Γ : Ctx2) : ∀ x : ASig2, ASubL kl Γ x x
  | .ex ks s => by
      have hg : ∀ i (hi : i < ks.length), (ks ++ Γ)[i]? = some ks[i] := fun i hi => by
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      refine ⟨1, .ex Ty.var Tail2.var ?_ ?_ ?_⟩
      · intro i hi L hk
        exact Tail2.var_fits (by rw [hg i hi, hk])
      · exact fun i hi hr => ⟨_, hg i hi, hr, Nat.le_refl _⟩
      · rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact .refl

theorem SubL.sub {Γ : Ctx2} {a b : Sig2} (h : SubL kl Γ a b) : Sub2 Γ a b :=
  let ⟨n, h⟩ := h; ⟨n, h.sub⟩

theorem ASubL.sub {Γ : Ctx2} {x y : ASig2} (h : ASubL kl Γ x y) : ASub2 Γ x y :=
  let ⟨n, h⟩ := h; ⟨n, h.sub⟩

end RowModules
