import RowModules.JoinFlexWK
import RowModules.TargetScope
import RowModules.ElabSound2

/-!
# Elaboration builds well-kinded signatures and well-scoped terms (M1.2)

With the environment's signatures well-kinded (`CxWK`), every signature elaboration produces is
well-kinded (`elabS2_wk`), and every elaborated module has a well-kinded signature and a
well-scoped term (`elabM2_ws`): every type annotation in it, including every witness the
checker's solver contributed, mentions only type variables in scope. For closed programs
(`elab_ws`) the elaborated term mentions no free type variable at all.
-/

namespace RowModules

/-! ## Terms -/

theorem Tm.WS_wk {k : Nat} : ∀ (e : Tm) (c : Nat), e.WS k → (e.wk c).WS k
  | .var _, _, _ => trivial
  | .lit _, _, _ => trivial
  | .lam _ e, c, h => ⟨h.1, Tm.WS_wk e (c + 1) h.2⟩
  | .app f e, c, h => ⟨Tm.WS_wk f c h.1, Tm.WS_wk e c h.2⟩
  | .tlam _ e, c, h => Tm.WS_wk (k := _ + _) e c h
  | .tapp e _, c, h => ⟨Tm.WS_wk e c h.1, h.2⟩
  | .pack _ e _, c, h => ⟨h.1, Tm.WS_wk e c h.2.1, h.2.2⟩
  | .unpack _ e₁ e₂, c, h => ⟨Tm.WS_wk e₁ c h.1, Tm.WS_wk (k := _ + _) e₂ (c + 1) h.2⟩
  | .rnil, _, _ => trivial
  | .rcons _ e r, c, h => ⟨Tm.WS_wk e c h.1, Tm.WS_wk r c h.2⟩
  | .proj e _, c, h => Tm.WS_wk e c h

theorem FTy.WS_shift {k : Nat} (n : Nat) (a : FTy) (h : a.WS k) : (a.shift n).WS (k + n) :=
  FTy.WS_subst a (fun i hi => by simp only [Subst.shiftBy, Ty.toF, FTy.WS]; omega) h

theorem FTy.WS_fsubst : ∀ {k k' : Nat} {σ : FSubst} (a : FTy), (∀ i < k, (σ i).WS k') →
    a.WS k → (a.fsubst σ).WS k'
  | _, _, _, .var i, hσ, h => hσ i h
  | _, _, _, .int, _, _ => trivial
  | _, _, _, .base _, _, _ => trivial
  | _, _, _, .arr a b, hσ, h => ⟨FTy.WS_fsubst a hσ h.1, FTy.WS_fsubst b hσ h.2⟩
  | k, k', σ, .all n a, hσ, h => FTy.WS_fsubst (k := k + n) a (fun i hi => by
      simp only [FSubst.lift]
      by_cases hn : i < n
      · simp only [hn, ite_true, FTy.WS]; omega
      · simp only [hn, ite_false]; exact FTy.WS_shift n _ (hσ _ (by omega))) h
  | k, k', σ, .ex n a, hσ, h => FTy.WS_fsubst (k := k + n) a (fun i hi => by
      simp only [FSubst.lift]
      by_cases hn : i < n
      · simp only [hn, ite_true, FTy.WS]; omega
      · simp only [hn, ite_false]; exact FTy.WS_shift n _ (hσ _ (by omega))) h
  | _, _, _, .rnil, _, _ => trivial
  | _, _, _, .rcons _ a r, hσ, h => ⟨FTy.WS_fsubst a hσ h.1, FTy.WS_fsubst r hσ h.2⟩

theorem FSubst.lift_WS {k k' : Nat} {σ : FSubst} (hσ : ∀ i < k, (σ i).WS k') (n : Nat) :
    ∀ i < k + n, (σ.lift n i).WS (k' + n) := fun i hi => by
  simp only [FSubst.lift]
  by_cases hn : i < n
  · simp only [hn, ite_true, FTy.WS]; omega
  · simp only [hn, ite_false]; exact FTy.WS_shift n _ (hσ _ (by omega))

theorem Tm.WS_tsubst : ∀ {k k' : Nat} {σ : FSubst} (e : Tm), (∀ i < k, (σ i).WS k') →
    e.WS k → (e.tsubst σ).WS k'
  | _, _, _, .var _, _, _ => trivial
  | _, _, _, .lit _, _, _ => trivial
  | _, _, _, .lam a e, hσ, h => ⟨FTy.WS_fsubst a hσ h.1, Tm.WS_tsubst e hσ h.2⟩
  | _, _, _, .app f e, hσ, h => ⟨Tm.WS_tsubst f hσ h.1, Tm.WS_tsubst e hσ h.2⟩
  | _, _, _, .tlam n e, hσ, h => Tm.WS_tsubst e (FSubst.lift_WS hσ n) h
  | _, _, _, .tapp e ts, hσ, h => ⟨Tm.WS_tsubst e hσ h.1, fun t ht => by
      simp only [List.mem_map] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact FTy.WS_fsubst t₀ hσ (h.2 t₀ ht₀)⟩
  | _, _, _, .pack ts e b, hσ, h => ⟨fun t ht => by
      simp only [List.mem_map] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact FTy.WS_fsubst t₀ hσ (h.1 t₀ ht₀), Tm.WS_tsubst e hσ h.2.1, by
      simp only [List.length_map]
      exact FTy.WS_fsubst b (FSubst.lift_WS hσ ts.length) h.2.2⟩
  | _, _, _, .unpack n e₁ e₂, hσ, h =>
      ⟨Tm.WS_tsubst e₁ hσ h.1, Tm.WS_tsubst e₂ (FSubst.lift_WS hσ n) h.2⟩
  | _, _, _, .rnil, _, _ => trivial
  | _, _, _, .rcons _ e r, hσ, h => ⟨Tm.WS_tsubst e hσ h.1, Tm.WS_tsubst r hσ h.2⟩
  | _, _, _, .proj e _, hσ, h => Tm.WS_tsubst e hσ h

theorem Tm.WS_under {k : Nat} (a : Nat) {e : Tm} (h : e.WS k) : (e.under a).WS (k + a) :=
  Tm.WS_wk _ 0 (Tm.WS_tsubst e (fun i hi => by
    simp only [Subst.toF, Subst.shiftBy, Ty.toF, FTy.WS]; omega) h)

theorem repackId_ws {k n : Nat} {body : Tm} {R : FTy} (hb : body.WS (k + n)) (hR : R.WS (n + k)) :
    (repackId n body R).WS (k + n) := by
  refine ⟨fun t ht => ?_, hb, ?_⟩
  · simp only [idTs, List.map_map, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    simp only [Function.comp, Ty.toF, FTy.WS]; omega
  · simp only [idTs, List.length_map, List.length_range]
    exact FTy.WS_mono _ (by omega) (FTy.WS_shift_lift (n := n) (m := k) n R hR)

theorem repack1_ws {k a : Nat} {e body : Tm} {R : FTy} (he : e.WS k) (hb : body.WS (k + a))
    (hR : R.WS (a + k)) : (repack1 a e body R).WS k :=
  ⟨he, repackId_ws hb hR⟩

theorem repack2_ws {k a b : Nat} {e₁ e₂ body : Tm} {R : FTy} (h₁ : e₁.WS k) (h₂ : e₂.WS (k + a))
    (hb : body.WS (k + a + b)) (hR : R.WS (a + b + k)) : (repack2 a b e₁ e₂ body R).WS k := by
  refine ⟨h₁, h₂, ?_⟩
  show (repackId (a + b) body R).WS (k + a + b)
  rw [Nat.add_assoc]
  exact repackId_ws (by rw [← Nat.add_assoc]; exact hb) hR

theorem Tm.buildR_ws {k : Nat} {ovr : List (Label × Tm × Sig2)} {srcs : List (Tm × Row2)}
    (hs : ∀ p ∈ srcs, p.1.WS k) (ho : ∀ q ∈ ovr, q.2.1.WS k) :
    ∀ (R : Row2) (t : Tm), Tm.buildR ovr srcs R = some t → t.WS k
  | .nil, t, h => by simp only [Tm.buildR, Option.some.injEq] at h; subst h; trivial
  | .cons l c rest, t, h => by
      simp only [Tm.buildR] at h
      split at h
      · rename_i t₁ tr hf hr
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨?_, Tm.buildR_ws hs ho rest tr hr⟩
        cases hq : ovr.find? (fun x => decide (x.1 = l)) with
        | some q =>
            obtain ⟨l', t', c'⟩ := q
            simp only [hq] at hf
            split at hf
            · simp only [Option.some.injEq] at hf
              subst hf
              exact ho _ (List.mem_of_find?_eq_some hq)
            · cases hf
        | none =>
            simp only [hq] at hf
            obtain ⟨⟨y, r⟩, hm, hf2⟩ := List.exists_of_findSome?_eq_some hf
            split at hf2
            · rename_i q c' hac
              split at hf2
              · simp only [Option.some.injEq] at hf2
                rw [← hf2]
                exact Tm.WS_projs q (hs _ hm)
              · cases hf2
            · cases hf2
      · cases h
  | .tail (.var j), t, h => by
      simp only [Tm.buildR] at h
      obtain ⟨⟨y, r⟩, hm, hf⟩ := List.exists_of_findSome?_eq_some h
      split at hf
      · rename_i q j' hta
        split at hf
        · simp only [Option.some.injEq] at hf
          subst hf
          exact ⟨Tm.WS_projs q (hs _ hm), trivial⟩
        · cases hf
      · cases hf
  | .tail (.nest r), t, h => by
      simp only [Tm.buildR] at h
      obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨Tm.buildR_ws hs ho r t' ht', trivial⟩

theorem Tm.removePath2_ws {k : Nat} : ∀ (p : SPath) (s : Sig2) (y t : Tm) (s' : Sig2),
    y.WS k → Tm.removePath2 p s y = some (t, s') → t.WS k
  | [l], .str r, y, t, s', hy, h => by
      simp only [Tm.removePath2, Option.map_eq_some_iff] at h
      obtain ⟨t₀, ht₀, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Tm.buildR_ws (by simpa using hy) (by simp) _ _ ht₀
  | l :: k' :: p, .str r, y, t, s', hy, h => by
      simp only [Tm.removePath2] at h
      split at h
      · rename_i q c hac
        split at h
        · rename_i t₁ c' h₁
          have ht₁ := Tm.removePath2_ws (k' :: p) c _ t₁ c' (Tm.WS_projs q hy) h₁
          obtain ⟨t₀, ht₀, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Tm.buildR_ws (by simpa using hy) (by simpa using ht₁) _ _ ht₀
        · cases h
      · cases h
  | [], _, _, _, _, _, h | _ :: _, .val _, _, _, _, _, h | _ :: _, .typ _, _, _, _, _, h
  | _ :: _, .sig _, _, _, _, _, h | _ :: _, .rcomp _, _, _, _, _, h
  | _ :: _, .fct _ _ _, _, _, _, _, h => by simp [Tm.removePath2] at h

/-! ## Contexts and name resolution -/

/-- The environment's signatures are well-kinded in the context's kinds. -/
def EnvWK (Γ : Ctx2) (E : Env2) : Prop := ∀ e ∈ E, e.sig.WK Γ

def CxWK (C : Cx) : Prop := EnvWK C.kinds C.env

theorem CxWK.bind {C : Cx} (h : CxWK C) (ks : List Kind2) (ns : List (Option String)) :
    CxWK (C.bind ks ns) := by
  intro e he
  simp only [Cx.bind, Env2.shift, List.mem_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact Sig2.WK_rename (Ctx2.RenOk.shift C.kinds ks) _ (h e₀ he₀)

theorem CxWK.push {C : Cx} (h : CxWK C) {e : Entry2} (he : e.sig.WK C.kinds) :
    CxWK (C.push e) := by
  intro e' he'
  simp only [Cx.push, List.mem_cons] at he'
  rcases he' with rfl | he'
  · exact he
  · exact h e' he'

theorem walkPath2_wk {Γ : Ctx2} {k : Nat} :
    ∀ (p : SPath) (t : Tm) (s : Sig2) (t' : Tm) (s' : Sig2),
      t.WS k → s.WK Γ → walkPath2 p (t, s) = some (t', s') → t'.WS k ∧ s'.WK Γ
  | [], t, s, t', s', ht, hs, h => by
      simp only [walkPath2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨ht, hs⟩
  | l :: p, t, .str r, t', s', ht, hs, h => by
      simp only [walkPath2] at h
      split at h
      · rename_i q c hac
        exact walkPath2_wk p _ c t' s' (Tm.WS_projs q ht) (Row2.access_WK hs hac) h
      · cases h
  | _ :: _, _, .val _, _, _, _, _, h | _ :: _, _, .typ _, _, _, _, _, h
  | _ :: _, _, .sig _, _, _, _, _, h | _ :: _, _, .rcomp _, _, _, _, _, h
  | _ :: _, _, .fct _ _ _, _, _, _, _, h => by simp [walkPath2] at h

theorem Env2.find_wk {Γ : Ctx2} {k' : Nat} (x : String) :
    ∀ (E : Env2) (k : Nat) (t : Tm) (s : Sig2), EnvWK Γ E →
      E.find x k = some (t, s) → t.WS k' ∧ s.WK Γ
  | [], _, _, _, _, h => by simp [Env2.find] at h
  | e :: E, k, t, s, hE, h => by
      have hrec : Env2.find x E (k + 1) = some (t, s) → t.WS k' ∧ s.WK Γ := fun h' =>
        Env2.find_wk x E (k + 1) t s (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) h'
      have he := hE e List.mem_cons_self
      simp only [Env2.find] at h
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, he⟩
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i q c hac
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [hr] at he
            exact ⟨Tm.WS_projs q trivial, Row2.access_WK he hac⟩
          · exact hrec h
        · exact hrec h

theorem Env2.resolve_wk {Γ : Ctx2} {k : Nat} {E : Env2} {p : SPath} {t : Tm} {s : Sig2}
    (hE : EnvWK Γ E) (h : E.resolve p = some (t, s)) : t.WS k ∧ s.WK Γ := by
  cases p with
  | nil => simp [Env2.resolve] at h
  | cons x p =>
      simp only [Env2.resolve, Option.bind_eq_some_iff] at h
      obtain ⟨⟨t₀, s₀⟩, hf, h⟩ := h
      obtain ⟨h₁, h₂⟩ := Env2.find_wk (k' := k) x E 0 t₀ s₀ hE hf
      exact walkPath2_wk p t₀ s₀ t s h₁ h₂ h

/-! ## Core types and expressions -/

theorem elabTy2_wk {Γ : Ctx2} {E : Env2} (hE : EnvWK Γ E) :
    ∀ (T : TyE) (τ : Ty), elabTy2 E T = some τ → τ.WK Γ
  | .path p, τ, h => by
      simp only [elabTy2] at h
      split at h
      · rename_i t τ' hr
        cases h
        exact (Env2.resolve_wk (k := 0) hE hr).2
      · cases h
  | .int, τ, h => by simp only [elabTy2, Option.some.injEq] at h; subst h; trivial
  | .base _, τ, h => by simp only [elabTy2, Option.some.injEq] at h; subst h; trivial
  | .arr a b, τ, h => by
      cases ha : elabTy2 E a with
      | none => simp [elabTy2, ha] at h
      | some τa =>
        cases hb : elabTy2 E b with
        | none => simp [elabTy2, ha, hb] at h
        | some τb =>
          simp only [elabTy2, ha, hb] at h
          cases h
          exact ⟨elabTy2_wk hE a τa ha, elabTy2_wk hE b τb hb⟩

theorem elabE2_ws {Γ : Ctx2} :
    ∀ (E : Env2) (X : ExpE) (τ : Ty) (t : Tm), EnvWK Γ E → elabE2 E X = some (τ, t) →
      τ.WK Γ ∧ t.WS Γ.length
  | E, .lit _, τ, t, _, h => by
      simp only [elabE2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, trivial⟩
  | E, .path p, τ, t, hE, h => by
      simp only [elabE2] at h
      split at h
      · rename_i t' τ' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h₁, h₂⟩ := Env2.resolve_wk (k := Γ.length) hE hr
        exact ⟨h₂, h₁⟩
      · cases h
  | E, .lam x T e, τ, t, hE, h => by
      simp only [elabE2] at h
      split at h
      · rename_i τ₁ hT
        split at h
        · rename_i τ₂ b hb
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hτ₁ := elabTy2_wk hE T τ₁ hT
          have hE' : EnvWK Γ ({ name := some x, sig := .val τ₁ } :: E) := fun e he => by
            rcases List.mem_cons.mp he with rfl | he
            · exact hτ₁
            · exact hE e he
          obtain ⟨h₁, h₂⟩ := elabE2_ws _ e τ₂ b hE' hb
          exact ⟨⟨hτ₁, h₁⟩, Ty.WS_toF τ₁ hτ₁, h₂⟩
        · cases h
      · cases h
  | E, .app f a, τ, t, hE, h => by
      simp only [elabE2] at h
      split at h
      · rename_i τ₁ τ₂ tf τ₁' ta hf ha
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h₁, h₂⟩ := elabE2_ws E f _ tf hE hf
          obtain ⟨-, h₄⟩ := elabE2_ws E a _ ta hE ha
          exact ⟨h₁.2, h₂, h₄⟩
        · cases h
      · cases h

/-! ## Signatures -/

theorem closedRec_wk {Γ : Ctx2} {fs : List (Label × Sig2)} (h : ∀ p ∈ fs, p.2.WK Γ) :
    (closedRec fs).WK Γ :=
  Row2.WK_ofFlat h (fun _ hj => by cases hj)

theorem closedRec_one_wk {Γ : Ctx2} {l : Label} {s : Sig2} (h : s.WK Γ) :
    (closedRec [(l, s)]).WK Γ :=
  closedRec_wk (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h)

/-- A binary signature operation keeps well-kindedness, through the `do` blocks of `elabS2`. -/
theorem bin_wk {Γ : Ctx2} {op : ASig2 → ASig2 → Option ASig2}
    (hop : ∀ x y z, x.WK Γ → y.WK Γ → op x y = some z → z.WK Γ) {a b : Option ASig2}
    (ha : ∀ x, a = some x → x.WK Γ) (hb : ∀ y, b = some y → y.WK Γ) {z : ASig2}
    (h : (do op (← a) (← b)) = some z) : z.WK Γ := by
  cases a with
  | none => simp at h
  | some x =>
    cases b with
    | none => simp at h
    | some y => exact hop x y z (ha x rfl) (hb y rfl) h

mutual
  theorem elabS2_wk : ∀ (C : Cx) (S : SigE2) (x : ASig2), CxWK C → elabS2 C S = some x →
      x.WK C.kinds
    | C, .path p, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i t x' hr
          cases h
          exact (Env2.resolve_wk (k := 0) hC hr).2
        · cases h
    | C, .decls Ds tl, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks r hd
          have hw := elabDs2_wk C false [] .nil Ds _ hC trivial hd
          split at h
          · cases h; exact hw
          · rename_i ρ
            split at h
            · rename_i j hj
              split at h
              · rename_i hc
                cases h
                obtain ⟨hn, hl⟩ := hc
                obtain ⟨L', hL', -⟩ := Ctx2.lacksB_sound hl
                exact Row2.WK_ofFlat (Row2.WK_fields hw) (fun k hk => by cases hk; exact ⟨L', hL'⟩)
              · cases h
            · cases h
        · cases h
    | C, .fct rows X S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s hs
          have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
          have hsw := elabS2_wk _ S₁ _ hC₁ hs
          have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) hsw
          obtain ⟨x₀, hx₀, h⟩ := Option.bind_eq_some_iff.mp h
          have hxw := elabS2_wk _ S₂ _ hC₂ hx₀
          split at h
          · cases h
            simp only [Cx.push, Cx.bind] at hsw hxw
            show Sig2.WK _ (.fct _ _ _)
            simp only [List.nil_append]
            exact ⟨by rw [List.append_assoc]; exact hsw, by rw [List.append_assoc]; exact hxw⟩
          · cases h
        · cases h
    | C, .ext S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wk (fun _ _ _ hx hy hz => ASig2.ext_wk hx hy hz)
          (fun x hx => elabS2_wk C S₁ x hC hx) (fun y hy => elabS2_wk C S₂ y hC hy) h
    | C, .remove S p, x, hC, h => by
        simp only [elabS2] at h
        cases hS : elabS2 C S with
        | none => simp [hS] at h
        | some y =>
          simp only [hS, Option.bind_some] at h
          exact ASig2.remove_wk (elabS2_wk C S y hC hS) h
    | C, .diff S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wk (fun _ _ _ hx _ hz => ASig2.diff_wk hx hz)
          (fun x hx => elabS2_wk C S₁ x hC hx) (fun y hy => elabS2_wk C S₂ y hC hy) h
    | C, .over S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wk (fun _ _ _ hx hy hz => ASig2.override_wk hx hy hz)
          (fun x hx => elabS2_wk C S₁ x hC hx) (fun y hy => elabS2_wk C S₂ y hC hy) h
    | C, .join S₁ S₂, x, hC, h => by
        simp only [elabS2] at h
        exact bin_wk (fun _ _ _ hx hy hz => ASig2.joinB_wk hx hy hz)
          (fun x hx => elabS2_wk C S₁ x hC hx) (fun y hy => elabS2_wk C S₂ y hC hy) h
    | C, .with_ S Ds, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks r hS
          obtain ⟨⟨ks', s'⟩, hy, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ASig2.nf_wk _ _ (ASig2.close_wk
            (elabDs2_wk C true ks r Ds _ hC (elabS2_wk C S _ hC hS) hy) hz)
        · cases h
    | C, .whereRow S p S', x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s r hS hS'
          have hsw : s.WK (ks ++ C.kinds) := elabS2_wk C S _ hC hS
          have hrw : r.WK C.kinds := by
            have := elabS2_wk C S' _ hC hS'
            simpa [ASig2.WK, Sig2.WK] using this
          split at h
          · split at h
            · split at h
              · split at h
                · cases h
                  refine ASig2.nf_wk _ _ ?_
                  exact Sig2.WK_substK (rowAt_kok (Row2.WK_rename
                    (Ctx2.RenOk.shift C.kinds ks) r hrw)) s hsw
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
    | C, .whereType S p T, x, hC, h => by
        simp only [elabS2] at h
        split at h
        · rename_i ks s τ hS hT
          have hsw : s.WK (ks ++ C.kinds) := elabS2_wk C S _ hC hS
          have hτ := elabTy2_wk hC T τ hT
          split at h
          · split at h
            · exact ASig2.close_wk
                (Sig2.WK_substK (tyAt_kok (Ty.WK_rename (Ctx2.RenOk.shift C.kinds ks) τ hτ)) s hsw) h
            · cases h
          · cases h
        · cases h
  theorem elabD2_wk : ∀ (C : Cx) (D : DeclE2) (x : ASig2), CxWK C → elabD2 C D = some x →
      x.WK C.kinds
    | C, .val l T, x, hC, h => by
        simp only [elabD2] at h
        obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact closedRec_one_wk (elabTy2_wk hC T τ hτ)
    | C, .typ l, x, hC, h => by
        simp only [elabD2, Option.some.injEq] at h
        subst h
        exact closedRec_one_wk (s := .typ (.var 0)) rfl
    | C, .typEq l T, x, hC, h => by
        simp only [elabD2] at h
        obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp h
        exact closedRec_one_wk (elabTy2_wk hC T τ hτ)
    | C, .module l S, x, hC, h => by
        simp only [elabD2] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ks, s⟩ := y
        exact closedRec_one_wk (elabS2_wk C S _ hC hy)
    | C, .sig l S, x, hC, h => by
        simp only [elabD2] at h
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
        exact closedRec_one_wk (s := .sig y) (elabS2_wk C S _ hC hy)
    | C, .include S, x, hC, h => by
        simp only [elabD2] at h
        exact elabS2_wk C S x hC h
    | C, .rowAbs l L, x, hC, h => by
        simp only [elabD2, Option.some.injEq] at h
        subst h
        exact closedRec_one_wk (s := .rcomp (.tail (.var 0))) ⟨L.kind, rfl⟩
    | C, .rowEq l S, x, hC, h => by
        simp only [elabD2] at h
        split at h
        · rename_i r hS
          cases h
          have := elabS2_wk C S _ hC hS
          exact closedRec_one_wk (s := .rcomp r) (by simpa [ASig2.WK, Sig2.WK] using this)
        · cases h
  theorem elabDs2_wk : ∀ (C : Cx) (ovr : Bool) (ks : List Kind2) (cur : Row2) (Ds : Decls2)
      (x : ASig2), CxWK C → (Sig2.str cur).WK (ks ++ C.kinds) →
      elabDs2 C ovr ks cur Ds = some x → x.WK C.kinds
    | C, ovr, ks, cur, .nil, x, hC, hc, h => by
        simp only [elabDs2, Option.some.injEq] at h
        subst h; exact hc
    | C, ovr, ks, cur, .cons D Ds, x, hC, hc, h => by
        simp only [elabDs2] at h
        split at h
        · rename_i kd rD hD
          have hC' := (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hc
          have hdw := elabD2_wk _ D _ hC' hD
          simp only [Cx.push, Cx.bind] at hdw
          split at h
          · rename_i cur' hs
            have hcur := Row2.WK_rename (Ctx2.RenOk.shift (ks ++ C.kinds) kd) cur hc
            have h₁ := seqRow_wk (Γc := kd ++ ks ++ C.kinds)
              (by simpa [List.append_assoc] using hcur)
              (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using hdw) hs
            exact elabDs2_wk C ovr (kd ++ ks) cur' Ds x hC h₁ h
          · cases h
        · cases h
end


/-! ## Modules -/

theorem Tm.WS_eq {k k' : Nat} {e : Tm} (h : k = k') (he : e.WS k) : e.WS k' := h ▸ he
theorem FTy.WS_eq {k k' : Nat} {a : FTy} (h : k = k') (ha : a.WS k) : a.WS k' := h ▸ ha

theorem pack0_ws {k : Nat} {t : Tm} {T : FTy} (ht : t.WS k) (hT : T.WS k) :
    (Tm.pack [] t T).WS k :=
  ⟨fun _ h => by simp at h, ht, by simpa using hT⟩

/-- The repacking coercion is well-scoped. -/
theorem gcCoe_ws {Γ : Ctx2} {ks : List Kind2} {s : Sig2} {kt : Bool} (hs : s.WK (ks ++ Γ)) :
    (gcCoe kt ks s).WS Γ.length := by
  have hw' := witTys_WS (gc_witWKB (Γ := Γ) ks s kt)
  have hy : (s.subst (canon2 ks.length (gcOrder ks s kt))).WK
      (nfKinds ks (gcOrder ks s kt) ++ Γ) :=
    Sig2.WK_subst canon2_ok s hs
  have hs' := Sig2.WS_tr _ hy
  simp only [List.length_append] at hw' hs'
  refine ⟨ASig2.WS_tr (Γ := Γ) (.ex ks s) hs, trivial, ?_⟩
  show Tm.WS (Γ.length + ks.length) _
  rw [Nat.add_comm Γ.length]
  refine ⟨hw', by simp [Tm.WS], ?_⟩
  rw [Subst2.witTys_length]
  exact FTy.WS_mono _ (by omega) (FTy.WS_shift_lift (n := (nfKinds ks (gcOrder ks s kt)).length)
    (m := Γ.length) ks.length _ hs')

theorem finishM_ws {kt : Bool} {C : Cx} {ks : List Kind2} {s : Sig2} {e : Tm} {y : ASig2}
    {e' : Tm} (hs : s.WK (ks ++ C.kinds)) (he : e.WS C.kinds.length)
    (h : finishM kt C (.ex ks s) e = some (y, e')) : y.WK C.kinds ∧ e'.WS C.kinds.length := by
  simp only [finishM] at h
  split at h
  · rename_i ks' s' hc
    have hy := ASig2.close_wk hs hc
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, he⟩
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hy, gcCoe_ws hs, he⟩
      · cases h
  · cases h

mutual
  theorem elabM2_ws : ∀ (C : Cx) (M : ModE2) (x : ASig2) (e : Tm), CxWK C →
      elabM2 C M = some (x, e) → x.WK C.kinds ∧ e.WS C.kinds.length
    | C, .path p, x, e, hC, h => by
        simp only [elabM2, Option.map_eq_some_iff] at h
        obtain ⟨⟨t, s⟩, hr, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ht, hs⟩ := Env2.resolve_wk (k := C.kinds.length) hC hr
        exact ⟨hs, pack0_ws ht (Sig2.WS_tr s hs)⟩
    | C, .struct Bs, x, e, hC, h => by
        simp only [elabM2] at h
        obtain ⟨⟨⟨ks, s⟩, e₀⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hw, hew⟩ := elabBs2_ws C [] .nil _ Bs _ e₀ hC trivial
          (pack0_ws (t := .rnil) (T := .rnil) trivial trivial) hb
        exact finishM_ws hw hew h
    | C, .fct rows X S M, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s hS
          have hC₁ := hC.bind (rowKinds rows) (rows.map fun r => some r.1)
          have hsw := elabS2_wk _ S _ hC₁ hS
          have hC₂ := (hC₁.bind ks (anon ks.length)).push (e := { name := some X, sig := s }) hsw
          obtain ⟨⟨x₀, e₀⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hxw, hew⟩ := elabM2_ws _ M x₀ e₀ hC₂ hm
          split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Cx.push, Cx.bind] at hsw hxw hew
            have hf : (Sig2.fct (ks ++ rowKinds rows) s x₀).WK C.kinds :=
              ⟨by rw [List.append_assoc]; exact hsw, by rw [List.append_assoc]; exact hxw⟩
            refine ⟨by simpa [ASig2.WK] using hf, pack0_ws ?_ (Sig2.WS_tr _ hf)⟩
            have hl : (ks ++ (rowKinds rows ++ C.kinds)).length =
                C.kinds.length + (ks ++ rowKinds rows).length := by simp <;> omega
            exact ⟨FTy.WS_eq hl (Sig2.WS_tr s hsw), Tm.WS_eq hl hew⟩
          · cases h
        · cases h
    | C, .app P₁ P₂, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i t₁ ks s x₀ t₂ s₂ h₁ h₂
          obtain ⟨ht₁, hf⟩ := Env2.resolve_wk (k := C.kinds.length) hC h₁
          obtain ⟨ht₂, hs₂⟩ := Env2.resolve_wk (k := C.kinds.length) hC h₂
          split at h
          · rename_i ts rs hma
            split at h
            · rename_i hchk
              simp only [Bool.and_eq_true] at hchk
              have hw := hchk.1.1.2
              have hk := Subst2.inst_kok (ks' := []) (Γ := C.kinds) hw
              obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hsσ := Sig2.WK_substK hk s hf.1
              refine ⟨ASig2.WK_substK hk x₀ hf.2, ⟨ht₁, witTys_WS hw⟩,
                coe2_ws _ _ _ s₂ _ c hs₂ hsσ hc, ht₂⟩
            · cases h
          · cases h
        · cases h
    | C, .seal M S, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i x₀ e₀ y hm hS
          obtain ⟨hxw, hew⟩ := elabM2_ws C M x₀ e₀ hC hm
          have hyw := elabS2_wk C S y hC hS
          split at h
          · obtain ⟨c, hc, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hyw, coeA2_ws _ _ _ x₀ y c hxw hyw hc, hew⟩
          · cases h
        · cases h
    | C, .ext M₁ M₂, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          obtain ⟨hw₁, he₁⟩ := elabM2_ws C M₁ _ e₁ hC h₁
          obtain ⟨hw₂, he₂⟩ := elabM2_ws C M₂ _ e₂ hC h₂
          split at h
          · rename_i ks R hext
            have hR := ASig2.ext_wk hw₁ hw₂ hext
            split at h
            · rename_i hlen
              obtain ⟨body, hb, h⟩ := Option.map_eq_some_iff.mp h
              simp only [Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨hR, repack2_ws he₁ (Tm.WS_under _ he₂)
                (Tm.buildR_ws (by simp [Tm.WS]) (by simp) _ _ hb) ?_⟩
              have := Sig2.WS_tr (Γ := ks ++ C.kinds) (.str R) hR
              exact FTy.WS_eq (by simp <;> omega) this
            · cases h
          · cases h
        · cases h
    | C, .over M₁ M₂, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks₁ r₁ e₁ ks₂ r₂ e₂ h₁ h₂
          obtain ⟨hw₁, he₁⟩ := elabM2_ws C M₁ _ e₁ hC h₁
          obtain ⟨hw₂, he₂⟩ := elabM2_ws C M₂ _ e₂ hC h₂
          split at h
          · rename_i ks R hov
            have hR := ASig2.overrideWith_wk (fun ks s y hs hy => by
              simp only [Option.some.injEq] at hy; subst hy; exact hs) hw₁ hw₂ hov
            split at h
            · rename_i hlen
              obtain ⟨body, hb, h⟩ := Option.bind_eq_some_iff.mp h
              refine finishM_ws hR (repack2_ws he₁ (Tm.WS_under _ he₂)
                (Tm.buildR_ws (by simp [Tm.WS]) (by simp) _ _ hb) ?_) h
              have := Sig2.WS_tr (Γ := ks ++ C.kinds) (.str R) hR
              exact FTy.WS_eq (by simp <;> omega) this
            · cases h
          · cases h
        · cases h
    | C, .remove M p, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks s e₀ hm
          obtain ⟨hw, hew⟩ := elabM2_ws C M _ e₀ hC hm
          split at h
          · rename_i s' t s'' hs' ht
            split at h
            · have hs'w := Sig2.removePath_wk p s s' hw hs'
              refine finishM_ws hs'w (repack1_ws hew
                (Tm.removePath2_ws p s (.var 0) t s'' trivial ht) ?_) h
              exact FTy.WS_eq (by simp <;> omega) (Sig2.WS_tr s' hs'w)
            · cases h
          · cases h
        · cases h
    | C, .with_ M Bs, x, e, hC, h => by
        simp only [elabM2] at h
        split at h
        · rename_i ks r e₀ hm
          obtain ⟨hw, hew⟩ := elabM2_ws C M _ e₀ hC hm
          obtain ⟨⟨⟨ks', s'⟩, e₁⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨hw', hew'⟩ := elabBs2_ws C ks r e₀ Bs _ e₁ hC hw hew hb
          exact finishM_ws hw' hew' h
        · cases h
  theorem elabB2_ws : ∀ (C : Cx) (B : BindE2) (x : ASig2) (e : Tm), CxWK C →
      elabB2 C B = some (x, e) → x.WK C.kinds ∧ e.WS C.kinds.length
    | C, .val l E, x, e, hC, h => by
        simp only [elabB2, Option.map_eq_some_iff] at h
        obtain ⟨⟨τ, t⟩, hE, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hτ, ht⟩ := elabE2_ws C.env E τ t hC hE
        have hc := closedRec_one_wk (l := l) (s := .val τ) hτ
        exact ⟨hc, pack0_ws ⟨ht, trivial⟩ (Sig2.WS_tr _ hc)⟩
    | C, .typ l T, x, e, hC, h => by
        simp only [elabB2, Option.map_eq_some_iff] at h
        obtain ⟨τ, hT, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hτ := elabTy2_wk hC T τ hT
        have hc := closedRec_one_wk (l := l) (s := .typ τ) hτ
        exact ⟨hc, pack0_ws ⟨⟨Ty.WS_toF τ hτ, trivial⟩, trivial⟩ (Sig2.WS_tr _ hc)⟩
    | C, .module l M, x, e, hC, h => by
        simp only [elabB2] at h
        split at h
        · rename_i ks s e₀ hm
          split at h
          · cases h
          rename_i ha
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hw, hew⟩ := elabM2_ws C M _ e₀ hC hm
          have hc := closedRec_one_wk (Γ := ks ++ C.kinds) (l := l) hw
          refine ⟨hc, repack1_ws hew ⟨trivial, trivial⟩ ?_⟩
          exact FTy.WS_eq (by simp <;> omega) (Sig2.WS_tr _ hc)
        · cases h
    | C, .sig l S, x, e, hC, h => by
        simp only [elabB2, Option.map_eq_some_iff] at h
        obtain ⟨y, hS, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hy := elabS2_wk C S y hC hS
        have hc := closedRec_one_wk (l := l) (s := .sig y) hy
        exact ⟨hc, pack0_ws ⟨⟨ASig2.WS_tr y hy, trivial⟩, trivial⟩ (Sig2.WS_tr _ hc)⟩
    | C, .include M, x, e, hC, h => by
        simp only [elabB2] at h
        exact elabM2_ws C M x e hC h
    | C, .row l S, x, e, hC, h => by
        simp only [elabB2] at h
        split at h
        · rename_i r hS
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hr : r.WK C.kinds := by
            have := elabS2_wk C S _ hC hS
            simpa [ASig2.WK, Sig2.WK] using this
          have hc := closedRec_one_wk (l := l) (s := .rcomp r) hr
          exact ⟨hc, pack0_ws ⟨⟨Row2.WS_tr r hr, trivial⟩, trivial⟩ (Sig2.WS_tr _ hc)⟩
        · cases h
  theorem elabBs2_ws : ∀ (C : Cx) (ks : List Kind2) (cur : Row2) (e₀ : Tm) (Bs : Binds2)
      (x : ASig2) (e : Tm), CxWK C → (Sig2.str cur).WK (ks ++ C.kinds) → e₀.WS C.kinds.length →
      elabBs2 C ks cur e₀ Bs = some (x, e) → x.WK C.kinds ∧ e.WS C.kinds.length
    | C, ks, cur, e₀, .nil, x, e, hC, hc, he, h => by
        simp only [elabBs2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hc, he⟩
    | C, ks, cur, e₀, .cons B Bs, x, e, hC, hc, he, h => by
        simp only [elabBs2] at h
        split at h
        · rename_i kb rB eB hB
          have hC' := (hC.bind ks (anon ks.length)).push (e := { name := none, sig := .str cur }) hc
          obtain ⟨hbw, hbe⟩ := elabB2_ws _ B _ eB hC' hB
          simp only [Cx.push, Cx.bind] at hbw hbe
          split at h
          · rename_i R hs
            have hcur := Row2.WK_rename (Ctx2.RenOk.shift (ks ++ C.kinds) kb) cur hc
            have hR := seqRow_wk (Γc := kb ++ ks ++ C.kinds)
              (by simpa [List.append_assoc] using hcur)
              (by simpa [ASig2.WK, Sig2.WK, List.append_assoc] using hbw) hs
            split at h
            · rename_i body hb
              refine elabBs2_ws C (kb ++ ks) R _ Bs x e hC hR ?_ h
              refine repack2_ws he (Tm.WS_eq (by simp <;> omega) hbe)
                (Tm.buildR_ws (by simp [Tm.WS]) (by simp) _ _ hb) ?_
              exact FTy.WS_eq (by simp <;> omega) (Sig2.WS_tr (Γ := kb ++ ks ++ C.kinds) (.str R) hR)
            · cases h
          · cases h
        · cases h
end

/-- **Kinding in the target (M1.2).** A closed program elaborates to a term with no free type
variable: every annotation, including every witness the checker's solver contributed, is in
scope; and its signature is well-kinded. -/
theorem elab_ws {f : Nat} {M : ModE2} {x : ASig2} {e : Tm} (h : elabM2 ⟨[], [], [], f⟩ M = some (x, e)) :
    x.WK [] ∧ e.WS 0 :=
  elabM2_ws _ M x e (fun _ he => by simp at he) h


end RowModules
