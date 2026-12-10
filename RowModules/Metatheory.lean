import RowModules.NormalForm

/-!
# General metatheory of signature subtyping (step 5a)

For **all** signatures of the kind-Ω fragment (functors and `[= Ξ]` components included):

* `Sub.subst`: subtyping is stable under substitution;
* `Sub.trans`: subtyping is transitive;
* `Sub.inj`: `Σα ≤ Σβ` for a well-formed `Σ` forces `α = β` on the free variables of `Σ`
  (no core subtyping, so every type position is an equation, also contravariant ones).

The first-order versions in `Matching`/`NormalForm` are special cases. Recursion is on the
structural size of signatures, which substitution preserves.
-/

namespace RowModules

/-! ## Size -/

mutual
  def Sig.size : Sig → Nat
    | .val _ => 1
    | .typ _ => 1
    | .sig x => x.size + 1
    | .str r => r.size + 1
    | .fct _ s x => s.size + x.size + 1
  def ASig.size : ASig → Nat
    | .ex _ s => s.size + 1
  def Fields.size : Fields → Nat
    | .nil => 0
    | .cons _ s r => s.size + r.size + 1
end

mutual
  theorem Sig.size_subst (σ : Subst) : ∀ s : Sig, (s.subst σ).size = s.size
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig.subst, Sig.size, ASig.size_subst σ x]
    | .str r => by simp [Sig.subst, Sig.size, Fields.size_subst σ r]
    | .fct n s x => by
        simp [Sig.subst, Sig.size, Sig.size_subst (σ.lift n) s, ASig.size_subst (σ.lift n) x]
  theorem ASig.size_subst (σ : Subst) : ∀ x : ASig, (x.subst σ).size = x.size
    | .ex n s => by simp [ASig.subst, ASig.size, Sig.size_subst (σ.lift n) s]
  theorem Fields.size_subst (σ : Subst) : ∀ r : Fields, (r.subst σ).size = r.size
    | .nil => rfl
    | .cons l s r => by simp [Fields.subst, Fields.size, Sig.size_subst σ s, Fields.size_subst σ r]
end

theorem Fields.size_lookup {l : Label} {s : Sig} : ∀ {r : Fields}, r.lookup l = some s → s.size < r.size
  | .nil, h => by simp [Fields.lookup] at h
  | .cons k t r, h => by
      simp only [Fields.lookup] at h
      split at h
      · cases h; simp [Fields.size]; omega
      · have := Fields.size_lookup h; simp [Fields.size]; omega

/-! ## Inversion -/

theorem Sub.inv_sig {s : Sig} {y : ASig} (h : Sub s (.sig y)) :
    ∃ x, s = .sig x ∧ ASub x y ∧ ASub y x := by
  cases h with
  | sig h₁ h₂ => exact ⟨_, rfl, h₁, h₂⟩

theorem Sub.inv_fct {s : Sig} {m : Nat} {s' : Sig} {x' : ASig} (h : Sub s (.fct m s' x')) :
    ∃ n t x ts, s = .fct n t x ∧ Sub s' (t.subst (Subst.inst n m ts)) ∧
      ASub (x.subst (Subst.inst n m ts)) x' := by
  cases h with
  | fct ts h₁ h₂ => exact ⟨_, _, _, ts, rfl, h₁, h₂⟩

theorem ASub.inv {n m : Nat} {s s' : Sig} (h : ASub (.ex n s) (.ex m s')) :
    ∃ ts, Sub s (s'.subst (Subst.inst m n ts)) := by
  cases h with
  | ex ts h => exact ⟨ts, h⟩

/-! ## Commuting substitutions past binders -/

theorem Ty.shift_subst_inst (n m : Nat) (ts : Nat → Ty) : ∀ t : Ty,
    (t.shift n).subst (Subst.inst n m ts) = t.shift m
  | .var j => by simp [Ty.shift, Ty.rename, Ty.subst, Subst.inst]; omega
  | .int => rfl
  | .base _ => rfl
  | .arr a b => by
      have ha := Ty.shift_subst_inst n m ts a
      have hb := Ty.shift_subst_inst n m ts b
      simp only [Ty.shift] at ha hb ⊢
      simp [Ty.rename, Ty.subst, ha, hb]

/-- Substituting under a binder, then instantiating it, equals instantiating, then
substituting. -/
theorem Subst.lift_inst (u : Subst) (n m : Nat) (ts : Nat → Ty) (i : Nat) :
    (u.lift n).comp (Subst.inst n m fun j => (ts j).subst (u.lift m)) i =
      (Subst.inst n m ts).comp (u.lift m) i := by
  simp only [Subst.comp, Subst.lift, Subst.inst]
  by_cases h : i < n
  · simp [h, Ty.subst, Subst.inst]
  · simp only [h, ite_false, Ty.subst]
    rw [Ty.shift_subst_inst]
    simp [Subst.lift, show ¬ (i - n + m < m) by omega, show i - n + m - m = i - n by omega]

theorem Subst.inst_comp (k m n : Nat) (ts₂ ts₁ : Nat → Ty) (i : Nat) :
    (Subst.inst k m ts₂).comp (Subst.inst m n ts₁) i =
      Subst.inst k n (fun j => (ts₂ j).subst (Subst.inst m n ts₁)) i := by
  simp only [Subst.comp, Subst.inst]
  split
  · rfl
  · simp [Ty.subst, Subst.inst]; omega

theorem Sig.subst_lift_inst (u : Subst) (n m : Nat) (ts : Nat → Ty) (s : Sig) :
    (s.subst (u.lift n)).subst (Subst.inst n m fun j => (ts j).subst (u.lift m)) =
      (s.subst (Subst.inst n m ts)).subst (u.lift m) := by
  rw [Sig.subst_comp, Sig.subst_comp, Sig.subst_ext (Subst.lift_inst u n m ts)]

theorem ASig.subst_lift_inst (u : Subst) (n m : Nat) (ts : Nat → Ty) (x : ASig) :
    (x.subst (u.lift n)).subst (Subst.inst n m fun j => (ts j).subst (u.lift m)) =
      (x.subst (Subst.inst n m ts)).subst (u.lift m) := by
  rw [ASig.subst_comp, ASig.subst_comp, ASig.subst_ext (Subst.lift_inst u n m ts)]

/-! ## Stability under substitution -/

mutual
  theorem Sub.subst : ∀ (a b : Sig) (u : Subst), Sub a b → Sub (a.subst u) (b.subst u)
    | a, .val _, u, h => by rw [Sub.inv_val h]; exact .val
    | a, .typ _, u, h => by rw [Sub.inv_typ h]; exact .typ
    | a, .str r', u, h => by
        obtain ⟨r, ha, g⟩ := Sub.inv_str h
        rw [ha]; exact .str (FSub.subst r r' u g)
    | a, .sig y, u, h => by
        obtain ⟨x, ha, h₁, h₂⟩ := Sub.inv_sig h
        rw [ha]; exact .sig (ASub.subst x y u h₁) (ASub.subst y x u h₂)
    | a, .fct m s' x', u, h => by
        obtain ⟨n, s, x, ts, ha, h₁, h₂⟩ := Sub.inv_fct h
        rw [ha]; refine .fct (fun j => (ts j).subst (u.lift m)) ?_ ?_
        · rw [Sig.subst_lift_inst]; exact Sub.subst s' _ (u.lift m) h₁
        · rw [ASig.subst_lift_inst]; exact ASub.subst _ x' (u.lift m) h₂
  termination_by a b => a.size + b.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega
  theorem ASub.subst : ∀ (x y : ASig) (u : Subst), ASub x y → ASub (x.subst u) (y.subst u)
    | .ex n s, .ex m s', u, h => by
        obtain ⟨ts, h⟩ := ASub.inv h
        refine .ex (fun j => (ts j).subst (u.lift n)) ?_
        rw [Sig.subst_lift_inst]; exact Sub.subst s _ (u.lift n) h
  termination_by x y => x.size + y.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [ASig.size, Sig.size_subst]
    all_goals omega
  theorem FSub.subst : ∀ (r r' : Fields) (u : Subst), FSub r r' → FSub (r.subst u) (r'.subst u)
    | _, .nil, _, _ => .nil
    | r, .cons l t rest, u, h => by
        obtain ⟨s, hs, hst⟩ := FSub.inv h (Fields.head_mem _ _ _)
        have := Fields.size_lookup hs
        exact .cons (by rw [Fields.lookup_subst, hs]; rfl) (Sub.subst s t u hst)
          (FSub.subst r rest u h.tail)
  termination_by r r' => r.size + r'.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Fields.size]
    all_goals omega
end

/-! ## Transitivity -/

mutual
  theorem Sub.trans : ∀ (a b c : Sig), Sub a b → Sub b c → Sub a c
    | a, b, .val _, h₁, h₂ => by rw [Sub.inv_val h₂] at h₁; rw [Sub.inv_val h₁]; exact .val
    | a, b, .typ _, h₁, h₂ => by rw [Sub.inv_typ h₂] at h₁; rw [Sub.inv_typ h₁]; exact .typ
    | a, b, .str rc, h₁, h₂ => by
        obtain ⟨rb, hb, g₂⟩ := Sub.inv_str h₂
        rw [hb] at h₁
        obtain ⟨ra, ha, g₁⟩ := Sub.inv_str h₁
        rw [ha]; exact .str (FSub.trans ra rb rc g₁ g₂)
    | a, b, .sig z, h₁, h₂ => by
        obtain ⟨y, hb, k₁, k₂⟩ := Sub.inv_sig h₂
        rw [hb] at h₁
        obtain ⟨x, ha, j₁, j₂⟩ := Sub.inv_sig h₁
        rw [ha]; exact .sig (ASub.trans x y z j₁ k₁) (ASub.trans z y x k₂ j₂)
    | a, b, .fct k s'' x'', h₁, h₂ => by
        obtain ⟨m, s', x', ts₂, hb, d₂, c₂⟩ := Sub.inv_fct h₂
        rw [hb] at h₁
        obtain ⟨n, s, x, ts₁, ha, d₁, c₁⟩ := Sub.inv_fct h₁
        rw [ha]; refine .fct (fun j => (ts₁ j).subst (Subst.inst m k ts₂)) ?_ ?_
        · have e := Sub.subst s' (s.subst (Subst.inst n m ts₁)) (Subst.inst m k ts₂) d₁
          rw [Sig.subst_comp, Sig.subst_ext (Subst.inst_comp n m k ts₁ ts₂)] at e
          exact Sub.trans s'' _ _ d₂ e
        · have e := ASub.subst _ x' (Subst.inst m k ts₂) c₁
          rw [ASig.subst_comp, ASig.subst_ext (Subst.inst_comp n m k ts₁ ts₂)] at e
          exact ASub.trans _ _ x'' e c₂
  termination_by a b c => a.size + b.size + c.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Sig.size, ASig.size, Sig.size_subst, ASig.size_subst]
    all_goals omega
  theorem ASub.trans : ∀ (x y z : ASig), ASub x y → ASub y z → ASub x z
    | .ex n s, .ex m s', .ex k s'', h₁, h₂ => by
        obtain ⟨ts₁, d₁⟩ := ASub.inv h₁
        obtain ⟨ts₂, d₂⟩ := ASub.inv h₂
        refine .ex (fun j => (ts₂ j).subst (Subst.inst m n ts₁)) ?_
        have e := Sub.subst s' _ (Subst.inst m n ts₁) d₂
        rw [Sig.subst_comp, Sig.subst_ext (Subst.inst_comp k m n ts₂ ts₁)] at e
        exact Sub.trans s _ _ d₁ e
  termination_by x y z => x.size + y.size + z.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [ASig.size, Sig.size_subst]
    all_goals omega
  theorem FSub.trans : ∀ (ra rb rc : Fields), FSub ra rb → FSub rb rc → FSub ra rc
    | _, _, .nil, _, _ => .nil
    | ra, rb, .cons l t rest, g₁, g₂ => by
        obtain ⟨y, hy, hyt⟩ := FSub.inv g₂ (Fields.head_mem _ _ _)
        obtain ⟨x, hx, hxy⟩ := FSub.inv g₁ (Fields.mem_of_lookup hy)
        have := Fields.size_lookup hx
        have := Fields.size_lookup hy
        exact .cons hx (Sub.trans x y t hxy hyt) (FSub.trans ra rb rest g₁ g₂.tail)
  termination_by ra rb rc => ra.size + rb.size + rc.size
  decreasing_by
    all_goals simp_wf
    all_goals (try subst_vars)
    all_goals simp only [Fields.size]
    all_goals omega
end

/-! ## Injectivity: `Σα ≤ Σβ` forces `α = β` on `fv Σ` -/

theorem Ty.shift_inj {k : Nat} : ∀ {t t' : Ty}, t.shift k = t'.shift k → t = t'
  | .var i, .var j, h => by simp [Ty.shift, Ty.rename] at h; rw [h]
  | .int, .int, _ => rfl
  | .base a, .base b, h => by simp [Ty.shift, Ty.rename] at h; rw [h]
  | .arr a b, .arr a' b', h => by
      simp only [Ty.shift, Ty.rename, Ty.arr.injEq] at h
      rw [Ty.shift_inj (k := k) h.1, Ty.shift_inj (k := k) h.2]
  | .var _, .int, h | .var _, .base _, h | .var _, .arr _ _, h
  | .int, .var _, h | .int, .base _, h | .int, .arr _ _, h
  | .base _, .var _, h | .base _, .int, h | .base _, .arr _ _, h
  | .arr _ _, .var _, h | .arr _ _, .int, h | .arr _ _, .base _, h => by
      simp [Ty.shift, Ty.rename] at h

/-- Free variables of a binder body, seen from outside. -/
theorem mem_fv_binder {n j : Nat} {l : List Nat} :
    j ∈ l.filterMap (fun i => if i < n then none else some (i - n)) ↔ j + n ∈ l := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, e⟩
    split at e
    · cases e
    · cases e; rwa [show i - n + n = i by omega]
  · intro h; exact ⟨j + n, h, by simp⟩

/-- Under a binder of arity `k`: if `lift α k` and `lift β k ; inst k k us` agree at `j + k`,
then `α` and `β` agree at `j`. -/
theorem lift_agree {α β : Subst} {k j : Nat} {us : Nat → Ty}
    (h : (α.lift k (j + k)) = (β.lift k (j + k)).subst (Subst.inst k k us)) : α j = β j := by
  simp only [Subst.lift, show ¬ (j + k < k) by omega, ite_false, Nat.add_sub_cancel] at h
  rw [Ty.shift_subst_inst] at h
  exact Ty.shift_inj h

mutual
  theorem Sub.inj : ∀ (s : Sig) (α β : Subst), s.WF → Sub (s.subst α) (s.subst β) →
      ∀ i ∈ s.fv, α i = β i
    | .val a, α, β, _, h, i, hi => by
        simp only [Sig.subst] at h
        have e := Sub.inv_val h; simp only [Sig.val.injEq] at e
        exact (Ty.eq_on_fv e.symm i hi).symm
    | .typ a, α, β, _, h, i, hi => by
        simp only [Sig.subst] at h
        have e := Sub.inv_typ h; simp only [Sig.typ.injEq] at e
        exact (Ty.eq_on_fv e.symm i hi).symm
    | .str r, α, β, w, h, i, hi => by
        simp only [Sig.subst] at h
        have g : FSub (r.subst α) (r.subst β) := by cases h; assumption
        exact Fields.inj r r w.1 (fun _ h => h) w.2 α β g i hi
    | .sig x, α, β, w, h, i, hi => by
        simp only [Sig.subst] at h
        obtain ⟨_, e, h₁, _⟩ := Sub.inv_sig h
        simp only [Sig.sig.injEq] at e; subst e
        exact ASub.inj x α β w h₁ i hi
    | .fct n a y, α, β, w, h, i, hi => by
        simp only [Sig.subst] at h
        obtain ⟨_, _, _, ts, e, d, c⟩ := Sub.inv_fct h
        simp only [Sig.fct.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        simp only [Sig.fv] at hi
        rw [mem_fv_binder, List.mem_append] at hi
        rw [Sig.subst_comp] at d
        rw [ASig.subst_comp] at c
        rcases hi with hi | hi
        · have := Sub.inj a (β.lift n) ((α.lift n).comp (Subst.inst n n ts)) w.1 d (i + n) hi
          exact (lift_agree (α := β) (β := α) (k := n) (us := ts) this).symm
        · have := ASub.inj y ((α.lift n).comp (Subst.inst n n ts)) (β.lift n) w.2 c (i + n) hi
          exact (lift_agree (α := β) (β := α) (k := n) (us := ts) this.symm).symm
  theorem ASub.inj : ∀ (x : ASig) (α β : Subst), x.WF → ASub (x.subst α) (x.subst β) →
      ∀ i ∈ x.fv, α i = β i
    | .ex k s, α, β, w, h, i, hi => by
        simp only [ASig.subst] at h
        obtain ⟨us, h⟩ := ASub.inv h
        rw [Sig.subst_comp] at h
        simp only [ASig.fv] at hi
        rw [mem_fv_binder] at hi
        have := Sub.inj s (α.lift k) ((β.lift k).comp (Subst.inst k k us)) w h (i + k) hi
        exact lift_agree this
  /-- Row version, for a sub-row `r` of a well-formed row `r₀`. -/
  theorem Fields.inj : ∀ (r r₀ : Fields), r₀.labels.Nodup → (∀ e ∈ r.toList, e ∈ r₀.toList) →
      r.WF → ∀ (α β : Subst), FSub (r₀.subst α) (r₀.subst β) → ∀ i ∈ r.fv, α i = β i
    | .nil, _, _, _, _, _, _, _, i, hi => by simp [Fields.fv] at hi
    | .cons l t rest, r₀, nd, sub, w, α, β, g, i, hi => by
        simp only [Fields.fv, List.mem_append] at hi
        rcases hi with hi | hi
        · have hm := sub (l, t) (Fields.head_mem _ _ _)
          obtain ⟨y, hy, hyt⟩ := FSub.inv g (Fields.mem_toList_subst' hm)
          rw [Fields.lookup_subst, Fields.lookup_of_mem nd hm] at hy
          cases hy
          exact Sub.inj t α β w.1 hyt i hi
        · exact Fields.inj rest r₀ nd (fun e he => sub e (by simp [Fields.toList, he])) w.2 α β g i hi
end

end RowModules
