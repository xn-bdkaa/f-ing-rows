import RowModules.MatchGenSound

/-!
# Completeness of matching into arbitrary targets (step 5e.4; M1)

`ASig.matchG_complete`: if `∃k.Σ ≤ ∃n.Σ'` (both well-formed), `matchG` succeeds.

The proof follows the generation while building a global solution `ρ` from the derivation:
whenever the generator allocates flexible slots for a binder, the derivation's witnesses for
that binder, translated to global variables (`fwd`), become their values. The solution
* keeps rigid variables fixed and respects every scope (`Sol`), so unification succeeds (it is
  complete for such solutions) and the escape check passes (the most general solution mentions
  only what `ρ` mentions);
* solves every generated equation, because reading back (`back`) is injective on in-scope
  variables.
-/

namespace RowModules

/-! ## Contexts: forward map and ordering -/

/-- Local de Bruijn indices under `ctx` to global variables. -/
def fwd : Ctx → Subst
  | [] => fun j => .var (outerId j)
  | (b, a) :: ctx => fun j => if j < a then .var (slotId (b + j)) else fwd ctx (j - a)

/-- Inner frames come after outer ones. -/
def FramesOrd : Ctx → Prop
  | [] => True
  | (b, _) :: ctx => (∀ fr ∈ ctx, fr.1 + fr.2 ≤ b) ∧ FramesOrd ctx

theorem inScope_odd (ctx : Ctx) {g : Nat} (h : g % 2 = 1) : inScope ctx g = true := by
  simp [inScope, h]

theorem inScope_cons {b a : Nat} {ctx : Ctx} {g : Nat} (h : inScope ctx g = true) :
    inScope ((b, a) :: ctx) g = true := by
  simp only [inScope, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h ⊢
  rcases h with h | ⟨he, j, hj⟩
  · exact .inl h
  · right; refine ⟨he, ?_⟩
    simp only [Ctx.idx]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨j + a, by rw [hj]; rfl⟩

theorem inScope_below {ctx : Ctx} {B g : Nat} (hf : FramesBelow ctx B) (h : inScope ctx g = true) :
    g % 2 = 1 ∨ g / 2 < B := by
  simp only [inScope, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with h | ⟨_, j, hj⟩
  · exact .inl h
  · obtain ⟨fr, hfr, h1, h2⟩ := Ctx.idx_frame hj
    have := hf fr hfr; exact .inr (by omega)

theorem fwd_scope : ∀ (ctx : Ctx) (j : Nat), ∀ g ∈ (fwd ctx j).fv, inScope ctx g = true
  | [], j, g, h => by simp [fwd, Ty.fv] at h; subst h; exact inScope_odd _ (by simp [outerId])
  | (b, a) :: ctx, j, g, h => by
      simp only [fwd] at h
      split at h
      · rename_i hj
        simp [Ty.fv] at h; subst h
        simp only [inScope, Ctx.idx, slotId]
        have : b ≤ b + j ∧ b + j < b + a := ⟨by omega, by omega⟩
        simp [this, show 2 * (b + j) / 2 = b + j by omega]
      · exact inScope_cons (fwd_scope ctx _ g h)

theorem FramesOrd.below {b a : Nat} {ctx : Ctx} (h : FramesOrd ((b, a) :: ctx)) : FramesBelow ctx b :=
  h.1

theorem back_fwd : ∀ (ctx : Ctx), FramesOrd ctx → ∀ j, (fwd ctx j).subst (back ctx) = .var j
  | [], _, j => by
      simp only [fwd, Ty.subst, back, outerId, Ctx.depth, show (2 * j + 1) % 2 = 1 by omega,
        show (2 * j + 1) / 2 = j by omega, ite_true, List.map_nil, List.sum_nil, Nat.add_zero]
  | (b, a) :: ctx, ho, j => by
      simp only [fwd]
      by_cases hj : j < a
      · simp only [hj, ite_true, Ty.subst, back, slotId, Ctx.idx]
        have : b ≤ b + j ∧ b + j < b + a := ⟨by omega, by omega⟩
        simp [show (2 * (b + j)) % 2 = 0 by omega, show 2 * (b + j) / 2 = b + j by omega, this]
      · simp only [hj, ite_false]
        rw [subst_back_push fun g hg => inScope_below ho.below (fwd_scope ctx _ g hg),
          back_fwd ctx ho.2]
        simp [Ty.shift, Ty.rename]; omega

theorem fwd_outer : ∀ (ctx : Ctx) (d : Nat), fwd ctx (d + Ctx.depth ctx) = .var (outerId d)
  | [], d => by simp [fwd, Ctx.depth]
  | (b, a) :: ctx, d => by
      simp only [fwd, Ctx.depth_cons, show ¬ (d + (a + Ctx.depth ctx) < a) by omega, ite_false,
        show d + (a + Ctx.depth ctx) - a = d + Ctx.depth ctx by omega]
      exact fwd_outer ctx d

theorem fwd_idx : ∀ (ctx : Ctx) {k j : Nat}, Ctx.idx ctx k = some j → fwd ctx j = .var (slotId k)
  | [], _, _, h => by simp [Ctx.idx] at h
  | (b, a) :: ctx, k, j, h => by
      simp only [Ctx.idx] at h
      split at h
      · rename_i hk
        simp only [Option.some.injEq] at h; subst h
        simp [fwd, show k - b < a by omega, show b + (k - b) = k by omega]
      · obtain ⟨j', h', rfl⟩ := Option.map_eq_some_iff.mp h
        simp only [fwd, show ¬ (j' + a < a) by omega, ite_false, Nat.add_sub_cancel]
        exact fwd_idx ctx h'

theorem fwd_back (ctx : Ctx) {g : Nat} (h : inScope ctx g = true) : (back ctx g).subst (fwd ctx) = .var g := by
  simp only [inScope, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with h | ⟨he, j, hj⟩
  · simp only [back, h, ite_true, Ty.subst]
    rw [fwd_outer]; simp [outerId]; omega
  · simp only [back, show ¬ (g % 2 = 1) by omega, ite_false, hj, Ty.subst]
    rw [fwd_idx ctx hj]; simp [slotId]; omega

theorem back_fwd_ty {ctx : Ctx} (ho : FramesOrd ctx) (u : Ty) :
    (u.subst (fwd ctx)).subst (back ctx) = u := by
  rw [Ty.subst_comp]
  conv => rhs; rw [← Ty.subst_var u]
  exact Ty.subst_ext (σ := (fwd ctx).comp (back ctx)) (τ := Ty.var) (fun j => back_fwd ctx ho j) u

/-- Reading back is injective on in-scope terms. -/
theorem back_inj {ctx : Ctx} {u v : Ty} (hu : ∀ g ∈ u.fv, inScope ctx g = true)
    (hv : ∀ g ∈ v.fv, inScope ctx g = true) (h : u.subst (back ctx) = v.subst (back ctx)) : u = v := by
  have k : ∀ w : Ty, (∀ g ∈ w.fv, inScope ctx g = true) → (w.subst (back ctx)).subst (fwd ctx) = w := by
    intro w hw
    rw [Ty.subst_comp]
    conv => rhs; rw [← Ty.subst_var w]
    exact Ty.subst_ext_fv fun g hg => fwd_back ctx (hw g hg)
  rw [← k u hu, ← k v hv, h]

/-! ## Invariants of the construction -/

/-- Environments mention in-scope variables, or flexible ones whose scope is in scope. -/
def EnvOK (ctx : Ctx) (st : GSt) (env : Subst) : Prop :=
  ∀ i, ∀ g ∈ (env i).fv, inScope ctx g = true ∨
    ∃ c, (g, c) ∈ st.flex ∧ ∀ j, inScope c j = true → inScope ctx j = true

/-- In-scope variables are rigid. -/
def ConstsRigid (ctx : Ctx) (st : GSt) : Prop := ∀ g, inScope ctx g = true → st.isFlex g = false

/-- Equations mention only variables allocated so far. -/
def EqsOld (st : GSt) : Prop := ∀ e ∈ st.eqs, ∀ g, g ∈ e.1.fv ∨ g ∈ e.2.fv → g % 2 = 1 ∨ g / 2 < st.next

/-- The solution under construction. -/
structure Sol (st : GSt) (ρ : Subst) : Prop where
  rigid : ∀ g, st.isFlex g = false → ρ g = .var g
  scope : ∀ p ∈ st.flex, ∀ j ∈ (ρ p.1).fv, inScope p.2 j = true
  sound : Unifies ρ st.eqs

def Agree (B : Nat) (ρ ρ' : Subst) : Prop := ∀ g, g % 2 = 1 ∨ g / 2 < B → ρ' g = ρ g

theorem Agree.trans {B B' : Nat} {ρ₁ ρ₂ ρ₃ : Subst} (h₁ : Agree B ρ₁ ρ₂) (h₂ : Agree B' ρ₂ ρ₃)
    (hB : B ≤ B') : Agree B ρ₁ ρ₃ := fun g hg => by
  rw [h₂ g (hg.elim .inl fun h => .inr (by omega)), h₁ g hg]

theorem Agree.refl (B : Nat) (ρ : Subst) : Agree B ρ ρ := fun _ _ => rfl

theorem Sol.mono {st : GSt} {ρ : Subst} (s : Sol st ρ) (w : StWF st) : Mono ρ := by
  intro g j hj
  cases hf : st.isFlex g
  · rw [s.rigid g hf] at hj; simp [Ty.fv] at hj; exact .inl hj
  · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp hf
    have hin := s.scope _ hc j hj
    obtain ⟨ge, _, gfr⟩ := w _ hc
    simp only [inScope, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      Option.isSome_iff_exists] at hin
    rcases hin with hin | ⟨_, j', hj'⟩
    · exact .inr (.inl hin)
    · obtain ⟨fr, hfr, h1, h2⟩ := Ctx.idx_frame hj'
      have := gfr fr hfr
      exact .inr (.inr ⟨ge, by omega⟩)

theorem EnvOK.fresh {ctx : Ctx} {st : GSt} {env : Subst} (h : EnvOK ctx st env) (w : StWF st)
    (hf : FramesBelow ctx st.next) : Fresh st.next env := by
  intro i g hg
  rcases h i g hg with h | ⟨c, hc, _⟩
  · exact inScope_below hf h
  · have := (w _ hc).2.1; exact .inr (by omega)

theorem EnvOK.scope {ctx : Ctx} {st : GSt} {env ρ : Subst} (h : EnvOK ctx st env)
    (cr : ConstsRigid ctx st) (s : Sol st ρ) (t : Ty) :
    ∀ j ∈ ((t.subst env).subst ρ).fv, inScope ctx j = true := by
  intro j hj
  rw [Ty.subst_comp, Ty.fv_subst'] at hj
  obtain ⟨i, _, hj⟩ := List.mem_flatMap.mp hj
  simp only [Subst.comp] at hj
  rw [Ty.fv_subst'] at hj
  obtain ⟨g, hg, hj⟩ := List.mem_flatMap.mp hj
  rcases h i g hg with h | ⟨c, hc, hsub⟩
  · rw [s.rigid g (cr g h)] at hj; simp [Ty.fv] at hj; subst hj; exact h
  · exact hsub j (s.scope _ hc j hj)

theorem EnvOK.ext {ctx : Ctx} {st st' : GSt} {env : Subst} (h : EnvOK ctx st env) (x : Ext st st') :
    EnvOK ctx st' env := fun i g hg =>
  (h i g hg).elim .inl fun ⟨c, hc, hs⟩ => .inr ⟨c, x.2.2.2 _ hc, hs⟩

theorem EnvOK.push {ctx : Ctx} {st : GSt} {env : Subst} (h : EnvOK ctx st env) (b a : Nat) :
    EnvOK ((b, a) :: ctx) st env := fun i g hg =>
  (h i g hg).elim (fun h => .inl (inScope_cons h)) fun ⟨c, hc, hs⟩ => .inr ⟨c, hc, fun j hj => inScope_cons (hs j hj)⟩

theorem ConstsRigid.ext {ctx : Ctx} {st st' : GSt} (h : ConstsRigid ctx st) (w : StWF st)
    (hf : FramesBelow ctx st.next) (x : Ext st st') : ConstsRigid ctx st' := by
  intro g hg
  cases e : st'.isFlex g
  · rfl
  · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp e
    rcases x.2.2.1 _ hc with h' | ⟨h1, h2, _⟩
    · have := h g hg; rw [GSt.isFlex_iff.mpr ⟨c, h'⟩] at this; cases this
    · rcases inScope_below hf hg with h3 | h3
      · simp at h2; omega
      · simp at h1; omega

/-- Agreeing solutions give the same read-back on fresh environments. -/
theorem L_agree {B : Nat} {ctx : Ctx} {env ρ ρ' : Subst} (hf : Fresh B env) (ha : Agree B ρ ρ') (i : Nat) :
    L ctx env ρ' i = L ctx env ρ i := by
  simp only [L]
  rw [Ty.subst_ext_fv fun g hg => ha g (hf i g hg)]

theorem Unifies.agree {B : Nat} {E : List Eqn} {ρ ρ' : Subst} (h : Unifies ρ E)
    (ho : ∀ e ∈ E, ∀ g, g ∈ e.1.fv ∨ g ∈ e.2.fv → g % 2 = 1 ∨ g / 2 < B) (ha : Agree B ρ ρ') :
    Unifies ρ' E := by
  intro e he
  rw [Ty.subst_ext_fv (τ := ρ) fun g hg => ha g (ho e he g (.inl hg)),
    Ty.subst_ext_fv (σ := ρ') (τ := ρ) fun g hg => ha g (ho e he g (.inr hg))]
  exact h e he

/-! ## Solving the equation of a value or type component -/

theorem eq_solved {ctx : Ctx} {st : GSt} {es et ρ : Subst} {a b : Ty} (hs : EnvOK ctx st es)
    (ht : EnvOK ctx st et) (cr : ConstsRigid ctx st) (s : Sol st ρ)
    (h : a.subst (L ctx es ρ) = b.subst (L ctx et ρ)) : (a.subst es).subst ρ = (b.subst et).subst ρ := by
  rw [subst_L, subst_L] at h
  exact back_inj (hs.scope cr s a) (ht.scope cr s b) h

theorem fresh_eq {B : Nat} {es et : Subst} (fs : Fresh B es) (ft : Fresh B et) (a b : Ty) :
    ∀ g, g ∈ (a.subst es).fv ∨ g ∈ (b.subst et).fv → g % 2 = 1 ∨ g / 2 < B := by
  intro g hg
  rcases hg with hg | hg
  · rw [Ty.fv_subst'] at hg; obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg; exact fs i g hg
  · rw [Ty.fv_subst'] at hg; obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg; exact ft i g hg

/-- Adding a solved, fresh equation keeps everything. -/
theorem addEq_ok {st : GSt} {es et ρ : Subst} {a b : Ty} (s : Sol st ρ) (eo : EqsOld st)
    (fs : Fresh st.next es) (ft : Fresh st.next et) (h : (a.subst es).subst ρ = (b.subst et).subst ρ) :
    Sol (st.addEq (a.subst es, b.subst et)) ρ ∧ EqsOld (st.addEq (a.subst es, b.subst et)) := by
  refine ⟨⟨s.rigid, s.scope, fun e he => ?_⟩, fun e he => ?_⟩
  · simp only [GSt.addEq, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact s.sound e he
  · simp only [GSt.addEq, List.mem_cons] at he
    rcases he with rfl | he
    · exact fresh_eq fs ft a b
    · exact eo e he

/-! ## Updating the solution at new flexible slots -/

def upd (ρ : Subst) (base n : Nat) (vals : Nat → Ty) : Subst := fun g =>
  if g % 2 = 0 ∧ base ≤ g / 2 ∧ g / 2 < base + n then vals (g / 2 - base) else ρ g

theorem upd_old {ρ : Subst} {base n : Nat} {vals : Nat → Ty} : Agree base ρ (upd ρ base n vals) := by
  intro g hg; simp only [upd]; split
  · omega
  · rfl

theorem upd_new {ρ : Subst} {base n : Nat} {vals : Nat → Ty} (j : Nat) (hj : j < n) :
    upd ρ base n vals (slotId (base + j)) = vals j := by
  simp [upd, slotId, show 2 * (base + j) / 2 = base + j by omega, hj]

/-- Allocating constants and flexible witnesses for a binder, with the witnesses' values. -/
theorem alloc_ok {st : GSt} {ρ : Subst} {ctx : Ctx} {m n : Nat} (vals : Nat → Ty)
    (s : Sol st ρ) (w : StWF st) (eo : EqsOld st) (hf : FramesBelow ctx st.next)
    (hv : ∀ j, j < n → ∀ g ∈ (vals j).fv, inScope ((st.next, m) :: ctx) g = true) :
    Sol ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) (upd ρ (st.next + m) n vals) ∧
    EqsOld ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) ∧
    Agree st.next ρ (upd ρ (st.next + m) n vals) := by
  have ag : Agree st.next ρ (upd ρ (st.next + m) n vals) :=
    fun g hg => upd_old g (hg.elim .inl fun h => .inr (by omega))
  refine ⟨⟨fun g hg => ?_, fun p hp => ?_, ?_⟩, fun e he => ?_, ag⟩
  · -- rigid
    have hnot : ¬ (g % 2 = 0 ∧ st.next + m ≤ g / 2 ∧ g / 2 < st.next + m + n) := by
      rintro ⟨h1, h2, h3⟩
      have : ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).isFlex g = true := by
        apply GSt.isFlex_iff.mpr
        refine ⟨(st.next, m) :: ctx, ?_⟩
        simp only [GSt.allocFlex, GSt.alloc, List.mem_append, List.mem_map, List.mem_range]
        exact .inl ⟨g / 2 - (st.next + m), by omega, by simp [slotId]; omega⟩
      rw [hg] at this; cases this
    simp only [upd, hnot, ite_false]
    apply s.rigid
    cases e : st.isFlex g
    · rfl
    · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp e
      have : ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).isFlex g = true :=
        GSt.isFlex_iff.mpr ⟨c, by simp [GSt.allocFlex, GSt.alloc, hc]⟩
      rw [hg] at this; cases this
  · -- scope
    simp only [GSt.allocFlex, GSt.alloc, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩ | hp
    · intro x hx
      simp only at hx ⊢
      rw [upd_new j hj] at hx
      exact hv j hj x hx
    · intro x hx
      have := (w _ hp).2.1
      rw [ag p.1 (.inr (by omega))] at hx
      exact s.scope p hp x hx
  · -- sound
    exact Unifies.agree s.sound eo ag
  · have := eo e he; intro g hg; have := this g hg; simp [GSt.allocFlex, GSt.alloc]; omega

/-! ## Pushing frames -/

theorem inScope_cons_inv {b a : Nat} {ctx : Ctx} {g : Nat} (h : inScope ((b, a) :: ctx) g = true) :
    (g % 2 = 0 ∧ b ≤ g / 2 ∧ g / 2 < b + a) ∨ inScope ctx g = true := by
  simp only [inScope, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h ⊢
  rcases h with h | ⟨he, j, hj⟩
  · exact .inr (.inl h)
  · simp only [Ctx.idx] at hj
    split at hj
    · rename_i hk; exact .inl ⟨he, hk⟩
    · obtain ⟨j', h', _⟩ := Option.map_eq_some_iff.mp hj
      exact .inr (.inr ⟨he, j', h'⟩)

theorem ConstsRigid.push {ctx : Ctx} {st : GSt} (h : ConstsRigid ctx st) (w : StWF st) (m : Nat) :
    ConstsRigid ((st.next, m) :: ctx) (st.alloc m) := by
  intro g hg
  rcases inScope_cons_inv hg with ⟨he, h1, _⟩ | hg
  · cases e : (st.alloc m).isFlex g
    · rfl
    · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp e
      have := (w _ hc).2.1; omega
  · exact h g hg

theorem EnvOK.extend_const {ctx : Ctx} {st : GSt} {env : Subst} (h : EnvOK ctx st env) (b n : Nat) :
    EnvOK ((b, n) :: ctx) st (extendEnv n b env) := by
  intro i g hg
  simp only [extendEnv] at hg
  split at hg
  · rename_i hi
    simp [Ty.fv] at hg; subst hg
    left
    simp only [inScope, Ctx.idx, slotId]
    have : b ≤ b + i ∧ b + i < b + n := ⟨by omega, by omega⟩
    simp [this, show 2 * (b + i) / 2 = b + i by omega]
  · exact h.push b n _ g hg

theorem EnvOK.extend_flex {ctx : Ctx} {st : GSt} {env : Subst} (h : EnvOK ctx st env) (b m n : Nat) :
    EnvOK ((b, m) :: ctx) ((st.alloc m).allocFlex n ((b, m) :: ctx)) (extendEnv n (st.next + m) env) := by
  intro i g hg
  simp only [extendEnv] at hg
  split at hg
  · rename_i hi
    simp [Ty.fv] at hg; subst hg
    right
    refine ⟨(b, m) :: ctx, ?_, fun _ h => h⟩
    simp only [GSt.allocFlex, GSt.alloc, List.mem_append, List.mem_map, List.mem_range]
    exact .inl ⟨i, hi, rfl⟩
  · rcases h _ g hg with h | ⟨c, hc, hs⟩
    · exact .inl (inScope_cons h)
    · exact .inr ⟨c, by simp [GSt.allocFlex, GSt.alloc, hc], fun j hj => inScope_cons (hs j hj)⟩

theorem StWF.alloc {st : GSt} (w : StWF st) (m : Nat) : StWF (st.alloc m) :=
  w.of_ext (GSt.ext_alloc st m)

theorem EqsOld.alloc {st : GSt} (e : EqsOld st) (m : Nat) : EqsOld (st.alloc m) := by
  intro x hx g hg; have := e x hx g hg; simp [GSt.alloc]; omega

theorem EqsOld.mono {st : GSt} (e : EqsOld st) {B : Nat} (hB : st.next ≤ B) :
    ∀ x ∈ st.eqs, ∀ g, g ∈ x.1.fv ∨ g ∈ x.2.fv → g % 2 = 1 ∨ g / 2 < B := by
  intro x hx g hg; have := e x hx g hg; omega

theorem Sol.alloc {st : GSt} {ρ : Subst} (s : Sol st ρ) (m : Nat) : Sol (st.alloc m) ρ :=
  ⟨s.rigid, s.scope, s.sound⟩

theorem FramesBelow.push {ctx : Ctx} {B m : Nat} (h : FramesBelow ctx B) {B' : Nat} (hB : B + m ≤ B') :
    FramesBelow ((B, m) :: ctx) B' := by
  intro fr hfr; simp only [List.mem_cons] at hfr
  rcases hfr with rfl | hfr
  · simp; omega
  · have := h fr hfr; omega

theorem FramesBelow.mono {ctx : Ctx} {B B' : Nat} (h : FramesBelow ctx B) (hB : B ≤ B') :
    FramesBelow ctx B' := fun fr hfr => by have := h fr hfr; omega

theorem constants_rigid' {st : GSt} {ρ : Subst} (s : Sol st ρ) (w : StWF st) (m : Nat) :
    ∀ i, i < m → ρ (slotId (st.next + i)) = .var (slotId (st.next + i)) := by
  intro i _
  apply s.rigid
  cases e : st.isFlex (slotId (st.next + i))
  · rfl
  · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp e
    have := (w _ hc).2.1; simp [slotId] at this; omega

/-! ## Completeness of the structural equations -/

mutual
  theorem gStructS_complete : ∀ (es et : Subst) (x y : Sig) (st : GSt) (ρ : Subst) (ctx : Ctx),
      FramesOrd ctx → FramesBelow ctx st.next → EnvOK ctx st es → EnvOK ctx st et →
      ConstsRigid ctx st → StWF st → EqsOld st → Sol st ρ →
      x.subst (L ctx es ρ) = y.subst (L ctx et ρ) →
      ∃ st', gStructS es et x y st = some st' ∧ Sol st' ρ ∧ EqsOld st'
    | es, et, .val a, y, st, ρ, ctx, _, hf, hs, ht, cr, w, eo, so, h => by
        cases y with
        | val b =>
            simp only [Sig.subst, Sig.val.injEq] at h
            obtain ⟨s', e'⟩ := addEq_ok so eo (hs.fresh w hf) (ht.fresh w hf) (eq_solved hs ht cr so h)
            exact ⟨_, rfl, s', e'⟩
        | _ => simp [Sig.subst] at h
    | es, et, .typ a, y, st, ρ, ctx, _, hf, hs, ht, cr, w, eo, so, h => by
        cases y with
        | typ b =>
            simp only [Sig.subst, Sig.typ.injEq] at h
            obtain ⟨s', e'⟩ := addEq_ok so eo (hs.fresh w hf) (ht.fresh w hf) (eq_solved hs ht cr so h)
            exact ⟨_, rfl, s', e'⟩
        | _ => simp [Sig.subst] at h
    | es, et, .sig x, y, st, ρ, ctx, ho, hf, hs, ht, cr, w, eo, so, h => by
        cases y with
        | sig y =>
            simp only [Sig.subst, Sig.sig.injEq] at h
            obtain ⟨st', h', s', e'⟩ := gStructA_complete es et x y st ρ ctx ho hf hs ht cr w eo so h
            exact ⟨st', by simp [gStructS, h'], s', e'⟩
        | _ => simp [Sig.subst] at h
    | es, et, .str r, y, st, ρ, ctx, ho, hf, hs, ht, cr, w, eo, so, h => by
        cases y with
        | str r' =>
            simp only [Sig.subst, Sig.str.injEq] at h
            obtain ⟨st', h', s', e'⟩ := gStructF_complete es et r r' st ρ ctx ho hf hs ht cr w eo so h
            exact ⟨st', by simp [gStructS, h'], s', e'⟩
        | _ => simp [Sig.subst] at h
    | es, et, .fct n a x, y, st, ρ, ctx, ho, hf, hs, ht, cr, w, eo, so, h => by
        cases y with
        | fct m b y =>
            simp only [Sig.subst, Sig.fct.injEq] at h
            obtain ⟨rfl, h₁, h₂⟩ := h
            have mo := so.mono w
            have hrig := constants_rigid' so w n
            rw [← Sig.subst_ext (push_const (ctx := ctx) (hs.fresh w hf) mo hrig),
              ← Sig.subst_ext (push_const (ctx := ctx) (ht.fresh w hf) mo hrig)] at h₁
            rw [← ASig.subst_ext (push_const (ctx := ctx) (hs.fresh w hf) mo hrig),
              ← ASig.subst_ext (push_const (ctx := ctx) (ht.fresh w hf) mo hrig)] at h₂
            have ho' : FramesOrd ((st.next, n) :: ctx) := ⟨hf, ho⟩
            have hf' : FramesBelow ((st.next, n) :: ctx) (st.alloc n).next := hf.push (by simp [GSt.alloc])
            obtain ⟨st₁, k₁, s₁, e₁⟩ := gStructS_complete _ _ a b (st.alloc n) ρ _ ho' hf'
              (hs.extend_const _ n) (ht.extend_const _ n) (cr.push w n) (w.alloc n) (eo.alloc n)
              (so.alloc n) h₁
            have x₁ := gStructS_ext _ _ a b _ _ k₁
            obtain ⟨st₂, k₂, s₂, e₂⟩ := gStructA_complete _ _ x y st₁ ρ _ ho' (hf'.mono x₁.1)
              (EnvOK.ext (st := st.alloc n) (hs.extend_const _ n) x₁)
              (EnvOK.ext (st := st.alloc n) (ht.extend_const _ n) x₁)
              ((cr.push w n).ext (w.alloc n) hf' x₁) ((w.alloc n).of_ext x₁) e₁ s₁ h₂
            exact ⟨st₂, by simp [gStructS, k₁, k₂], s₂, e₂⟩
        | _ => simp [Sig.subst] at h
  theorem gStructA_complete : ∀ (es et : Subst) (x y : ASig) (st : GSt) (ρ : Subst) (ctx : Ctx),
      FramesOrd ctx → FramesBelow ctx st.next → EnvOK ctx st es → EnvOK ctx st et →
      ConstsRigid ctx st → StWF st → EqsOld st → Sol st ρ →
      x.subst (L ctx es ρ) = y.subst (L ctx et ρ) →
      ∃ st', gStructA es et x y st = some st' ∧ Sol st' ρ ∧ EqsOld st'
    | es, et, .ex n X, .ex m Y, st, ρ, ctx, ho, hf, hs, ht, cr, w, eo, so, h => by
        simp only [ASig.subst, ASig.ex.injEq] at h
        obtain ⟨rfl, h⟩ := h
        have mo := so.mono w
        have hrig := constants_rigid' so w n
        rw [← Sig.subst_ext (push_const (ctx := ctx) (hs.fresh w hf) mo hrig),
          ← Sig.subst_ext (push_const (ctx := ctx) (ht.fresh w hf) mo hrig)] at h
        obtain ⟨st₁, k₁, s₁, e₁⟩ := gStructS_complete _ _ X Y (st.alloc n) ρ ((st.next, n) :: ctx)
          (show FramesOrd ((st.next, n) :: ctx) from ⟨hf, ho⟩)
          (hf.push (by simp [GSt.alloc])) (hs.extend_const _ n) (ht.extend_const _ n) (cr.push w n)
          (w.alloc n) (eo.alloc n) (so.alloc n) h
        exact ⟨st₁, by simp [gStructA, k₁], s₁, e₁⟩
  theorem gStructF_complete : ∀ (es et : Subst) (r r' : Fields) (st : GSt) (ρ : Subst) (ctx : Ctx),
      FramesOrd ctx → FramesBelow ctx st.next → EnvOK ctx st es → EnvOK ctx st et →
      ConstsRigid ctx st → StWF st → EqsOld st → Sol st ρ →
      r.subst (L ctx es ρ) = r'.subst (L ctx et ρ) →
      ∃ st', gStructF es et r r' st = some st' ∧ Sol st' ρ ∧ EqsOld st'
    | _, _, .nil, .nil, st, _, _, _, _, _, _, _, _, eo, so, _ => ⟨st, rfl, so, eo⟩
    | es, et, .cons l s r, .cons l' s' r', st, ρ, ctx, ho, hf, hs, ht, cr, w, eo, so, h => by
        simp only [Fields.subst, Fields.cons.injEq] at h
        obtain ⟨rfl, h₁, h₂⟩ := h
        obtain ⟨st₁, k₁, s₁, e₁⟩ := gStructS_complete es et s s' st ρ ctx ho hf hs ht cr w eo so h₁
        have x₁ := gStructS_ext _ _ s s' _ _ k₁
        obtain ⟨st₂, k₂, s₂, e₂⟩ := gStructF_complete es et r r' st₁ ρ ctx ho (hf.mono x₁.1)
          (hs.ext x₁) (ht.ext x₁) (cr.ext w hf x₁) (w.of_ext x₁) e₁ s₁ h₂
        exact ⟨st₂, by simp [gStructF, k₁, k₂], s₂, e₂⟩
    | _, _, .nil, .cons _ _ _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, .cons _ _ _, .nil, _, _, _, _, _, _, _, _, _, _, _, h => by simp [Fields.subst] at h
end

/-! ## Completeness of the subtyping equations -/

theorem vals_scope (ctx : Ctx) (ts : Nat → Ty) :
    ∀ j, ∀ g ∈ ((ts j).subst (fwd ctx)).fv, inScope ctx g = true := by
  intro j g hg
  rw [Ty.fv_subst'] at hg
  obtain ⟨i, _, hg⟩ := List.mem_flatMap.mp hg
  exact fwd_scope ctx i g hg

/-- After allocating constants and witnesses for a binder: the read-back environments. -/
theorem binder_readback {ctx : Ctx} {st : GSt} {ρ : Subst} {es et : Subst} {m n : Nat}
    (ts : Nat → Ty) (ho : FramesOrd ctx) (hf : FramesBelow ctx st.next) (w : StWF st)
    (so : Sol st ρ) (fes : Fresh st.next es) (fet : Fresh st.next et)
    (s₁ : Sol ((st.alloc m).allocFlex n ((st.next, m) :: ctx))
      (upd ρ (st.next + m) n fun j => (ts j).subst (fwd ((st.next, m) :: ctx))))
    (ag : Agree st.next ρ (upd ρ (st.next + m) n fun j => (ts j).subst (fwd ((st.next, m) :: ctx)))) :
    (∀ i, L ((st.next, m) :: ctx) (extendEnv m st.next et)
        (upd ρ (st.next + m) n fun j => (ts j).subst (fwd ((st.next, m) :: ctx))) i =
      (L ctx et ρ).lift m i) ∧
    (∀ i, L ((st.next, m) :: ctx) (extendEnv n (st.next + m) es)
        (upd ρ (st.next + m) n fun j => (ts j).subst (fwd ((st.next, m) :: ctx))) i =
      ((L ctx es ρ).lift n).comp (Subst.inst n m ts) i) := by
  have w₁ : StWF ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) :=
    w.of_ext ((GSt.ext_alloc st m).trans
      (GSt.ext_allocFlex _ n _ (hf.push (by simp [GSt.alloc]))))
  have mo := s₁.mono w₁
  have hrig : ∀ i, i < m → (upd ρ (st.next + m) n fun j => (ts j).subst (fwd ((st.next, m) :: ctx)))
      (slotId (st.next + i)) = .var (slotId (st.next + i)) := by
    intro i hi
    rw [upd_old _ (.inr (by simp [slotId]; omega))]
    exact constants_rigid' so w m i hi
  have ho' : FramesOrd ((st.next, m) :: ctx) := ⟨hf, ho⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [push_const fet mo hrig]
    exact Subst.lift_ext (L_agree fet ag) m i
  · rw [push_flex fes mo i]
    simp only [Subst.comp]
    rw [Subst.lift_ext (L_agree fes ag) n i]
    apply Ty.subst_ext; intro j
    simp only [Subst.inst]
    split
    · rename_i hj
      simp only [tsOf]
      rw [upd_new j hj, back_fwd_ty ho']
    · rfl

mutual
  theorem gSub_complete : ∀ (ctx : Ctx) (es et : Subst) (s t : Sig) (st : GSt) (ρ : Subst),
      FramesOrd ctx → FramesBelow ctx st.next → EnvOK ctx st es → EnvOK ctx st et →
      ConstsRigid ctx st → StWF st → EqsOld st → Sol st ρ → s.WF → t.WF →
      Sub (s.subst (L ctx es ρ)) (t.subst (L ctx et ρ)) →
      ∃ st' ρ', gSub ctx es et s t st = some st' ∧ Sol st' ρ' ∧ EqsOld st' ∧ Agree st.next ρ ρ'
    | ctx, es, et, .val a, .val b, st, ρ, _, hf, hs, ht, cr, w, eo, so, _, _, h => by
        simp only [Sig.subst] at h
        have e := Sub.inv_val h; simp only [Sig.val.injEq] at e
        obtain ⟨s', e'⟩ := addEq_ok so eo (hs.fresh w hf) (ht.fresh w hf) (eq_solved hs ht cr so e)
        exact ⟨_, ρ, by simp [gSub], s', e', Agree.refl _ _⟩
    | ctx, es, et, .typ a, .typ b, st, ρ, _, hf, hs, ht, cr, w, eo, so, _, _, h => by
        simp only [Sig.subst] at h
        have e := Sub.inv_typ h; simp only [Sig.typ.injEq] at e
        obtain ⟨s', e'⟩ := addEq_ok so eo (hs.fresh w hf) (ht.fresh w hf) (eq_solved hs ht cr so e)
        exact ⟨_, ρ, by simp [gSub], s', e', Agree.refl _ _⟩
    | ctx, es, et, .str r, .str r', st, ρ, ho, hf, hs, ht, cr, w, eo, so, ws, wt, h => by
        simp only [Sig.subst] at h
        have g : FSub (r.subst (L ctx es ρ)) (r'.subst (L ctx et ρ)) := by cases h; assumption
        obtain ⟨st', ρ', k, s', e', ag⟩ :=
          gFields_complete ctx es et r r' st ρ ho hf hs ht cr w eo so ws wt g
        exact ⟨st', ρ', by simp [gSub, k], s', e', ag⟩
    | ctx, es, et, .sig x, .sig y, st, ρ, ho, hf, hs, ht, cr, w, eo, so, ws, wt, h => by
        simp only [Sig.subst] at h
        obtain ⟨_, e, h₁, h₂⟩ := Sub.inv_sig h
        simp only [Sig.sig.injEq] at e; subst e
        have en := ASig.nf_unique (ASig.WF_subst _ x ws) (ASig.WF_subst _ y wt) h₁ h₂
        rw [ASig.nf_subst, ASig.nf_subst] at en
        obtain ⟨st', k, s', e'⟩ := gStructA_complete es et x.nf y.nf st ρ ctx ho hf hs ht cr w eo so en
        exact ⟨st', ρ, by simp [gSub, k], s', e', Agree.refl _ _⟩
    | ctx, es, et, .fct n a x, .fct m b y, st, ρ, ho, hf, hs, ht, cr, w, eo, so, ws, wt, h => by
        simp only [Sig.subst] at h
        obtain ⟨_, _, _, ts, e, d, c⟩ := Sub.inv_fct h
        simp only [Sig.fct.injEq] at e; obtain ⟨rfl, rfl, rfl⟩ := e
        have fes := hs.fresh w hf
        have fet := ht.fresh w hf
        obtain ⟨s₁, e₁, ag₁⟩ := alloc_ok (ctx := ctx) (m := m) (n := n)
          (fun j => (ts j).subst (fwd ((st.next, m) :: ctx))) so w eo hf
          (fun j _ g hg => vals_scope _ ts j g hg)
        obtain ⟨Lt₁, Ls₁⟩ := binder_readback (es := es) (et := et) ts ho hf w so fes fet s₁ ag₁
        rw [Sig.subst_comp, ← Sig.subst_ext Ls₁, ← Sig.subst_ext Lt₁] at d
        rw [ASig.subst_comp, ← ASig.subst_ext Ls₁, ← ASig.subst_ext Lt₁] at c
        -- the state after allocation
        have x₀ : Ext st ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) :=
          (GSt.ext_alloc st m).trans (GSt.ext_allocFlex _ n _ (hf.push (by simp [GSt.alloc])))
        have w₁ := w.of_ext x₀
        have ho' : FramesOrd ((st.next, m) :: ctx) := ⟨hf, ho⟩
        have hf₁ : FramesBelow ((st.next, m) :: ctx) ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).next :=
          hf.push (by simp [GSt.allocFlex, GSt.alloc])
        have het : EnvOK ((st.next, m) :: ctx) ((st.alloc m).allocFlex n ((st.next, m) :: ctx))
            (extendEnv m st.next et) := (ht.extend_const st.next m).ext x₀
        have hea : EnvOK ((st.next, m) :: ctx) ((st.alloc m).allocFlex n ((st.next, m) :: ctx))
            (extendEnv n (st.next + m) es) := hs.extend_flex st.next m n
        have cr₁ : ConstsRigid ((st.next, m) :: ctx) ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) :=
          (cr.push w m).ext (w.alloc m) (hf.push (by simp [GSt.alloc]))
            (GSt.ext_allocFlex _ n _ (hf.push (by simp [GSt.alloc])))
        obtain ⟨st₂, ρ₂, k₂, s₂, e₂, ag₂⟩ := gSub_complete _ _ _ b a _ _ ho' hf₁ het hea cr₁ w₁ e₁ s₁
          wt.1 ws.1 d
        have x₂ := gSub_ext _ _ _ b a _ _ hf₁ k₂
        have fea := hea.fresh w₁ hf₁
        have fet' := het.fresh w₁ hf₁
        rw [ASig.subst_ext (fun i => (L_agree fea ag₂ i).symm),
          ASig.subst_ext (fun i => (L_agree fet' ag₂ i).symm)] at c
        obtain ⟨st₃, ρ₃, k₃, s₃, e₃, ag₃⟩ := gASub_complete _ _ _ x y st₂ ρ₂ ho' (hf₁.mono x₂.1)
          (hea.ext x₂) (het.ext x₂) (cr₁.ext w₁ hf₁ x₂) (w₁.of_ext x₂) e₂ s₂ ws.2 wt.2 c
        refine ⟨st₃, ρ₃, by rw [gSub]; simp only [k₂, Option.bind_some, k₃], s₃, e₃, ?_⟩
        exact (ag₁.trans ag₂ x₀.1).trans ag₃ (Nat.le_trans x₀.1 x₂.1)
    | _, _, _, .val _, .typ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .val _, .sig _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .val _, .str _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .val _, .fct _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .typ _, .val _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .typ _, .sig _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .typ _, .str _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .typ _, .fct _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .sig _, .val _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .sig _, .typ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .sig _, .str _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .sig _, .fct _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .str _, .val _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .str _, .typ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .str _, .sig _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .str _, .fct _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .fct _ _ _, .val _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .fct _ _ _, .typ _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .fct _ _ _, .sig _, _, _, _, _, _, _, _, _, _, _, _, _, h
    | _, _, _, .fct _ _ _, .str _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
        simp only [Sig.subst] at h; cases h
  termination_by _ _ _ s t => s.size + t.size
  decreasing_by all_goals simp_wf <;> simp only [Sig.size, ASig.size] <;> omega
  theorem gASub_complete : ∀ (ctx : Ctx) (es et : Subst) (x y : ASig) (st : GSt) (ρ : Subst),
      FramesOrd ctx → FramesBelow ctx st.next → EnvOK ctx st es → EnvOK ctx st et →
      ConstsRigid ctx st → StWF st → EqsOld st → Sol st ρ → x.WF → y.WF →
      ASub (x.subst (L ctx es ρ)) (y.subst (L ctx et ρ)) →
      ∃ st' ρ', gASub ctx es et x y st = some st' ∧ Sol st' ρ' ∧ EqsOld st' ∧ Agree st.next ρ ρ'
    | ctx, es, et, .ex k X, .ex k' Y, st, ρ, ho, hf, hs, ht, cr, w, eo, so, wx, wy, h => by
        simp only [ASig.subst] at h
        obtain ⟨us, d⟩ := ASub.inv h
        have fes := hs.fresh w hf
        have fet := ht.fresh w hf
        obtain ⟨s₁, e₁, ag₁⟩ := alloc_ok (ctx := ctx) (m := k) (n := k')
          (fun j => (us j).subst (fwd ((st.next, k) :: ctx))) so w eo hf
          (fun j _ g hg => vals_scope _ us j g hg)
        obtain ⟨Ls₁, Lt₁⟩ := binder_readback (es := et) (et := es) us ho hf w so fet fes s₁ ag₁
        rw [Sig.subst_comp, ← Sig.subst_ext Ls₁, ← Sig.subst_ext Lt₁] at d
        have x₀ : Ext st ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)) :=
          (GSt.ext_alloc st k).trans (GSt.ext_allocFlex _ k' _ (hf.push (by simp [GSt.alloc])))
        have hf₁ : FramesBelow ((st.next, k) :: ctx) ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)).next :=
          hf.push (by simp [GSt.allocFlex, GSt.alloc])
        obtain ⟨st₂, ρ₂, k₂, s₂, e₂, ag₂⟩ := gSub_complete _ _ _ X Y _ _
          (show FramesOrd ((st.next, k) :: ctx) from ⟨hf, ho⟩) hf₁
          ((hs.extend_const st.next k).ext x₀) (ht.extend_flex st.next k k')
          ((cr.push w k).ext (w.alloc k) (hf.push (by simp [GSt.alloc]))
            (GSt.ext_allocFlex _ k' _ (hf.push (by simp [GSt.alloc]))))
          (w.of_ext x₀) e₁ s₁ wx wy d
        exact ⟨st₂, ρ₂, by rw [gASub]; exact k₂, s₂, e₂, ag₁.trans ag₂ x₀.1⟩
  termination_by _ _ _ x y => x.size + y.size
  decreasing_by all_goals simp_wf <;> simp only [ASig.size] <;> omega
  theorem gFields_complete : ∀ (ctx : Ctx) (es et : Subst) (r r' : Fields) (st : GSt) (ρ : Subst),
      FramesOrd ctx → FramesBelow ctx st.next → EnvOK ctx st es → EnvOK ctx st et →
      ConstsRigid ctx st → StWF st → EqsOld st → Sol st ρ → Sig.WF (.str r) → Sig.WF (.str r') →
      FSub (r.subst (L ctx es ρ)) (r'.subst (L ctx et ρ)) →
      ∃ st' ρ', gFields ctx es et r r' st = some st' ∧ Sol st' ρ' ∧ EqsOld st' ∧ Agree st.next ρ ρ'
    | _, _, _, _, .nil, st, ρ, _, _, _, _, _, _, eo, so, _, _, _ =>
        ⟨st, ρ, by simp [gFields], so, eo, Agree.refl _ _⟩
    | ctx, es, et, r, .cons l t rest, st, ρ, ho, hf, hs, ht, cr, w, eo, so, wr, wr', h => by
        simp only [Fields.subst] at h
        obtain ⟨x, hx, hxt⟩ := FSub.inv h (Fields.head_mem _ _ _)
        rw [Fields.lookup_subst] at hx
        obtain ⟨s₀, hs₀, rfl⟩ := Option.map_eq_some_iff.mp hx
        have := Fields.size_lookup hs₀
        obtain ⟨st₁, ρ₁, k₁, s₁, e₁, ag₁⟩ := gSub_complete ctx es et s₀ t st ρ ho hf hs ht cr w eo so
          (Fields.WF_of_mem wr.2 (Fields.mem_of_lookup hs₀)) wr'.2.1 hxt
        have x₁ := gSub_ext ctx es et s₀ t st st₁ hf k₁
        have w₁ := w.of_ext x₁
        have hf₁ := hf.mono x₁.1
        have hs₁ := hs.ext x₁
        have ht₁ := ht.ext x₁
        have g := h.tail
        rw [Fields.subst_ext (fun i => (L_agree (hs.fresh w hf) ag₁ i).symm),
          Fields.subst_ext (fun i => (L_agree (ht.fresh w hf) ag₁ i).symm)] at g
        have wrest : Sig.WF (.str rest) := ⟨(List.nodup_cons.mp wr'.1).2, wr'.2.2⟩
        obtain ⟨st₂, ρ₂, k₂, s₂, e₂, ag₂⟩ := gFields_complete ctx es et r rest st₁ ρ₁ ho hf₁ hs₁ ht₁
          (cr.ext w hf x₁) w₁ e₁ s₁ wr wrest g
        refine ⟨st₂, ρ₂, ?_, s₂, e₂, ag₁.trans ag₂ x₁.1⟩
        rw [gFields]
        split
        · rename_i s' hs'
          rw [hs₀] at hs'; cases hs'
          simp only [k₁, Option.bind_some, k₂]
        · rename_i hn; rw [hs₀] at hn; cases hn
  termination_by _ _ _ r r' => r.size + r'.size
  decreasing_by all_goals simp_wf <;> simp only [Fields.size] <;> omega
end

/-! ## M1, completeness -/

theorem ASig.matchG_complete {k n : Nat} {s t : Sig} (ws : s.WF) (wt : t.WF)
    (h : ASub (.ex k s) (.ex n t)) : ∃ ts, ASig.matchG (.ex k s) (.ex n t) = some ts := by
  obtain ⟨ts, d⟩ := ASub.inv h
  generalize hst₀ : ({ next := n, flex := (List.range n).map fun i => (slotId i, []), eqs := [] } : GSt) = st₀
  let ρ₀ := upd Ty.var 0 n fun i => (ts i).subst (fwd [])
  have flex₀ : ∀ g, st₀.isFlex g = true ↔ g % 2 = 0 ∧ g / 2 < n := by
    intro g
    rw [GSt.isFlex_iff, ← hst₀]
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq, slotId]
    constructor
    · rintro ⟨_, i, hi, rfl, _⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨[], g / 2, h2, by omega, rfl⟩
  have w₀ : StWF st₀ := by
    rw [← hst₀]; intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨by simp [slotId], by simp [slotId]; omega, by simp⟩
  have s₀ : Sol st₀ ρ₀ := by
    refine ⟨fun g hg => ?_, fun p hp => ?_, ?_⟩
    · have : ¬ (g % 2 = 0 ∧ 0 ≤ g / 2 ∧ g / 2 < 0 + n) := by
        intro hc; have := (flex₀ g).mpr ⟨hc.1, by omega⟩; rw [hg] at this; cases this
      show upd Ty.var 0 n _ g = _
      unfold upd; rw [if_neg this]
    · rw [← hst₀] at hp
      simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      intro j hj
      simp only [ρ₀] at hj
      rw [show slotId i = slotId (0 + i) by simp, upd_new i hi] at hj
      exact vals_scope [] ts i j hj
    · rw [← hst₀]; intro e he; simp at he
  have eo₀ : EqsOld st₀ := by rw [← hst₀]; intro e he; simp at he
  have cr₀ : ConstsRigid [] st₀ := by
    intro g hg
    simp [inScope, Ctx.idx] at hg
    cases e : st₀.isFlex g
    · rfl
    · have := ((flex₀ g).mp e).1; omega
  have hes : EnvOK [] st₀ matchEnvS := by
    intro i g hg; simp [matchEnvS, Ty.fv, outerId] at hg; subst hg
    exact .inl (inScope_odd _ (by omega))
  have het : EnvOK [] st₀ (matchEnvT n k) := by
    intro i g hg
    simp only [matchEnvT] at hg
    split at hg
    · rename_i hi
      simp [Ty.fv] at hg; subst hg
      right; refine ⟨[], ?_, fun _ h => h⟩
      rw [← hst₀]; simp only [List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
    · simp [Ty.fv, outerId] at hg; subst hg; exact .inl (inScope_odd _ (by omega))
  -- the derivation, read through ρ₀
  have Ls : ∀ i, L [] matchEnvS ρ₀ i = .var i := by
    intro i
    show ((Ty.var (outerId i)).subst ρ₀).subst (back []) = _
    have : ρ₀ (outerId i) = .var (outerId i) := by simp [ρ₀, upd, outerId] <;> omega
    rw [show (Ty.var (outerId i)).subst ρ₀ = ρ₀ (outerId i) from rfl, this]
    exact back_fwd [] trivial i
  have Lt : ∀ i, L [] (matchEnvT n k) ρ₀ i = Subst.inst n k ts i := by
    intro i
    simp only [L, matchEnvT, Subst.inst]
    split
    · rename_i hi
      show (ρ₀ (slotId i)).subst (back []) = _
      simp only [ρ₀]
      rw [show slotId i = slotId (0 + i) by simp, upd_new i hi, back_fwd_ty (ctx := []) trivial]
    · have : ρ₀ (outerId (i - n + k)) = .var (outerId (i - n + k)) := by
        simp [ρ₀, upd, outerId] <;> omega
      show (ρ₀ (outerId (i - n + k))).subst (back []) = _
      rw [this]; exact back_fwd [] trivial _
  have d' : Sub (s.subst (L [] matchEnvS ρ₀)) (t.subst (L [] (matchEnvT n k) ρ₀)) := by
    rw [Sig.subst_ext Ls, Sig.subst_var, Sig.subst_ext Lt]; exact d
  have hf₀ : FramesBelow [] st₀.next := by simp [FramesBelow]
  obtain ⟨st, ρ, hg, sol, _, _⟩ := gSub_complete [] _ _ s t st₀ ρ₀ trivial hf₀ hes het cr₀ w₀ eo₀ s₀ ws wt d'
  have wst := w₀.of_ext (gSub_ext [] _ _ s t st₀ st hf₀ hg)
  -- unification succeeds
  have hinj : RigidInjP (2 * st.next + 1) st.isFlex ρ := by
    have rig : ∀ g, ¬ Flex (2 * st.next + 1) st.isFlex g → ρ g = .var g := by
      intro g hg
      apply sol.rigid
      cases e : st.isFlex g
      · rfl
      · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp e
        have := (wst _ hc).2.1
        exact absurd ⟨by omega, e⟩ hg
    refine ⟨fun i hi => ⟨i, rig i hi⟩, fun i i' hi hi' e => ?_⟩
    rw [rig i hi, rig i' hi'] at e; simpa using e
  obtain ⟨θ, hθ⟩ := unifyP_complete _ _ ρ hinj st.eqs sol.sound
  have spec := unifyP_spec _ _ _ _ hθ
  -- the escape check passes
  have hcheck : (st.flex.all fun (f, ctx) => ((ground st.isFlex θ) f).fv.all (inScope ctx)) = true := by
    simp only [List.all_eq_true]
    rintro ⟨f, c⟩ hfc j hj
    have hj2 : j ∈ ((θ f).subst fun h => if st.isFlex h then Ty.int else Ty.var h).fv := hj
    rw [Ty.fv_subst'] at hj2
    obtain ⟨g', hg', hj3⟩ := List.mem_flatMap.mp hj2
    cases e : st.isFlex g'
    · simp only [e] at hj3; simp [Ty.fv] at hj3; subst hj3
      have hm := spec.mgu ρ sol.sound f
      have : j ∈ (ρ f).fv := by
        rw [← hm, Ty.fv_subst']
        exact List.mem_flatMap.mpr ⟨j, hg', by rw [sol.rigid j e]; simp [Ty.fv]⟩
      exact sol.scope _ hfc j this
    · simp [e, Ty.fv] at hj3
  refine ⟨fun i => ((ground st.isFlex θ) (slotId i)).subst (back []), ?_⟩
  simp only [ASig.matchG]
  rw [hst₀, hg]
  simp only [hθ, hcheck, ite_true]

end RowModules
