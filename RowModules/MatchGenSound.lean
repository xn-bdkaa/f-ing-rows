import RowModules.MatchGen

/-!
# Soundness of matching into arbitrary targets (step 5e.3; M1)

`ASig.matchG_sound`: if `matchG (∃k.Σ) (∃n.Σ') = some ts` (both well-formed) then
`∃k.Σ ≤ ∃n.Σ'`, with witnesses `ts`.

The invariant: at every node of the generation, with its context of constant frames `ctx`, the
final solution `θ` read back into local variables (`L ctx env θ`) turns the generated
environments into exactly the substitutions that F-ing's subtyping rules ask for:
* pushing a frame of constants is going under a binder (`push_const`);
* allocating flexible witnesses is instantiating a binder with them (`push_flex`).
-/

namespace RowModules

/-! ## Invariants on states and solutions -/

/-- How a state can grow: more slots, more equations, and new flexible variables only at new
slots, each in scope of frames allocated before it. -/
def Ext (st st' : GSt) : Prop :=
  st.next ≤ st'.next ∧ (∀ e ∈ st.eqs, e ∈ st'.eqs) ∧
  (∀ p ∈ st'.flex, p ∈ st.flex ∨
    (2 * st.next ≤ p.1 ∧ p.1 % 2 = 0 ∧ p.1 < 2 * st'.next ∧ ∀ fr ∈ p.2, fr.1 + fr.2 ≤ p.1 / 2)) ∧
  ∀ p ∈ st.flex, p ∈ st'.flex

theorem Ext.refl (st : GSt) : Ext st st := ⟨Nat.le_refl _, fun _ h => h, fun p h => .inl h, fun _ h => h⟩

theorem Ext.trans {a b c : GSt} (h₁ : Ext a b) (h₂ : Ext b c) : Ext a c := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun e he => h₂.2.1 e (h₁.2.1 e he), fun p hp => ?_,
    fun p hp => h₂.2.2.2 p (h₁.2.2.2 p hp)⟩
  rcases h₂.2.2.1 p hp with h | ⟨h1, h2, h3, h4⟩
  · rcases h₁.2.2.1 p h with h | ⟨k1, k2, _, k4⟩
    · exact .inl h
    · exact .inr ⟨k1, k2, by have := h₁.1; have := h₂.1; omega, k4⟩
  · exact .inr ⟨by have := h₁.1; omega, h2, h3, h4⟩

/-- Flexible variables of a state are below its next slot. -/
def StWF (st : GSt) : Prop := ∀ p ∈ st.flex, p.1 % 2 = 0 ∧ p.1 < 2 * st.next ∧
  ∀ fr ∈ p.2, fr.1 + fr.2 ≤ p.1 / 2

theorem StWF.of_ext {st st' : GSt} (w : StWF st) (h : Ext st st') : StWF st' := by
  intro p hp
  rcases h.2.2.1 p hp with h' | ⟨_, h2, h3, h4⟩
  · obtain ⟨a, b, c⟩ := w p h'; exact ⟨a, by have := h.1; omega, c⟩
  · exact ⟨h2, h3, h4⟩

theorem GSt.isFlex_iff {st : GSt} {g : Nat} : st.isFlex g = true ↔ ∃ c, (g, c) ∈ st.flex := by
  simp only [GSt.isFlex, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨f, c⟩, h, e⟩ => ⟨c, by simp at e; subst e; exact h⟩, fun ⟨c, h⟩ => ⟨(g, c), h, rfl⟩⟩

/-- A slot allocated before `st'` but not flexible in `st` stays rigid in any extension. -/
theorem not_flex_of_ext {st st' fin : GSt} (w : StWF st) (h : Ext st' fin) {g : Nat}
    (hflex : st'.flex = st.flex) (hlo : 2 * st.next ≤ g) (hhi : g < 2 * st'.next) :
    fin.isFlex g = false := by
  cases e : fin.isFlex g
  · rfl
  · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp e
    rcases h.2.2.1 _ hc with h' | ⟨h1, _⟩
    · rw [hflex] at h'; have := (w _ h').2.1; simp at this; omega
    · simp at h1; omega

/-- What the final solution satisfies. -/
structure Good (fin : GSt) (θ : Subst) : Prop where
  sound : Unifies θ fin.eqs
  rigid : ∀ g, fin.isFlex g = false → θ g = .var g
  mono : ∀ g j, j ∈ (θ g).fv → j = g ∨ j % 2 = 1 ∨ (g % 2 = 0 ∧ j / 2 < g / 2)

/-- An environment mentions only outer variables and slots below `B`. -/
def Fresh (B : Nat) (env : Subst) : Prop := ∀ i, ∀ g ∈ (env i).fv, g % 2 = 1 ∨ g / 2 < B

theorem Fresh.mono {B B' : Nat} {env : Subst} (h : Fresh B env) (hB : B ≤ B') : Fresh B' env :=
  fun i g hg => (h i g hg).elim .inl fun h => .inr (by omega)

theorem Fresh.extend {B n : Nat} {env : Subst} (h : Fresh B env) : Fresh (B + n) (extendEnv n B env) := by
  intro i g hg
  simp only [extendEnv] at hg
  split at hg
  · simp [Ty.fv, slotId] at hg; subst hg; right; omega
  · exact (h _ g hg).elim .inl fun h => .inr (by omega)

/-- A solution maps each variable to terms over itself, outer variables, or earlier slots. -/
def Mono (θ : Subst) : Prop := ∀ g j, j ∈ (θ g).fv → j = g ∨ j % 2 = 1 ∨ (g % 2 = 0 ∧ j / 2 < g / 2)

theorem Good.mono' {fin : GSt} {θ : Subst} (g : Good fin θ) : Mono θ := g.mono

theorem Fresh.subst {B : Nat} {env : Subst} {θ : Subst} (h : Fresh B env) (g : Mono θ)
    (i : Nat) : ∀ j ∈ ((env i).subst θ).fv, j % 2 = 1 ∨ j / 2 < B := by
  intro j hj
  rw [Ty.fv_subst'] at hj
  obtain ⟨x, hx, hj⟩ := List.mem_flatMap.mp hj
  rcases g x j hj with rfl | h' | ⟨_, h'⟩
  · exact h i _ hx
  · exact .inl h'
  · rcases h i x hx with h'' | h''
    · omega
    · exact .inr (by omega)

/-! ## Reading global variables back as local ones -/

def L (ctx : Ctx) (env θ : Subst) : Subst := fun i => ((env i).subst θ).subst (back ctx)

theorem Ctx.depth_cons (b a : Nat) (ctx : Ctx) : Ctx.depth ((b, a) :: ctx) = a + Ctx.depth ctx := by
  simp [Ctx.depth]

theorem back_push {b m : Nat} {ctx : Ctx} {g : Nat} (hg : g % 2 = 1 ∨ g / 2 < b) :
    back ((b, m) :: ctx) g = (back ctx g).shift m := by
  simp only [back, Ctx.depth_cons]
  by_cases h : g % 2 = 1
  · simp [h, Ty.shift, Ty.rename]; omega
  · have hb : g / 2 < b := hg.resolve_left h
    simp only [h, ite_false, Ctx.idx, show ¬ (b ≤ g / 2 ∧ g / 2 < b + m) by omega, ite_false]
    cases Ctx.idx ctx (g / 2) <;> simp [Ty.shift, Ty.rename]

theorem Ty.shift_eq_subst (m : Nat) (t : Ty) : t.shift m = t.subst (Subst.shiftBy m) := by
  induction t with
  | var => rfl
  | int => rfl
  | base => rfl
  | arr a b iha ihb => simp only [Ty.shift] at iha ihb ⊢; simp [Ty.rename, Ty.subst, iha, ihb]

theorem subst_back_push {b m : Nat} {ctx : Ctx} {u : Ty} (hu : ∀ g ∈ u.fv, g % 2 = 1 ∨ g / 2 < b) :
    u.subst (back ((b, m) :: ctx)) = (u.subst (back ctx)).shift m := by
  rw [Ty.shift_eq_subst, Ty.subst_comp]
  apply Ty.subst_ext_fv; intro g hg
  simp only [Subst.comp]; rw [back_push (hu g hg), Ty.shift_eq_subst]

/-- Pushing a frame of constants is going under a binder. -/
theorem push_const {b n : Nat} {ctx : Ctx} {env θ : Subst} (henv : Fresh b env)
    (g : Mono θ) (hrig : ∀ i, i < n → θ (slotId (b + i)) = .var (slotId (b + i))) (i : Nat) :
    L ((b, n) :: ctx) (extendEnv n b env) θ i = (L ctx env θ).lift n i := by
  by_cases hi : i < n
  · have h1 : extendEnv n b env i = .var (slotId (b + i)) := by simp [extendEnv, hi]
    have h2 : (L ctx env θ).lift n i = .var i := by simp [Subst.lift, hi]
    rw [h2]; simp only [L, h1, Ty.subst, hrig i hi]
    have hk : b ≤ b + i ∧ b + i < b + n := ⟨by omega, by omega⟩
    simp [back, slotId, Ctx.idx, show (2 * (b + i)) % 2 = 0 by omega,
      show 2 * (b + i) / 2 = b + i by omega, hk]
  · have h1 : extendEnv n b env i = env (i - n) := by simp [extendEnv, hi]
    have h2 : (L ctx env θ).lift n i = (L ctx env θ (i - n)).shift n := by simp [Subst.lift, hi]
    rw [h2]; simp only [L, h1]
    exact subst_back_push (henv.subst g (i - n))

/-- The witnesses read back from flexible slots `base, …` under `ctx`. -/
def tsOf (ctx : Ctx) (base : Nat) (θ : Subst) : Nat → Ty :=
  fun j => (θ (slotId (base + j))).subst (back ctx)

/-- Allocating flexible witnesses is instantiating a binder with them. -/
theorem push_flex {b m n : Nat} {ctx : Ctx} {env θ : Subst} (henv : Fresh b env)
    (g : Mono θ) (i : Nat) :
    L ((b, m) :: ctx) (extendEnv n (b + m) env) θ i =
      ((L ctx env θ).lift n).comp (Subst.inst n m (tsOf ((b, m) :: ctx) (b + m) θ)) i := by
  simp only [L, extendEnv, Subst.comp, Subst.lift]
  by_cases hi : i < n
  · simp [hi, Ty.subst, Subst.inst, tsOf]
  · simp only [hi, ite_false]
    rw [Ty.shift_subst_inst, subst_back_push (henv.subst g (i - n))]

/-! ## Each generator call extends the state -/

theorem GSt.ext_addEq (st : GSt) (e : Eqn) : Ext st (st.addEq e) :=
  ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun p h => .inl h, fun _ h => h⟩

theorem GSt.ext_alloc (st : GSt) (n : Nat) : Ext st (st.alloc n) :=
  ⟨by simp [GSt.alloc], fun _ h => h, fun p h => .inl h, fun _ h => h⟩

theorem GSt.ext_allocFlex (st : GSt) (n : Nat) (ctx : Ctx) (hctx : ∀ fr ∈ ctx, fr.1 + fr.2 ≤ st.next) :
    Ext st (st.allocFlex n ctx) := by
  refine ⟨by simp [GSt.allocFlex], fun _ h => h, fun p hp => ?_,
    fun p hp => by simp only [GSt.allocFlex, List.mem_append]; exact .inr hp⟩
  simp only [GSt.allocFlex, List.mem_append, List.mem_map, List.mem_range] at hp ⊢
  rcases hp with ⟨j, hj, rfl⟩ | hp
  · right
    simp only [slotId]
    refine ⟨by omega, by omega, by omega, fun fr hfr => ?_⟩
    have := hctx fr hfr; omega
  · exact .inl hp

mutual
  theorem gStructS_ext : ∀ (es et : Subst) (x y : Sig) (st st' : GSt),
      gStructS es et x y st = some st' → Ext st st'
    | es, et, .val a, .val b, st, st', h => by
        simp [gStructS] at h; subst h; exact GSt.ext_addEq _ _
    | es, et, .typ a, .typ b, st, st', h => by
        simp [gStructS] at h; subst h; exact GSt.ext_addEq _ _
    | es, et, .sig x, .sig y, st, st', h => by
        simp only [gStructS] at h; exact gStructA_ext es et x y st st' h
    | es, et, .str r, .str r', st, st', h => by
        simp only [gStructS] at h; exact gStructF_ext es et r r' st st' h
    | es, et, .fct n a x, .fct m b y, st, st', h => by
        simp only [gStructS] at h
        split at h
        · obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          exact ((GSt.ext_alloc st n).trans (gStructS_ext _ _ a b _ _ h₁)).trans
            (gStructA_ext _ _ x y _ _ h₂)
        · cases h
    | _, _, .val _, .typ _, _, _, h | _, _, .val _, .sig _, _, _, h | _, _, .val _, .str _, _, _, h
    | _, _, .val _, .fct _ _ _, _, _, h | _, _, .typ _, .val _, _, _, h | _, _, .typ _, .sig _, _, _, h
    | _, _, .typ _, .str _, _, _, h | _, _, .typ _, .fct _ _ _, _, _, h | _, _, .sig _, .val _, _, _, h
    | _, _, .sig _, .typ _, _, _, h | _, _, .sig _, .str _, _, _, h | _, _, .sig _, .fct _ _ _, _, _, h
    | _, _, .str _, .val _, _, _, h | _, _, .str _, .typ _, _, _, h | _, _, .str _, .sig _, _, _, h
    | _, _, .str _, .fct _ _ _, _, _, h | _, _, .fct _ _ _, .val _, _, _, h
    | _, _, .fct _ _ _, .typ _, _, _, h | _, _, .fct _ _ _, .sig _, _, _, h
    | _, _, .fct _ _ _, .str _, _, _, h => by simp [gStructS] at h
  theorem gStructA_ext : ∀ (es et : Subst) (x y : ASig) (st st' : GSt),
      gStructA es et x y st = some st' → Ext st st'
    | es, et, .ex n X, .ex m Y, st, st', h => by
        simp only [gStructA] at h
        split at h
        · exact (GSt.ext_alloc st n).trans (gStructS_ext _ _ X Y _ _ h)
        · cases h
  theorem gStructF_ext : ∀ (es et : Subst) (r r' : Fields) (st st' : GSt),
      gStructF es et r r' st = some st' → Ext st st'
    | _, _, .nil, .nil, st, st', h => by simp [gStructF] at h; subst h; exact Ext.refl _
    | es, et, .cons l s r, .cons l' s' r', st, st', h => by
        simp only [gStructF] at h
        split at h
        · obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          exact (gStructS_ext _ _ s s' _ _ h₁).trans (gStructF_ext _ _ r r' _ _ h₂)
        · cases h
    | _, _, .nil, .cons _ _ _, _, _, h | _, _, .cons _ _ _, .nil, _, _, h => by simp [gStructF] at h
end

mutual
  theorem gSub_ext : ∀ (ctx : Ctx) (es et : Subst) (s t : Sig) (st st' : GSt),
      (∀ fr ∈ ctx, fr.1 + fr.2 ≤ st.next) → gSub ctx es et s t st = some st' → Ext st st'
    | ctx, es, et, .val a, .val b, st, st', _, h => by
        simp [gSub] at h; subst h; exact GSt.ext_addEq _ _
    | ctx, es, et, .typ a, .typ b, st, st', _, h => by
        simp [gSub] at h; subst h; exact GSt.ext_addEq _ _
    | ctx, es, et, .str r, .str r', st, st', hc, h => by
        simp only [gSub] at h; exact gFields_ext ctx es et r r' st st' hc h
    | ctx, es, et, .sig x, .sig y, st, st', _, h => by
        simp only [gSub] at h; exact gStructA_ext es et _ _ st st' h
    | ctx, es, et, .fct n a x, .fct m b y, st, st', hc, h => by
        simp only [gSub] at h
        obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        have hc' : ∀ fr ∈ (st.next, m) :: ctx, fr.1 + fr.2 ≤ st.next + m := by
          intro fr hfr; simp only [List.mem_cons] at hfr
          rcases hfr with rfl | hfr
          · simp
          · have := hc fr hfr; omega
        have e₀ := (GSt.ext_alloc st m).trans (GSt.ext_allocFlex (st.alloc m) n ((st.next, m) :: ctx) (by simpa [GSt.alloc] using hc'))
        have hc₁ : ∀ fr ∈ (st.next, m) :: ctx, fr.1 + fr.2 ≤ ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).next := by
          intro fr hfr; have := hc' fr hfr; simp [GSt.allocFlex, GSt.alloc]; omega
        have e₁ := gSub_ext _ _ _ b a _ _ hc₁ h₁
        have e₂ := gASub_ext _ _ _ x y _ _ (fun fr hfr => by have := hc₁ fr hfr; have := e₁.1; omega) h₂
        exact (e₀.trans e₁).trans e₂
    | _, _, _, .val _, .typ _, _, _, _, h | _, _, _, .val _, .sig _, _, _, _, h
    | _, _, _, .val _, .str _, _, _, _, h | _, _, _, .val _, .fct _ _ _, _, _, _, h
    | _, _, _, .typ _, .val _, _, _, _, h | _, _, _, .typ _, .sig _, _, _, _, h
    | _, _, _, .typ _, .str _, _, _, _, h | _, _, _, .typ _, .fct _ _ _, _, _, _, h
    | _, _, _, .sig _, .val _, _, _, _, h | _, _, _, .sig _, .typ _, _, _, _, h
    | _, _, _, .sig _, .str _, _, _, _, h | _, _, _, .sig _, .fct _ _ _, _, _, _, h
    | _, _, _, .str _, .val _, _, _, _, h | _, _, _, .str _, .typ _, _, _, _, h
    | _, _, _, .str _, .sig _, _, _, _, h | _, _, _, .str _, .fct _ _ _, _, _, _, h
    | _, _, _, .fct _ _ _, .val _, _, _, _, h | _, _, _, .fct _ _ _, .typ _, _, _, _, h
    | _, _, _, .fct _ _ _, .sig _, _, _, _, h | _, _, _, .fct _ _ _, .str _, _, _, _, h => by
        simp [gSub] at h
  termination_by _ _ _ s t => s.size + t.size
  decreasing_by all_goals simp_wf <;> simp only [Sig.size, ASig.size] <;> omega
  theorem gASub_ext : ∀ (ctx : Ctx) (es et : Subst) (x y : ASig) (st st' : GSt),
      (∀ fr ∈ ctx, fr.1 + fr.2 ≤ st.next) → gASub ctx es et x y st = some st' → Ext st st'
    | ctx, es, et, .ex k X, .ex k' Y, st, st', hc, h => by
        simp only [gASub] at h
        have hc' : ∀ fr ∈ (st.next, k) :: ctx, fr.1 + fr.2 ≤ st.next + k := by
          intro fr hfr; simp only [List.mem_cons] at hfr
          rcases hfr with rfl | hfr
          · simp
          · have := hc fr hfr; omega
        have e₀ := (GSt.ext_alloc st k).trans (GSt.ext_allocFlex (st.alloc k) k' ((st.next, k) :: ctx) (by simpa [GSt.alloc] using hc'))
        exact e₀.trans (gSub_ext _ _ _ X Y _ _ (fun fr hfr => by
          have := hc' fr hfr; simp [GSt.allocFlex, GSt.alloc]; omega) h)
  termination_by _ _ _ x y => x.size + y.size
  decreasing_by all_goals simp_wf <;> simp only [ASig.size] <;> omega
  theorem gFields_ext : ∀ (ctx : Ctx) (es et : Subst) (r r' : Fields) (st st' : GSt),
      (∀ fr ∈ ctx, fr.1 + fr.2 ≤ st.next) → gFields ctx es et r r' st = some st' → Ext st st'
    | _, _, _, _, .nil, st, st', _, h => by simp [gFields] at h; subst h; exact Ext.refl _
    | ctx, es, et, r, .cons l t rest, st, st', hc, h => by
        simp only [gFields] at h
        split at h
        · rename_i s hs
          have := Fields.size_lookup hs
          obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          have e₁ := gSub_ext ctx es et s t st st₁ hc h₁
          exact e₁.trans (gFields_ext ctx es et r rest st₁ st' (fun fr hfr => by
            have := hc fr hfr; have := e₁.1; omega) h₂)
        · cases h
  termination_by _ _ _ r r' => r.size + r'.size
  decreasing_by all_goals simp_wf <;> simp only [Fields.size] <;> omega
end

/-! ## Soundness of the generated equations -/

theorem subst_L (ctx : Ctx) (env θ : Subst) (t : Ty) :
    t.subst (L ctx env θ) = ((t.subst env).subst θ).subst (back ctx) := by
  rw [Ty.subst_comp, Ty.subst_comp]
  apply Ty.subst_ext; intro i
  show ((env i).subst θ).subst (back ctx) = (env i).subst (θ.comp (back ctx))
  rw [Ty.subst_comp]

/-- A solved equation, read back. -/
theorem eq_read {ctx : Ctx} {es et θ : Subst} {a b : Ty} (h : (a.subst es).subst θ = (b.subst et).subst θ) :
    a.subst (L ctx es θ) = b.subst (L ctx et θ) := by
  rw [subst_L, subst_L, h]

theorem constants_rigid {st fin : GSt} {θ : Subst} {m : Nat} (w : StWF st) (h : Ext (st.alloc m) fin)
    (g : Good fin θ) : ∀ i, i < m → θ (slotId (st.next + i)) = .var (slotId (st.next + i)) := by
  intro i hi
  exact g.rigid _ (not_flex_of_ext w h rfl (by simp only [slotId]; omega) (by simp [slotId, GSt.alloc]; omega))

mutual
  theorem gStructS_sound : ∀ (es et : Subst) (x y : Sig) (st st' : GSt),
      gStructS es et x y st = some st' → Fresh st.next es → Fresh st.next et → StWF st →
      ∀ (ctx : Ctx) (fin : GSt) (θ : Subst), Ext st' fin → Good fin θ →
      x.subst (L ctx es θ) = y.subst (L ctx et θ)
    | es, et, .val a, .val b, st, st', h, _, _, _, ctx, fin, θ, hx, g => by
        simp [gStructS] at h; subst h
        have := g.sound _ (hx.2.1 _ (List.mem_cons_self ..))
        simp only [Sig.subst, eq_read this]
    | es, et, .typ a, .typ b, st, st', h, _, _, _, ctx, fin, θ, hx, g => by
        simp [gStructS] at h; subst h
        have := g.sound _ (hx.2.1 _ (List.mem_cons_self ..))
        simp only [Sig.subst, eq_read this]
    | es, et, .sig x, .sig y, st, st', h, fs, ft, w, ctx, fin, θ, hx, g => by
        simp only [gStructS] at h
        simp only [Sig.subst, gStructA_sound es et x y st st' h fs ft w ctx fin θ hx g]
    | es, et, .str r, .str r', st, st', h, fs, ft, w, ctx, fin, θ, hx, g => by
        simp only [gStructS] at h
        simp only [Sig.subst, gStructF_sound es et r r' st st' h fs ft w ctx fin θ hx g]
    | es, et, .fct n a x, .fct m b y, st, st', h, fs, ft, w, ctx, fin, θ, hx, g => by
        simp only [gStructS] at h
        split at h
        · rename_i hnm; cases hnm
          obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          have x₁ := gStructS_ext _ _ a b _ _ h₁
          have x₂ := gStructA_ext _ _ x y _ _ h₂
          have hfin : Ext (st.alloc n) fin := (x₁.trans x₂).trans hx
          have hrig := constants_rigid w hfin g
          have w₁ : StWF (st.alloc n) := w.of_ext (GSt.ext_alloc st n)
          have fs' : Fresh (st.alloc n).next (extendEnv n st.next es) := fs.extend
          have ft' : Fresh (st.alloc n).next (extendEnv n st.next et) := ft.extend
          have e₁ := gStructS_sound _ _ a b _ _ h₁ fs' ft' w₁ ((st.next, n) :: ctx) fin θ
            (x₂.trans hx) g
          have e₂ := gStructA_sound _ _ x y _ _ h₂ (fs'.mono x₁.1) (ft'.mono x₁.1) (w₁.of_ext x₁)
            ((st.next, n) :: ctx) fin θ hx g
          rw [Sig.subst_ext (push_const fs g.mono hrig), Sig.subst_ext (push_const ft g.mono hrig)] at e₁
          rw [ASig.subst_ext (push_const fs g.mono hrig), ASig.subst_ext (push_const ft g.mono hrig)] at e₂
          simp only [Sig.subst, e₁, e₂]
        · cases h
    | _, _, .val _, .typ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .val _, .sig _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .val _, .str _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .val _, .fct _ _ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .typ _, .val _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .typ _, .sig _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .typ _, .str _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .typ _, .fct _ _ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .sig _, .val _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .sig _, .typ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .sig _, .str _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .sig _, .fct _ _ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .str _, .val _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .str _, .typ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .str _, .sig _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .str _, .fct _ _ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .fct _ _ _, .val _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .fct _ _ _, .typ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .fct _ _ _, .sig _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .fct _ _ _, .str _, _, _, h, _, _, _, _, _, _, _, _ => by simp [gStructS] at h
  theorem gStructA_sound : ∀ (es et : Subst) (x y : ASig) (st st' : GSt),
      gStructA es et x y st = some st' → Fresh st.next es → Fresh st.next et → StWF st →
      ∀ (ctx : Ctx) (fin : GSt) (θ : Subst), Ext st' fin → Good fin θ →
      x.subst (L ctx es θ) = y.subst (L ctx et θ)
    | es, et, .ex n X, .ex m Y, st, st', h, fs, ft, w, ctx, fin, θ, hx, g => by
        simp only [gStructA] at h
        split at h
        · rename_i hnm; cases hnm
          have x₁ := gStructS_ext _ _ X Y _ _ h
          have hrig := constants_rigid w (x₁.trans hx) g
          have e := gStructS_sound _ _ X Y _ _ h fs.extend ft.extend (w.of_ext (GSt.ext_alloc st n))
            ((st.next, n) :: ctx) fin θ hx g
          rw [Sig.subst_ext (push_const fs g.mono hrig), Sig.subst_ext (push_const ft g.mono hrig)] at e
          simp only [ASig.subst, e]
        · cases h
  theorem gStructF_sound : ∀ (es et : Subst) (r r' : Fields) (st st' : GSt),
      gStructF es et r r' st = some st' → Fresh st.next es → Fresh st.next et → StWF st →
      ∀ (ctx : Ctx) (fin : GSt) (θ : Subst), Ext st' fin → Good fin θ →
      r.subst (L ctx es θ) = r'.subst (L ctx et θ)
    | _, _, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _ => rfl
    | es, et, .cons l s r, .cons l' s' r', st, st', h, fs, ft, w, ctx, fin, θ, hx, g => by
        simp only [gStructF] at h
        split at h
        · rename_i hll; cases hll
          obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          have x₁ := gStructS_ext _ _ s s' _ _ h₁
          have x₂ := gStructF_ext _ _ r r' _ _ h₂
          have e₁ := gStructS_sound _ _ s s' _ _ h₁ fs ft w ctx fin θ (x₂.trans hx) g
          have e₂ := gStructF_sound _ _ r r' _ _ h₂ (fs.mono x₁.1) (ft.mono x₁.1) (w.of_ext x₁)
            ctx fin θ hx g
          simp only [Fields.subst, e₁, e₂]
        · cases h
    | _, _, .nil, .cons _ _ _, _, _, h, _, _, _, _, _, _, _, _
    | _, _, .cons _ _ _, .nil, _, _, h, _, _, _, _, _, _, _, _ => by simp [gStructF] at h
end

/-- Frames of a context are allocated below `B`. -/
def FramesBelow (ctx : Ctx) (B : Nat) : Prop := ∀ fr ∈ ctx, fr.1 + fr.2 ≤ B

mutual
  theorem gSub_sound : ∀ (ctx : Ctx) (es et : Subst) (s t : Sig) (st st' : GSt),
      FramesBelow ctx st.next → gSub ctx es et s t st = some st' →
      Fresh st.next es → Fresh st.next et → StWF st → s.WF → t.WF →
      ∀ (fin : GSt) (θ : Subst), Ext st' fin → Good fin θ →
      Sub (s.subst (L ctx es θ)) (t.subst (L ctx et θ))
    | ctx, es, et, .val a, .val b, st, st', _, h, _, _, _, _, _, fin, θ, hx, g => by
        simp [gSub] at h; subst h
        have := g.sound _ (hx.2.1 _ (List.mem_cons_self ..))
        simp only [Sig.subst, eq_read this]; exact .val
    | ctx, es, et, .typ a, .typ b, st, st', _, h, _, _, _, _, _, fin, θ, hx, g => by
        simp [gSub] at h; subst h
        have := g.sound _ (hx.2.1 _ (List.mem_cons_self ..))
        simp only [Sig.subst, eq_read this]; exact .typ
    | ctx, es, et, .str r, .str r', st, st', hc, h, fs, ft, w, ws, wt, fin, θ, hx, g => by
        simp only [gSub] at h
        simp only [Sig.subst]
        exact .str (gFields_sound ctx es et r r' st st' hc h fs ft w ws wt fin θ hx g)
    | ctx, es, et, .sig x, .sig y, st, st', _, h, fs, ft, w, ws, wt, fin, θ, hx, g => by
        simp only [gSub] at h
        have e := gStructA_sound es et _ _ st st' h fs ft w ctx fin θ hx g
        rw [← ASig.nf_subst, ← ASig.nf_subst] at e
        obtain ⟨k₁, k₂⟩ := ASig.equiv_of_nf (ASig.WF_subst _ x ws) (ASig.WF_subst _ y wt) e
        simp only [Sig.subst]; exact .sig k₁ k₂
    | ctx, es, et, .fct n a x, .fct m b y, st, st', hc, h, fs, ft, w, ws, wt, fin, θ, hx, g => by
        simp only [gSub] at h
        obtain ⟨st₂, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
        -- the states
        have hc' : FramesBelow ((st.next, m) :: ctx) (st.alloc m).next := by
          intro fr hfr; simp only [List.mem_cons] at hfr
          rcases hfr with rfl | hfr
          · simp [GSt.alloc]
          · have := hc fr hfr; simp [GSt.alloc]; omega
        have x₀ : Ext (st.alloc m) ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) :=
          GSt.ext_allocFlex _ n _ hc'
        have hc₁ : FramesBelow ((st.next, m) :: ctx) ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).next :=
          fun fr hfr => by have := hc' fr hfr; have := x₀.1; omega
        have x₁ := gSub_ext _ _ _ b a _ _ hc₁ h₁
        have x₂ := gASub_ext _ _ _ x y _ _ (fun fr hfr => by have := hc₁ fr hfr; have := x₁.1; omega) h₂
        have hfin : Ext (st.alloc m) fin := ((x₀.trans x₁).trans x₂).trans hx
        have hrig := constants_rigid w hfin g
        have w₀ : StWF ((st.alloc m).allocFlex n ((st.next, m) :: ctx)) :=
          w.of_ext ((GSt.ext_alloc st m).trans x₀)
        -- the environments
        have hB : st.next + m + n ≤ ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).next := by
          simp [GSt.allocFlex, GSt.alloc]
        have ft' : Fresh ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).next (extendEnv m st.next et) :=
          ft.extend.mono (by omega)
        have fa : Fresh ((st.alloc m).allocFlex n ((st.next, m) :: ctx)).next (extendEnv n (st.next + m) es) :=
          (fs.mono (Nat.le_add_right _ m)).extend.mono (by omega)
        have d := gSub_sound _ _ _ b a _ _ hc₁ h₁ ft' fa w₀ wt.1 ws.1 fin θ (x₂.trans hx) g
        have c := gASub_sound _ _ _ x y _ _ (fun fr hfr => by have := hc₁ fr hfr; have := x₁.1; omega)
          h₂ (fa.mono x₁.1) (ft'.mono x₁.1) (w₀.of_ext x₁) ws.2 wt.2 fin θ hx g
        rw [Sig.subst_ext (push_const ft g.mono hrig), Sig.subst_ext (push_flex fs g.mono)] at d
        rw [ASig.subst_ext (push_const ft g.mono hrig), ASig.subst_ext (push_flex fs g.mono)] at c
        simp only [Sig.subst]
        refine .fct (tsOf ((st.next, m) :: ctx) (st.next + m) θ) ?_ ?_
        · rw [Sig.subst_comp]; exact d
        · rw [ASig.subst_comp]; exact c
    | _, _, _, .val _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .val _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .val _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .val _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .typ _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .typ _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .typ _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .typ _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .sig _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .sig _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .sig _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .sig _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .str _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .str _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .str _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .str _, .fct _ _ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .fct _ _ _, .val _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .fct _ _ _, .typ _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .fct _ _ _, .sig _, _, _, _, h, _, _, _, _, _, _, _, _, _
    | _, _, _, .fct _ _ _, .str _, _, _, _, h, _, _, _, _, _, _, _, _, _ => by simp [gSub] at h
  termination_by _ _ _ s t => s.size + t.size
  decreasing_by all_goals simp_wf <;> simp only [Sig.size, ASig.size] <;> omega
  theorem gASub_sound : ∀ (ctx : Ctx) (es et : Subst) (x y : ASig) (st st' : GSt),
      FramesBelow ctx st.next → gASub ctx es et x y st = some st' →
      Fresh st.next es → Fresh st.next et → StWF st → x.WF → y.WF →
      ∀ (fin : GSt) (θ : Subst), Ext st' fin → Good fin θ →
      ASub (x.subst (L ctx es θ)) (y.subst (L ctx et θ))
    | ctx, es, et, .ex k X, .ex k' Y, st, st', hc, h, fs, ft, w, wx, wy, fin, θ, hx, g => by
        simp only [gASub] at h
        have hc' : FramesBelow ((st.next, k) :: ctx) (st.alloc k).next := by
          intro fr hfr; simp only [List.mem_cons] at hfr
          rcases hfr with rfl | hfr
          · simp [GSt.alloc]
          · have := hc fr hfr; simp [GSt.alloc]; omega
        have x₀ : Ext (st.alloc k) ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)) :=
          GSt.ext_allocFlex _ k' _ hc'
        have hc₁ : FramesBelow ((st.next, k) :: ctx) ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)).next :=
          fun fr hfr => by have := hc' fr hfr; have := x₀.1; omega
        have x₁ := gSub_ext _ _ _ X Y _ _ hc₁ h
        have hrig := constants_rigid w ((x₀.trans x₁).trans hx) g
        have hB : st.next + k + k' ≤ ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)).next := by
          simp [GSt.allocFlex, GSt.alloc]
        have fs' : Fresh ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)).next (extendEnv k st.next es) :=
          fs.extend.mono (by omega)
        have ft' : Fresh ((st.alloc k).allocFlex k' ((st.next, k) :: ctx)).next (extendEnv k' (st.next + k) et) :=
          (ft.mono (Nat.le_add_right _ k)).extend.mono (by omega)
        have d := gSub_sound _ _ _ X Y _ _ hc₁ h fs' ft' (w.of_ext ((GSt.ext_alloc st k).trans x₀))
          wx wy fin θ hx g
        rw [Sig.subst_ext (push_const fs g.mono hrig), Sig.subst_ext (push_flex ft g.mono)] at d
        simp only [ASig.subst]
        refine .ex (tsOf ((st.next, k) :: ctx) (st.next + k) θ) ?_
        rw [Sig.subst_comp]; exact d
  termination_by _ _ _ x y => x.size + y.size
  decreasing_by all_goals simp_wf <;> simp only [ASig.size] <;> omega
  theorem gFields_sound : ∀ (ctx : Ctx) (es et : Subst) (r r' : Fields) (st st' : GSt),
      FramesBelow ctx st.next → gFields ctx es et r r' st = some st' →
      Fresh st.next es → Fresh st.next et → StWF st → Sig.WF (.str r) → Sig.WF (.str r') →
      ∀ (fin : GSt) (θ : Subst), Ext st' fin → Good fin θ →
      FSub (r.subst (L ctx es θ)) (r'.subst (L ctx et θ))
    | _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _ => .nil
    | ctx, es, et, r, .cons l t rest, st, st', hc, h, fs, ft, w, wr, wr', fin, θ, hx, g => by
        simp only [gFields] at h
        split at h
        · rename_i s hs
          have := Fields.size_lookup hs
          obtain ⟨st₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          have x₁ := gSub_ext ctx es et s t st st₁ hc h₁
          have x₂ := gFields_ext ctx es et r rest st₁ st' (fun fr hfr => by
            have := hc fr hfr; have := x₁.1; omega) h₂
          have d := gSub_sound ctx es et s t st st₁ hc h₁ fs ft w
            (Fields.WF_of_mem wr.2 (Fields.mem_of_lookup hs)) wr'.2.1 fin θ (x₂.trans hx) g
          have wrest : Sig.WF (.str rest) := ⟨(List.nodup_cons.mp wr'.1).2, wr'.2.2⟩
          have e := gFields_sound ctx es et r rest st₁ st' (fun fr hfr => by
            have := hc fr hfr; have := x₁.1; omega) h₂ (fs.mono x₁.1) (ft.mono x₁.1) (w.of_ext x₁)
            wr wrest fin θ hx g
          simp only [Fields.subst]
          exact .cons (by rw [Fields.lookup_subst, hs]; rfl) d e
        · cases h
  termination_by _ _ _ r r' => r.size + r'.size
  decreasing_by all_goals simp_wf <;> simp only [Fields.size] <;> omega
end

/-! ## M1, soundness -/

theorem Ctx.idx_frame {k j : Nat} : ∀ {ctx : Ctx}, Ctx.idx ctx k = some j →
    ∃ fr ∈ ctx, fr.1 ≤ k ∧ k < fr.1 + fr.2
  | [], h => by simp [Ctx.idx] at h
  | (b, a) :: ctx, h => by
      simp only [Ctx.idx] at h
      split at h
      · rename_i hk; exact ⟨(b, a), by simp, hk.1, hk.2⟩
      · obtain ⟨j', h', _⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨fr, hfr, h1, h2⟩ := Ctx.idx_frame h'
        exact ⟨fr, by simp [hfr], h1, h2⟩

/-- Soundness with the returned witnesses: `Σ ≤ Σ'[ts]`. -/
theorem ASig.matchG_sound' {k n : Nat} {s t : Sig} {ts : Nat → Ty} (ws : s.WF) (wt : t.WF)
    (h : ASig.matchG (.ex k s) (.ex n t) = some ts) : Sub s (t.subst (Subst.inst n k ts)) := by
  simp only [ASig.matchG] at h
  generalize hst₀ : ({ next := n, flex := (List.range n).map fun i => (slotId i, []), eqs := [] } : GSt) = st₀ at h
  cases hg : gSub [] matchEnvS (matchEnvT n k) s t st₀ with
  | none => simp [hg] at h
  | some st =>
    simp only [hg] at h
    cases hu : unifyP (2 * st.next + 1) st.isFlex st.eqs with
    | none => simp [hu] at h
    | some θ =>
      simp only [hu] at h
      split at h
      · rename_i hcheck
        simp only [Option.some.injEq] at h; subst h
        have spec := unifyP_spec _ _ _ _ hu
        have w₀ : StWF st₀ := by
          rw [← hst₀]; intro p hp
          simp only [List.mem_map, List.mem_range] at hp
          obtain ⟨i, hi, rfl⟩ := hp
          exact ⟨by simp [slotId], by simp [slotId]; omega, by simp⟩
        have xst := gSub_ext [] _ _ s t st₀ st (by simp) hg
        have wst := w₀.of_ext xst
        obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = ground st.isFlex θ := ⟨_, rfl⟩
        rw [← hθ'] at hcheck
        have hsub : ∀ t : Ty, t.subst θ' = (t.subst θ).subst fun h => if st.isFlex h then .int else .var h := by
          intro t; rw [hθ', Ty.subst_comp]; rfl
        have rig : ∀ g, st.isFlex g = false → θ' g = .var g := by
          intro g hgf
          have : θ g = .var g := spec.rigid g (by simp [Flex, hgf])
          rw [hθ']; simp [ground, this, Ty.subst, hgf]
        have good : Good st θ' := by
          refine ⟨fun e he => ?_, rig, fun g j hj => ?_⟩
          · rw [hsub, hsub, spec.sound e he]
          · cases hf : st.isFlex g
            · rw [rig g hf] at hj; simp [Ty.fv] at hj; exact .inl hj
            · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp hf
              simp only [List.all_eq_true] at hcheck
              have hin := hcheck (g, c) hc j hj
              obtain ⟨ge, _, gfr⟩ := wst _ hc
              simp only [inScope, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
                Option.isSome_iff_exists] at hin
              rcases hin with hin | ⟨_, j', hj'⟩
              · exact .inr (.inl hin)
              · obtain ⟨fr, hfr, h1, h2⟩ := Ctx.idx_frame hj'
                have := gfr fr hfr
                exact .inr (.inr ⟨ge, by omega⟩)
        have fs : Fresh st₀.next matchEnvS := by
          intro i g hg; simp [matchEnvS, Ty.fv, outerId] at hg; subst hg; left; omega
        have ft : Fresh st₀.next (matchEnvT n k) := by
          rw [← hst₀]
          intro i g hg
          simp only [matchEnvT] at hg
          split at hg
          · simp [Ty.fv, slotId] at hg; subst hg; right; simp; omega
          · simp [Ty.fv, outerId] at hg; subst hg; left; omega
        have d := gSub_sound [] _ _ s t st₀ st (by simp [FramesBelow]) hg fs ft w₀ ws wt st θ'
          (Ext.refl _) good
        -- read back: the source is unchanged, the target is instantiated with the witnesses
        have odd_rigid : ∀ i, θ' (outerId i) = .var (outerId i) := by
          intro i; apply rig
          cases hf : st.isFlex (outerId i)
          · rfl
          · obtain ⟨c, hc⟩ := GSt.isFlex_iff.mp hf
            have := (wst _ hc).1; simp [outerId] at this
        have es : s.subst (L [] matchEnvS θ') = s := by
          conv => rhs; rw [← Sig.subst_var s]
          apply Sig.subst_ext; intro i
          show ((Ty.var (outerId i)).subst θ').subst (back []) = Ty.var i
          rw [show (Ty.var (outerId i)).subst θ' = θ' (outerId i) from rfl, odd_rigid]
          show back [] (outerId i) = _
          simp only [back, outerId, Ctx.depth, show (2 * i + 1) % 2 = 1 by omega,
            show (2 * i + 1) / 2 = i by omega, ite_true, List.map_nil, List.sum_nil, Nat.add_zero]
        have et : t.subst (L [] (matchEnvT n k) θ') =
            t.subst (Subst.inst n k fun i => (θ' (slotId i)).subst (back [])) := by
          apply Sig.subst_ext; intro i
          simp only [L, matchEnvT, Subst.inst]
          split
          · rfl
          · rename_i hi
            rw [show (Ty.var (outerId (i - n + k))).subst θ' = θ' (outerId (i - n + k)) from rfl, odd_rigid]
            show back [] (outerId (i - n + k)) = _
            simp only [back, outerId, Ctx.depth, show (2 * (i - n + k) + 1) % 2 = 1 by omega,
              show (2 * (i - n + k) + 1) / 2 = i - n + k by omega, ite_true, List.map_nil,
              List.sum_nil, Nat.add_zero]
        rw [es, et, hθ'] at d
        exact d
      · cases h

theorem ASig.matchG_sound {k n : Nat} {s t : Sig} {ts : Nat → Ty} (ws : s.WF) (wt : t.WF)
    (h : ASig.matchG (.ex k s) (.ex n t) = some ts) : ASub (.ex k s) (.ex n t) :=
  .ex ts (ASig.matchG_sound' ws wt h)

end RowModules
