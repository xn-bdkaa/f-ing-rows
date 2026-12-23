import RowModules.Archive.SmallRowsStable
import RowModules.Match2GenSolver

/-!
# The checker's solver stabilises in fuel (2026-12-19)

`SolverStable genSolver`: the proposals of the checker's solver no longer change from some fuel
on. With `subS_stable` this gives a terminating small-row checker *with* the real solver.

* D8 (`d8Solver`): its recursions descend their first argument without substituting, so from a
  fuel above that argument's depth (`Sig2.cd`, counting `rcomp` twice since collection
  re-enters it as a record) the result no longer changes (saturation: `glbS_sat`, `lubS_sat`,
  `collectS_sat`). Folds and maps of eventually constant steps are eventually constant (`EvC`).
* The generator (`gSub2`, `matchG2`, `matchFctG2`): a chain of `Option` binds with no fallback,
  so a successful run is unchanged by more fuel (`gSub2_mono`). Its result is therefore
  eventually constant even when it does not terminate (then it is `none` at every fuel).

**Archived (2026-12-23).** Superseded by the stratified checker (`StratRows.lean`, `Official.lean`);
kept for later research. Built by `lake build RowModulesArchive`.
-/

namespace RowModules

/-! ## Eventually constant functions of the fuel -/

/-- `g` is eventually constant. -/
def EvC {α : Type} (g : Nat → α) : Prop := ∃ f₀, ∀ f ≥ f₀, g f = g f₀

theorem EvC.const {α : Type} (a : α) : EvC (fun _ => a) := ⟨0, fun _ _ => rfl⟩

theorem EvC.of_eq {α : Type} {g g' : Nat → α} (h : ∀ f, g f = g' f) (hs : EvC g') : EvC g := by
  obtain ⟨f₀, hf⟩ := hs
  exact ⟨f₀, fun f hf' => by rw [h, h]; exact hf f hf'⟩

theorem EvC.of_ev {α : Type} {g g' : Nat → α} (h : ∃ f₁, ∀ f ≥ f₁, g f = g' f) (hs : EvC g') :
    EvC g := by
  obtain ⟨f₁, h₁⟩ := h
  obtain ⟨f₀, h₀⟩ := hs
  refine ⟨max f₀ f₁, fun f hf => ?_⟩
  rw [h₁ f (by omega), h₁ (max f₀ f₁) (by omega), h₀ f (by omega), h₀ (max f₀ f₁) (by omega)]

/-- From some fuel on, `g` equals a fixed value. -/
theorem EvC.of_lim {α : Type} {g : Nat → α} (a : α) (h : ∃ f₁, ∀ f ≥ f₁, g f = a) : EvC g :=
  EvC.of_ev (g' := fun _ => a) h (EvC.const a)

theorem EvC.lim {α : Type} {g : Nat → α} (h : EvC g) : ∃ a f₁, ∀ f ≥ f₁, g f = a := by
  obtain ⟨f₀, h₀⟩ := h
  exact ⟨g f₀, f₀, h₀⟩

/-- Two eventually constant functions, combined. -/
theorem EvC.map₂ {α β γ : Type} {g : Nat → α} {h : Nat → β} (F : Nat → α → β → γ)
    (hg : EvC g) (hh : EvC h) (hF : ∀ a b, EvC (fun f => F f a b)) : EvC (fun f => F f (g f) (h f)) := by
  obtain ⟨a, fa, ha⟩ := hg.lim
  obtain ⟨b, fb, hb⟩ := hh.lim
  exact EvC.of_ev ⟨max fa fb, fun f hf => by
    rw [ha f (by omega), hb f (by omega)]⟩ (hF a b)

/-- One eventually constant function, then a step depending on its value. -/
theorem EvC.bind {α β : Type} {g : Nat → α} (F : Nat → α → β) (hg : EvC g)
    (hF : ∀ a, EvC (fun f => F f a)) : EvC (fun f => F f (g f)) := by
  obtain ⟨a, fa, ha⟩ := hg.lim
  exact EvC.of_ev ⟨fa, fun f hf => by rw [ha f hf]⟩ (hF a)

/-! ## A depth for the D8 recursions -/

mutual
  /-- Depth, with `rcomp` counted twice (collection re-enters it as a record). -/
  def Sig2.cd : Sig2 → Nat
    | .val _ => 1
    | .typ _ => 1
    | .sig x => x.cd + 1
    | .str r => r.cd + 1
    | .rcomp r => r.cd + 2
    | .fct _ s x => max s.cd x.cd + 1
  def ASig2.cd : ASig2 → Nat
    | .ex _ s => s.cd + 1
  def Row2.cd : Row2 → Nat
    | .nil => 0
    | .cons _ s r => max s.cd r.cd
    | .tail t => t.cd
  def Tail2.cd : Tail2 → Nat
    | .var _ => 0
    | .nest r => r.cd
end

mutual
  theorem Row2.fields_cd : ∀ r : Row2, ∀ p ∈ r.fields, p.2.cd ≤ r.cd
    | .nil, p, h => by simp [Row2.fields] at h
    | .cons l s r, p, h => by
        simp only [Row2.fields, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [Row2.cd]; omega
        · have := Row2.fields_cd r p h
          simp only [Row2.cd]; omega
    | .tail t, p, h => by
        have := Tail2.fields_cd t p h
        simpa [Row2.cd] using this
  theorem Tail2.fields_cd : ∀ t : Tail2, ∀ p ∈ t.fields, p.2.cd ≤ t.cd
    | .var _, p, h => by simp [Tail2.fields] at h
    | .nest r, p, h => by
        have := Row2.fields_cd r p h
        simpa [Tail2.cd] using this
end

theorem Sig2.cd_pos : ∀ s : Sig2, 1 ≤ s.cd
  | .val _ | .typ _ => by simp [Sig2.cd]
  | .sig _ | .str _ | .rcomp _ | .fct .. => by simp [Sig2.cd]

theorem List.mapM_congr' {α β : Type} {F G : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, F a = G a) → l.mapM F = l.mapM G
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons]
    rw [h a (by simp), List.mapM_congr' l (fun b hb => h b (by simp [hb]))]

theorem List.filterMap_congr' {α β : Type} {F G : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, F a = G a) → l.filterMap F = l.filterMap G
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons]
    rw [h a (by simp), List.filterMap_congr' l (fun b hb => h b (by simp [hb]))]

/-! ## Saturation of ⊓ and ⊔ -/

mutual
  theorem glbS_sat : ∀ (f g : Nat) (Γ : Ctx2) (s₁ s₂ : Sig2), s₁.cd ≤ f → s₁.cd ≤ g →
      glbS f Γ s₁ s₂ = glbS g Γ s₁ s₂
    | 0, _, _, s₁, _, h, _ => absurd h (by have := Sig2.cd_pos s₁; omega)
    | _, 0, _, s₁, _, _, h => absurd h (by have := Sig2.cd_pos s₁; omega)
    | f + 1, g + 1, Γ, s₁, s₂, hf, hg => by
        cases s₁ <;> cases s₂
        case fct.fct ks d₁ x₁ ks' d₂ x₂ =>
          rcases x₁ with ⟨k₁, c₁⟩
          rcases x₂ with ⟨k₂, c₂⟩
          cases ks <;> cases ks' <;> cases k₁ <;> cases k₂
          all_goals try (simp only [glbS]; done)
          simp only [Sig2.cd, ASig2.cd] at hf hg
          simp only [glbS]
          rw [glbS_sat f g Γ c₁ c₂ (by omega) (by omega),
            lubS_sat f g d₁ d₂ (by omega) (by omega)]
        case str.str r₁ r₂ =>
          simp only [Sig2.cd] at hf hg
          simp only [glbS]
          congr 1
          apply List.mapM_congr'
          intro p hp
          have := Row2.fields_cd r₁ p hp
          split
          · rw [glbS_sat f g Γ p.2 _ (by omega) (by omega)]
          · rfl
        all_goals simp only [glbS]
  theorem lubS_sat : ∀ (f g : Nat) (s₁ s₂ : Sig2), s₁.cd ≤ f → s₁.cd ≤ g →
      lubS f s₁ s₂ = lubS g s₁ s₂
    | 0, _, s₁, _, h, _ => absurd h (by have := Sig2.cd_pos s₁; omega)
    | _, 0, s₁, _, _, h => absurd h (by have := Sig2.cd_pos s₁; omega)
    | f + 1, g + 1, s₁, s₂, hf, hg => by
        cases s₁ <;> cases s₂
        case fct.fct ks d₁ x₁ ks' d₂ x₂ =>
          rcases x₁ with ⟨k₁, c₁⟩
          rcases x₂ with ⟨k₂, c₂⟩
          cases ks <;> cases ks' <;> cases k₁ <;> cases k₂
          all_goals try (simp only [lubS]; done)
          simp only [Sig2.cd, ASig2.cd] at hf hg
          simp only [lubS]
          rw [glbS_sat f g [] d₁ d₂ (by omega) (by omega),
            lubS_sat f g c₁ c₂ (by omega) (by omega)]
        case str.str r₁ r₂ =>
          simp only [Sig2.cd] at hf hg
          simp only [lubS]
          congr 2; congr 1
          apply List.filterMap_congr'
          intro p hp
          have := Row2.fields_cd r₁ p hp
          cases r₂.lookup p.1 with
          | none => rfl
          | some c₂ => simp only [Option.bind_some]; rw [lubS_sat f g p.2 c₂ (by omega) (by omega)]
        all_goals simp only [lubS]
end

/-! ## Saturation of bound collection -/

theorem Row2.lookup_cd {r : Row2} {l : Label} {c : Sig2} (h : r.lookup l = some c) : c.cd ≤ r.cd :=
  Row2.fields_cd r (l, c) (List.mem_of_lookup h)

mutual
  theorem collectS_sat (n : Nat) : ∀ (f g da db : Nat) (pos : Bool) (a b : Sig2), a.cd ≤ f →
      a.cd ≤ g → collectS n f da db pos a b = collectS n g da db pos a b
    | 0, _, _, _, _, a, _, h, _ => absurd h (by have := Sig2.cd_pos a; omega)
    | _, 0, _, _, _, a, _, _, h => absurd h (by have := Sig2.cd_pos a; omega)
    | f + 1, g + 1, da, db, pos, a, b, hf, hg => by
        cases a <;> cases b
        case fct.fct ka sa xa kb sb xb =>
          simp only [Sig2.cd] at hf hg
          simp only [collectS]
          rw [collectS_sat n f g _ _ _ sa sb (by omega) (by omega),
            collectA_sat n f g _ _ _ xa xb (by omega) (by omega)]
        case str.str ra rb =>
          simp only [Sig2.cd] at hf hg
          simp only [collectS]
          congr 1
          funext acc p
          split
          · rename_i ca hl
            have := Row2.lookup_cd hl
            rw [collectS_sat n f g _ _ _ ca _ (by omega) (by omega)]
          · rfl
        case rcomp.rcomp ra rb =>
          simp only [Sig2.cd] at hf hg
          simp only [collectS]
          rw [collectS_sat n f g _ _ pos (.str ra) (.str rb) (by simp [Sig2.cd]; omega)
              (by simp [Sig2.cd]; omega),
            collectS_sat n f g _ _ (!pos) (.str ra) (.str rb) (by simp [Sig2.cd]; omega)
              (by simp [Sig2.cd]; omega)]
        case sig.sig xa xb =>
          simp only [Sig2.cd] at hf hg
          simp only [collectS]
          rw [collectA_sat n f g _ _ pos xa xb (by omega) (by omega),
            collectA_sat n f g _ _ (!pos) xa xb (by omega) (by omega)]
        all_goals simp only [collectS]
  theorem collectA_sat (n : Nat) : ∀ (f g da db : Nat) (pos : Bool) (a b : ASig2), a.cd ≤ f →
      a.cd ≤ g → collectA n f da db pos a b = collectA n g da db pos a b
    | 0, _, _, _, _, .ex _ s, _, h, _ => absurd h (by simp [ASig2.cd])
    | _, 0, _, _, _, .ex _ s, _, _, h => absurd h (by simp [ASig2.cd])
    | f + 1, g + 1, da, db, pos, .ex ka sa, .ex kb sb, hf, hg => by
        simp only [ASig2.cd] at hf hg
        simp only [collectA]
        rw [collectS_sat n f g _ _ pos sa sb (by omega) (by omega)]
end

/-! ## D8 is eventually constant -/

theorem glbS_evc (Γ : Ctx2) (s₁ s₂ : Sig2) : EvC (fun f => glbS f Γ s₁ s₂) :=
  EvC.of_lim _ ⟨s₁.cd, fun f hf => glbS_sat f s₁.cd Γ s₁ s₂ hf (Nat.le_refl _)⟩

theorem collectA_evc (n da db : Nat) (pos : Bool) (a b : ASig2) :
    EvC (fun f => collectA n f da db pos a b) :=
  EvC.of_lim _ ⟨a.cd, fun f hf => collectA_sat n f a.cd da db pos a b hf (Nat.le_refl _)⟩

theorem foldlM_glb_evc (Γ : Ctx2) : ∀ (cs : List Sig2) (c : Sig2),
    EvC (fun f => cs.foldlM (init := c) fun acc u => glbS f Γ acc u)
  | [], c => EvC.const _
  | u :: cs, c => by
    refine EvC.of_eq (fun f => by rw [List.foldlM_cons]; rfl)
      (EvC.bind (fun f o => o.bind fun acc => cs.foldlM (init := acc) fun acc u => glbS f Γ acc u)
        (glbS_evc Γ c u) (fun o => ?_))
    cases o with
    | none => exact EvC.const _
    | some acc => exact EvC.of_eq (fun f => rfl) (foldlM_glb_evc Γ cs acc)

theorem glbList_evc (Γ : Ctx2) (cs : List Sig2) : EvC (fun f => glbList f Γ cs) := by
  cases cs with
  | nil => exact EvC.const _
  | cons c cs => exact EvC.of_eq (fun f => rfl) (foldlM_glb_evc Γ cs c)

/-- Finitely many eventually constant functions are constant from a common fuel on. -/
theorem EvC.forall_list {α β : Type} (G : Nat → α → β) :
    ∀ (l : List α), (∀ a ∈ l, EvC (fun f => G f a)) → ∃ f₁, ∀ f ≥ f₁, ∀ a ∈ l, G f a = G f₁ a
  | [], _ => ⟨0, fun _ _ _ h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨fa, ha⟩ := h a (by simp)
    obtain ⟨fl, hl⟩ := EvC.forall_list G l (fun b hb => h b (by simp [hb]))
    refine ⟨max fa fl, fun f hf b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (ha f (by omega)).trans (ha (max fa fl) (by omega)).symm
    · rw [hl f (by omega) b hb, hl (max fa fl) (by omega) b hb]

theorem solveRow_evc (Γ : Ctx2) (j : Nat) (b : Bounds) : EvC (fun f => solveRow f Γ j b) := by
  obtain ⟨f₁, h₁⟩ := EvC.forall_list (fun f cs => glbList f Γ cs)
    (((b.1.filter (·.1 == j)).map (·.2.1)).eraseDups.map fun l =>
      ((b.1.filter (·.1 == j)).filter (·.2.1 == l)).map (·.2.2))
    (fun cs _ => glbList_evc Γ cs)
  refine ⟨f₁, fun f hf => ?_⟩
  simp only [solveRow]
  congr 1
  apply List.mapM_congr'
  intro l hl
  rw [h₁ f hf _ (List.mem_map.mpr ⟨l, hl, rfl⟩)]

theorem List.foldl_congr' {α β : Type} {F G : β → α → β} :
    ∀ (l : List α) (init : β), (∀ a ∈ l, ∀ acc, F acc a = G acc a) → l.foldl F init = l.foldl G init
  | [], _, _ => rfl
  | a :: l, init, h => by
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact List.foldl_congr' l _ (fun b hb => h b (by simp [hb]))

/-- `d8Solver` with its fuel-dependent steps as parameters. -/
def d8Core (ks : List Kind2) (probs : List Prob) (C : Prob → Bounds)
    (S : Nat → Bounds → Option Tail2) : Option ((Nat → Ty) × (Nat → Tail2)) :=
  let b : Bounds := probs.foldl (init := ([], [])) fun acc p => (acc.1 ++ (C p).1, acc.2 ++ (C p).2)
  let rsL := (List.range ks.length).mapM fun i =>
    match (ks[i]? : Option Kind2) with
    | some (Kind2.row _) => S i b
    | _ => some (.var 0)
  let tys : Nat → Ty := match probs with
    | [(.ex [] tgt, .ex [] src, false)] => ((wits ks src tgt).map (·.1)).getD fun _ => .int
    | [(_, _, true), (.ex [] s, .ex [] s', false)] => ((wits ks s' s).map (·.1)).getD fun _ => .int
    | _ => fun _ => .int
  rsL.map fun rsL => (tys, fun i => rsL.getD i (.var 0))

theorem d8Solver_core (f : Nat) (Γ : Ctx2) (ks : List Kind2) (probs : List Prob) :
    d8Solver f Γ ks probs = d8Core ks probs (fun p => collectA ks.length f 0 0 p.2.2 p.1 p.2.1)
      (fun i b => solveRow f Γ i b) := by
  simp only [d8Solver, d8Core]
  congr 3

theorem d8Core_congr {ks : List Kind2} {probs : List Prob} {C C' : Prob → Bounds}
    {S S' : Nat → Bounds → Option Tail2} (hC : ∀ p ∈ probs, C p = C' p)
    (hS : ∀ i < ks.length, ∀ b, S i b = S' i b) : d8Core ks probs C S = d8Core ks probs C' S' := by
  simp only [d8Core]
  rw [List.foldl_congr' probs _ (G := fun acc p => (acc.1 ++ (C' p).1, acc.2 ++ (C' p).2))
    (fun p hp acc => by rw [hC p hp])]
  congr 1
  apply List.mapM_congr'
  intro i hi
  split
  · exact hS i (List.mem_range.mp hi) _
  · rfl

theorem d8Solver_evc (Γ : Ctx2) (ks : List Kind2) (probs : List Prob) :
    EvC (fun f => d8Solver f Γ ks probs) := by
  obtain ⟨f₁, h₁⟩ := EvC.forall_list (fun f (p : Prob) => collectA ks.length f 0 0 p.2.2 p.1 p.2.1)
    probs (fun p _ => collectA_evc _ _ _ _ _ _)
  -- with the bounds fixed, each row's solution is eventually constant
  let B : Bounds := probs.foldl (init := ([], [])) fun acc p =>
    (acc.1 ++ (collectA ks.length f₁ 0 0 p.2.2 p.1 p.2.1).1,
     acc.2 ++ (collectA ks.length f₁ 0 0 p.2.2 p.1 p.2.1).2)
  obtain ⟨f₂, h₂⟩ := EvC.forall_list (fun f i => solveRow f Γ i B) (List.range ks.length)
    (fun i _ => solveRow_evc Γ i B)
  refine ⟨max f₁ f₂, fun f hf => ?_⟩
  simp only
  rw [d8Solver_core, d8Solver_core,
    d8Core_congr (C' := fun p => collectA ks.length f₁ 0 0 p.2.2 p.1 p.2.1)
      (S' := fun i b => solveRow f Γ i b) (fun p hp => h₁ f (by omega) p hp) (fun _ _ _ => rfl),
    d8Core_congr (C := fun p => collectA ks.length (max f₁ f₂) 0 0 p.2.2 p.1 p.2.1)
      (C' := fun p => collectA ks.length f₁ 0 0 p.2.2 p.1 p.2.1)
      (S' := fun i b => solveRow (max f₁ f₂) Γ i b) (fun p hp => h₁ _ (by omega) p hp)
      (fun _ _ _ => rfl)]
  simp only [d8Core]
  congr 1
  apply List.mapM_congr'
  intro i hi
  split
  · exact (h₂ f (by omega) i hi).trans (h₂ (max f₁ f₂) (by omega) i hi).symm
  · rfl

/-! ## The generator: a successful run is unchanged by more fuel -/

/-- A fold that stays `none` once `none`, whose successful steps are preserved. -/
theorem foldl_step_mono {α σ : Type} {F G : Option σ → α → Option σ} :
    ∀ (l : List α), (∀ a ∈ l, F none a = none) →
      (∀ a ∈ l, ∀ x y, F (some x) a = some y → G (some x) a = some y) →
      ∀ init r, l.foldl F init = some r → l.foldl G init = some r
  | [], _, _, _, _, h => h
  | a :: l, hn, hs, init, r, h => by
    simp only [List.foldl_cons] at h ⊢
    have hn' : ∀ b ∈ l, F none b = none := fun b hb => hn b (by simp [hb])
    have hs' := fun b hb => hs b (List.mem_cons_of_mem a hb)
    have hnone : ∀ (l' : List α), (∀ b ∈ l', F none b = none) → l'.foldl F none = none := by
      intro l' h'
      induction l' with
      | nil => rfl
      | cons b l' ih =>
        simp only [List.foldl_cons, h' b (by simp)]
        exact ih (fun c hc => h' c (by simp [hc]))
    cases init with
    | none =>
      rw [hn a (by simp), hnone l hn'] at h; cases h
    | some x =>
      cases e : F (some x) a with
      | none => rw [e, hnone l hn'] at h; cases h
      | some y =>
        rw [e] at h
        rw [hs a (by simp) x y e]
        exact foldl_step_mono l hn' hs' (some y) r h

mutual
  theorem gSub2_mono (Γ : Ctx2) : ∀ (f : Nat) (sc : Scope) (s t : Sig2) (st st' : G2),
      gSub2 Γ f sc s t st = some st' → gSub2 Γ (f + 1) sc s t st = some st'
    | 0, _, _, _, _, _, h => by simp [gSub2] at h
    | f + 1, sc, s, t, st, st', h => by
        cases s <;> cases t
        all_goals try (simp only [gSub2] at h ⊢; exact h)
        case str.str r r' =>
          simp only [gSub2] at h ⊢
          exact gRec2_mono Γ f sc r r' st st' h
        case rcomp.rcomp r r' =>
          simp only [gSub2] at h ⊢
          obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          rw [gRec2_mono Γ f sc r r' st m h₁]
          exact gRec2_mono Γ f sc r' r m st' h₂
        case sig.sig x y =>
          simp only [gSub2] at h ⊢
          obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
          rw [gASub2_mono Γ f sc x y st m h₁]
          exact gASub2_mono Γ f sc y x m st' h₂
        case fct.fct ks s₀ x ks' s' x' =>
          simp only [gSub2] at h ⊢
          split at h
          · cases h
          · rename_i st₂ σw hw
            try rw [hw]
            try simp only at h ⊢
            obtain ⟨m, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
            rw [gSub2_mono Γ f _ _ _ _ m h₁]
            exact gASub2_mono Γ f _ _ _ m st' h₂
  termination_by f _ _ _ _ _ _ => 2 * f
  theorem gASub2_mono (Γ : Ctx2) : ∀ (f : Nat) (sc : Scope) (x y : ASig2) (st st' : G2),
      gASub2 Γ f sc x y st = some st' → gASub2 Γ (f + 1) sc x y st = some st'
    | 0, _, _, _, _, _, h => by simp [gASub2] at h
    | f + 1, sc, .ex ks s, .ex ks' s', st, st', h => by
        simp only [gASub2] at h ⊢
        split at h
        · cases h
        · rename_i st₂ σw hw
          try rw [hw]
          exact gSub2_mono Γ f _ _ _ _ st' h
  termination_by f _ _ _ _ _ _ => 2 * f
  theorem gRec2_mono (Γ : Ctx2) : ∀ (f : Nat) (sc : Scope) (r r' : Row2) (st st' : G2),
      gRec2 Γ f sc r r' st = some st' → gRec2 Γ (f + 1) sc r r' st = some st'
    | f, sc, r, r', st, st', h => by
        simp only [gRec2] at h ⊢
        split at h
        · rename_i ht
          rw [ite_eq_left_iff.mpr (fun h => absurd ht h)]
          refine foldl_step_mono _ (fun a _ => ?_) (fun a _ x y hxy => ?_) _ _ h
          · obtain ⟨⟨l, t⟩, _⟩ := a; rfl
          · obtain ⟨⟨l, t⟩, _⟩ := a
            simp only [Option.bind_some] at hxy ⊢
            split at hxy
            · rename_i s hl
              try rw [hl]
              exact gSub2_mono Γ f sc s t x y hxy
            · cases hxy
        · cases h
  termination_by f _ _ _ _ _ _ => 2 * f + 1
end

/-- A function into `Option` whose `some` values persist is eventually constant. -/
theorem EvC.of_mono {α : Type} {g : Nat → Option α}
    (h : ∀ f a, g f = some a → g (f + 1) = some a) : EvC g := by
  by_cases hex : ∃ f a, g f = some a
  · obtain ⟨f₁, a, ha⟩ := hex
    refine EvC.of_lim (some a) ⟨f₁, fun f hf => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, f = f₁ + k := ⟨f - f₁, by omega⟩
    induction k with
    | zero => exact ha
    | succ k ih => exact h _ _ (ih (by omega))
  · refine EvC.of_lim none ⟨0, fun f _ => ?_⟩
    cases e : g f with
    | none => rfl
    | some a => exact absurd ⟨f, a, e⟩ hex

theorem matchG2_mono (Γ : Ctx2) (x y : ASig2) :
    ∀ f a, matchG2 f Γ x y = some a → matchG2 (f + 1) Γ x y = some a := by
  intro f a h
  obtain ⟨ks, s⟩ := x
  obtain ⟨ks', s'⟩ := y
  simp only [matchG2] at h ⊢
  split at h
  · cases h
  · rename_i st₂ σw hw
    try rw [hw]
    try simp only at h ⊢
    split at h
    · cases h
    · rename_i st hst
      rw [gSub2_mono Γ f _ _ _ _ st hst]
      exact h

theorem matchFctG2_mono (Γ : Ctx2) (ks : List Kind2) (s : Sig2) (x : ASig2) (s' : Sig2)
    (x' : ASig2) : ∀ f a, matchFctG2 f Γ ks s x s' x' = some a →
      matchFctG2 (f + 1) Γ ks s x s' x' = some a := by
  intro f a h
  simp only [matchFctG2] at h ⊢
  split at h
  · cases h
  · rename_i st₂ σw hw
    try rw [hw]
    try simp only at h ⊢
    split at h
    · cases h
    · rename_i st₃ h₃
      rw [gSub2_mono Γ f _ _ _ _ st₃ h₃]
      try simp only at h ⊢
      split at h
      · cases h
      · rename_i st h₄
        rw [gASub2_mono Γ f _ _ _ _ st h₄]
        exact h

/-! ## The checker's solver -/

theorem rawGenSolver_evc (Γ : Ctx2) (ks : List Kind2) (probs : List Prob) :
    EvC (fun f => rawGenSolver f Γ ks probs) := by
  unfold rawGenSolver
  split
  · split
    · exact d8Solver_evc Γ ks _
    · exact EvC.of_mono (matchG2_mono Γ _ _)
  · split
    · exact d8Solver_evc Γ ks _
    · exact EvC.of_mono (matchFctG2_mono Γ ks _ _ _ _)
  · exact d8Solver_evc Γ ks _

theorem Solver.guard_evc {sv : Solver} (Γ : Ctx2) (ks : List Kind2) (probs : List Prob)
    (h : EvC (fun f => sv f Γ ks probs)) : EvC (fun f => sv.guard f Γ ks probs) :=
  EvC.of_eq (fun f => rfl)
    (EvC.bind (fun _ o => Solver.guard (fun _ _ _ _ => o) 0 Γ ks probs) h (fun _ => EvC.const _))

/-- **The checker's solver stabilises in fuel.** -/
theorem genSolver_stable : SolverStable genSolver := fun Γ ks probs =>
  Solver.guard_evc Γ ks probs (rawGenSolver_evc Γ ks probs)

/-- **The small-row checker with the real solver terminates**: its answer no longer changes from
some fuel on. -/
theorem subS_stable_gen (Γ : Ctx2) (s t : Sig2) :
    ∃ f₀, ∀ f ≥ f₀, subS genSolver f Γ s t = subS genSolver f₀ Γ s t :=
  subS_stable genSolver_stable Γ s t

end RowModules
