import RowModules.UndecidableEq

/-!
# Without levels, the specification's subtyping is undecidable: the reduction (2026-12-23)

`UH`, `UA`: the specification's subtyping (`Sub2.lean`) without the level condition, and with well-kinded,
well-formed witnesses. Row components are compared by subtyping both ways, as in the specification.

`halts_iff_spec`: a closed rowing machine halts if and only if its encoding is a subtype of `L`. So levels, or some
other restriction, are needed for a decidable system: `decideHaltsSpec`.

From a derivation to a run, the induction is on the cost (`UndecidableU.lean`). The witnesses that a
derivation uses are only equivalent to the registers. Replacing them by the registers is free
(`free_equiv`), and each step of the machine puts a register, which has content, for a parameter.
-/

open RowModules

namespace RowMachine

/-! ## The plain relation -/

mutual
  /-- `Γ ⊢ s ≤ t` without levels. -/
  inductive UH : Ctx2 → Sig2 → Sig2 → Prop
    | refl {Γ s} : UH Γ s s
    | sig {Γ x y} : UA Γ x y → UA Γ y x → UH Γ (.sig x) (.sig y)
    | str {Γ r₁ r₂} : UF Γ r₁ r₂.fields → r₁.TailLe r₂ → UH Γ (.str r₁) (.str r₂)
    | rcomp {Γ r₁ r₂} : UH Γ (.str r₁) (.str r₂) → UH Γ (.str r₂) (.str r₁) → UH Γ (.rcomp r₁) (.rcomp r₂)
    | fct {Γ ks ks' s x s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) : Subst2.WitOk (ks' ++ Γ) ks ts rs →
        UH (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        UA (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        UH Γ (.fct ks s x) (.fct ks' s' x')
  inductive UA : Ctx2 → ASig2 → ASig2 → Prop
    | ex {Γ ks ks' s s'} (ts : Nat → Ty) (rs : Nat → Tail2) : Subst2.WitOk (ks ++ Γ) ks' ts rs →
        UH (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) → UA Γ (.ex ks s) (.ex ks' s')
  inductive UF : Ctx2 → Row2 → List (Label × Sig2) → Prop
    | nil {Γ r} : UF Γ r []
    | cons {Γ r l s₁ s₂ fs} : (l, s₁) ∈ r.fields → UH Γ s₁ s₂ → UF Γ r fs → UF Γ r ((l, s₂) :: fs)
end

mutual
  theorem UH.cost : ∀ {Γ : Ctx2} {a b : Sig2}, UH Γ a b → ∃ n c, CH Γ n c a b
    | _, _, _, .refl => ⟨0, 0, .refl⟩
    | _, _, _, .sig h₁ h₂ => by
        obtain ⟨n, c, d⟩ := UA.cost h₁; obtain ⟨m, e, f⟩ := UA.cost h₂
        exact ⟨max n m + 1, max c e, .sig (d.mono (by omega) (by omega)) (f.mono (by omega) (by omega))⟩
    | _, _, _, .str g t => by obtain ⟨n, c, d⟩ := UF.cost g; exact ⟨n + 1, c, .str d t⟩
    | _, _, _, .rcomp h₁ h₂ => by
        obtain ⟨n, c, d⟩ := UH.cost h₁; obtain ⟨m, e, f⟩ := UH.cost h₂
        exact ⟨max n m + 1, max c e, .rcomp (d.mono (by omega) (by omega)) (f.mono (by omega) (by omega))⟩
    | _, _, _, .fct ts rs w h₁ h₂ => by
        obtain ⟨n, c, d⟩ := UH.cost h₁; obtain ⟨m, e, f⟩ := UA.cost h₂
        exact ⟨max n m + 1, max c e + 1, .fct ts rs w (.inl rfl) (d.mono (by omega) (by omega))
          (f.mono (by omega) (by omega))⟩
  theorem UA.cost : ∀ {Γ : Ctx2} {x y : ASig2}, UA Γ x y → ∃ n c, CA Γ n c x y
    | _, _, _, .ex ts rs w h => by obtain ⟨n, c, d⟩ := UH.cost h; exact ⟨n + 1, c, .ex ts rs w d⟩
  theorem UF.cost : ∀ {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)}, UF Γ r fs → ∃ n c, CF Γ n c r fs
    | _, _, _, .nil => ⟨0, 0, .nil⟩
    | _, _, _, .cons hm h g => by
        obtain ⟨n, c, d⟩ := UH.cost h; obtain ⟨m, e, f⟩ := UF.cost g
        exact ⟨max n m, max c e, .cons hm (d.mono (by omega) (by omega)) (f.mono (by omega) (by omega))⟩
end

mutual
  theorem CH.forget : ∀ {Γ : Ctx2} {n c : Nat} {a b : Sig2}, CH Γ n c a b → UH Γ a b
    | _, _, _, _, _, .refl => .refl
    | _, _, _, _, _, .sig h₁ h₂ => .sig (CA.forget h₁) (CA.forget h₂)
    | _, _, _, _, _, .str g t => .str (CF.forget g) t
    | _, _, _, _, _, .rcomp h₁ h₂ => .rcomp (CH.forget h₁) (CH.forget h₂)
    | _, _, _, _, _, .fct ts rs w _ h₁ h₂ => .fct ts rs w (CH.forget h₁) (CA.forget h₂)
  theorem CA.forget : ∀ {Γ : Ctx2} {n c : Nat} {x y : ASig2}, CA Γ n c x y → UA Γ x y
    | _, _, _, _, _, .ex ts rs w h => .ex ts rs w (CH.forget h)
  theorem CF.forget : ∀ {Γ : Ctx2} {n c : Nat} {r : Row2} {fs : List (Label × Sig2)}, CF Γ n c r fs → UF Γ r fs
    | _, _, _, _, _, .nil => .nil
    | _, _, _, _, _, .cons hm h g => .cons hm (CH.forget h) (CF.forget g)
end

/-! ## Equivalent rows may be exchanged -/

/-- Equivalent, at any cost. -/
def Eqv (Γ : Ctx2) (a b : Sig2) : Prop := ∃ n c, CH Γ n c a b ∧ CH Γ n c b a

theorem Eqv.of {Γ : Ctx2} {n c n' c' : Nat} {a b : Sig2} (h₁ : CH Γ n c a b) (h₂ : CH Γ n' c' b a) :
    Eqv Γ a b := ⟨max n n', max c c', h₁.mono (by omega) (by omega), h₂.mono (by omega) (by omega)⟩
theorem Eqv.rfl' {Γ : Ctx2} (a : Sig2) : Eqv Γ a a := ⟨0, 0, .refl, .refl⟩

theorem ofRen_ok {Γ : Ctx2} (ks : List Kind2) : (Subst2.ofRen (· + ks.length)).Ok Γ (ks ++ Γ) := by
  have h := renOk_shift ks Γ
  refine ⟨fun i hi => h i _ hi, fun i L hi => ?_⟩
  have hg := h i _ hi
  exact ⟨⟨L, hg⟩, trivial, Tail2.var_fits hg⟩

/-- Two substitutions with equivalent rows. -/
structure SEqv (Γ : Ctx2) (σ τ : Subst2) : Prop where
  ty : σ.ty = τ.ty
  row : ∀ i, Eqv Γ (.str (.tail (σ.row i))) (.str (.tail (τ.row i)))

theorem SEqv.lift {Γ : Ctx2} {σ τ : Subst2} (h : SEqv Γ σ τ) (ks : List Kind2) :
    SEqv (ks ++ Γ) (σ.lift ks.length) (τ.lift ks.length) := by
  refine ⟨by simp only [Subst2.lift, h.ty], fun i => ?_⟩
  simp only [Subst2.lift]
  split
  · exact Eqv.rfl' _
  · obtain ⟨n, c, d, e⟩ := h.row (i - ks.length)
    refine ⟨n, c, ?_, ?_⟩
    · have := d.subst (ofRen_ok ks)
      simpa only [Sig2.subst, Row2.subst, Tail2.shift, Tail2.rename_eq_subst] using this
    · have := e.subst (ofRen_ok ks)
      simpa only [Sig2.subst, Row2.subst, Tail2.shift, Tail2.rename_eq_subst] using this

theorem CH.under {Γ : Ctx2} {n c : Nat} {ks : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : CH (ks ++ Γ) n c s' s) (k : CA (ks ++ Γ) n c x x') : CH Γ (n + 1) (c + 1) (.fct ks s x) (.fct ks s' x') := by
  refine .fct Ty.var Tail2.var (WOk.self Γ ks) (.inl rfl) ?_ ?_
  · rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact h
  · rw [ASig2.subst_ext (Subst2.inst_self _), ASig2.subst_id]; exact k

theorem CA.under {Γ : Ctx2} {n c : Nat} {ks : List Kind2} {s s' : Sig2} (h : CH (ks ++ Γ) n c s s') :
    CA Γ (n + 1) c (.ex ks s) (.ex ks s') := by
  refine .ex Ty.var Tail2.var (WOk.self Γ ks) ?_
  rw [Sig2.subst_ext (Subst2.inst_self _), Sig2.subst_id]; exact h

/-- Records whose named fields are equivalent, with equivalent tails. -/
theorem str_congr {Γ : Ctx2} {σ τ : Subst2} (h : SEqv Γ σ τ) (r : Row2)
    (hf : ∀ p ∈ r.fields, Eqv Γ (p.2.subst σ) (p.2.subst τ)) :
    Eqv Γ (.str (r.subst σ)) (.str (r.subst τ)) := by
  have half : ∀ {σ τ : Subst2}, (∀ i, ∃ n c, CH Γ n c (.str (.tail (σ.row i))) (.str (.tail (τ.row i)))) →
      (∀ p ∈ r.fields, ∃ n c, CH Γ n c (p.2.subst σ) (p.2.subst τ)) →
      ∃ n c, CH Γ n c (.str (r.subst σ)) (.str (r.subst τ)) := by
    intro σ τ hr hf
    -- a common cost
    have cost : ∀ fs : List (Label × Sig2), (∀ l s₂, (l, s₂) ∈ fs → ∃ s₁ n c, (l, s₁) ∈ (r.subst σ).fields ∧
        CH Γ n c s₁ s₂) → ∃ n c, CF Γ n c (r.subst σ) fs := by
      intro fs
      induction fs with
      | nil => exact fun _ => ⟨0, 0, .nil⟩
      | cons p fs ih =>
        intro H
        obtain ⟨l, s⟩ := p
        obtain ⟨s₁, n, c, h₁, d⟩ := H l s (List.mem_cons_self ..)
        obtain ⟨m, e, g⟩ := ih fun l s hm => H l s (List.mem_cons_of_mem _ hm)
        exact ⟨max n m, max c e, .cons h₁ (d.mono (by omega) (by omega)) (g.mono (by omega) (by omega))⟩
    obtain ⟨n, c, g⟩ := cost (r.subst τ).fields fun l s hs => by
      rcases mem_sub.mp hs with ⟨s₀, h₀, rfl⟩ | ⟨z, hz, h₀⟩
      · obtain ⟨n, c, d⟩ := hf _ h₀
        exact ⟨_, n, c, mem_sub.mpr (.inl ⟨s₀, h₀, rfl⟩), d⟩
      · obtain ⟨n, c, d⟩ := hr z
        obtain ⟨s₁, h₁, d⟩ := d.str_inv.2 (l := l) (s₂ := s) h₀
        exact ⟨s₁, n, c, mem_sub.mpr (.inr ⟨z, hz, h₁⟩), d⟩
    refine ⟨n + 1, c, .str g ?_⟩
    unfold Row2.TailLe
    rw [Row2.subst_tailVar, Row2.subst_tailVar]
    cases hz : r.tailVar with
    | none => exact .inl rfl
    | some z => obtain ⟨n, c, d⟩ := hr z; exact d.str_inv.1
  obtain ⟨n, c, d⟩ := half (σ := σ) (τ := τ) (fun i => by obtain ⟨n, c, d, -⟩ := h.row i; exact ⟨n, c, d⟩)
    fun p hp => by obtain ⟨n, c, d, -⟩ := hf p hp; exact ⟨n, c, d⟩
  obtain ⟨n', c', d'⟩ := half (σ := τ) (τ := σ) (fun i => by obtain ⟨n, c, -, d⟩ := h.row i; exact ⟨n, c, d⟩)
    fun p hp => by obtain ⟨n, c, -, d⟩ := hf p hp; exact ⟨n, c, d⟩
  exact .of d d'

mutual
  theorem congr_sig : ∀ (t : Sig2) {Γ : Ctx2} {σ τ : Subst2}, SEqv Γ σ τ → Eqv Γ (t.subst σ) (t.subst τ)
    | .val _, _, _, _, h => by simp only [Sig2.subst, h.ty]; exact Eqv.rfl' _
    | .typ _, _, _, _, h => by simp only [Sig2.subst, h.ty]; exact Eqv.rfl' _
    | .sig x, _, _, _, h => by
        obtain ⟨n, c, d, e⟩ := congr_asig x h
        exact ⟨n + 1, c, .sig d e, .sig e d⟩
    | .str r, _, _, _, h => str_congr h r (congr_row r h)
    | .rcomp r, _, _, _, h => by
        obtain ⟨n, c, d, e⟩ := str_congr h r (congr_row r h)
        exact ⟨n + 1, c, .rcomp d e, .rcomp e d⟩
    | .fct ks s x, _, _, _, h => by
        obtain ⟨n, c, d, e⟩ := congr_sig s (h.lift ks)
        obtain ⟨m, k, f, g⟩ := congr_asig x (h.lift ks)
        exact .of (CH.under (n := max n m) (c := max c k) (e.mono (by omega) (by omega)) (f.mono (by omega) (by omega)))
          (CH.under (n := max n m) (c := max c k) (d.mono (by omega) (by omega)) (g.mono (by omega) (by omega)))
  theorem congr_asig : ∀ (x : ASig2) {Γ : Ctx2} {σ τ : Subst2}, SEqv Γ σ τ →
      ∃ n c, CA Γ n c (x.subst σ) (x.subst τ) ∧ CA Γ n c (x.subst τ) (x.subst σ)
    | .ex ks s, _, _, _, h => by
        obtain ⟨n, c, d, e⟩ := congr_sig s (h.lift ks)
        exact ⟨n + 1, c, CA.under d, CA.under e⟩
  theorem congr_row : ∀ (r : Row2) {Γ : Ctx2} {σ τ : Subst2}, SEqv Γ σ τ →
      ∀ p ∈ r.fields, Eqv Γ (p.2.subst σ) (p.2.subst τ)
    | .nil, _, _, _, _, _, hp => by simp [Row2.fields] at hp
    | .cons _ s r, _, _, _, h, p, hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact congr_sig s h
        · exact congr_row r h p hp
    | .tail (.var _), _, _, _, _, _, hp => by simp [Row2.fields, Tail2.fields] at hp
    | .tail (.nest r), _, _, _, h, p, hp => congr_row r h p hp
end

/-! ## The encoding is good, well-kinded and well-formed -/

/-- The row's fields are good. -/
def GoodT (t : Tail2) : Prop := Good (.str (.tail t))

theorem goodT_var (i : Nat) : GoodT (.var i) :=
  .str (by simp [Row2.labels, Row2.fields, Tail2.fields]) fun p hp => by simp [Row2.fields, Tail2.fields] at hp
theorem goodT_one {s : Sig2} (h : Good s) : GoodT (one s) :=
  .str (by simp [one, Row2.labels, Row2.fields, Tail2.fields]) fun p hp => by
    simp [one, Row2.fields, Tail2.fields] at hp; subst hp; exact h

theorem good_regs : ∀ {ts : List Tail2}, (∀ t ∈ ts, GoodT t) → Good (regs ts)
  | [], _ => .str (by simp [Row2.labels, Row2.fields]) fun p hp => by simp [Row2.fields] at hp
  | t :: ts, h => by
      refine .str (by simp [Row2.labels, Row2.fields]) fun p hp => ?_
      simp only [Row2.fields, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .rcomp (h t (by simp))
      · exact good_regs fun u hu => h u (by simp [hu])

theorem good_vars (N : Nat) : ∀ t ∈ vars N, GoodT t := fun t ht => by
  simp only [vars, List.mem_ofFn] at ht
  obtain ⟨i, rfl⟩ := ht; exact goodT_var _

theorem root_regs {i : Nat} : ∀ {ts : List Tail2}, .var i ∈ ts → ∃ r, regs ts = .str r ∧ Root i r
  | t :: ts, h => by
      refine ⟨_, rfl, ?_⟩
      by_cases e : t = .var i
      · subst e; exact .here (l := "h") (by simp [Row2.fields])
      · obtain ⟨r, hr, h'⟩ := root_regs (ts := ts) (by
          rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm e
          · exact h)
        exact .there (l := "t") (r' := r) (by simp [Row2.fields, hr]) h'

theorem mem_vars {N i : Nat} (h : i < N) : Tail2.var i ∈ vars N := List.mem_ofFn.mpr ⟨⟨i, h⟩, rfl⟩

/-- Records with two or three distinct labels. -/
theorem good₂ {a b : Label} {A B : Sig2} (hab : a ≠ b) (hA : Good A) (hB : Good B) :
    Good (.str (.cons a A (.cons b B .nil))) :=
  .str (by simp [Row2.labels, Row2.fields, hab]) fun p hp => by
    simp only [Row2.fields, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
theorem good₃ {a b c : Label} {A B C : Sig2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hA : Good A)
    (hB : Good B) (hC : Good C) : Good (.str (.cons a A (.cons b B (.cons c C .nil)))) :=
  .str (by simp [Row2.labels, Row2.fields, hab, hac, hbc]) fun p hp => by
    simp only [Row2.fields, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
theorem good₁ {a : Label} {A : Sig2} (hA : Good A) : Good (.str (.cons a A .nil)) :=
  .str (by simp [Row2.labels, Row2.fields]) fun p hp => by
    simp only [Row2.fields, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact hA

theorem good_neg {r : Row2} (h : Good (.str r)) : Good (neg (.str r)) :=
  Good.fct (N := 0) h fun _ h => absurd h (Nat.not_lt_zero _)

theorem good_L (N : Nat) : Good (negEx (N + 1) (Lbody N)) := by
  refine .fct (good₃ (by decide) (by decide) (by decide) (.rcomp (goodT_var _)) (good_regs (good_vars N))
    (good₁ (good_neg (good₂ (by decide) (good_regs (good_vars N)) (goodT_var _))))) fun i hi => ?_
  by_cases h : i = N
  · subst h; exact .here (l := "s") (by simp [Row2.fields])
  · obtain ⟨r, hr, h'⟩ := root_regs (mem_vars (show i < N by omega))
    exact .there (l := "r") (r' := r) (by simp [Row2.fields, hr]) h'

theorem good_Lrow (N : Nat) : GoodT (Lrow N) := goodT_one (good_L N)

theorem good_state {N : Nat} {u : Tail2} {us : List Tail2} (hu : GoodT u) (hs : ∀ t ∈ us, GoodT t) :
    Good (state N u us) :=
  good₃ (by decide) (by decide) (by decide) (.rcomp (good_Lrow N)) (good_regs hs) hu

variable {n : Nat}

theorem root_vars {N i : Nat} (hi : i < N) {r : Row2} (h : ("r", regs (vars N)) ∈ r.fields) : Root i r := by
  obtain ⟨r', hr, h'⟩ := root_regs (mem_vars hi)
  exact .there (l := "r") (hr ▸ h) h'

theorem good_enc : ∀ r : RRow n, GoodT (enc r)
  | .var i => goodT_var i
  | .halt => goodT_one (.fct (good₁ (good_regs (good_vars _))) fun i hi => root_vars hi (by simp [Row2.fields]))
  | .abs m => goodT_one (.fct (good₂ (by decide) (good_regs (good_vars _))
      (good₁ (good_neg (good_state (good_enc (m 0)) fun t ht => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact good_enc (m i)))))
      fun i hi => root_vars hi (by simp [Row2.fields]))

theorem good_encM (m : Machine n) : Good (encM m) :=
  good_state (good_enc _) fun t ht => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact good_enc (m i)

/-- Well-kinded and well-formed. -/
def KW (Γ : Ctx2) (s : Sig2) : Prop := s.WK Γ ∧ s.WF Γ
def KWT (Γ : Ctx2) (t : Tail2) : Prop := t.WK Γ ∧ t.WF Γ ∧ t.Fits Γ []

theorem kw_tail {Γ : Ctx2} {t : Tail2} (h : KWT Γ t) : KW Γ (.str (.tail t)) :=
  ⟨h.1, ⟨h.2.2.1, h.2.2.2.1⟩, fun j hj => (h.2.2.2.2.2 j hj).2, h.2.1⟩
theorem kw_comp {Γ : Ctx2} {t : Tail2} (h : KWT Γ t) : KW Γ (.rcomp (.tail t)) := kw_tail h

theorem kw_rec {Γ : Ctx2} {fs : List (Label × Sig2)} (nd : (fs.map Prod.fst).Nodup)
    (nt : tailLabel ∉ fs.map Prod.fst) (h : ∀ p ∈ fs, KW Γ p.2) : KW Γ (.str (Row2.ofFlat fs none)) :=
  ⟨Row2.WK_ofFlat (fun p hp => (h p hp).1) (fun _ h => by cases h),
    Sig2.WF_str_ofFlat nd nt (fun _ h => by cases h) fun p hp => (h p hp).2⟩

theorem kw₁ {Γ : Ctx2} {a : Label} {A : Sig2} (ha : a ≠ tailLabel) (h : KW Γ A) :
    KW Γ (.str (.cons a A .nil)) :=
  kw_rec (fs := [(a, A)]) (by simp) (by simpa using Ne.symm ha) fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact h
theorem kw₂ {Γ : Ctx2} {a b : Label} {A B : Sig2} (hab : a ≠ b) (ha : a ≠ tailLabel) (hb : b ≠ tailLabel)
    (h : KW Γ A) (k : KW Γ B) : KW Γ (.str (.cons a A (.cons b B .nil))) :=
  kw_rec (fs := [(a, A), (b, B)]) (by simp [hab]) (by simp [Ne.symm ha, Ne.symm hb]) fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> assumption
theorem kw₃ {Γ : Ctx2} {a b c : Label} {A B C : Sig2} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ tailLabel) (hb : b ≠ tailLabel) (hc : c ≠ tailLabel) (h : KW Γ A) (k : KW Γ B) (l : KW Γ C) :
    KW Γ (.str (.cons a A (.cons b B (.cons c C .nil)))) :=
  kw_rec (fs := [(a, A), (b, B), (c, C)]) (by simp [hab, hac, hbc]) (by simp [Ne.symm ha, Ne.symm hb, Ne.symm hc])
    fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption

theorem kwt_one {Γ : Ctx2} {s : Sig2} (h : KW Γ s) : KWT Γ (one s) :=
  ⟨⟨h.1, trivial⟩, ⟨h.2, trivial⟩, one_fits Γ s⟩

/-- `Γ` starts with `k` row parameters. -/
def Rows (k : Nat) (Γ : Ctx2) : Prop := ∀ i < k, Γ[i]? = some (.row ⟨[], 0⟩)

theorem Rows.more {k : Nat} {Γ : Ctx2} (h : Rows k Γ) (N : Nat) : Rows (k + N) (kinds N ++ Γ) := fun i hi => by
  by_cases hN : i < N
  · rw [List.getElem?_append_left (by simpa [kinds] using hN)]; simp [kinds, hN]
  · rw [List.getElem?_append_right (by simpa [kinds] using hN), kinds_len]; exact h _ (by omega)

theorem kwt_var {k i : Nat} {Γ : Ctx2} (h : Rows k Γ) (hi : i < k) : KWT Γ (.var i) :=
  ⟨⟨_, h i hi⟩, trivial, Tail2.var_fits (L := ⟨[], 0⟩) (h i hi)⟩

theorem kw_regs {Γ : Ctx2} : ∀ {ts : List Tail2}, (∀ t ∈ ts, KWT Γ t) → KW Γ (regs ts)
  | [], _ => kw_rec (fs := []) (by simp) (by simp) fun _ h => by cases h
  | t :: ts, h => kw₂ (by decide) (by decide) (by decide) (kw_comp (h t (by simp)))
      (kw_regs fun u hu => h u (by simp [hu]))

theorem kw_vars {k N : Nat} {Γ : Ctx2} (h : Rows k Γ) (hN : N ≤ k) : KW Γ (regs (vars N)) :=
  kw_regs fun t ht => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact kwt_var h (by have := i.2; omega)

theorem Root.rooted {i : Nat} {r : Row2} (h : Root i r) : (Sig2.str r).Rooted i := by
  induction h with
  | here h => exact .inr (Row2.RootedIn_of_mem h rfl)
  | there h _ ih => exact .inr (Row2.RootedIn_of_mem h ih)

theorem kw_negEx {Γ : Ctx2} {N : Nat} {r : Row2} (h : KW (kinds N ++ Γ) (.str r)) (hr : ∀ i < N, Root i r) :
    KW Γ (negEx N (.str r)) :=
  ⟨⟨h.1, trivial⟩, fun i hi _ => (hr i (by simpa [kinds] using hi)).rooted, h.2,
    fun i hi => absurd hi (Nat.not_lt_zero i),
    ⟨⟨by simp [Row2.labels, Row2.fields], by simp [Row2.labels, Row2.fields]⟩, fun _ h => by simp [Row2.tailVar] at h, trivial⟩⟩

theorem kw_neg {Γ : Ctx2} {r : Row2} (h : KW Γ (.str r)) : KW Γ (neg (.str r)) :=
  kw_negEx (N := 0) h fun _ h => absurd h (Nat.not_lt_zero _)

theorem kw_L (N : Nat) (Γ : Ctx2) : KW (kinds (N + 1) ++ Γ) (Lbody N) := by
  have h : Rows (N + 1) (kinds (N + 1) ++ Γ) := by
    have := Rows.more (k := 0) (Γ := Γ) (fun _ h => absurd h (Nat.not_lt_zero _)) (N + 1)
    simpa using this
  exact kw₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (kw_comp (kwt_var h (by omega))) (kw_vars h (by omega))
    (kw₁ (by decide) (kw_neg (kw₂ (by decide) (by decide) (by decide) (kw_vars h (by omega))
      (kw_tail (kwt_var h (by omega))))))

theorem root_L {N i : Nat} (hi : i < N + 1) : ∃ r, Lbody N = .str r ∧ Root i r := by
  refine ⟨_, rfl, ?_⟩
  by_cases h : i = N
  · subst h; exact .here (l := "s") (by simp [Row2.fields])
  · exact root_vars (N := N) (by omega) (by simp [Row2.fields])

theorem kwt_Lrow (N : Nat) (Γ : Ctx2) : KWT Γ (Lrow N) :=
  kwt_one (kw_negEx (r := _) (kw_L N Γ) fun i hi => by
    obtain ⟨r, e, h⟩ := root_L (N := N) hi; simp only [Lbody, Sig2.str.injEq] at e; exact e ▸ h)

theorem kw_state {Γ : Ctx2} {N : Nat} {u : Tail2} {us : List Tail2} (hu : KWT Γ u) (hs : ∀ t ∈ us, KWT Γ t) :
    KW Γ (state N u us) :=
  kw₃ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (kw_comp (kwt_Lrow N Γ))
    (kw_regs hs) (kw_tail hu)

theorem kwt_enc : ∀ {r : RRow n} {k : Nat} {Γ : Ctx2}, r.Cl k → Rows k Γ → KWT Γ (enc r)
  | .var _, _, _, h, hΓ => kwt_var hΓ h
  | .halt, _, _, _, hΓ => kwt_one (kw_negEx (kw₁ (by decide) (kw_vars (hΓ.more (n + 1)) (by omega)))
      fun i hi => root_vars hi (by simp [Row2.fields]))
  | .abs m, _, _, h, hΓ => kwt_one (kw_negEx (kw₂ (by decide) (by decide) (by decide)
      (kw_vars (hΓ.more (n + 1)) (by omega)) (kw₁ (by decide) (kw_neg (kw_state (kwt_enc (h 0) (hΓ.more _))
        fun t ht => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact kwt_enc (h i) (hΓ.more _)))))
      fun i hi => root_vars hi (by simp [Row2.fields]))

theorem rows0 (Γ : Ctx2) : Rows 0 Γ := fun _ h => absurd h (Nat.not_lt_zero _)

/-! ## From a derivation to a run -/

theorem CH.fld₂ {Γ : Ctx2} {k e : Nat} {a b : Label} {A B A' B' : Sig2} (hab : a ≠ b)
    (h : CH Γ k e (.str (.cons a A (.cons b B .nil))) (.str (.cons a A' (.cons b B' .nil)))) :
    CH Γ k e A A' ∧ CH Γ k e B B' := by
  obtain ⟨s₁, h₁, d₁⟩ := h.str_inv.2 (l := a) (s₂ := A') (by simp [Row2.fields])
  obtain ⟨s₂, h₂, d₂⟩ := h.str_inv.2 (l := b) (s₂ := B') (by simp [Row2.fields])
  simp [Row2.fields, hab, Ne.symm hab] at h₁ h₂
  exact ⟨h₁ ▸ d₁, h₂ ▸ d₂⟩

theorem CH.fld₃ {Γ : Ctx2} {k e : Nat} {a b c : Label} {A B C A' B' C' : Sig2} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : CH Γ k e (.str (.cons a A (.cons b B (.cons c C .nil))))
      (.str (.cons a A' (.cons b B' (.cons c C' .nil))))) :
    CH Γ k e A A' ∧ CH Γ k e B B' ∧ CH Γ k e C C' := by
  obtain ⟨s₁, h₁, d₁⟩ := h.str_inv.2 (l := a) (s₂ := A') (by simp [Row2.fields])
  obtain ⟨s₂, h₂, d₂⟩ := h.str_inv.2 (l := b) (s₂ := B') (by simp [Row2.fields])
  obtain ⟨s₃, h₃, d₃⟩ := h.str_inv.2 (l := c) (s₂ := C') (by simp [Row2.fields])
  simp [Row2.fields, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] at h₁ h₂ h₃
  exact ⟨h₁ ▸ d₁, h₂ ▸ d₂, h₃ ▸ d₃⟩

theorem CH.comp_eqv {Γ : Ctx2} {k e : Nat} {t u : Tail2} (h : CH Γ k e (.rcomp (.tail t)) (.rcomp (.tail u))) :
    Eqv Γ (.str (.tail t)) (.str (.tail u)) := .of h.rcomp_inv.1 h.rcomp_inv.2

/-- Registers are equivalent one by one. -/
theorem regs_eqv {Γ : Ctx2} {k e : Nat} : ∀ {ts us : List Tail2}, ts.length = us.length →
    CH Γ k e (regs ts) (regs us) → ∀ i (h : i < ts.length) (h' : i < us.length),
      Eqv Γ (.str (.tail ts[i])) (.str (.tail us[i]))
  | [], _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | t :: ts, u :: us, hl, h, i, hi, hi' => by
      obtain ⟨d₁, d₂⟩ := CH.fld₂ (by decide) h
      cases i with
      | zero => exact d₁.comp_eqv
      | succ i => exact regs_eqv (by simpa using hl) d₂ i (by simpa using hi) (by simpa using hi')
  | _ :: _, [], hl, _, _, _, _ => by simp at hl

theorem reg_eqv {Γ : Ctx2} {k e N : Nat} {f g : Fin N → Tail2}
    (h : CH Γ k e (regs (List.ofFn f)) (regs (List.ofFn g))) (i : Fin N) :
    Eqv Γ (.str (.tail (f i))) (.str (.tail (g i))) := by
  have := regs_eqv (by simp) h i (by simp) (by simp)
  simpa using this

theorem Eqv.symm {Γ : Ctx2} {a b : Sig2} (h : Eqv Γ a b) : Eqv Γ b a := by
  obtain ⟨n, c, d, e⟩ := h; exact ⟨n, c, e, d⟩
theorem Eqv.trans {Γ : Ctx2} {a b c : Sig2} (h : Eqv Γ a b) (h' : Eqv Γ b c) : Eqv Γ a c := by
  obtain ⟨_, _, d, e⟩ := h; obtain ⟨_, _, d', e'⟩ := h'
  exact .of (CH.trans _ _ d d') (CH.trans _ _ e' e)

theorem vars_sub (N : Nat) (σ : Subst2) :
    (vars N).map (·.subst σ) = List.ofFn fun i : Fin N => σ.row i := by
  simp only [vars, List.map_ofFn]; rfl

/-- The domain of a negation, with its cost. -/
theorem CH.negs {Γ : Ctx2} {k e N : Nat} {s s' : Sig2} (h : CH Γ k e (negEx (N + 1) s) (neg s')) :
    ∃ k' e' ts rs, WOk Γ (kinds (N + 1)) ts rs ∧ (e = e' + 1 ∨ (Thin 0 (rs 0) ∧ e' = e)) ∧
      CH Γ k' e' s' (s.subst (Subst2.inst (N + 1) 0 ts rs)) := by
  have hne : kinds (N + 1) ≠ [] := by simp [kinds, List.replicate_succ]
  unfold negEx neg at h
  generalize hK : kinds (N + 1) = K at h hne
  cases h with
  | refl => exact absurd rfl hne
  | fct ts rs w hc d _ =>
    subst hK
    simp only [kinds_len, List.length_nil, List.nil_append] at d
    refine ⟨_, _, ts, rs, w, hc.imp id fun ⟨hf, h⟩ => ⟨?_, h.symm⟩, d⟩
    exact hf 0 (by simp [kinds]) ⟨[], 0⟩ (by simp [kinds])

theorem neg_free {Γ : Ctx2} {k : Nat} {s s' : Sig2} (h : CH Γ k 0 s' s) : CH Γ (k + 3) 0 (neg s) (neg s') := by
  refine .fct (ks := []) (ks' := []) (fun _ => .int) (fun _ => .nest .nil) (nil_wok _ _)
    (.inr ⟨fun i hi => absurd hi (Nat.not_lt_zero i), rfl⟩) ?_ ?_
  · rw [List.length_nil, Sig2.subst_inst00]; exact h.mono (by omega) (Nat.le_refl _)
  · rw [List.length_nil, ASig2.subst_inst00]
    exact (unit_top (kx := []) (X := .nil) (σ := Subst2.id)).mono (by omega) (Nat.le_refl _)

theorem kinds_wok {Γ : Ctx2} {N : Nat} {ts : Nat → Ty} {rs : Nat → Tail2} (h : WOk Γ (kinds N) ts rs) {i : Nat}
    (hi : i < N) : KWT Γ (rs i) := by
  have := h.row (i := i) (by simpa [kinds] using hi) (L := ⟨[], 0⟩) (by simp [kinds])
  exact this

theorem wok_kinds {Γ : Ctx2} {N : Nat} {ts : Nat → Ty} {rs : Nat → Tail2} (h : ∀ i < N, KWT Γ (rs i)) :
    WOk Γ (kinds N) ts rs := fun i hi => by
  have hi' : i < N := by simpa [kinds] using hi
  split
  · rename_i hk; simp [kinds] at hk
  · rename_i L hk
    simp only [kinds, List.getElem_replicate, Kind2.row.injEq] at hk
    subst hk; exact h i hi'

/-- **From a derivation to a halting run**, by induction on the cost. -/
theorem halts_of_cost : ∀ (e : Nat) {m : Machine n}, Closed m → ∀ {k : Nat} {ts : Nat → Ty} {rs : Nat → Tail2},
    WOk [] (kinds (n + 2)) ts rs →
    CH [] k e (encM m) ((Lbody (n + 1)).subst (Subst2.inst (n + 2) 0 ts rs)) → Halts m := by
  intro e
  induction e using Nat.strongRecOn with
  | _ e ih =>
  intro m hm k ts rs w h
  have σr : ∀ i < n + 2, (Subst2.inst (n + 2) 0 ts rs).row i = rs i := fun i hi => by simp [Subst2.inst, hi]
  simp only [Lbody, Sig2.subst, Row2.subst, Tail2.subst, neg_subst, regs_subst, vars_sub, encM, state] at h
  obtain ⟨d₁, d₂, d₃⟩ := CH.fld₃ (by decide) (by decide) (by decide) h
  have hβ : Eqv [] (.str (.tail (Lrow (n + 1)))) (.str (.tail (rs (n + 1)))) := by
    have := d₁.comp_eqv; rwa [σr (n + 1) (Nat.lt_succ_self _)] at this
  have hw : ∀ i : Fin (n + 1), Eqv [] (.str (.tail (enc (m i)))) (.str (.tail (rs i))) := fun i => by
    have := reg_eqv d₂ i
    rwa [σr (i : Nat) (Nat.lt_succ_of_lt i.2)] at this
  cases hp : m 0 with
  | halt => exact .now hp
  | var j =>
    rw [hp] at d₃
    obtain ⟨_, h₁, -⟩ := d₃.str_inv.2 (l := "x") (s₂ := _) (List.mem_cons_self ..)
    simp [enc, Row2.fields, Tail2.fields] at h₁
  | abs p =>
    rw [hp] at d₃
    simp only [enc] at d₃
    have f₁ : ∀ {k e : Nat} {s s' : Sig2}, CH [] k e (.str (.tail (one s))) (.str (.cons "x" s' .nil)) →
        CH [] k e s s' := fun {k e s s'} h => by
      obtain ⟨s₁, h₁, d⟩ := h.str_inv.2 (l := "x") (s₂ := s') (by simp [Row2.fields])
      simp [one, Row2.fields, Tail2.fields] at h₁
      exact h₁ ▸ d
    obtain ⟨k₁, e₁, ts₁, v, wv, hc, g⟩ := (f₁ d₃).negs
    let τ := Subst2.inst (n + 1) 0 ts₁ v
    simp only [Sig2.subst, Row2.subst, regs_subst, neg_subst, vars_sub] at g
    obtain ⟨g₂, g₃⟩ := CH.fld₂ (by decide) g
    have hv : ∀ i : Fin (n + 1), Eqv [] (.str (.tail (enc (m i)))) (.str (.tail (v i))) := fun i => by
      have := reg_eqv g₂ i
      rw [σr (i : Nat) (Nat.lt_succ_of_lt i.2),
        show (Subst2.inst (n + 1) 0 ts₁ v).row i = v i by simp [Subst2.inst]] at this
      exact (hw i).trans this
    -- the program is put for a parameter, and it has content
    have hc : e = e₁ + 1 := by
      rcases hc with h | ⟨ht, -⟩
      · exact h
      · exfalso
        obtain ⟨_, _, -, d⟩ := hv 0
        rw [hp] at d
        obtain ⟨s₁, h₁, -⟩ := d.str_inv.2 (l := "x") (s₂ := _) (by
          simp only [enc, one, Row2.fields, Tail2.fields, List.mem_singleton]; rfl)
        have : (v ((0 : Fin (n + 1)) : Nat)).fields = [] := ht.1
        simp only [Row2.fields] at h₁
        rw [this] at h₁; cases h₁
    -- the next state, with the registers themselves
    let m' : Machine n := fun i => (p i).sub (inst m)
    have hp0 : (RRow.abs p).Cl 0 := hp ▸ hm 0
    have hS : KW (kinds (n + 1) ++ []) (state (n + 1) (enc (p 0)) (List.ofFn fun i => enc (p i))) :=
      kw_state (kwt_enc (hp0 0) ((rows0 _).more _)) fun t ht => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact kwt_enc (hp0 i) ((rows0 _).more _)
    let τ₀ := Subst2.inst (n + 1) 0 ts₁ fun i => enc (inst m i)
    have next : (state (n + 1) (enc (p 0)) (List.ofFn fun i => enc (p i))).subst τ₀ = encM m' := by
      refine encM_step m p ?_
      rw [vars_sub]; congr 1; funext i
      simp [Subst2.inst, inst]
    have eq : Eqv [] (encM m') ((state (n + 1) (enc (p 0)) (List.ofFn fun i => enc (p i))).subst τ) := by
      rw [← next]
      refine congr_sig _ ⟨rfl, fun i => ?_⟩
      simp only [τ₀, τ, Subst2.inst]
      split
      · rename_i hi
        have := hv ⟨i, hi⟩
        simpa [inst, hi] using this
      · exact Eqv.rfl' _
    have okτ : τ.Ok (kinds (n + 1) ++ []) [] := by
      have := WOk.ok (ks := kinds (n + 1)) (ks' := []) (Γ := []) wv
      simpa only [kinds_len, List.length_nil, List.nil_append] using this
    have wS := Sig2.WF_subst okτ _ hS.1 hS.2
    obtain ⟨_, _, q₁, q₂⟩ := eq
    obtain ⟨⟨a, qa⟩, -⟩ := free_equiv (good_encM m') wS q₁ q₂
    -- and `¬L` itself
    have wβ := (kw_tail (kinds_wok w (show n + 1 < n + 2 by omega))).2
    obtain ⟨_, _, r₁, r₂⟩ := hβ
    obtain ⟨⟨b, qb⟩, -⟩ := free_equiv (good_Lrow (n + 1)) wβ r₁ r₂
    rw [σr (n + 1) (Nat.lt_succ_self _)] at g₃
    have all := f₁ (CH.trans _ _ qb g₃)
    have all := CH.trans _ _ all (neg_free qa)
    obtain ⟨k₂, e₂, ts₂, rs₂, w₂, hc₂, z⟩ := all.negs
    have le : e₂ < e := by rcases hc₂ with h | ⟨-, h⟩ <;> omega
    exact .step hp (ih e₂ le (hm.step hp) w₂ z)

/-! ## From a run to a derivation -/

theorem UH.negs {Γ : Ctx2} {N : Nat} {s s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (w : WOk Γ (kinds N) ts rs) (h : UH Γ s' (s.subst (Subst2.inst N 0 ts rs))) : UH Γ (negEx N s) (neg s') := by
  refine .fct (ks := kinds N) (ks' := []) ts rs w ?_ ?_
  · simp only [kinds_len, List.length_nil, List.nil_append]; exact h
  · exact .ex (ks := []) (ks' := []) ts rs (fun i hi => absurd hi (Nat.not_lt_zero i)) .refl

theorem UH.one {Γ : Ctx2} {s s' : Sig2} (h : UH Γ s s') :
    UH Γ (.str (.tail (one s))) (.str (.cons "x" s' .nil)) :=
  .str (.cons (by simp [RowMachine.one, Row2.fields, Tail2.fields]) h .nil) (.inl rfl)

theorem rowsOf_kwt {m : Machine n} (hm : Closed m) (i : Nat) : KWT [] (rowsOf m i) := by
  simp only [rowsOf]; split
  · exact kwt_enc (hm _) (rows0 _)
  · exact kwt_Lrow _ _

theorem derivation_spec {m : Machine n} (h : Halts m) : Closed m →
    UH [] (encM m) ((Lbody (n + 1)).subst (Subst2.inst (n + 2) 0 (fun _ => .int) (rowsOf m))) := by
  have wrap : ∀ {m : Machine n} {s : Sig2}, enc (m 0) = one s →
      UH [] s (neg (back (n + 1) (List.ofFn fun i => enc (m i)))) →
      UH [] (encM m) ((Lbody (n + 1)).subst (Subst2.inst (n + 2) 0 (fun _ => .int) (rowsOf m))) := by
    intro m s e h
    have hβ : (Subst2.inst (n + 2) 0 (fun _ => .int) (rowsOf m)).row (n + 1) = Lrow (n + 1) := by
      simp [Subst2.inst, rowsOf]
    simp only [Lbody, Sig2.subst, Row2.subst, Tail2.subst, neg_subst, regs_subst,
      vars_rows m (by omega : n + 1 ≤ n + 2), hβ, encM, state, e]
    exact .str (.cons (by simp [Row2.fields]) .refl (.cons (by simp [Row2.fields]) .refl
      (.cons (by simp [Row2.fields]) h.one .nil))) (.inl rfl)
  induction h with
  | @now m hp =>
    intro hm
    refine wrap (m := m) (by rw [hp]; rfl) (UH.negs (wok_kinds (ts := fun _ => .int) fun i _ => rowsOf_kwt hm i) ?_)
    simp only [Sig2.subst, Row2.subst, regs_subst, vars_rows m (Nat.le_refl _), back]
    exact .str (.cons (by simp [Row2.fields]) .refl .nil) (.inl rfl)
  | @step m p hp _ ih =>
    intro hm
    have hk := ih (hm.step hp)
    refine wrap (m := m) (by rw [hp]; rfl) (UH.negs (wok_kinds (ts := fun _ => .int) fun i _ => rowsOf_kwt hm i) ?_)
    simp only [Sig2.subst, Row2.subst, regs_subst, vars_rows m (Nat.le_refl _), back, neg_subst,
      encM_step m p (vars_rows m (Nat.le_refl _) _)]
    refine .str (.cons (by simp [Row2.fields]) .refl (.cons (by simp [Row2.fields]; rfl)
      (UH.one (UH.negs (N := n + 2) (wok_kinds fun i _ => rowsOf_kwt (hm.step hp) i) hk)) .nil)) (.inl rfl)

/-! ## The reduction -/

/-- **The specification's subtyping without levels encodes halting.** A closed rowing machine halts if and only
if its encoding is a subtype of `L`. -/
theorem halts_iff_spec {m : Machine n} (hm : Closed m) :
    Halts m ↔ UA [] (.ex [] (encM m)) (.ex (kinds (n + 2)) (Lbody (n + 1))) := by
  constructor
  · intro h
    refine .ex (ks := []) (ks' := kinds (n + 2)) (fun _ => .int) (rowsOf m)
      (wok_kinds fun i _ => rowsOf_kwt hm i) ?_
    simp only [kinds_len, List.length_nil, List.nil_append]; exact derivation_spec h hm
  · intro h
    obtain ⟨_, _, h⟩ := h.cost
    cases h with
    | ex ts rs w h =>
    simp only [kinds_len, List.length_nil, List.nil_append] at h
    exact halts_of_cost _ hm w h

/-- Both sides are well-kinded and well-formed. -/
theorem encoding_wf {m : Machine n} (hm : Closed m) : KW [] (encM m) ∧
    (ASig2.ex (kinds (n + 2)) (Lbody (n + 1))).WK [] ∧ (ASig2.ex (kinds (n + 2)) (Lbody (n + 1))).WF [] := by
  refine ⟨kw_state (kwt_enc (hm 0) (rows0 _)) fun t ht => ?_, (kw_L (n + 1) []).1, fun i hi _ => ?_, (kw_L (n + 1) []).2⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact kwt_enc (hm i) (rows0 _)
  · obtain ⟨r, e, h⟩ := root_L (N := n + 1) (i := i) (by simpa [kinds] using hi)
    rw [e]; exact h.rooted

/-- **A decision procedure for the specification's subtyping without levels would decide halting** of row
machines, which is undecidable (Pierce 1992). Well-formed signatures are enough. -/
def decideHaltsSpec (dec : ∀ x y : ASig2, x.WK [] → x.WF [] → y.WK [] → y.WF [] → Decidable (UA [] x y))
    (m : Machine n) (hm : Closed m) : Decidable (Halts m) :=
  have w := encoding_wf hm
  @decidable_of_iff _ _ (halts_iff_spec hm).symm (dec _ _ w.1.1
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), w.1.2⟩ w.2.1 w.2.2)

/-- The looping machine is rejected for good: no choice of witnesses helps. -/
theorem loops_rejected_spec : ¬ UA [] (.ex [] (encM loops)) (.ex (kinds 2) (Lbody 1)) := fun h =>
  loops_not ((halts_iff_spec loops_closed).mpr h) rfl

end RowMachine
