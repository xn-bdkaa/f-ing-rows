import RowModules.InterpFct

/-!
# Without levels, subtyping encodes row machines (step 3 of `docs/levels.md`, 2026-12-23)

Lillibridge (*Translucent Sums*, 1997, §10.9) proves subtyping of translucent sums undecidable by encoding
Pierce's *row machines* (B. Pierce, *Bounded quantification is undecidable*, 1992/94), whose halting
problem is undecidable. This file does the same for signatures with rows, **without levels**.

**Row machines** of width `N` have `N` registers holding *rows*; a row is `HALT` or `[α₁ … α_N]⟨r₁ … r_N⟩`. The
first register is the program: a step replaces register `i` by `rᵢ`, with the registers for the `α`s.
(They are Pierce's rows, not ours.)

**The relation**, `EH`: the specification's subtyping with two changes. Row witnesses only respect lacks
constraints, not levels; and row components `⟨r⟩` are related only when equal, as Lillibridge's
transparent types are. `halts_iff`: a machine halts if and only if `state ≤ L` for its encoding. So a
decision procedure for `EH` would decide halting (`decideHalts`).

*Not shown:* the same for the specification's own rule, where `⟨r⟩ ≤ ⟨r'⟩` when each record is a subtype of the
other. There a witness is determined only up to equivalence. That a halting machine's encoding is
accepted holds there too, since `EH` is included in it; the converse is open.
-/

open RowModules

namespace RowMachine

/-! ## Row machines -/

/-- Rows of width `n + 1`. -/
inductive RRow (n : Nat) where
  | var : Nat → RRow n
  | halt : RRow n
  | abs : (Fin (n + 1) → RRow n) → RRow n

variable {n : Nat}

namespace RRow

def ren (f : Nat → Nat) : RRow n → RRow n
  | var i => var (f i)
  | halt => halt
  | abs m => abs fun i => (m i).ren (Ren.lift f (n + 1))

def lift (σ : Nat → RRow n) : Nat → RRow n := fun i =>
  if i < n + 1 then var i else (σ (i - (n + 1))).ren (· + (n + 1))

def sub (σ : Nat → RRow n) : RRow n → RRow n
  | var i => σ i
  | halt => halt
  | abs m => abs fun i => (m i).sub (lift σ)

end RRow

/-- The registers. -/
abbrev Machine (n : Nat) := Fin (n + 1) → RRow n

/-- The registers for the variables a program binds. -/
def inst (m : Machine n) : Nat → RRow n := fun i =>
  if h : i < n + 1 then m ⟨i, h⟩ else .var (i - (n + 1))

/-- The first register becomes `HALT`. -/
inductive Halts : Machine n → Prop
  | now {m : Machine n} : m 0 = .halt → Halts m
  | step {m p : Machine n} : m 0 = .abs p → Halts (fun i => (p i).sub (inst m)) → Halts m

/-! ## Subtyping without levels -/

mutual
  /-- `Γ ⊢ s ≤ t`, derivations of height at most `k`. -/
  inductive EH : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | refl {Γ k s} : EH Γ k s s
    | str {Γ k r₁ r₂} : EF Γ k r₁ r₂.fields → r₁.TailLe r₂ → EH Γ (k + 1) (.str r₁) (.str r₂)
    | fct {Γ k ks ks' s x s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) : WitLacks (ks' ++ Γ) ks rs →
        EH (ks' ++ Γ) k s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        EA (ks' ++ Γ) k (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        EH Γ (k + 1) (.fct ks s x) (.fct ks' s' x')
  inductive EA : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Γ k ks ks' s s'} (ts : Nat → Ty) (rs : Nat → Tail2) : WitLacks (ks ++ Γ) ks' rs →
        EH (ks ++ Γ) k s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        EA Γ (k + 1) (.ex ks s) (.ex ks' s')
  /-- Every field of the list is in the row, with a subtype. -/
  inductive EF : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Γ k r} : EF Γ k r []
    | cons {Γ k r l s₁ s₂ fs} : (l, s₁) ∈ r.fields → EH Γ k s₁ s₂ → EF Γ k r fs →
        EF Γ k r ((l, s₂) :: fs)
end

mutual
  theorem EH.mono {Γ : Ctx2} {a b : Sig2} : ∀ {n m : Nat}, EH Γ n a b → n ≤ m → EH Γ m a b
    | _, _, .refl, _ => .refl
    | _, m + 1, .str g t, h => .str (EF.mono g (by omega)) t
    | _, m + 1, .fct ts rs w d c, h => .fct ts rs w (EH.mono d (by omega)) (EA.mono c (by omega))
    | _, 0, .str _ _, h | _, 0, .fct _ _ _ _ _, h => by omega
  theorem EA.mono {Γ : Ctx2} {x y : ASig2} : ∀ {n m : Nat}, EA Γ n x y → n ≤ m → EA Γ m x y
    | _, m + 1, .ex ts rs w d, h => .ex ts rs w (EH.mono d (by omega))
    | _, 0, .ex _ _ _ _, h => by omega
  theorem EF.mono {Γ : Ctx2} {r : Row2} {fs : List (Label × Sig2)} : ∀ {n m : Nat}, EF Γ n r fs → n ≤ m →
      EF Γ m r fs
    | _, _, .nil, _ => .nil
    | _, _, .cons hm d g, h => .cons hm (EH.mono d h) (EF.mono g h)
end

theorem EF.inv {Γ : Ctx2} {k : Nat} {r : Row2} : ∀ {fs : List (Label × Sig2)}, EF Γ k r fs →
    ∀ {l s₂}, (l, s₂) ∈ fs → ∃ s₁, (l, s₁) ∈ r.fields ∧ EH Γ k s₁ s₂
  | _, .nil, _, _, h => by simp at h
  | _, .cons hm d g, _, _, h => by
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨_, hm, d⟩
      · exact EF.inv g h

/-- `Γ ⊢ Ξ ≤ Ξ'` without levels. -/
def SubU (Γ : Ctx2) (x y : ASig2) : Prop := ∃ k, EA Γ k x y

/-! ## The encoding -/

def unitA : ASig2 := .ex [] (.str .nil)
/-- `Σ → {}`: `¬Σ`. -/
def neg (s : Sig2) : Sig2 := .fct [] s unitA
def kinds (N : Nat) : List Kind2 := List.replicate N (.row ⟨[], 0⟩)
/-- `∀ρ₁ … ρ_N. Σ → {}`: `¬∃ρ₁ … ρ_N. Σ`. -/
def negEx (N : Nat) (s : Sig2) : Sig2 := .fct (kinds N) s unitA
/-- The row `x : s`. -/
def one (s : Sig2) : Tail2 := .nest (.cons "x" s .nil)

/-- `{h : ⟨t₁⟩, t : {h : ⟨t₂⟩, …}}`: the rows `t₁, t₂, …`, made known. -/
def regs : List Tail2 → Sig2
  | [] => .str .nil
  | t :: ts => .str (.cons "h" (.rcomp (.tail t)) (.cons "t" (regs ts) .nil))

/-- The row parameters `ρ₁ … ρ_N`. -/
def vars (N : Nat) : List Tail2 := List.ofFn fun i : Fin N => .var i

/-- `L = ∃ρ₁ … ρ_N β. {s : ⟨..β⟩, r : ρ₁ … ρ_N, k : {x : ¬{r : ρ₁ … ρ_N, k : {..β}}}}`. -/
def Lbody (N : Nat) : Sig2 :=
  .str (.cons "s" (.rcomp (.tail (.var N))) (.cons "r" (regs (vars N))
    (.cons "k" (.str (.cons "x" (neg (.str (.cons "r" (regs (vars N))
      (.cons "k" (.str (.tail (.var N))) .nil)))) .nil)) .nil)))
/-- `x : ¬L`. -/
def Lrow (N : Nat) : Tail2 := one (negEx (N + 1) (Lbody N))

/-- `{s : ⟨x : ¬L⟩, r : u₁ … u_N, k : {..u₁}}`: the registers `u₁ … u_N`. -/
def state (N : Nat) (u : Tail2) (us : List Tail2) : Sig2 :=
  .str (.cons "s" (.rcomp (.tail (Lrow N))) (.cons "r" (regs us) (.cons "k" (.str (.tail u)) .nil)))

/-- A program: `HALT` is `x : ¬∃ρ̄. {r : ρ̄}`, and `[ρ̄]m` is `x : ¬∃ρ̄. {r : ρ̄, k : {x : ¬state m}}`. -/
def enc : RRow n → Tail2
  | .var i => .var i
  | .halt => one (negEx (n + 1) (.str (.cons "r" (regs (vars (n + 1))) .nil)))
  | .abs m => one (negEx (n + 1) (.str (.cons "r" (regs (vars (n + 1)))
      (.cons "k" (.str (.cons "x" (neg (state (n + 1) (enc (m 0)) (List.ofFn fun i => enc (m i)))) .nil)) .nil))))

def encM (m : Machine n) : Sig2 := state (n + 1) (enc (m 0)) (List.ofFn fun i => enc (m i))

/-! ## The encoding and substitution -/

theorem kinds_len (N : Nat) : (kinds N).length = N := by simp [kinds]

theorem neg_subst (s : Sig2) (σ : Subst2) : (neg s).subst σ = neg (s.subst σ) := by
  simp only [neg, unitA, Sig2.subst, ASig2.subst, List.length_nil, Row2.subst]
  rw [Sig2.subst_ext (Interp.Subst2.lift_zero σ)]

theorem negEx_subst (N : Nat) (s : Sig2) (σ : Subst2) :
    (negEx N s).subst σ = negEx N (s.subst (σ.lift N)) := by
  simp only [negEx, unitA, Sig2.subst, ASig2.subst, kinds_len, Row2.subst]

theorem regs_subst (σ : Subst2) : ∀ ts : List Tail2, (regs ts).subst σ = regs (ts.map (·.subst σ))
  | [] => rfl
  | t :: ts => by simp only [regs, Sig2.subst, Row2.subst, List.map_cons, regs_subst σ ts]

theorem vars_subst (N : Nat) (σ : Subst2) (h : ∀ i < N, σ.row i = .var i) :
    (vars N).map (·.subst σ) = vars N := by
  simp only [vars, List.map_ofFn]
  congr 1; funext i; exact h i i.2

theorem lift_row {σ : Subst2} {N i : Nat} (h : i < N) : (σ.lift N).row i = .var i := by
  simp [Subst2.lift, h]

theorem Lbody_subst (N : Nat) (σ : Subst2) (h : ∀ i < N + 1, σ.row i = .var i) :
    (Lbody N).subst σ = Lbody N := by
  simp only [Lbody, Sig2.subst, Row2.subst, Tail2.subst, neg_subst, regs_subst,
    vars_subst N σ (fun i hi => h i (by omega)), h N (by omega)]

theorem Lrow_subst (N : Nat) (σ : Subst2) : (Lrow N).subst σ = Lrow N := by
  simp only [Lrow, one, Tail2.subst, Row2.subst, negEx_subst, Lbody_subst N _ (fun _ h => lift_row h)]

theorem state_subst (N : Nat) (u : Tail2) (us : List Tail2) (σ : Subst2) :
    (state N u us).subst σ = state N (u.subst σ) (us.map (·.subst σ)) := by
  simp only [state, Sig2.subst, Row2.subst, regs_subst, Lrow_subst]

theorem enc_sub_ren (f : Nat → Nat) : ∀ (r : RRow n) {τ : Subst2}, (∀ i, τ.row i = .var (f i)) →
    enc (r.ren f) = (enc r).subst τ := by
  intro r
  induction r generalizing f with
  | var i => intro τ h; exact (h i).symm
  | halt =>
    intro τ _
    simp only [RRow.ren, enc, one, Tail2.subst, Row2.subst, negEx_subst, Sig2.subst, regs_subst,
      vars_subst _ _ (fun i hi => lift_row hi)]
  | abs m ih =>
    intro τ h
    have hl : ∀ i, (τ.lift (n + 1)).row i = .var (Ren.lift f (n + 1) i) := fun i => by
      simp only [Subst2.lift, Ren.lift]
      split
      · rfl
      · rw [h]; rfl
    simp only [RRow.ren, enc, one, Tail2.subst, Row2.subst, negEx_subst, Sig2.subst, regs_subst,
      vars_subst _ _ (fun i hi => lift_row hi), neg_subst, state_subst, List.map_ofFn, ih _ _ hl]
    rfl

theorem enc_sub : ∀ (r : RRow n) {σ : Nat → RRow n} {τ : Subst2}, (∀ i, τ.row i = enc (σ i)) →
    enc (r.sub σ) = (enc r).subst τ := by
  intro r
  induction r with
  | var i => intro σ τ h; exact (h i).symm
  | halt =>
    intro σ τ _
    simp only [RRow.sub, enc, one, Tail2.subst, Row2.subst, negEx_subst, Sig2.subst, regs_subst,
      vars_subst _ _ (fun i hi => lift_row hi)]
  | abs m ih =>
    intro σ τ h
    have hl : ∀ i, (τ.lift (n + 1)).row i = enc (RRow.lift σ i) := fun i => by
      simp only [Subst2.lift, RRow.lift]
      split
      · rfl
      · rw [h, enc_sub_ren (τ := .ofRen (· + (n + 1))) _ _ (fun _ => rfl), Tail2.shift,
          Tail2.rename_eq_subst]
    simp only [RRow.sub, enc, one, Tail2.subst, Row2.subst, negEx_subst, Sig2.subst, regs_subst,
      vars_subst _ _ (fun i hi => lift_row hi), neg_subst, state_subst, List.map_ofFn, ih _ hl]
    rfl

/-! ## Inversion -/

/-- Fields of a record above another. -/
theorem EH.fld {Γ : Ctx2} {k : Nat} {r₁ r₂ : Row2} (h : EH Γ k (.str r₁) (.str r₂)) {l : Label}
    {s₂ : Sig2} (hm : (l, s₂) ∈ r₂.fields) : ∃ s₁, (l, s₁) ∈ r₁.fields ∧ EH Γ k s₁ s₂ := by
  cases h with
  | refl => exact ⟨s₂, hm, .refl⟩
  | str f _ => obtain ⟨s₁, h₁, h₂⟩ := f.inv hm; exact ⟨s₁, h₁, h₂.mono (Nat.le_succ _)⟩

/-- Records with the same two, or three, labels. -/
theorem EH.fld₂ {Γ : Ctx2} {k : Nat} {a b : Label} {A B A' B' : Sig2} (hab : a ≠ b)
    (h : EH Γ k (.str (.cons a A (.cons b B .nil))) (.str (.cons a A' (.cons b B' .nil)))) :
    EH Γ k A A' ∧ EH Γ k B B' := by
  obtain ⟨s₁, h₁, d₁⟩ := EH.fld h (l := a) (s₂ := A') (by simp [Row2.fields])
  obtain ⟨s₂, h₂, d₂⟩ := EH.fld h (l := b) (s₂ := B') (by simp [Row2.fields])
  simp [Row2.fields, hab, Ne.symm hab] at h₁ h₂
  exact ⟨h₁ ▸ d₁, h₂ ▸ d₂⟩

theorem EH.fld₃ {Γ : Ctx2} {k : Nat} {a b c : Label} {A B C A' B' C' : Sig2} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : EH Γ k (.str (.cons a A (.cons b B (.cons c C .nil))))
      (.str (.cons a A' (.cons b B' (.cons c C' .nil))))) :
    EH Γ k A A' ∧ EH Γ k B B' ∧ EH Γ k C C' := by
  obtain ⟨s₁, h₁, d₁⟩ := EH.fld h (l := a) (s₂ := A') (by simp [Row2.fields])
  obtain ⟨s₂, h₂, d₂⟩ := EH.fld h (l := b) (s₂ := B') (by simp [Row2.fields])
  obtain ⟨s₃, h₃, d₃⟩ := EH.fld h (l := c) (s₂ := C') (by simp [Row2.fields])
  simp [Row2.fields, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] at h₁ h₂ h₃
  exact ⟨h₁ ▸ d₁, h₂ ▸ d₂, h₃ ▸ d₃⟩

theorem EH.comp {Γ : Ctx2} {k : Nat} {t : Tail2} {b : Row2} {s : Sig2} (h : EH Γ k s (.rcomp b))
    (hs : s = .rcomp (.tail t)) : b = .tail t := by
  subst hs; cases h; rfl

/-- The domain, for functors with different binders. -/
theorem EH.dom {Γ : Ctx2} {k : Nat} {ks ks' : List Kind2} {s s' : Sig2} {x x' : ASig2}
    (h : EH Γ k (.fct ks s x) (.fct ks' s' x')) (hne : ks ≠ ks') : ∃ k' < k, ∃ ts rs,
      EH (ks' ++ Γ) k' s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) := by
  cases h with
  | refl => exact absurd rfl hne
  | fct ts rs _ d _ => exact ⟨_, Nat.lt_succ_self _, ts, rs, d⟩

theorem EH.negs {Γ : Ctx2} {k N : Nat} {s s' : Sig2} (h : EH Γ k (negEx (N + 1) s) (neg s')) :
    ∃ k' < k, ∃ ts rs, EH Γ k' s' (s.subst (Subst2.inst (N + 1) 0 ts rs)) := by
  have := EH.dom h (by simp [kinds, List.replicate_succ])
  simpa only [kinds_len, List.length_nil, List.nil_append] using this

theorem regs_eq {Γ : Ctx2} {k : Nat} : ∀ {ts us : List Tail2}, ts.length = us.length →
    EH Γ k (regs ts) (regs us) → ts = us
  | [], [], _, _ => rfl
  | t :: ts, u :: us, hl, h => by
      obtain ⟨s₁, h₁, d₁⟩ := EH.fld h (l := "h") (s₂ := .rcomp (.tail u)) (by simp [Row2.fields])
      obtain ⟨s₂, h₂, d₂⟩ := EH.fld h (l := "t") (s₂ := regs us) (by simp [Row2.fields])
      simp only [Row2.fields, List.mem_cons, Prod.mk.injEq, true_and, List.not_mem_nil, or_false,
        show ("h" : Label) ≠ "t" by decide, show ("t" : Label) ≠ "h" by decide, false_and, false_or] at h₁ h₂
      have e := EH.comp d₁ h₁
      simp only [Row2.tail.injEq] at e
      subst h₂
      rw [e, regs_eq (by simpa using hl) d₂]
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The argument that `L` asks its last component for: the registers, and `¬L` as the way on. -/
def back (N : Nat) (us : List Tail2) : Sig2 :=
  .str (.cons "r" (regs us) (.cons "k" (.str (.tail (Lrow N))) .nil))

/-- What `state ≤ L` says. -/
theorem state_inv {Γ : Ctx2} {k N : Nat} {u : Tail2} {us : List Tail2} (hl : us.length = N) {σ : Subst2}
    (h : EH Γ k (state N u us) ((Lbody N).subst σ)) :
    EH Γ k (.str (.tail u)) (.str (.cons "x" (neg (back N us)) .nil)) := by
  simp only [Lbody, Sig2.subst, Row2.subst, Tail2.subst, neg_subst, regs_subst] at h
  obtain ⟨d₁, d₂, d₃⟩ := EH.fld₃ (by decide) (by decide) (by decide) h
  have e₁ := EH.comp d₁ rfl
  simp only [Row2.tail.injEq] at e₁
  have e₂ := regs_eq (by simp [vars, hl]) d₂
  rw [← e₂, e₁] at d₃
  exact d₃

theorem one_inv {Γ : Ctx2} {k : Nat} {s s' : Sig2}
    (h : EH Γ k (.str (.tail (one s))) (.str (.cons "x" s' .nil))) : EH Γ k s s' := by
  obtain ⟨s₁, h₁, d⟩ := EH.fld h (l := "x") (s₂ := s') (by simp [Row2.fields])
  simp [one, Row2.fields, Tail2.fields] at h₁
  exact h₁ ▸ d

/-- The step, on encodings. -/
theorem encM_step (m p : Machine n) {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : (vars (n + 1)).map (·.subst (Subst2.inst (n + 1) 0 ts rs)) = List.ofFn fun i => enc (m i)) :
    (state (n + 1) (enc (p 0)) (List.ofFn fun i => enc (p i))).subst (Subst2.inst (n + 1) 0 ts rs) =
      encM fun i => (p i).sub (inst m) := by
  have hr : ∀ i, (Subst2.inst (n + 1) 0 ts rs).row i = enc (inst m i) := fun i => by
    by_cases hi : i < n + 1
    · have := congrArg (·[i]?) h
      simp only [vars, List.map_ofFn, List.getElem?_ofFn, hi, dite_true, Function.comp, Tail2.subst,
        Option.some.injEq] at this
      rw [this]; simp [inst, hi]
    · simp [Subst2.inst, inst, hi, enc]
  simp only [state_subst, encM, List.map_ofFn, enc_sub _ hr]
  rfl

/-! ## The reduction -/

/-- **From a derivation to a halting run.** -/
theorem halts_of {m : Machine n} : ∀ {k : Nat} {ts : Nat → Ty} {rs : Nat → Tail2},
    EH [] k (encM m) ((Lbody (n + 1)).subst (Subst2.inst (n + 2) 0 ts rs)) → Halts m := by
  intro k
  induction k using Nat.strongRecOn generalizing m with
  | _ k ih =>
  intro ts rs h
  have h := state_inv (by simp) h
  cases hp : m 0 with
  | halt => exact .now hp
  | var j =>
    rw [hp] at h
    obtain ⟨_, h₁, -⟩ := EH.fld h (l := "x") (s₂ := neg (back (n + 1) (List.ofFn fun i => enc (m i))))
      (by simp [Row2.fields])
    simp [enc, Row2.fields, Tail2.fields] at h₁
  | abs p =>
    rw [hp] at h
    simp only [enc] at h
    -- into the program
    obtain ⟨k₁, l₁, ts₁, rs₁, h₁⟩ := (one_inv h).negs
    simp only [back, Sig2.subst, Row2.subst, regs_subst, neg_subst] at h₁
    obtain ⟨d₂, d₃⟩ := EH.fld₂ (by decide) h₁
    have e := regs_eq (by simp [vars]) d₂
    -- and back to `L`
    obtain ⟨k₂, l₂, ts₂, rs₂, h₂⟩ := (one_inv d₃).negs
    rw [encM_step m p e.symm] at h₂
    exact .step hp (ih k₂ (by omega) h₂)

/-! ### From a halting run to a derivation -/

/-- Variables below `k`. -/
def RRow.Cl : Nat → RRow n → Prop
  | k, .var i => i < k
  | _, .halt => True
  | k, .abs m => ∀ i, (m i).Cl (k + (n + 1))

theorem RRow.Cl_ren {f : Nat → Nat} : ∀ {r : RRow n} {j k : Nat}, r.Cl j → (∀ i < j, f i < k) →
    (r.ren f).Cl k := by
  intro r
  induction r generalizing f with
  | var i => intro j k h hf; exact hf i h
  | halt => intros; trivial
  | abs m ih =>
    intro j k h hf i
    refine ih i (h i) fun l hl => ?_
    simp only [Ren.lift]; split
    · omega
    · have := hf (l - (n + 1)) (by omega); omega

theorem RRow.Cl_sub {σ : Nat → RRow n} : ∀ {r : RRow n} {j k : Nat}, r.Cl j → (∀ i < j, (σ i).Cl k) →
    (r.sub σ).Cl k := by
  intro r
  induction r generalizing σ with
  | var i => intro j k h hf; exact hf i h
  | halt => intros; trivial
  | abs m ih =>
    intro j k h hf i
    refine ih i (h i) fun l hl => ?_
    simp only [RRow.lift]; split
    · show l < _; omega
    · exact RRow.Cl_ren (hf (l - (n + 1)) (by omega)) fun a ha => by omega

/-- A machine without free variables. -/
def Closed (m : Machine n) : Prop := ∀ i, (m i).Cl 0

theorem Closed.step {m p : Machine n} (hm : Closed m) (hp : m 0 = .abs p) :
    Closed fun i => (p i).sub (inst m) := fun i => by
  have h : (RRow.abs p).Cl 0 := hp ▸ hm 0
  refine RRow.Cl_sub (h i) fun l hl => ?_
  simp only [inst, show l < n + 1 by omega, dite_true]
  exact hm _

theorem one_fits (Γ : Ctx2) (s : Sig2) : (one s).Fits Γ [] := by
  refine ⟨by simp [one, Tail2.labels, Tail2.fields, Row2.fields], ?_, by simp, fun _ h => ?_⟩
  · simp only [one, Tail2.labels, Tail2.fields, Row2.fields, List.map_cons, List.map_nil, List.mem_singleton]
    decide
  · simp [one, Tail2.tailVar, Row2.tailVar] at h

theorem enc_fits (Γ : Ctx2) : ∀ {r : RRow n}, r.Cl 0 → (enc r).Fits Γ []
  | .var _, h => absurd h (Nat.not_lt_zero _)
  | .halt, _ => one_fits _ _
  | .abs _, _ => one_fits _ _

theorem kinds_fits {Γ : Ctx2} {N : Nat} {rs : Nat → Tail2} (h : ∀ i < N, (rs i).Fits Γ []) :
    WitLacks Γ (kinds N) rs := fun i hi L hk => by
  simp only [kinds, List.getElem_replicate, Kind2.row.injEq] at hk
  subst hk
  exact h i (by simpa [kinds] using hi)

theorem unitA_sub {Γ : Ctx2} {k N : Nat} {ts : Nat → Ty} {rs : Nat → Tail2} :
    EA Γ (k + 1) (unitA.subst (Subst2.inst N 0 ts rs)) unitA :=
  .ex (ks := []) (ks' := []) ts rs (fun i hi => absurd hi (Nat.not_lt_zero i)) .refl

/-- Instantiate a negated existential. -/
theorem negs_of {Γ : Ctx2} {k N : Nat} {s s' : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hr : ∀ i < N, (rs i).Fits Γ []) (h : EH Γ k s' (s.subst (Subst2.inst N 0 ts rs))) :
    EH Γ (k + 2) (negEx N s) (neg s') := by
  refine .fct (ks := kinds N) (ks' := []) ts rs (kinds_fits hr) ?_ unitA_sub
  simp only [kinds_len, List.length_nil, List.nil_append]
  exact h.mono (Nat.le_succ _)

theorem one_sub {Γ : Ctx2} {k : Nat} {s s' : Sig2} (h : EH Γ k s s') :
    EH Γ (k + 1) (.str (.tail (one s))) (.str (.cons "x" s' .nil)) :=
  .str (.cons (by simp [one, Row2.fields, Tail2.fields]) h .nil) (.inl rfl)

/-- The registers as rows for `ρ₁ … ρ_N`, and `¬L` for `β`. -/
def rowsOf (m : Machine n) : Nat → Tail2 := fun i => if h : i < n + 1 then enc (m ⟨i, h⟩) else Lrow (n + 1)

theorem vars_rows (m : Machine n) {N : Nat} (hN : n + 1 ≤ N) (ts : Nat → Ty) :
    (vars (n + 1)).map (·.subst (Subst2.inst N 0 ts (rowsOf m))) = List.ofFn fun i => enc (m i) := by
  simp only [vars, List.map_ofFn]
  congr 1; funext i
  have := i.2
  simp only [Function.comp, Tail2.subst, Subst2.inst, show (i : Nat) < N by omega, ite_true, rowsOf,
    this, dite_true]

theorem derivation_of {m : Machine n} (h : Halts m) : Closed m → ∃ k,
    EH [] k (encM m) ((Lbody (n + 1)).subst (Subst2.inst (n + 2) 0 (fun _ => .int) (rowsOf m))) := by
  -- it is enough to answer the last component
  have wrap : ∀ {m : Machine n} {k : Nat} {s : Sig2}, enc (m 0) = one s →
      EH [] k s (neg (back (n + 1) (List.ofFn fun i => enc (m i)))) → ∃ k,
      EH [] k (encM m) ((Lbody (n + 1)).subst (Subst2.inst (n + 2) 0 (fun _ => .int) (rowsOf m))) := by
    intro m k s e h
    refine ⟨k + 2, ?_⟩
    have hβ : (Subst2.inst (n + 2) 0 (fun _ => .int) (rowsOf m)).row (n + 1) = Lrow (n + 1) := by
      simp [Subst2.inst, rowsOf]
    simp only [Lbody, Sig2.subst, Row2.subst, Tail2.subst, neg_subst, regs_subst, vars_rows m (by omega : n + 1 ≤ n + 2),
      hβ, encM, state, e]
    refine .str (.cons (by simp [Row2.fields]) .refl (.cons (by simp [Row2.fields]) .refl
      (.cons (by simp [Row2.fields]) (one_sub h) .nil))) (.inl rfl)
  have fit : ∀ {m : Machine n}, Closed m → ∀ N, ∀ i < N, (rowsOf m i).Fits [] [] := fun hm _ i _ => by
    simp only [rowsOf]; split
    · exact enc_fits _ (hm _)
    · exact one_fits _ _
  induction h with
  | @now m hp =>
    intro hm
    refine wrap (m := m) (k := 1 + 2) (by rw [hp]; rfl) (negs_of (ts := fun _ => .int) (fit hm _) ?_)
    simp only [Sig2.subst, Row2.subst, regs_subst, vars_rows m (Nat.le_refl _), back]
    exact .str (.cons (by simp [Row2.fields]) .refl .nil) (.inl rfl)
  | @step m p hp _ ih =>
    intro hm
    obtain ⟨k, hk⟩ := ih (hm.step hp)
    refine wrap (m := m) (k := k + 2 + 1 + 1 + 2) (by rw [hp]; rfl) (negs_of (ts := fun _ => .int) (fit hm _) ?_)
    simp only [Sig2.subst, Row2.subst, regs_subst, vars_rows m (Nat.le_refl _), back, neg_subst,
      encM_step m p (vars_rows m (Nat.le_refl _) _)]
    exact .str (.cons (by simp [Row2.fields]) .refl (.cons (by simp [Row2.fields]; rfl)
      (one_sub (negs_of (N := n + 2) (fit (hm.step hp) _) hk)) .nil)) (.inl rfl)

/-- **Subtyping without levels encodes halting.** A closed machine halts if and only if its encoding is
below `L = ∃ρ₁ … ρ_N β. …`. -/
theorem halts_iff {m : Machine n} (hm : Closed m) :
    Halts m ↔ SubU [] (.ex [] (encM m)) (.ex (kinds (n + 2)) (Lbody (n + 1))) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := derivation_of h hm
    refine ⟨k + 1, .ex (ks := []) (ks' := kinds (n + 2)) (fun _ => .int) (rowsOf m) (kinds_fits fun i _ => ?_) ?_⟩
    · simp only [rowsOf]; split
      · exact enc_fits _ (hm _)
      · exact one_fits _ _
    · simp only [kinds_len, List.length_nil, List.nil_append]; exact hk
  · rintro ⟨_, h⟩
    cases h with
    | ex ts rs _ h =>
    simp only [kinds_len, List.length_nil, List.nil_append] at h
    exact halts_of h

/-- **A decision procedure for subtyping without levels would decide halting** of row machines, of every
width; that is undecidable (Pierce 1992, by reduction from two-counter machines). -/
def decideHalts (dec : ∀ x y : ASig2, Decidable (SubU [] x y)) (m : Machine n) (hm : Closed m) :
    Decidable (Halts m) :=
  @decidable_of_iff _ _ (halts_iff hm).symm (dec _ _)

/-! ## Two machines of width 1 -/

/-- `⟨[α]⟨HALT⟩⟩` halts after one step. -/
def stops : Machine 0 := fun _ => .abs fun _ => .halt
theorem stops_closed : Closed stops := fun _ _ => trivial
theorem stops_accepted : SubU [] (.ex [] (encM stops)) (.ex (kinds 2) (Lbody 1)) :=
  (halts_iff stops_closed).mp (.step rfl (.now rfl))

/-- `⟨[α]⟨α⟩⟩` steps to itself: the loop of `TermLoop.lean`. -/
def loops : Machine 0 := fun _ => .abs fun _ => .var 0
theorem loops_not {m : Machine 0} (h : Halts m) : m ≠ loops := by
  induction h with
  | now h => rintro rfl; cases h
  | @step m p hp _ ih =>
    rintro rfl
    simp only [loops, RRow.abs.injEq] at hp
    subst hp
    exact ih (by funext i; simp [RRow.sub, inst, loops])
theorem loops_closed : Closed loops := fun _ _ => by show 0 < _; omega
theorem loops_rejected : ¬ SubU [] (.ex [] (encM loops)) (.ex (kinds 2) (Lbody 1)) := fun h =>
  loops_not ((halts_iff loops_closed).mpr h) rfl

/-- A machine of width 2 that swaps its data once and halts. -/
def swaps : Machine 1 := fun i => if i = 0 then .abs (fun j => if j = 0 then .var 1 else .var 0) else .abs fun _ => .halt

def okB (N : Nat) (s : Sig2) : Bool :=
  s.wkB [] && s.wfB [] && (ASig2.ex (kinds (N + 1)) (Lbody N)).wkB [] && (ASig2.ex (kinds (N + 1)) (Lbody N)).wfB []
-- the encodings are well-kinded and well-formed
#guard okB 1 (encM stops) && okB 1 (encM loops) && okB 2 (encM swaps)
-- with levels, all of them are rejected at once, also where the machine halts: `ρ` has level 0 and would
-- stand for a row that binds rows
#guard !Interp.leAT [] (.ex [] (encM stops)) (.ex (kinds 2) (Lbody 1)) &&
  !Interp.leAT [] (.ex [] (encM loops)) (.ex (kinds 2) (Lbody 1)) &&
  !Interp.leAT [] (.ex [] (encM swaps)) (.ex (kinds 3) (Lbody 2))

end RowMachine
