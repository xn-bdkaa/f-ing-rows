import RowModules.Sub2

/-!
# Matching and algorithmic subtyping with tails (spec §3–§4): definitions and soundness (M2)

    Γ ⊢ Σ ≤ ∃ks. Σ' ↑ τ̄, r̄

1. **Row witnesses**, by exact remainder at the first root (`rowWit`): the root path `p` of `ρ` in
   Σ' (a component root if there is one, else a tail root; the first in depth-first order with
   sorted labels, i.e. the lexicographically least path); then `Σ.p` must be of the same sort,
   with at least the labels of `Σ'.p`, and `r_ρ := rem(Σ.p, Σ'.p)`.
2. **Type witnesses**, by lookup at their root (`tyWit`). A type variable that does not occur is
   grounded to `int`. Unrooted type variables that occur are not supported here (Layer 1's
   `MatchGen` solves them by unification; generalizing it is later work).
3. **Lacks:** each row witness fits its constraint (`fitsB`, decidable).
4. **Check:** `Γ ⊢ Σ ≤ Σ'[τ̄, r̄]`, by the algorithmic subtyping `subA`.

Witnesses are computed in the source's context directly: lookup copies types and rows from Σ,
so no combined context or unshifting is needed.

`subA` and `asubA` use the same steps at (fct) and (ex). The candidate row witnesses are the
exact remainder first, then (D8) the witness solved from its bounds; the solver is a parameter
here (`Solver`), and soundness holds for any solver, because the final check decides.
Application uses the exact remainder only (`matchApp`).

Row substitution makes signatures grow, so the checker takes fuel. Soundness holds for any fuel.

**Soundness (M2):** `subA_sound`, `asubA_sound`, `matchApp_sound`: a successful check yields
the declarative relation of `Sub2.lean`.
-/

namespace RowModules

/-! ## Paths and roots -/

/-- `Σ.p`: follow labels through records (flat view, first match). -/
def Sig2.lookupPath : List Label → Sig2 → Option Sig2
  | [], s => some s
  | l :: p, .str r => match r.lookup l with
    | some s => Sig2.lookupPath p s
    | none => none
  | _ :: _, _ => none

mutual
  /-- All label paths (through records, not into functors or components) at which `P` holds. -/
  def Sig2.pathsWhere (P : Sig2 → Bool) : Sig2 → List (List Label)
    | s@(.str r) => (if P s then [[]] else []) ++ r.pathsWhere P
    | s => if P s then [[]] else []
  def Row2.pathsWhere (P : Sig2 → Bool) : Row2 → List (List Label)
    | .nil => []
    | .cons l s r => (s.pathsWhere P).map (l :: ·) ++ r.pathsWhere P
    | .tail t => t.pathsWhere P
  def Tail2.pathsWhere (P : Sig2 → Bool) : Tail2 → List (List Label)
    | .var _ => []
    | .nest r => r.pathsWhere P
end

/-- Lexicographic order on paths; depth-first order with sorted labels. -/
def pathLt : List Label → List Label → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: p, b :: q => decide (a < b) || (a == b && pathLt p q)

def pathMin : List (List Label) → Option (List Label)
  | [] => none
  | p :: ps => some (ps.foldl (fun m q => if pathLt q m then q else m) p)

def Sig2.isTailOf (j : Nat) : Sig2 → Bool
  | .str r => r.tailVar == some j
  | _ => false

def Sig2.isCompOf (j : Nat) : Sig2 → Bool
  | .rcomp r => r.tailVar == some j
  | _ => false

def Sig2.isTypVar (i : Nat) : Sig2 → Bool
  | .typ (.var i') => i' == i
  | _ => false

/-- The root of a row variable: a component root if there is one, else a tail root (D7 (c)). -/
def Sig2.rowRoot (j : Nat) (s : Sig2) : Option (List Label) :=
  (pathMin (s.pathsWhere (Sig2.isCompOf j))).orElse fun _ => pathMin (s.pathsWhere (Sig2.isTailOf j))

def Sig2.typeRoot (i : Nat) (s : Sig2) : Option (List Label) :=
  pathMin (s.pathsWhere (Sig2.isTypVar i))

/-! ## Free type variables (for grounding unconstrained ones) -/

def Ty.fvs : Ty → List Nat
  | .var i => [i]
  | .int => []
  | .base _ => []
  | .arr a b => a.fvs ++ b.fvs

/-- Variables `≥ n`, moved down by `n` (leaving `n` binders). -/
def unbind2 (n : Nat) (vs : List Nat) : List Nat :=
  vs.filterMap fun j => if j < n then none else some (j - n)

mutual
  /-- Free variables of either kind. -/
  def Sig2.fvs : Sig2 → List Nat
    | .val t => t.fvs
    | .typ t => t.fvs
    | .sig x => x.fvs
    | .str r => r.fvs
    | .rcomp r => r.fvs
    | .fct ks s x => unbind2 ks.length (s.fvs ++ x.fvs)
  def ASig2.fvs : ASig2 → List Nat
    | .ex ks s => unbind2 ks.length s.fvs
  def Row2.fvs : Row2 → List Nat
    | .nil => []
    | .cons _ s r => s.fvs ++ r.fvs
    | .tail t => t.fvs
  def Tail2.fvs : Tail2 → List Nat
    | .var j => [j]
    | .nest r => r.fvs
end

/-! ## Witnesses (steps 1–2) -/

/-- The exact remainder `rem(r_s, r')`: the source's fields not named in the target, and the
source's tail. Requires the target's labels to be among the source's. -/
def Row2.rem (rs rt : Row2) : Option Tail2 :=
  if rt.labels.all (· ∈ rs.labels) then
    some (.nest (Row2.ofFlat (rs.fields.filter fun p => p.1 ∉ rt.labels) rs.tailVar))
  else none

/-- Step 1: the witness of row variable `j` of the target, by exact remainder at its root. -/
def rowWit (src tgt : Sig2) (j : Nat) : Option Tail2 := do
  let p ← tgt.rowRoot j
  let st ← tgt.lookupPath p
  let ss ← src.lookupPath p
  match st, ss with
  | .str rt, .str rs => Row2.rem rs rt
  | .rcomp rt, .rcomp rs => Row2.rem rs rt
  | _, _ => none

/-- Step 2: the witness of type variable `i`, by lookup; `int` if it does not occur. -/
def tyWit (src tgt : Sig2) (i : Nat) : Option Ty :=
  match tgt.typeRoot i with
  | some p => match src.lookupPath p with
    | some (.typ τ) => some τ
    | _ => none
  | none => if i ∈ tgt.fvs then none else some .int

/-- Witnesses for the binders `ks` of the target `tgt`, from the source `src`. -/
def wits (ks : List Kind2) (src tgt : Sig2) : Option ((Nat → Ty) × (Nat → Tail2)) := do
  let tsL ← (List.range ks.length).mapM fun i =>
    match (ks[i]? : Option Kind2) with
    | some Kind2.ty => tyWit src tgt i
    | _ => some .int
  let rsL ← (List.range ks.length).mapM fun i =>
    match (ks[i]? : Option Kind2) with
    | some (Kind2.row _) => rowWit src tgt i
    | _ => some (.var 0)
  pure (fun i => tsL.getD i .int, fun i => rsL.getD i (.var 0))

/-! ## Lacks (step 3), decidably -/

def Ctx2.lacksB (Γ : Ctx2) (k : Nat) (L : List Label) : Bool :=
  match Γ[k]? with
  | some (.row L') => L.all (· ∈ L')
  | _ => false

def Tail2.fitsB (Γ : Ctx2) (t : Tail2) (L : List Label) : Bool :=
  decide t.labels.Nodup && decide (tailLabel ∉ t.labels) && t.labels.all (· ∉ L) &&
    match t.tailVar with
    | some k => Γ.lacksB k L && Γ.lacksB k t.labels
    | none => true

def witFitsB (Γ : Ctx2) (ks : List Kind2) (rs : Nat → Tail2) : Bool :=
  (List.range ks.length).all fun i =>
    match ks[i]? with
    | some (.row L) => (rs i).fitsB Γ L
    | _ => true

def Row2.tailLeB (r₁ r₂ : Row2) : Bool := r₂.tailVar.isNone || r₂.tailVar == r₁.tailVar

/-! ## The checker -/

/-- A subtyping problem for the D8 solver: `(a, b, pos)`, where `a` contains the flexible rows
(the binders being instantiated, at the top of `a`'s context) and `b` is the other side;
`pos = true` means `a ≤ b`, `false` means `b ≤ a`. Signatures are passed as `∃[]. Σ`. -/
abbrev Prob := ASig2 × ASig2 × Bool

/-- A solver: given fuel, the context of the witnesses, the binders and the problems,
proposes witnesses, tried when the exact ones are missing or fail: rows from their bounds (D8),
types by unification when a type variable is unrooted (spec §4, step 2).
Soundness does not depend on it. -/
abbrev Solver := Nat → Ctx2 → List Kind2 → List Prob → Option ((Nat → Ty) × (Nat → Tail2))

/-- The solver that proposes nothing: the exact rule. -/
def Solver.none : Solver := fun _ _ _ _ => Option.none

/-- The problems for (fct) when the exact witnesses fail: the left functor's codomain and domain
(under its binders `ks` over Γ) moved under the right one's binders `ks'`, so that both sides of
each problem share the context `ks' ++ Γ`. -/
def fctProbs (ks ks' : List Kind2) (s : Sig2) (x : ASig2) (s' : Sig2) (x' : ASig2) : List Prob :=
  [(x.rename (Ren.lift (· + ks'.length) ks.length), x', true),
   (.ex [] (s.rename (Ren.lift (· + ks'.length) ks.length)), .ex [] s', false)]

/-- The problem for (ex): the target's body (under its binders `ks'` over Γ) moved under the
source's binders `ks`, so that both sides share the context `ks ++ Γ`. -/
def exProbs (ks ks' : List Kind2) (s s' : Sig2) : List Prob :=
  [(.ex [] (s'.rename (Ren.lift (· + ks.length) ks'.length)), .ex [] s, false)]

mutual
  /-- `Γ ⊢ s ≤ t`, with fuel. -/
  def subA (sv : Solver) : Nat → Ctx2 → Sig2 → Sig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, s, t =>
      if s = t then true else
      match s, t with
      | .str r, .str r' => recA sv f Γ r r'
      | .rcomp r, .rcomp r' => recA sv f Γ r r' && recA sv f Γ r' r
      | .sig x, .sig y => asubA sv f Γ x y && asubA sv f Γ y x
      | .fct ks s x, .fct ks' s' x' =>
        -- the left functor's binders are instantiated, under the right one's
        let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
          let σ := Subst2.inst ks.length ks'.length ts rs
          witFitsB (ks' ++ Γ) ks rs && subA sv f (ks' ++ Γ) s' (s.subst σ) &&
            asubA sv f (ks' ++ Γ) (x.subst σ) x'
        match wits ks s' s with
        | some (ts, rs) =>
          try_ ts rs || match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
        | none =>
          match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
            | some (ts', rs') => try_ ts' rs'
            | none => false
      | _, _ => false
  /-- Records: every field of the right is in the left with a subtype; tails fit. -/
  def recA (sv : Solver) : Nat → Ctx2 → Row2 → Row2 → Bool
    | f, Γ, r, r' => r.tailLeB r' && r'.fields.attach.all fun ⟨(l, s₂), _⟩ =>
        match r.lookup l with
        | some s₁ => subA sv f Γ s₁ s₂
        | none => false
  /-- `Γ ⊢ Ξ ≤ Ξ'`. -/
  def asubA (sv : Solver) : Nat → Ctx2 → ASig2 → ASig2 → Bool
    | 0, _, _, _ => false
    | f + 1, Γ, .ex ks s, .ex ks' s' =>
      let try_ := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
        witFitsB (ks ++ Γ) ks' rs &&
          subA sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs))
      match wits ks' s s' with
      | some (ts, rs) =>
        try_ ts rs || match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
          | some (ts', rs') => try_ ts' rs'
          | none => false
      | none =>
        match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
          | some (ts', rs') => try_ ts' rs'
          | none => false
end

/-- Matching for functor application: the exact remainder only (D1). -/
def matchApp (sv : Solver) (f : Nat) (Γ : Ctx2) (s : Sig2) (ks : List Kind2) (t : Sig2) :
    Option ((Nat → Ty) × (Nat → Tail2)) :=
  let check := fun (ts : Nat → Ty) (rs : Nat → Tail2) =>
    if witFitsB Γ ks rs && subA sv f Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) then
      some (ts, rs)
    else none
  match wits ks s t with
  | some (ts, rs) => check ts rs
  | none =>
    -- an unrooted type variable: the solver's witnesses (its rows must be exact, D1)
    match sv f Γ ks [(.ex [] t, .ex [] s, false)] with
    | some (ts, rs) => check ts rs
    | none => none

/-! ## Soundness of the decidable checks -/

theorem Ctx2.lacksB_sound {Γ : Ctx2} {k : Nat} {L : List Label} (h : Γ.lacksB k L = true) :
    Γ.Lacks k L := by
  unfold Ctx2.lacksB at h
  split at h
  · rename_i L' hk
    exact ⟨L', hk, fun l hl => by simpa using List.all_eq_true.mp h l hl⟩
  · simp at h

theorem Tail2.fitsB_sound {Γ : Ctx2} {t : Tail2} {L : List Label} (h : t.fitsB Γ L = true) :
    t.Fits Γ L := by
  simp only [Tail2.fitsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hnd, hb⟩, hdis⟩, htl⟩ := h
  refine ⟨hnd, hb, fun l hl => by simpa using List.all_eq_true.mp hdis l hl, ?_⟩
  intro k hk
  rw [hk] at htl
  simp only [Bool.and_eq_true] at htl
  exact ⟨Ctx2.lacksB_sound htl.1, Ctx2.lacksB_sound htl.2⟩

theorem witFitsB_sound {Γ : Ctx2} {ks : List Kind2} {rs : Nat → Tail2}
    (h : witFitsB Γ ks rs = true) : WitFits Γ ks rs := by
  intro i hi L hk
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [List.getElem?_eq_getElem hi, hk] at this
  exact Tail2.fitsB_sound this

theorem Row2.tailLeB_sound {r₁ r₂ : Row2} (h : r₁.tailLeB r₂ = true) : r₁.TailLe r₂ := by
  simp only [Row2.tailLeB, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
  exact h

theorem List.mem_of_lookup {α β} [BEq α] [LawfulBEq α] {l : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup l = some v → (l, v) ∈ xs
  | [], h => by simp [List.lookup] at h
  | (a, b) :: xs, h => by
      by_cases e : l = a
      · subst e; simp [List.lookup] at h; subst h; simp
      · have : (l == a) = false := by simp [e]
        simp only [List.lookup, this] at h
        exact List.mem_cons_of_mem _ (List.mem_of_lookup h)

/-! ## Soundness of the checker (M2) -/

/-- Heights combine: a finite list of derivations has a common height. -/
theorem FSubH.of_all {Γ : Ctx2} {r : Row2} :
    ∀ (fs : List (Label × Sig2)), (∀ p ∈ fs, ∃ s₁, (p.1, s₁) ∈ r.fields ∧ Sub2 Γ s₁ p.2) →
      ∃ n, FSubH Γ n r fs
  | [], _ => ⟨0, .nil⟩
  | (l, s₂) :: fs, h => by
      obtain ⟨s₁, hm, n₁, h₁⟩ := h (l, s₂) (by simp)
      obtain ⟨n₂, h₂⟩ := FSubH.of_all fs (fun p hp => h p (by simp [hp]))
      exact ⟨max n₁ n₂, .cons hm (SubH.mono h₁ (by omega)) (FSubH.mono h₂ (by omega))⟩

mutual
  theorem subA_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (s t : Sig2),
      subA sv f Γ s t = true → Sub2 Γ s t
    | 0, _, _, _, h => by simp [subA] at h
    | f + 1, Γ, s, t, h => by
        unfold subA at h
        by_cases e : s = t
        · subst e; exact Sub2.refl Γ s
        · simp only [e, ite_false] at h
          split at h
          · exact recA_sound sv f Γ _ _ h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := recA_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := recA_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1,
              .rcomp (SubH.mono g₁ (by omega)) (SubH.mono g₂ (by omega))⟩
          · simp only [Bool.and_eq_true] at h
            obtain ⟨n₁, g₁⟩ := asubA_sound sv f Γ _ _ h.1
            obtain ⟨n₂, g₂⟩ := asubA_sound sv f Γ _ _ h.2
            exact ⟨max n₁ n₂ + 1, .sig (ASubH.mono g₁ (by omega)) (ASubH.mono g₂ (by omega))⟩
          · rename_i ks s₀ x ks' s' x'
            -- any candidate: the check decides
            have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
                (witFitsB (ks' ++ Γ) ks rs' &&
                  subA sv f (ks' ++ Γ) s' (s₀.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
                  asubA sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x')
                  = true → Sub2 Γ (.fct ks s₀ x) (.fct ks' s' x') := by
              intro ts' rs' hc
              simp only [Bool.and_eq_true] at hc
              obtain ⟨⟨hw, hd⟩, hx⟩ := hc
              obtain ⟨n₁, d⟩ := subA_sound sv f _ _ _ hd
              obtain ⟨n₂, c⟩ := asubA_sound sv f _ _ _ hx
              exact ⟨max n₁ n₂ + 1, .fct ts' rs' (witFitsB_sound hw)
                (SubH.mono d (by omega)) (ASubH.mono c (by omega))⟩
            split at h
            · simp only [Bool.or_eq_true] at h
              rcases h with h | h
              · exact key _ _ h
              · split at h
                · exact key _ _ h
                · simp at h
            · split at h
              · exact key _ _ h
              · simp at h
          · simp at h
  theorem recA_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (r r' : Row2),
      recA sv f Γ r r' = true → Sub2 Γ (.str r) (.str r') := by
    intro f Γ r r' h
    unfold recA at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, hall⟩ := h
    have hf : ∀ p ∈ r'.fields, ∃ s₁, (p.1, s₁) ∈ r.fields ∧ Sub2 Γ s₁ p.2 := by
      intro p hp
      have := List.all_eq_true.mp hall ⟨p, hp⟩ (List.mem_attach _ _)
      simp only at this
      split at this
      · rename_i s₁ hl
        exact ⟨s₁, List.mem_of_lookup hl, subA_sound sv f Γ _ _ this⟩
      · simp at this
    obtain ⟨n, g⟩ := FSubH.of_all _ hf
    exact ⟨n + 1, .str g (Row2.tailLeB_sound ht)⟩
  theorem asubA_sound (sv : Solver) : ∀ (f : Nat) (Γ : Ctx2) (x y : ASig2),
      asubA sv f Γ x y = true → ASub2 Γ x y
    | 0, _, _, _, h => by simp [asubA] at h
    | f + 1, Γ, .ex ks s, .ex ks' s', h => by
        unfold asubA at h
        have key : ∀ (ts' : Nat → Ty) (rs' : Nat → Tail2),
            (witFitsB (ks ++ Γ) ks' rs' &&
              subA sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs')))
              = true → ASub2 Γ (.ex ks s) (.ex ks' s') := by
          intro ts' rs' hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨n, d⟩ := subA_sound sv f _ _ _ hc.2
          exact ⟨n + 1, .ex ts' rs' (witFitsB_sound hc.1) d⟩
        split at h
        · simp only [Bool.or_eq_true] at h
          rcases h with h | h
          · exact key _ _ h
          · split at h
            · exact key _ _ h
            · simp at h
        · split at h
          · exact key _ _ h
          · simp at h
end

/-- **M2, soundness for application:** the returned witnesses fit the lacks constraints, and the
argument is a subtype of the instantiated domain. -/
theorem matchApp_sound {sv : Solver} {f : Nat} {Γ : Ctx2} {s t : Sig2} {ks : List Kind2}
    {ts : Nat → Ty} {rs : Nat → Tail2} (h : matchApp sv f Γ s ks t = some (ts, rs)) :
    WitFits Γ ks rs ∧ Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) := by
  unfold matchApp at h
  have key : ∀ ts₀ rs₀, (if witFitsB Γ ks rs₀ &&
      subA sv f Γ s (t.subst (Subst2.inst ks.length 0 ts₀ rs₀)) then some (ts₀, rs₀) else none) =
      some (ts, rs) → WitFits Γ ks rs ∧ Sub2 Γ s (t.subst (Subst2.inst ks.length 0 ts rs)) := by
    intro ts₀ rs₀ h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨witFitsB_sound hc.1, subA_sound sv f Γ _ _ hc.2⟩
    · simp at h
  split at h
  · exact key _ _ h
  · split at h
    · exact key _ _ h
    · simp at h

end RowModules
