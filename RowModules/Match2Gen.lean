import RowModules.Match2
import RowModules.Join2

/-!
# Matching with unrooted type variables (spec §4, step 2; M2)

`matchG2 f Γ (∃ks. Σ) (∃ks'. Σ')` decides `∃ks. Σ ≤ ∃ks'. Σ'` with the exact rule for rows (D1)
and *unification* for type witnesses, so that type variables need not be rooted (Layer 1's L1,
`MatchGen.lean`). It returns the witnesses for `ks'`.

**Why a generator.** A type witness may be determined only deep inside, e.g. in a functor's
codomain, where subtyping instantiates further binders whose own witnesses may mention the
binders around them: first-order unification under a mixed prefix. As in Layer 1, one pass
generates equations over *global* variables, which are then solved once.

**Global form.** Signatures are walked with their free variables named by fixed ids: the outer
context's variable `i` is `2i+1`; every binder met on the way is instantiated with fresh *slots*
`2k`. Inside a signature, de Bruijn indices still bind locally; a global id `g` appears as
`g + d` under `d` binders, so substitution and lifting work unchanged.
* Binders that stay abstract (the target functor's `∀`, the source's `∃`) become **constants**;
  the scope lists the constants with their kinds, so row constants keep their lacks constraints.
* Type binders being instantiated (the target's `∃`, the source functor's `∀`) become **flexible**
  slots, each recording the constants in scope.
* Row binders being instantiated get their **exact remainder** (spec §4, step 1) from the source
  in global form (`rowWit`), checked against their lacks constraint (step 3, `fitsG`). Rows are
  never unified: two rows must agree syntactically on global ids.

The walk emits type equations: `[τ] ≤ [τ']` and `[= τ] ≤ [= τ']` give `τ = τ'`; `[= Ξ]`
components give the structural equations of their normal forms (`Sig2.structEqs`), with their
own binders closed by fresh constants. The equations are solved by Layer 1's `unifyP`; unsolved
flexible slots are grounded to `int`; every flexible slot must mention only constants in its
scope (escape check).

The D8 solver is not used here: this is the exact rule, the case `subA` cannot decide when a
type variable is unrooted. Soundness is proved in `Match2GenSound.lean`.
-/

namespace RowModules

/-! ## Global ids and state -/

/-- The global id of the outer variable `i`. -/
def gOuter (i : Nat) : Nat := 2 * i + 1

/-- The global id of slot `k`. -/
def gSlot (k : Nat) : Nat := 2 * k

/-- Generator state: next slot, flexible slots with the constants in their scope, equations. -/
structure G2 where
  next : Nat
  flex : List (Nat × List Nat)
  eqs : List Eqn

/-- Constants in scope, with their kinds. -/
abbrev Scope := List (Nat × Kind2)

def G2.addEq (st : G2) (e : Eqn) : G2 := { st with eqs := e :: st.eqs }

def G2.isFlex (st : G2) (g : Nat) : Bool := st.flex.any (·.1 == g)

/-- The kind of a global id: an outer variable's from Γ, a constant's from the scope. -/
def kindOfG (Γ : Ctx2) (sc : Scope) (g : Nat) : Option Kind2 :=
  if g % 2 = 1 then Γ[g / 2]? else sc.lookup g

def lacksG (Γ : Ctx2) (sc : Scope) (g : Nat) (L : List Label) : Bool :=
  match kindOfG Γ sc g with
  | some (.row L') => L.all (· ∈ L')
  | _ => false

/-- `Tail2.fitsB` over global ids. -/
def fitsG (Γ : Ctx2) (sc : Scope) (t : Tail2) (L : List Label) : Bool :=
  decide t.labels.Nodup && decide (tailLabel ∉ t.labels) && t.labels.all (· ∉ L) &&
    match t.tailVar with
    | some k => lacksG Γ sc k L && lacksG Γ sc k t.labels
    | none => true

/-- Instantiate the `n` innermost binders with the given global terms (removing them). -/
def instG (n : Nat) (tys : Nat → Ty) (rows : Nat → Tail2) : Subst2 := Subst2.inst n 0 tys rows

/-- Fresh constants for the binders `ks`: their scope entries, the state, and the
instantiation. -/
def G2.consts (st : G2) (ks : List Kind2) : Scope × G2 × Subst2 :=
  (ks.mapIdx fun i k => (gSlot (st.next + i), k), { st with next := st.next + ks.length },
   instG ks.length (fun i => .var (gSlot (st.next + i))) (fun i => .var (gSlot (st.next + i))))

/-- Witnesses for the binders `ks` of `tgt` (local, `ks` innermost) against the global `src`:
flexible slots for types, exact remainders for rows (with the lacks check). -/
def G2.wits (Γ : Ctx2) (st : G2) (sc : Scope) (ks : List Kind2) (src tgt : Sig2) :
    Option (G2 × Subst2) := do
  let rsL ← (List.range ks.length).mapM fun i =>
    match (ks[i]? : Option Kind2) with
    | some (.row L) => do
        let w ← rowWit src tgt i
        if fitsG Γ sc w L then some w else none
    | _ => some (.nest .nil)
  let tyIds := (List.range ks.length).filterMap fun i =>
    if ks[i]? = some .ty then some (gSlot (st.next + i)) else none
  pure ({ st with next := st.next + ks.length, flex := tyIds.map (·, sc.map Prod.fst) ++ st.flex },
    instG ks.length (fun i => if ks[i]? = some .ty then .var (gSlot (st.next + i)) else .int)
      (fun i => rsL.getD i (.nest .nil)))

/-- Close an equation under `d` binders with fresh constants (the same on both sides). -/
def closeD (base d : Nat) (t : Ty) : Ty :=
  t.subst fun i => if i < d then .var (gSlot (base + i)) else .var (i - d)

def G2.addDEqs (st : G2) (E : List DEqn) : G2 :=
  let d := (E.map (·.2.2)).foldl max 0
  { st with next := st.next + d,
            eqs := E.map (fun e => (closeD st.next e.2.2 e.1, closeD st.next e.2.2 e.2.1)) ++ st.eqs }

/-! ## The generator -/

mutual
  /-- Equations for `s ≤ t` (both global), constants `sc` in scope. -/
  def gSub2 (Γ : Ctx2) : Nat → Scope → Sig2 → Sig2 → G2 → Option G2
    | 0, _, _, _, _ => none
    | f + 1, sc, s, t, st =>
      match s, t with
      | .val a, .val b => some (st.addEq (a, b))
      | .typ a, .typ b => some (st.addEq (a, b))
      | .str r, .str r' => gRec2 Γ f sc r r' st
      | .rcomp r, .rcomp r' => (gRec2 Γ f sc r r' st).bind (gRec2 Γ f sc r' r)
      | .sig x, .sig y =>
        -- equal normal forms, and exact subtyping both ways (2026-12-18, for `SubXH` soundness)
        ((ASig2.structEqs 0 x.nf y.nf).map st.addDEqs).bind fun st₁ =>
          (gASub2 Γ f sc x y st₁).bind (gASub2 Γ f sc y x)
      | .fct ks s₀ x, .fct ks' s' x' =>
        -- the target's `∀ks'` stays abstract; the source's `∀ks` is instantiated
        let (cs, st₁, σc) := st.consts ks'
        let sc' := cs ++ sc
        match st₁.wits Γ sc' ks (s'.subst σc) s₀ with
        | none => none
        | some (st₂, σw) =>
          (gSub2 Γ f sc' (s'.subst σc) (s₀.subst σw) st₂).bind
            (gASub2 Γ f sc' (x.subst σw) (x'.subst σc))
      | _, _ => none
  /-- `x ≤ y`: the source's `∃` stays abstract, the target's is instantiated. -/
  def gASub2 (Γ : Ctx2) : Nat → Scope → ASig2 → ASig2 → G2 → Option G2
    | 0, _, _, _, _ => none
    | f + 1, sc, .ex ks s, .ex ks' s', st =>
      let (cs, st₁, σc) := st.consts ks
      let sc' := cs ++ sc
      match st₁.wits Γ sc' ks' (s.subst σc) s' with
      | none => none
      | some (st₂, σw) => gSub2 Γ f sc' (s.subst σc) (s'.subst σw) st₂
  /-- Records: tails as in `recA`; every field of the target, looked up in the source. -/
  def gRec2 (Γ : Ctx2) : Nat → Scope → Row2 → Row2 → G2 → Option G2
    | f, sc, r, r', st =>
      if r.tailLeB r' then
        r'.fields.attach.foldl (init := some st) fun acc ⟨(l, t), _⟩ =>
          acc.bind fun st => match r.lookup l with
            | some s => gSub2 Γ f sc s t st
            | none => none
      else none
end

/-! ## Solving, and back to local variables -/

/-- Replace the unsolved flexible slots by `int`. -/
def groundG (p : Nat → Bool) (θ : Subst) : Subst :=
  fun g => (θ g).subst fun h => if p h then .int else .var h

/-- From global ids back to `ks ++ Γ`: the top-level constants (slots `0 … n-1`) to the
binders, outer variables past them. -/
def backG (n : Nat) (g : Nat) : Nat := if g % 2 = 0 ∧ g < 2 * n then g / 2 else g / 2 + n

/-- The outer context in global form. -/
def outG : Subst2 := ⟨fun i => .var (gOuter i), fun i => .var (gOuter i)⟩

/-- **Matching with unrooted type variables**: the witnesses for `ks'`, if `∃ks. Σ ≤ ∃ks'. Σ'`
by the exact rule. -/
def matchG2 (f : Nat) (Γ : Ctx2) : ASig2 → ASig2 → Option ((Nat → Ty) × (Nat → Tail2))
  | .ex ks s, .ex ks' s' =>
    let st₀ : G2 := { next := 0, flex := [], eqs := [] }
    let (cs, st₁, σc) := st₀.consts ks
    let src := (s.subst (outG.lift ks.length)).subst σc
    let tgt := s'.subst (outG.lift ks'.length)
    match st₁.wits Γ cs ks' src tgt with
    | none => none
    | some (st₂, σw) =>
      match gSub2 Γ f cs src (tgt.subst σw) st₂ with
      | none => none
      | some st =>
        let M := 2 * st.next + 2 * Γ.length + 2
        match unifyP M st.isFlex st.eqs with
        | none => none
        | some θ =>
          let θ' := groundG st.isFlex θ
          if st.flex.all fun (g, sc) => (θ' g).fv.all fun h => h % 2 = 1 || h ∈ sc then
            let toL : Subst2 := ⟨fun g => .var (backG ks.length g), fun g => .var (backG ks.length g)⟩
            let fin : Subst2 := ⟨fun g => (θ' g).subst toL.ty, toL.row⟩
            some (fun i => (σw.ty i).subst fin.ty, fun i => (σw.row i).subst fin)
          else none

end RowModules
