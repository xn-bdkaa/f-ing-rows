import RowModules.JoinGen

/-!
# Matching into arbitrary targets (step 5e; spec §7.3, M1)

`ASig.matchG (∃k.Σ) (∃n.Σ')` decides `∃k.Σ ≤ ∃n.Σ'` for all well-formed signatures,
functors and `[= Ξ]` components included, and computes witnesses for the `n` variables.

**Why a new algorithm.** Inside a functor, subtyping instantiates the functor's own `∀` with
witnesses, and a codomain's `∃` with more witnesses. Those witnesses may mention the binders
around them; the target's outer variables may not. This is first-order unification under a
*mixed prefix*.

**How.** One pass generates first-order equations over *global* variables:
* outer variables (the source context) are `2i+1`;
* every binder met on the way gets fresh *slots* `2k`: rigid **constants** for binders that stay
  abstract (the target functor's `∀`, the source codomain's `∃`, aligned binders of `[= Ξ]`),
  **flexible** variables for witnesses (the target's `∃`, the source functor's `∀`, the target
  codomain's `∃`). Each flexible variable records the frames of constants in scope.

Shared `[= Ξ]` components compare normal forms structurally. The equations are solved once
(`unifyP`). Leftover unknowns are grounded to `int`. Then each flexible variable must mention
only constants in its scope (escape check).
-/

namespace RowModules

/-! ## Global variables and generator state -/

def outerId (i : Nat) : Nat := 2 * i + 1
def slotId (k : Nat) : Nat := 2 * k

/-- A frame of constants: first slot and arity. Contexts list frames innermost first. -/
abbrev Frame := Nat × Nat
abbrev Ctx := List Frame

structure GSt where
  next : Nat
  flex : List (Nat × Ctx)
  eqs : List Eqn

def GSt.alloc (st : GSt) (n : Nat) : GSt := { st with next := st.next + n }

def GSt.allocFlex (st : GSt) (n : Nat) (ctx : Ctx) : GSt :=
  { st with next := st.next + n,
            flex := ((List.range n).map fun j => (slotId (st.next + j), ctx)) ++ st.flex }

def GSt.addEq (st : GSt) (e : Eqn) : GSt := { st with eqs := e :: st.eqs }

/-- Go under a binder of arity `n` whose variables are the slots `base, base+1, …`. -/
def extendEnv (n base : Nat) (env : Subst) : Subst :=
  fun i => if i < n then .var (slotId (base + i)) else env (i - n)

/-! ## Structural equations (equal normal forms) -/

mutual
  def gStructS (es et : Subst) : Sig → Sig → GSt → Option GSt
    | .val a, .val b, st => some (st.addEq (a.subst es, b.subst et))
    | .typ a, .typ b, st => some (st.addEq (a.subst es, b.subst et))
    | .sig x, .sig y, st => gStructA es et x y st
    | .str r, .str r', st => gStructF es et r r' st
    | .fct n a x, .fct m b y, st =>
        if n = m then
          (gStructS (extendEnv n st.next es) (extendEnv n st.next et) a b (st.alloc n)).bind
            (gStructA (extendEnv n st.next es) (extendEnv n st.next et) x y)
        else none
    | _, _, _ => none
  def gStructA (es et : Subst) : ASig → ASig → GSt → Option GSt
    | .ex n X, .ex m Y, st =>
        if n = m then gStructS (extendEnv n st.next es) (extendEnv n st.next et) X Y (st.alloc n)
        else none
  def gStructF (es et : Subst) : Fields → Fields → GSt → Option GSt
    | .nil, .nil, st => some st
    | .cons l s r, .cons l' s' r', st =>
        if l = l' then (gStructS es et s s' st).bind (gStructF es et r r') else none
    | _, _, _ => none
end

/-! ## Subtyping equations -/

mutual
  /-- Equations for `s[es] ≤ t[et]`. -/
  def gSub (ctx : Ctx) (es et : Subst) : Sig → Sig → GSt → Option GSt
    | .val a, .val b, st => some (st.addEq (a.subst es, b.subst et))
    | .typ a, .typ b, st => some (st.addEq (a.subst es, b.subst et))
    | .str r, .str r', st => gFields ctx es et r r' st
    | .sig x, .sig y, st => gStructA es et x.nf y.nf st
    | .fct n a x, .fct m b y, st =>
        -- the target's `∀m` stays abstract (constants); the source's `∀n` is instantiated
        -- (flexible witnesses that may mention those constants)
        let ctx' := (st.next, m) :: ctx
        let et' := extendEnv m st.next et
        let ea := extendEnv n (st.next + m) es
        (gSub ctx' et' ea b a ((st.alloc m).allocFlex n ctx')).bind (gASub ctx' ea et' x y)
    | _, _, _ => none
  termination_by s t => s.size + t.size
  decreasing_by all_goals simp_wf <;> simp only [Sig.size, ASig.size] <;> omega
  /-- Equations for `x[es] ≤ y[et]`: the source's `∃` stays abstract, the target's is
  instantiated. -/
  def gASub (ctx : Ctx) (es et : Subst) : ASig → ASig → GSt → Option GSt
    | .ex k X, .ex k' Y, st =>
        let ctx' := (st.next, k) :: ctx
        gSub ctx' (extendEnv k st.next es) (extendEnv k' (st.next + k) et) X Y
          ((st.alloc k).allocFlex k' ctx')
  termination_by x y => x.size + y.size
  decreasing_by all_goals simp_wf <;> simp only [ASig.size] <;> omega
  /-- Width and depth: every field of the target, looked up in the source. -/
  def gFields (ctx : Ctx) (es et : Subst) (r : Fields) : Fields → GSt → Option GSt
    | .nil, st => some st
    | .cons l t rest, st =>
        match h : r.lookup l with
        | some s =>
            have := Fields.size_lookup h
            (gSub ctx es et s t st).bind (gFields ctx es et r rest)
        | none => none
  termination_by r' => r.size + r'.size
  decreasing_by all_goals simp_wf <;> simp only [Fields.size] <;> omega
end

/-! ## Back to local variables -/

def Ctx.depth (ctx : Ctx) : Nat := (ctx.map (·.2)).sum

/-- The local index of slot `k` in a context, if it is one of its constants. -/
def Ctx.idx : Ctx → Nat → Option Nat
  | [], _ => none
  | (b, a) :: ctx, k => if b ≤ k ∧ k < b + a then some (k - b) else (Ctx.idx ctx k).map (· + a)

/-- Global variables back to local de Bruijn indices under `ctx`. -/
def back (ctx : Ctx) : Subst := fun g =>
  if g % 2 = 1 then .var (g / 2 + Ctx.depth ctx)
  else match Ctx.idx ctx (g / 2) with
    | some j => .var j
    | none => .int

def inScope (ctx : Ctx) (g : Nat) : Bool := g % 2 == 1 || (g % 2 == 0 && (Ctx.idx ctx (g / 2)).isSome)

/-! ## Matching -/

def matchEnvS : Subst := fun i => .var (outerId i)
def matchEnvT (n k : Nat) : Subst :=
  fun i => if i < n then .var (slotId i) else .var (outerId (i - n + k))

def GSt.isFlex (st : GSt) (g : Nat) : Bool := st.flex.any (·.1 == g)

/-- Replace the unsolved flexible variables by `int`. -/
def ground (p : Nat → Bool) (θ : Subst) : Subst :=
  fun g => (θ g).subst fun h => if p h then .int else .var h

/-- `∃k.Σ ≤ ∃n.Σ'`: the witnesses for the `n` variables, if any. -/
def ASig.matchG : ASig → ASig → Option (Nat → Ty)
  | .ex k s, .ex n t =>
      let st₀ : GSt := { next := n, flex := (List.range n).map fun i => (slotId i, []), eqs := [] }
      match gSub [] matchEnvS (matchEnvT n k) s t st₀ with
      | none => none
      | some st =>
        match unifyP (2 * st.next + 1) st.isFlex st.eqs with
        | none => none
        | some θ =>
          let θ' := ground st.isFlex θ
          if st.flex.all fun (f, ctx) => (θ' f).fv.all (inScope ctx)
          then some fun i => (θ' (slotId i)).subst (back [])
          else none

/-! ## Tests -/

namespace MatchGenTests

def rec (xs : List (Label × Sig)) : Sig := .str (Fields.ofList xs)
def v (i : Nat) : Ty := .var i
def w0 (x : Option (Nat → Ty)) : Option Ty := x.map (· 0)

-- the first-order examples of `Matching.lean`
#guard w0 (ASig.matchG (.ex 0 (rec [("t", .typ .int), ("zero", .val .int),
    ("incr", .val (.arr .int .int)), ("get", .val (.arr .int .int))]))
  (.ex 1 (rec [("zero", .val (v 0)), ("incr", .val (.arr (v 0) (v 0))),
    ("get", .val (.arr (v 0) .int))]))) == some .int
#guard w0 (ASig.matchG (.ex 0 (rec [("t", .typ .int), ("zero", .val (.base "bool")),
    ("incr", .val (.arr .int .int)), ("get", .val (.arr .int .int))]))
  (.ex 1 (rec [("zero", .val (v 0)), ("incr", .val (.arr (v 0) (v 0))),
    ("get", .val (.arr (v 0) .int))]))) == none
#guard w0 (ASig.matchG (.ex 1 (rec [("t", .typ (v 0)), ("x", .val (v 0))]))
  (.ex 1 (rec [("x", .val (v 0))]))) == some (.var 0)
#guard (ASig.matchG (.ex 1 (rec [("x", .val (v 0))])) (.ex 0 (rec [("x", .val .int)]))).isSome == false

-- a target variable determined inside a functor's codomain
#guard w0 (ASig.matchG (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 0 (rec [("y", .val .int)])))]))
  (.ex 1 (rec [("f", .fct 0 (rec []) (.ex 0 (rec [("y", .val (v 0))])))]))) == some .int
-- the source functor's own `∀` is instantiated from its codomain: `∀α.{} → {y:[α]} ≤ ∀.{} → {y:[int]}`
#guard (ASig.matchG (.ex 0 (rec [("f", .fct 1 (rec []) (.ex 0 (rec [("y", .val (v 0))])))]))
  (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 0 (rec [("y", .val .int)])))]))).isSome
-- but not the other way round: the target's `∀` stays abstract
#guard (ASig.matchG (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 0 (rec [("y", .val .int)])))]))
  (.ex 0 (rec [("f", .fct 1 (rec []) (.ex 0 (rec [("y", .val (v 0))])))]))).isSome == false
-- a target variable only in a contravariant position the source ignores: any witness works
#guard (ASig.matchG (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 0 (rec [])))]))
  (.ex 1 (rec [("f", .fct 0 (rec [("x", .val (v 0))]) (.ex 0 (rec [])))]))).isSome
-- escape: a target variable cannot be the source codomain's abstract type
#guard (ASig.matchG (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 1 (rec [("y", .val (v 0))])))]))
  (.ex 1 (rec [("f", .fct 0 (rec []) (.ex 0 (rec [("y", .val (v 0))])))]))).isSome == false
-- the target codomain's own `∃` can be that abstract type
#guard (ASig.matchG (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 1 (rec [("y", .val (v 0))])))]))
  (.ex 0 (rec [("f", .fct 0 (rec []) (.ex 1 (rec [("y", .val (v 0))])))]))).isSome
-- `[= Ξ]`: equivalence up to field order and binder names solves the outer variable
#guard w0 (ASig.matchG (.ex 0 (rec [("M", .sig (.ex 1 (rec [("t", .typ (v 0)), ("g", .val (.arr (v 0) .int))])))]))
  (.ex 1 (rec [("M", .sig (.ex 1 (rec [("g", .val (.arr (v 0) (v 1))), ("t", .typ (v 0))])))]))) == some .int
-- `[= Ξ]` escape
#guard (ASig.matchG (.ex 0 (rec [("M", .sig (.ex 1 (rec [("t", .typ (v 0)), ("u", .typ (v 0))])))]))
  (.ex 1 (rec [("M", .sig (.ex 1 (rec [("t", .typ (v 0)), ("u", .typ (v 1))])))]))).isSome == false

end MatchGenTests

end RowModules
