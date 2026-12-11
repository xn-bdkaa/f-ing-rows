import RowModules.ProtoRows

/-!
# Laws of stage 2a, checked on all small inputs (`docs/prototype-plan.md`, P2.8)

Small-scope testing: the laws of `docs/layer2-spec.md` §8 are checked on *every* signature of
an enumerated universe, not on chosen samples.

**Vocabulary.**
* labels `a`, `b` (and `x` inside rows);
* base types `int`, `bool`;
* the rigid type `c`;
* the rigid rows `ρ` (lacking `{a, b}`) and `σ` (lacking `{a, b, x}`).

**Universe.**
* `comps`: the four components.
* `recs1`: every record over `a, b` with those components and tail `∅`, `ρ` or `σ` (75).
* `recs2`: records with nested records (24).
* `fcts`: row-polymorphic functors built from a grid of domains, codomains and lacks sets,
  kept when well-formed (87).

Each law names the spec property it instantiates.
-/

namespace RowModules.ProtoRows.Laws
open RowModules.ProtoRows

def int : Ty := .base "int"
def bool : Ty := .base "bool"
def rec (fs : Fields) : Sig := .str fs .nil
def opn (fs : Fields) (ρ : String) : Sig := .str fs (.rvar ρ)

def Γ : Ctx := { tvars := ["c"], rows := [("ρ", ["a", "b"]), ("σ", ["a", "b", "x"])] }
/-- The same context with the experimental witness search in functor subtyping. -/
def Γs : Ctx := { Γ with fctSearch := 1 }

def comps : List Sig := [.val int, .val bool, .typ int, .typ (.var "c")]

def tails : List (Option String) := [none, some "ρ", some "σ"]

def mkRec (fa fb : Option Sig) (t : Option String) : Sig :=
  .str ((fa.map fun s => [("a", s)]).getD [] ++ (fb.map fun s => [("b", s)]).getD []) (tailSig t)

def recs1 : List Sig := Id.run do
  let opts := none :: comps.map some
  let mut out := []
  for fa in opts do
    for fb in opts do
      for t in tails do
        out := out ++ [mkRec fa fb t]
  return out

def inner : List Sig := [rec [], rec [("a", .val int)], rec [("b", .typ (.var "c"))],
  opn [("a", .val int)] "ρ"]

def recs2 : List Sig := Id.run do
  let fas := [none, some (.val int), some (.typ (.var "c"))] ++ inner.map some
  let fbs := [none, some (.val int), some (.typ int)]
  let mut out := []
  for fa in fas do
    for fb in fbs do
      if fa.any (fun s => match s with | .str .. => true | _ => false) then
        for t in [none, some "ρ"] do
          out := out ++ [mkRec fa fb t]
  return out

def recs : Array Sig := (recs1 ++ recs2).toArray
def univ : Array Sig := (comps ++ recs1 ++ recs2).toArray

/-! ## Functors -/

def doms : List (List String × Sig) :=
  [([], opn [("a", .val int)] "π"), (["d"], opn [("a", .typ (.var "d"))] "π"),
   ([], rec [("a", .val int)]), ([], opn [] "π"),
   ([], .str [("a", .val int), ("G", .fct [] [] (opn [] "π") [] (rec []))] (.rvar "π"))]

def cods : List Sig :=
  [rec [], opn [] "π", opn [("b", .val int)] "π", rec [("G", .fct [] [] (opn [] "π") [] (rec []))],
   opn [("a", .val int)] "π", rec [("x", .val (.var "d"))], rec [("b", .val int)]]

def fcts : Array Sig := Id.run do
  let mut out := #[]
  for (as, d) in doms do
    for c in cods do
      for L in [["a"], ["a", "b"], ["G", "a"], ["G", "a", "b"], []] do
        let usesπ := !(d.frv ++ c.frv).isEmpty
        let f := Sig.fct as (if usesπ then [("π", L)] else []) d [] c
        if ok (f.wf Γ) && !(out.any fun g => g.toStr == f.toStr) then out := out.push f
  return out

/-! ## Finding (P2.8): functor subtyping as specified is not transitive

Rule (fct) of `layer2-spec.md` §3 takes the row witness by the exact remainder. On this universe
that breaks transitivity (108 failing triples) and N1 (144 pairs). Two minimal counterexamples:
-/

def F₁ : Sig := .fct [] [("π", ["G", "a", "b"])] (opn [("a", .val int)] "π") [] (rec [])
def F₂ : Sig := .fct [] [("π", ["a", "b"])] (opn [("a", .val int)] "π") [] (rec [])
def Fmid : Sig := .fct [] [] (rec [("a", .val int)]) [] (rec [])
-- a lacks label that sits next to nothing
#guard ok (sub Γ F₁ Fmid) && ok (sub Γ Fmid F₂) &&
  err (sub Γ F₁ F₂) == "`π` is not known to lack [G, a, b]"
-- exact lacks sets, but the result needs ρ only positively and the target forgets it
def F₃ : Sig := .fct [] [("π", ["a", "b"])] (opn [("a", .val int)] "π") [] (opn [("b", .val int)] "π")
def F₄ : Sig := .fct [] [("π", ["a"])] (opn [("a", .val int)] "π") [] (rec [])
#guard ok (sub Γ F₃ Fmid) && ok (sub Γ Fmid F₄) &&
  err (sub Γ F₃ F₄) == "`π` is not known to lack [a, b]"
-- With option 1 (width-sub-remainders, `Ctx.fctSearch := 1`), both hold.
#guard ok (sub Γs F₁ F₂) && ok (sub Γs F₃ F₄)

/-! Option 1 is beaten by a witness that needs a supertype from the target (option 1′ finds
it), and option 1′ by one that needs the glb of two upper bounds, found nowhere literally.
See `layer2.md` §9.1, D8. -/

def R (ls : List String) : Sig := rec (ls.map fun l => (l, .val int))
def F3 (L : List String) (dom x1 x2 h : Fields) : Sig :=
  .fct [] [("π", L)] (opn (("a", .val int) :: dom) "π") []
    (rec [("X1", opn x1 "π"), ("X2", opn x2 "π"), ("H", .fct [] [] (opn h "π") [] (rec []))])
def Ga := F3 ["a"] [] [] [] []
def Gb := F3 ["a", "b"] [("b", R ["y", "z"])] [("b", R ["y"])] [("b", R ["z"])] [("b", R ["y", "z"])]
def Gc := F3 ["a", "b"] [("b", R ["y", "z", "w"])] [("b", R ["y"])] [("b", R ["z"])] [("b", R ["y", "z", "v"])]
#guard [1, 2].all fun lvl =>
  let G : Ctx := { Γ with fctSearch := lvl }
  ok (sub G Ga Gb) && ok (sub G Gb Gc) && !(ok (sub G Ga Gc))

/-! ## Precomputed subtyping matrices -/

def matrix (xs : Array Sig) : Array (Array Bool) :=
  xs.map fun s => xs.map fun t => ok (sub Γ s t)

def M : Array (Array Bool) := matrix univ
/-- Functor laws are checked with the experimental search (see the finding above). -/
def MF : Array (Array Bool) := fcts.map fun s => fcts.map fun t => ok (sub Γs s t)

def idx (n : Nat) : List Nat := List.range n

/-! ## Sanity: the universe is what it claims -/

#guard recs1.length == 75 && recs2.length == 24
#guard univ.all fun s => ok (s.wf Γ)
#guard fcts.size ≥ 80

/-! ## S1: subtyping is reflexive and transitive -/

#guard (idx univ.size).all fun i => M[i]![i]!
#guard (idx univ.size).all fun i => (idx univ.size).all fun j =>
  !M[i]![j]! || (idx univ.size).all fun k => !M[j]![k]! || M[i]![k]!
#guard (idx fcts.size).all fun i => MF[i]![i]!
#guard (idx fcts.size).all fun i => (idx fcts.size).all fun j =>
  !MF[i]![j]! || (idx fcts.size).all fun k => !MF[j]![k]! || MF[i]![k]!

/-! ## S1: nesting is unobservable (`{r} ≡ {flat r}`, observationally) -/

/-- Move all fields but the first into a nested tail. -/
def nest : Sig → Sig
  | .str (f :: fs) t => .str [f] (.str fs t)
  | s => s

#guard (idx univ.size).all fun i =>
  let n := nest univ[i]!
  (idx univ.size).all fun j =>
    ok (sub Γ n univ[j]!) == M[i]![j]! && ok (sub Γ univ[j]! n) == M[j]![i]!

/-! ## S1, W4: stability under row and type substitution -/

/-- Rows that may replace ρ: they lack `{a, b}`. -/
def rowsFor : List Sig := [rec [], rec [("x", .val int)], opn [("x", .val int)] "σ"]

#guard (idx univ.size).all fun i => rowsFor.all fun r =>
  ok ((univ[i]!.subst [] [("ρ", r)]).wf Γ)
#guard (idx univ.size).all fun i => (idx univ.size).all fun j => !M[i]![j]! ||
  rowsFor.all fun r => ok (sub Γ (univ[i]!.subst [] [("ρ", r)]) (univ[j]!.subst [] [("ρ", r)]))
#guard (idx univ.size).all fun i => (idx univ.size).all fun j => !M[i]![j]! ||
  ok (sub Γ (univ[i]!.subst [("c", int)] []) (univ[j]!.subst [("c", int)] []))

/-! ## W5: operations give well-formed lower bounds (W1–W2 with tails) -/

def wfOk (s : Sig) : Bool := ok (s.wf Γ)

#guard recs.all fun s => ["a", "b"].all fun l =>
  match remove s l with
  | .ok r => wfOk r && ok (sub Γ s r)
  | .error _ => true
#guard recs.all fun s₁ => recs.all fun s₂ =>
  match ext Γ s₁ s₂ with
  | .ok r => wfOk r && ok (sub Γ r s₁) && ok (sub Γ r s₂)
  | .error _ => true
#guard recs.all fun s₁ => recs.all fun s₂ =>
  match diff s₁ s₂ with
  | .ok r => wfOk r && ok (sub Γ s₁ r)
  | .error _ => true
#guard recs.all fun s₁ => recs.all fun s₂ =>
  match override Γ s₁ s₂ with
  | .ok r => wfOk r && ok (sub Γ r s₁)
  | .error _ => true
-- `with`: the declarations win, and the rest of S is kept
#guard recs.all fun s => (recs.filter fun d => match d.flat with
    | .ok (_, none) => true | _ => false).all fun d =>
  match withS Γ s d with
  | .ok r => wfOk r && ok (sub Γ r d) &&
    (match diff s d with | .ok rest => ok (sub Γ r rest) | .error _ => true)
  | .error _ => true

/-! ## M2, W4: matching is sound and exact, and instantiated results are well-formed -/

/-- Flat label set at a path, sorted. -/
def labelsAt (s : Sig) (p : List String) : List String :=
  match s.lookupPath p with
  | some t => match t.flat with
    | .ok (fs, _) => (sortFields fs).map (·.1)
    | .error _ => []
  | none => []

#guard fcts.all fun f => recs.all fun arg =>
  match f with
  | .fct as rs d _ c =>
    match matchSig Γ arg as rs d with
    | .ok (θ, φ) =>
      let d' := d.subst θ φ
      ok (sub Γ arg d') && wfOk (c.subst θ φ) &&
      rs.all fun (π, _) => match d.firstRoot π with
        | some p => labelsAt d' p == labelsAt arg p
        | none => false
    | .error _ => true
  | _ => false

/-! ## O2: application is monotone when the row occurs only positively in the result -/

#guard fcts.all fun f =>
  match f with
  | .fct _ rs _ _ c =>
    !(rs.all fun (π, _) => (c.occ π true).all id) ||
    (idx univ.size).all fun i => (idx univ.size).all fun j => !M[i]![j]! ||
      match apply Γ f univ[i]!, apply Γ f univ[j]! with
      | .ok r₁, .ok r₂ => ok (sub Γ r₁ r₂)
      | _, _ => true
  | _ => false

-- ... and the non-monotone case does occur in the universe (Example 4's shape)
#guard fcts.any fun f =>
  (idx univ.size).any fun i => (idx univ.size).any fun j => M[i]![j]! &&
    match apply Γ f univ[i]!, apply Γ f univ[j]! with
    | .ok r₁, .ok r₂ => !(ok (sub Γ r₁ r₂))
    | _, _ => false

/-! ## J4 (stage 2a): J1, J2 (glb) and J3 on all pairs of records -/

def asA (s : Sig) : ASig := ([], s)

def idxRec : List Nat := (idx univ.size).filter fun i => match univ[i]! with
  | .str .. => true | _ => false

#guard idxRec.all fun i => idxRec.all fun j =>
  match join Γ (asA univ[i]!) (asA univ[j]!) with
  | .ok r =>
    -- J1
    ok (subA Γ r (asA univ[i]!)) && ok (subA Γ r (asA univ[j]!)) &&
    -- J2: every common lower bound in the universe is below the join
    (idx univ.size).all fun k => !(M[k]![i]! && M[k]![j]!) || ok (subA Γ (asA univ[k]!) r)
  | .error _ =>
    -- J3 (no functor components here): no common lower bound exists in the universe
    (idx univ.size).all fun k => !(M[k]![i]! && M[k]![j]!)

/-! ## N2: nf is equivalent and idempotent; N1 on all equivalent pairs -/

#guard univ.all fun s =>
  ok (sub Γ s s.nf) && ok (sub Γ s.nf s) && s.nf.nf.toStr == s.nf.toStr
#guard fcts.all fun s =>
  ok (sub Γs s s.nf) && ok (sub Γs s.nf s) && s.nf.nf.toStr == s.nf.toStr
#guard (idx univ.size).all fun i => (idx univ.size).all fun j =>
  !(M[i]![j]! && M[j]![i]!) || univ[i]!.nf.toStr == univ[j]!.nf.toStr
#guard (idx fcts.size).all fun i => (idx fcts.size).all fun j =>
  !(MF[i]![j]! && MF[j]![i]!) || fcts[i]!.nf.toStr == fcts[j]!.nf.toStr
-- converse: equal normal forms mean equivalent
#guard (idx fcts.size).all fun i => (idx fcts.size).all fun j =>
  fcts[i]!.nf.toStr != fcts[j]!.nf.toStr || (MF[i]![j]! && MF[j]![i]!)
-- the universe contains non-trivial equivalences (collapse is exercised)
#guard (idx fcts.size).any fun i => (idx fcts.size).any fun j =>
  i != j && MF[i]![j]! && MF[j]![i]!

end RowModules.ProtoRows.Laws
