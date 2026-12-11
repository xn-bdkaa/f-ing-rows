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
/-- The specified rule (D8, option 1″) is the default. -/
def Γs : Ctx := Γ
/-- The rule before D8: exact remainder only. Used to show the counterexamples. -/
def Γ0 : Ctx := { Γ with fctSearch := 0 }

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

/-! ## Finding (P2.8, D8): functor subtyping with the exact remainder is not transitive

Rule (fct) of `layer2-spec.md` §3 used to take the row witness by the exact remainder (`Γ0`).
On this universe that breaks transitivity (108 failing triples) and N1 (144 pairs). Two minimal counterexamples:
-/

def F₁ : Sig := .fct [] [("π", ["G", "a", "b"])] (opn [("a", .val int)] "π") [] (rec [])
def F₂ : Sig := .fct [] [("π", ["a", "b"])] (opn [("a", .val int)] "π") [] (rec [])
def Fmid : Sig := .fct [] [] (rec [("a", .val int)]) [] (rec [])
-- a lacks label that sits next to nothing
#guard ok (sub Γ0 F₁ Fmid) && ok (sub Γ0 Fmid F₂) &&
  err (sub Γ0 F₁ F₂) == "`π` is not known to lack [G, a, b]"
-- exact lacks sets, but the result needs ρ only positively and the target forgets it
def F₃ : Sig := .fct [] [("π", ["a", "b"])] (opn [("a", .val int)] "π") [] (opn [("b", .val int)] "π")
def F₄ : Sig := .fct [] [("π", ["a"])] (opn [("a", .val int)] "π") [] (rec [])
#guard ok (sub Γ0 F₃ Fmid) && ok (sub Γ0 Fmid F₄) &&
  err (sub Γ0 F₃ F₄) == "`π` is not known to lack [a, b]"
-- With option 1 (`fctSearch := 1`) and with option 1″ (`:= 3`, the proposal), both hold.
#guard [1, 3].all fun lvl => let G := { Γ with fctSearch := lvl }; ok (sub G F₁ F₂) && ok (sub G F₃ F₄)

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
-- option 1″ computes the witness `b : {y, z}` from the two upper bounds
#guard ok (sub Γs Ga Gc)

/-! **Residual gap of option 1″**: a field whose upper bounds are *polymorphic* functors. Their
glb is only taken when they are equivalent, so here `b : ∀α. … → {x, y}` is not found. -/
def P (ls : List String) : Sig :=
  .fct ["α"] [] (rec [("t", .typ (.var "α"))]) [] (rec (ls.map fun l => (l, .val (.var "α"))))
def Pa := F3 ["a"] [] [] [] []
def Pb := F3 ["a", "b"] [("b", P ["x", "y"])] [("b", P ["x"])] [("b", P ["y"])] [("b", P ["x", "y"])]
def Pc := F3 ["a", "b"] [("b", P ["x", "y", "z"])] [("b", P ["x"])] [("b", P ["y"])] [("b", P ["x", "y"])]
#guard ok (sub Γs Pa Pb) && ok (sub Γs Pb Pc) && !(ok (sub Γs Pa Pc))

/-! ## Two more functor families (D8)

* `fctsD`: record-valued fields; results that use the row covariantly and contravariantly.
* `fctsF`: functor-valued fields, whose upper bounds need a glb of functors.
-/

def bE : Sig := rec []
def bY : Sig := rec [("y", .val int)]
def ia : String × Sig := ("a", .val int)
def Hh (fs : Fields) : String × Sig := ("H", .fct [] [] (opn fs "π") [] (rec []))
def Xx (fs : Fields) : String × Sig := ("X", opn fs "π")

def mkFcts (ds cs : List Sig) : Array Sig := Id.run do
  let mut out := #[]
  for d in ds do
    for c in cs do
      for L in [["a"], ["a", "b"]] do
        let f := Sig.fct [] (if (d.frv ++ c.frv).isEmpty then [] else [("π", L)]) d [] c
        if ok (f.wf Γ) && !(out.any fun g => g.toStr == f.toStr) then out := out.push f
  return out

def fctsD : Array Sig := mkFcts
  [opn [ia] "π", opn [ia, ("b", bE)] "π", opn [ia, ("b", bY)] "π", rec [ia], rec [ia, ("b", bY)]]
  [rec [], opn [] "π", rec [Xx []], rec [Hh []], rec [Xx [], Hh []],
   rec [Xx [("b", bE)], Hh [("b", bE)]], rec [Xx [("b", bY)], Hh [("b", bY)]],
   rec [Xx [("b", bE)]], rec [Hh [("b", bE)]], rec [Xx [("b", bY)], Hh [("b", bE)]]]

def fM (ls : List String) : Sig := .fct [] [] (rec []) [] (R ls)
def fctsF : Array Sig := mkFcts
  [opn [ia] "π", opn [ia, ("b", fM ["x", "y"])] "π", opn [ia, ("b", fM ["x", "y", "z"])] "π"]
  [rec [Xx [("b", fM ["x"])], ("X2", opn [("b", fM ["y"])] "π"), Hh [("b", fM ["x", "y"])]],
   rec [Xx [], ("X2", opn [] "π"), Hh []],
   rec [Xx [("b", fM ["x"])], ("X2", opn [("b", fM ["y"])] "π"), Hh [("b", fM ["x", "y", "z"])]],
   rec [Xx [("b", fM ["x", "y"])], ("X2", opn [("b", fM ["x", "y"])] "π"), Hh [("b", fM ["x", "y"])]]]

/-! ## Precomputed subtyping matrices -/

def matrix (xs : Array Sig) : Array (Array Bool) :=
  xs.map fun s => xs.map fun t => ok (sub Γ s t)

def M : Array (Array Bool) := matrix univ
/-- Functor laws use the specified rule (D8, option 1″). -/
def MF : Array (Array Bool) := fcts.map fun s => fcts.map fun t => ok (sub Γs s t)

def idx (n : Nat) : List Nat := List.range n

/-! ## Sanity: the universe is what it claims -/

#guard recs1.length == 75 && recs2.length == 24
#guard univ.all fun s => ok (s.wf Γ)
#guard fcts.size == 87 && fctsD.size == 37 && fctsF.size == 13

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
-- transitivity and N1 on the two extra families, with option 1″
def MD : Array (Array Bool) := fctsD.map fun s => fctsD.map fun t => ok (sub Γs s t)
def MFF : Array (Array Bool) := fctsF.map fun s => fctsF.map fun t => ok (sub Γs s t)
#guard (idx fctsD.size).all fun i => (idx fctsD.size).all fun j =>
  !MD[i]![j]! || (idx fctsD.size).all fun k => !MD[j]![k]! || MD[i]![k]!
#guard (idx fctsF.size).all fun i => (idx fctsF.size).all fun j =>
  !MFF[i]![j]! || (idx fctsF.size).all fun k => !MFF[j]![k]! || MFF[i]![k]!
#guard (idx fctsD.size).all fun i => (idx fctsD.size).all fun j =>
  (MD[i]![j]! && MD[j]![i]!) == (fctsD[i]!.nf.toStr == fctsD[j]!.nf.toStr)
#guard (idx fctsF.size).all fun i => (idx fctsF.size).all fun j =>
  (MFF[i]![j]! && MFF[j]![i]!) == (fctsF[i]!.nf.toStr == fctsF[j]!.nf.toStr)
-- the rule before D8 (level 0) fails on this family: it does exercise D8
#guard (idx fctsD.size).any fun i => (idx fctsD.size).any fun j => (idx fctsD.size).any fun k =>
  let m (a b : Nat) := ok (sub Γ0 fctsD[a]! fctsD[b]!)
  m i j && m j k && !m i k

-- the universe contains non-trivial equivalences (collapse is exercised)
#guard (idx fcts.size).any fun i => (idx fcts.size).any fun j =>
  i != j && MF[i]![j]! && MF[j]![i]!

end RowModules.ProtoRows.Laws
