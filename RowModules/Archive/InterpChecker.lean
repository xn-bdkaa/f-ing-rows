import RowModules.Official
import RowModules.TermLoop

/-!
# Transitivity test for the checker with interpolated rows (2026-12-23)

`leT` (`RowModules/Interp.lean`) against `subTD` on nine pools of whole functor problems: every
chain `A ≤ B ≤ C` is checked.

    lake env lean --run RowModules/Archive/InterpChecker.lean      (about 2 minutes)

`subTD` breaks 1,340 of 105,494 chains; `leT` breaks none of 107,336 and accepts everything `subTD`
does. The pool "abstract results" was added after a miss outside the first five. A test, not a proof.
-/
open RowModules
namespace Interp
/-- The official checker before interpolation: exact and D8 witnesses. -/
def oldB (Γ : Ctx2) (a b : Sig2) : Bool := subTD stdLvl (complSolver stdLvl) Γ a b

def R (fs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat fs none)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def Id (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
def Dr (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] E)
def vI : Sig2 := .val .int

def leU (a b : Sig2) : Bool := leT [] a b
def c0 : List Sig2 := [E, R [("a", vI)], R [("b", vI)], R [("a", vI), ("b", vI)]]
def f1 : List Sig2 := c0.flatMap (fun a => c0.map (fn a)) ++ [Id 0, Id 1, Dr 0, Dr 1]
def c1 : List Sig2 := c0 ++ [Id 0, fn (R [("a", vI)]) (R [("a", vI)]), fn E E].flatMap fun g => [R [("G", g)], R [("a", vI), ("G", g)]]
def under (i : Nat) : List Sig2 :=
  let t := fun fs => Sig2.str (Row2.ofFlat fs (some 0))
  let ds := [t [], t [("G", Id 0)], t [("a", vI)]]
  let cs := [t [], R [], t [("G", Id 0)], R [("a", vI)], R [("H", fn (t []) E)]]
  ds.flatMap fun d => cs.map fun c => .fct [.row ⟨["G", "a"], i⟩] d (.ex [] c)
def pool : List Sig2 := f1 ++ c1.flatMap (fun a => c1.map (fn a)) ++ under 0 ++ under 1
/-- abstract results: a hidden row (with its component) or a hidden type -/
def exs : List ASig2 :=
  let t := fun fs => Sig2.str (Row2.ofFlat (("r", .rcomp (.tail (.var 0))) :: fs) (some 0))
  let bodies := [t [], t [("a", vI)], t [("G", Id 0)]]
  ([0, 1].flatMap fun i => bodies.map fun b => ASig2.ex [.row ⟨["r", "a", "G"], i⟩] b) ++
  [.ex [.ty] (R [("t", .typ (.var 0)), ("x", .val (.var 0))]), .ex [.ty] (R [("t", .typ (.var 0)), ("x", .val (.var 0)), ("G", Id 0)]),
   .ex [] (R [("t", .typ .int), ("x", vI)]), .ex [] (R [("t", .typ .int), ("x", vI), ("G", Id 0)]),
   .ex [] (R [("t", .typ .int), ("x", vI), ("G", fn E E)]), .ex [] E] ++
  ([[], [("a", vI)], [("G", Id 0)], [("G", fn E E)]].map fun (fs : List (Label × Sig2)) =>
    ASig2.ex [] (R (("r", .rcomp (Row2.ofFlat fs none)) :: fs)))
def poolEx : List Sig2 := (c0.take 2 ++ [R [("G", Id 0)], R [("G", fn E E)]]).flatMap fun a => exs.map fun x => .fct [] a x

/-- one more layer around a sample of the pool, in domain and codomain, and mixed levels -/
def deep : List Sig2 :=
  let g := [Id 0, Id 1, Dr 0, fn E E, fn (R [("a", vI)]) (R [("a", vI)]), fn (R [("a", vI), ("G", Id 0)]) (R [("a", vI)]),
    fn (R [("G", Id 0)]) (R [("G", Id 0)]), fn (R [("G", fn E E)]) (R [("G", fn E E)])]
  g ++ g.flatMap fun x => g.flatMap fun y => [fn (R [("H", x)]) (R [("K", y)]), fn (R [("H", x)]) E, fn E (R [("K", y)])]

/-- polymorphic functors that name some of the fields, and their instances -/
def names : List Sig2 :=
  let gs := [("G", Id 0), ("H", Id 0), ("H", fn (R [("G", Id 0)]) E), ("a", vI)]
  let sub : List (List (Label × Sig2)) := [[], [gs[0]!], [gs[1]!], [gs[0]!, gs[1]!], [gs[0]!, gs[2]!], [gs[0]!, gs[3]!]]
  let t := fun fs => Sig2.str (Row2.ofFlat fs (some 0))
  ([0, 1].flatMap fun i => sub.flatMap fun d => sub.map fun c =>
    .fct [.row ⟨["G", "H", "a"], i⟩] (t d) (.ex [] (t (c.filter fun p => d.any (·.1 == p.1))))) ++
  sub.flatMap (fun d => (sub.map fun c => fn (R d) (R c))) ++ [Id 0, Id 1]


/-! whole functor problems -/
def one (l : Label) (s : Sig2) : Sig2 := R [(l, s)]
def comps : List Sig2 := [fn E E, fn (one "G" (Id 0)) E, Id 0, fn (one "a" vI) (one "a" vI), fn (R [("a", vI), ("G", Id 0)]) (one "a" vI), fn (one "b" vI) (one "b" vI)]
/-- uses of a row: covariant, twice, contravariant, invariant, nested -/
def uses : List (Row2 → Sig2) :=
  [ fun t => .str t, fun t => R [("u", .str t), ("v", .str t)], fun t => one "f" (fn (.str t) E),
    fun t => one "g" (.rcomp t), fun t => one "h" (fn E (.str t)), fun _ => E ]
def tl : Row2 := .tail (.var 0)
/-- `∀ρ@i # p. {..ρ} → C[ρ]`, also with `p` named -/
def polys : List Sig2 := [0, 1].flatMap fun i => uses.flatMap fun u =>
  [ .fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (u tl)), .fct [.row ⟨["p"], i⟩] (.str (.cons "p" vI tl)) (.ex [] (u tl)) ]
def rowsOf1 : List Row2 := .nil :: comps.map fun c => Row2.ofFlat [("F", c)] none
/-- instances: `{p : int, F : x} → C[{F : u}]` -/
def insts1 : List Sig2 := rowsOf1.flatMap fun d => rowsOf1.flatMap fun c => (uses.take 5).map fun u =>
  fn (.str (.cons "p" vI d)) (u c)
/-- two demands on the same row at different types -/
def insts2 : List Sig2 := (rowsOf1.drop 1).flatMap fun d => (rowsOf1.drop 1).flatMap fun c => (rowsOf1.drop 1).map fun c' =>
  fn (.str (.cons "p" vI d)) (R [("u", .str c), ("v", .str c')])
/-- the row demanded and supplied at once, at different types -/
def mixed (dem sup : Row2) (inv : Option Row2) : Sig2 :=
  R ([("u", .str dem), ("f", fn (.str sup) E)] ++ (inv.map fun r => ("g", Sig2.rcomp r)).toList)
def cs3 : List Sig2 := [fn E E, fn (one "G" (Id 0)) E, Id 0, fn (one "a" vI) (one "a" vI)]
def rs3 : List Row2 := .nil :: cs3.map fun c => Row2.ofFlat [("F", c)] none
def hard1 : List Sig2 :=
  ([0, 1, 2].flatMap fun i => [.fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (mixed tl tl none)),
     .fct [.row ⟨["p"], i⟩] (.str (.cons "p" vI tl)) (.ex [] (mixed tl tl none)),
     .fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (mixed tl tl (some tl)))]) ++
  rs3.flatMap fun d => rs3.flatMap fun c => rs3.map fun e => fn (.str (.cons "p" vI d)) (mixed c e none)
/-- polymorphic on both sides: named fields before a tail -/
def pr (i : Nat) (d c : List (Label × Sig2)) (dt ct : Bool) : Sig2 :=
  .fct [.row ⟨["p", "F"], i⟩] (.str (.cons "p" vI (Row2.ofFlat d (if dt then some 0 else none))))
    (.ex [] (.str (Row2.ofFlat c (if ct then some 0 else none))))
def hard2 : List Sig2 :=
  let fs : List (List (Label × Sig2)) := [] :: (cs3 ++ [Id 1]).map fun c => [("F", c)]
  ([0, 1, 2].flatMap fun i => fs.flatMap fun d => fs.flatMap fun c => [pr i d c true true]) ++
  ([0, 1, 2].map fun i => .fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (.str tl))) ++
  fs.flatMap fun d => fs.map fun c => fn (.str (.cons "p" vI (Row2.ofFlat d none))) (R c)
/-- levels up to 2, functors carried two deep, rows demanded at two types and as components -/
def tower : List Sig2 :=
  let g1 := [Id 0, Id 1, fn (one "G" (Id 1)) E, fn (one "G" (Id 0)) (one "G" (Id 0)), fn (one "G" (fn (one "H" (Id 1)) E)) E, fn E E]
  ([1, 2].flatMap fun i => uses.map fun u => .fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (u tl))) ++
  ([1, 2].map fun i => .fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (R [("u", .str tl), ("g", .rcomp tl), ("f", fn (.str tl) E)]))) ++
  g1.flatMap (fun d => g1.flatMap fun c => [fn (.str (.cons "p" vI (Row2.ofFlat [("F", d)] none))) (one "F" c),
    fn (.str (.cons "p" vI (Row2.ofFlat [("F", d)] none))) (R [("u", one "F" c), ("v", one "F" d)]),
    fn (.str (.cons "p" vI (Row2.ofFlat [("F", d)] none))) (R [("u", one "F" c), ("g", .rcomp (Row2.ofFlat [("F", d)] none)), ("f", fn (one "F" c) E)])])
/-- abstract results: hidden types and rows, with the row demanded beside them -/
def abst : List Sig2 :=
  let tI : Sig2 := .typ .int; let tA : Sig2 := .typ (.var 0); let vA : Sig2 := .val (.var 0)
  let k := fun i => [Kind2.row ⟨["p", "h"], i⟩]
  let rowUnder := fun d => Row2.tail (.var d)
  let left := [0, 1].flatMap fun i => [Row2.nil, Row2.cons "p" vI .nil].flatMap fun pre =>
    let d := Sig2.str (match pre with | .nil => tl | _ => .cons "p" vI tl)
    [ .fct (k i) d (.ex [] (.str tl)), .fct (k i) d (.ex [] (R [("u", .str tl), ("v", .str tl)])),
      .fct (k i) d (.ex [.ty] (.str (.cons "h" tA (rowUnder 1)))),
      .fct (k i) d (.ex [] (R [("u", .str tl), ("f", fn (.str tl) E)])) ]
  let args : List (List (Label × Sig2)) := [[("t", tI)], [("t", tI), ("x", vI)], [("F", fn E E)],
    [("t", tI), ("F", fn E E)], [("t", tI), ("F", Id 0)], []]
  let ups := [fn E E, fn (one "G" (Id 0)) E, fn (one "x" vI) E]
  let res : List ASig2 :=
    [ .ex [] (R [("t", tI)]), .ex [.ty] (R [("t", tA)]), .ex [.ty] (R [("t", tA), ("x", vA)]), .ex [] E,
      .ex [] (R [("t", tI), ("x", vI)]), .ex [.ty] (R [("t", tA), ("x", vI)]),
      .ex [.row ⟨["t"], 0⟩] (.str (.cons "t" tI tl)), .ex [.row ⟨[], 1⟩] (.str tl),
      .ex [.ty] (R [("u", R [("t", tA)]), ("v", R [("x", vA)])]),
      .ex [.ty] (R [("u", R [("t", tA)]), ("v", E)]),
      .ex [.ty] (R [("u", R [("t", tA)]), ("f", fn (R [("t", tA), ("x", vA)]) E)]),
      .ex [.ty] (R [("h", tA), ("t", tI)]), .ex [.ty, .ty] (R [("h", tA), ("t", .typ (.var 1))]) ] ++
    ups.flatMap fun c => [.ex [] (R [("F", c)]), .ex [.ty] (R [("t", tA), ("F", c)]),
      .ex [.ty] (R [("t", tA), ("F", fn (R [("x", vA)]) E)]), .ex [] (R [("t", tI), ("F", c)])]
  left ++ args.flatMap fun a => res.map fun x => .fct [] (R (("p", vI) :: a)) x
/-! binders inside the signatures -/
def tI : Sig2 := .typ .int
def ty0 : Sig2 := .typ (.var 0)
/-- `∀ρ@i. {x : a, ..ρ} → {..ρ}` where `a` is a type of the context (shifted under ρ) -/
def pf (i : Nat) (a : Ty) : Sig2 := .fct [.row ⟨["x"], i⟩] (.str (.cons "x" (.val (a.shift 1)) tl)) (.ex [] (.str tl))
/-- `∀α. {t : [= α]} → {}` -/
def pt : Sig2 := .fct [.ty] (R [("t", ty0)]) (.ex [] E)
def lefts (is : List Nat) : List Sig2 := is.flatMap fun i =>
  let k := [Kind2.row ⟨["p", "h"], i⟩]
  [ .fct k (.str tl) (.ex [] (.str tl)), .fct k (.str (.cons "p" vI tl)) (.ex [] (.str tl)),
    .fct k (.str tl) (.ex [] (R [("u", .str tl), ("v", .str tl)])),
    .fct k (.str tl) (.ex [] (R [("u", .str tl), ("f", fn (.str tl) E)])),
    .fct k (.str tl) (.ex [] (R [("u", .str tl), ("g", .rcomp tl)])),
    .fct k (.str tl) (.ex [.ty] (.str (.cons "h" ty0 (.tail (.var 1))))) ]
def P1 : List Sig2 := -- polymorphic functors that mention the hidden type
  let args := [[("t", tI)], [("t", tI), ("F", pf 0 .int)], [("t", tI), ("F", fn (R [("x", vI)]) E)], [("t", tI), ("F", pf 1 .int)], [("t", tI), ("F", pt)]]
  let res : List ASig2 := [ .ex [] (R [("t", tI)]), .ex [.ty] (R [("t", ty0)]) ] ++
    ([fun a => pf 0 a, fun a => pf 1 a, fun a => fn (R [("x", .val a)]) E, fun a => fn (R [("x", .val a), ("y", vI)]) E,
      fun a => fn (R [("x", .val a), ("G", pf 0 a)]) E, fun _ => pt, fun a => fn (R [("t", .typ a)]) E] : List (Ty → Sig2)).flatMap fun g =>
        [.ex [] (R [("t", tI), ("F", g .int)]), .ex [.ty] (R [("t", ty0), ("F", g (.var 0))]), .ex [] (R [("F", g .int)])]
  lefts [0, 1] ++ args.flatMap fun a => res.map fun x => .fct [] (R (("p", vI) :: a)) x
def P2 : List Sig2 := -- signature components
  let sg := fun x => Sig2.sig x
  let e1 : ASig2 := .ex [] (R [("a", vI), ("b", vI)]); let e2 : ASig2 := .ex [] (.str (.cons "b" vI (.cons "a" vI .nil)))
  let d1 : ASig2 := .ex [.ty] (R [("a", ty0)]); let d2 : ASig2 := .ex [.ty, .ty] (R [("a", .typ (.var 1))])
  let o1 : ASig2 := .ex [] (Id 0); let o2 : ASig2 := .ex [] (.fct [.row ⟨[], 0⟩] (.str (.tail (.nest tl))) (.ex [] (.str tl)))
  let hi : ASig2 := .ex [] (.fct [.row ⟨[], 0⟩, .row ⟨[], 1⟩] (R [("u", .str tl), ("w", .str (.tail (.var 1)))]) (.ex [] E))
  let cs := [e1, e2, d1, d2, o1, o2, hi].map sg
  let ty : List ASig2 := [.ex [] (R [("t", tI), ("S", sg (.ex [] (R [("x", vI)])))]), .ex [.ty] (R [("t", ty0), ("S", sg (.ex [] (R [("x", .val (.var 0))])))]),
    .ex [.ty] (R [("t", ty0), ("S", sg (.ex [.ty] (R [("x", .val (.var 1)), ("y", ty0)])))])]
  lefts [0, 1] ++ (cs.flatMap fun c => (cs.map fun d => fn (R [("p", vI), ("S", c)]) (R [("S", d)])) ++ [fn (R [("p", vI), ("S", c)]) E]) ++
    [sg (.ex [] (R [("x", vI)])), sg (.ex [.ty] (R [("x", vI), ("y", ty0)]))].flatMap fun c => ty.map fun x => .fct [] (R [("p", vI), ("t", tI), ("S", c)]) x
def P3 : List Sig2 := -- a row parameter on the right, fields mentioning it
  let k := fun j => [Kind2.row ⟨["p", "h", "F", "x"], j⟩]
  let fs : List Sig2 := [.str tl, fn (.str tl) E, fn E (.str tl), fn E E, .fct [.row ⟨[], 0⟩] (.str tl) (.ex [] (R [("m", .str (.tail (.var 1))), ("n", .str tl)])),
    fn (R [("G", Id 0)]) (.str tl)]
  lefts [0, 1, 2] ++ [0, 1].flatMap fun j => fs.flatMap fun a => (fs.flatMap fun b =>
    [ .fct (k j) (.str (.cons "p" vI (.cons "F" a tl))) (.ex [] (R [("F", b)])) ]) ++
    [ .fct (k j) (.str (.cons "p" vI (.cons "F" a tl))) (.ex [] (.str (.cons "F" a tl))), .fct (k j) (.str (.cons "p" vI (.cons "F" a tl))) (.ex [] (.str tl)) ]
def prep (P : List Sig2) : Array Sig2 := (P.filter fun s => s.wfB [] && s.wkB []).eraseDups.toArray

def broken (M : Array (Array Bool)) : Nat × Nat × List (Nat × Nat × Nat) := Id.run do
  let n := M.size; let mut c := 0; let mut b := 0; let mut ex := []
  for i in [0:n] do for j in [0:n] do if i != j && M[i]![j]! then for k in [0:n] do
    if j != k && M[j]![k]! then
      c := c + 1
      if !M[i]![k]! then b := b + 1; if ex.length < 2 then ex := (i, j, k) :: ex
  return (c, b, ex)
def runW (name : String) (P : Array Sig2) : IO Unit := do
  let M := P.map fun a => P.map fun b => oldB [] a b
  let N := P.map fun a => P.map fun b => leU a b
  let cnt := fun (M : Array (Array Bool)) => M.foldl (fun a r => a + (r.filter id).size) 0
  let lost := (List.range P.size).foldl (fun a i => a + ((List.range P.size).filter fun j => M[i]![j]! && !N[i]![j]!).length) 0
  let (c, b, _) := broken M; let (c', b', ex) := broken N
  IO.println s!"{name}: {P.size} signatures. official: accepts {cnt M}, chains {c}, broken {b}. with interpolation: accepts {cnt N} (lost {lost}), chains {c'}, broken {b'}"
  for (i, j, k) in ex do IO.println s!"  A={reprStr P[i]!}\n  B={reprStr P[j]!}\n  C={reprStr P[k]!}"
  (← IO.getStdout).flush
def main : IO Unit := do
  let F := fun i => Sig2.fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (.str tl))
  let G := fun x u => fn (.str (.cons "p" vI (Row2.ofFlat [("F", x)] none))) (one "F" u)
  if (← IO.getEnv "ONLY").isSome then runW "abstract results" (prep abst); return
  IO.println s!"level example: old {oldB [] (F 0) (G (fn E E) (fn (one "G" (Id 0)) E))}, new {leU (F 0) (G (fn E E) (fn (one "G" (Id 0)) E))}"
  let H := Sig2.fct [.row ⟨["p"], 1⟩] (.str tl) (.ex [] (R [("u", .str tl), ("v", .str tl)]))
  let H' := fn (.str (.cons "p" vI (Row2.ofFlat [("F", Id 0)] none))) (R [("u", one "F" (fn (one "a" vI) (one "a" vI))), ("v", one "F" (fn (one "b" vI) (one "b" vI)))])
  IO.println s!"glb example: old {oldB [] H H'}, new {leU H H'}"
  IO.println s!"loop: {(List.range 3).map fun i => leU (TermLoop.N i) (TermLoop.M i)}"
  runW "levels to 2" (prep tower)
  runW "one demand" (prep (polys ++ insts1))
  runW "two demands" (prep (polys ++ insts2))
  runW "opposite uses" (prep hard1)
  runW "polymorphic both sides" (prep hard2)
  runW "abstract results" (prep abst)
  runW "hidden types in polymorphic functors" (prep P1)
  runW "signature components" (prep P2)
  runW "row parameter on the right" (prep P3)
end Interp
def main := Interp.main
