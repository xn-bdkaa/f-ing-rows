import RowModules.Official

/-!
# Interpolation against brute force, with polymorphic bounds (2026-12-23)

A row parameter gets a field `F` between lower bounds from the argument and upper bounds from the
result. For fixed families of functor signatures, polymorphic ones included, every problem for which
some member of the family lies between the bounds, at the right level, is given to `leT`.

    lake env lean --run RowModules/Archive/InterpBrute.lean      (about 8 minutes)

* Two lower and two upper bounds, levels 0 and 1: 103,372 problems, in 100,195 of which no bound
  itself works. The first run missed 1,414; the cases of `interpS` that came out of it are in
  `docs/notes.md`. Now none is missed.
* One lower and three upper bounds, levels 0 to 2, on a new family, run only after those fixes:
  55,808 problems, 52,212 of them without a bound that works. None missed.

A test, not a proof: a problem counts as solvable only when the family has a solution. Problems where a
bound itself works are sampled (1 in 40, 1 in 30).
-/
open RowModules
namespace Interp

def R (fs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat fs none)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def Id (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
def vI : Sig2 := .val .int
def leU (a b : Sig2) : Bool := leT [] a b
def one (l : Label) (s : Sig2) : Sig2 := R [(l, s)]
def tl : Row2 := .tail (.var 0)
def pol (i : Nat) (nm : List (Label × Sig2)) (c : Sig2) : Sig2 :=
  .fct [.row ⟨["a", "b", "G"], i⟩] (.str (Row2.ofFlat nm (some 0))) (.ex [] c)
def cands : List Sig2 := (
  let r := [E, R [("a", vI)], R [("b", vI)], R [("a", vI), ("b", vI)], R [("G", Id 0)], R [("a", vI), ("G", Id 0)], R [("G", fn E E)]]
  (r.flatMap fun a => r.map (fn a)) ++ r ++
  ([0, 1].flatMap fun i => [[], [("a", vI)], [("G", Id 0)]].flatMap fun nm => [pol i nm (.str tl), pol i nm E, pol i nm (.str (Row2.ofFlat nm (some 0)))]) ++
  [Id 0, Id 1, .fct [.ty] (R [("t", .typ (.var 0))]) (.ex [] E), .fct [.ty] (R [("t", .typ (.var 0))]) (.ex [] (R [("t", .typ (.var 0))])),
   fn (R [("t", .typ .int)]) E, fn (R [("t", .typ .int)]) (R [("t", .typ .int)]),
   .fct [] E (.ex [.ty] (R [("t", .typ (.var 0))])), fn E (R [("t", .typ .int)]), .fct [] E (.ex [.ty] (R [("t", .typ (.var 0)), ("x", .val (.var 0))])),
   fn E (R [("t", .typ .int), ("x", vI)])]).filter fun s => s.wfB [] && s.wkB []
/-- `∀ρ@i#p. {p, u : {..ρ}, v : {..ρ}} → {..ρ}` against `{p, u : {F : x}, v : {F : y}} → {F : z}` -/
def L2 (i : Nat) : Sig2 := .fct [.row ⟨["p"], i⟩] (R [("p", vI), ("u", .str tl), ("v", .str tl)]) (.ex [] (.str tl))

def poly2 : List Sig2 :=
  let f := [("G", Id 0)]; let H := pol 0 [] (.str tl)
  ([0, 1].flatMap fun i => [[("a", vI), ("G", Id 0)], [("G", fn E E)], [("a", vI), ("b", vI)]].flatMap fun nm =>
    [pol i nm (.str tl), pol i nm (R nm), pol i nm (R (nm.take 1))]) ++
  [ .fct [.row ⟨["a"], 0⟩, .row ⟨[], 1⟩] (R [("u", .str tl), ("w", .str (.tail (.var 1)))]) (.ex [] (.str tl)),
    .fct [.row ⟨["a"], 0⟩, .row ⟨[], 1⟩] (R [("u", .str tl), ("w", .str (.tail (.var 1)))]) (.ex [] (.str (.tail (.var 1)))),
    .fct [.row ⟨["a"], 1⟩] (R [("u", .str tl)]) (.ex [] (R [("m", fn (.str tl) E)])),
    .fct [.row ⟨["a"], 0⟩] (R [("u", .str tl)]) (.ex [] (R [("m", fn (.str tl) E), ("n", .str tl)])),
    fn (one "H" H) E, fn (one "H" (Id 1)) E, fn E (one "H" H), fn (one "H" H) (one "G" (fn E E)), fn (one "u" (R f)) (R f), fn (one "u" (R f)) (one "G" (fn E E)),
    fn (one "u" (R [("G", Id 1)])) (R f), fn (R [("u", R f), ("w", R [("G", Id 1)])]) (R f), fn (R [("u", E), ("w", E)]) E,
    .fct [.ty, .row ⟨["t"], 0⟩] (.str (.cons "t" (.typ (.var 0)) (.tail (.var 1)))) (.ex [] (.str (.tail (.var 1)))),
    .fct [.row ⟨["t"], 0⟩] (.str tl) (.ex [.ty] (.str (.cons "t" (.typ (.var 0)) (.tail (.var 1))))),
    .fct [] (R f) (.ex [.ty] (R [("t", .typ (.var 0)), ("G", fn E E)])), .fct [] E (.ex [.row ⟨["G"], 0⟩] (.str (.cons "G" (Id 0) tl))),
    .sig (.ex [] (Id 0)), .rcomp (Row2.ofFlat f none), fn (one "S" (.sig (.ex [] (Id 0)))) E, fn (one "S" (.rcomp (Row2.ofFlat f none))) (R f) ].filter fun s => s.wfB [] && s.wkB []
mutual
partial def ppT : Ty → String | .var i => s!"#{i}" | .int => "int" | .arr a b => s!"({ppT a}→{ppT b})" | .base b => b
partial def pp : Sig2 → String
  | .val t => ppT t | .typ t => s!"[={ppT t}]" | .sig x => s!"[={ppA x}]" | .rcomp r => s!"⟨{ppR r}⟩" | .str r => "{" ++ ppR r ++ "}"
  | .fct ks s x => (if ks.isEmpty then "" else "∀" ++ ppK ks ++ ".") ++ s!"({pp s}→{ppA x})"
partial def ppA : ASig2 → String | .ex ks s => (if ks.isEmpty then "" else "∃" ++ ppK ks ++ ".") ++ pp s
partial def ppR (r : Row2) : String := ", ".intercalate ((r.fields.map fun (p : Label × Sig2) => s!"{p.1}:{pp p.2}") ++ (match r.tailVar with | some j => [s!"..#{j}"] | none => []))
partial def ppK (ks : List Kind2) : String := ",".intercalate (ks.map fun | .ty => "α" | .row K => s!"ρ@{K.lv}")
end
def L3 (i : Nat) : Sig2 := .fct [.row ⟨["p"], i⟩] (R [("p", vI), ("u", .str tl), ("v", .str tl)]) (.ex [] (R [("u", .str tl), ("v", .str tl)]))
def fresh : List Sig2 :=
  let n1 := [("G", Id 1)]; let k1 := pol 1 [] (.str tl)
  ([0, 1, 2].flatMap fun i => [[], n1, [("a", vI)], [("a", vI), ("G", fn E E)]].flatMap fun nm =>
    [pol i nm (.str tl), pol i nm E, pol i nm (.str (Row2.ofFlat nm (some 0)))]) ++ [Id 0, Id 1, Id 2] ++
  ([E, R n1, R [("G", Id 0)], R [("G", fn E E)], one "a" vI].flatMap fun a => [E, R n1, R [("G", fn E E)], one "a" vI].map (fn a)) ++
  [ fn (one "K" k1) E, fn (one "K" (Id 0)) (one "K" (fn E E)), fn (one "K" k1) (one "K" k1), fn E (one "K" (Id 2)), fn E (one "K" (Id 1)), fn E (one "K" (fn E E)),
    .fct [.row ⟨[], 1⟩] (R [("u", .str tl), ("K", fn (.str tl) E)]) (.ex [] (.str tl)), .fct [.row ⟨[], 0⟩] (R [("u", .str tl), ("K", fn (.str tl) E)]) (.ex [] (.str tl)),
    .fct [.row ⟨[], 1⟩, .row ⟨[], 0⟩] (R [("u", .str tl), ("w", .str (.tail (.var 1)))]) (.ex [] (R [("m", .str tl), ("n", .str (.tail (.var 1)))])),
    .fct [.row ⟨[], 0⟩, .row ⟨[], 0⟩] (R [("u", .str tl), ("w", .str (.tail (.var 1)))]) (.ex [] (R [("m", .str tl), ("n", .str (.tail (.var 1)))])),
    fn (R [("u", E), ("w", E)]) (R [("m", E), ("n", E)]), fn (R [("u", one "a" vI), ("w", R n1)]) (R [("m", one "a" vI), ("n", E)]), fn (R [("u", one "a" vI), ("w", R n1)]) (R [("m", E), ("n", R [("G", fn E E)])]),
    .fct [.ty, .ty] (R [("t", .typ (.var 0)), ("s", .typ (.var 1))]) (.ex [] (R [("t", .typ (.var 0))])), .fct [.ty] (R [("t", .typ (.var 0)), ("s", .typ (.var 0))]) (.ex [] (R [("t", .typ (.var 0))])),
    fn (R [("t", .typ .int), ("s", .typ .int)]) E, .fct [.ty] (R [("t", .typ (.var 0)), ("s", .typ .int)]) (.ex [] (R [("t", .typ (.var 0))])) ]
def FL (i : Nat) : Sig2 := .fct [.row ⟨["p"], i⟩] (.str (.cons "p" vI tl)) (.ex [] (R [("u", .str tl), ("v", .str tl), ("w", .str tl)]))
def main₂ : IO Unit := do
  let C := (cands ++ poly2).eraseDups.toArray; let n := C.size
  let M := C.map fun a => C.map fun b => leU a b
  let mut tot := 0; let mut hard := 0; let mut miss := 0; let mut shown := 0
  let mut cnt := 0; let mut seen : List (Nat × Nat) := []; let mut hist : List (String × Nat) := []
  for i in [0, 1] do
    let low := C.map fun c => c.lvLeB [] i
    for x in [0:n] do for y in [x:n] do for z in [0:n] do
      if M[x]![z]! && M[y]![z]! then for z' in [z:n] do
       if M[x]![z']! && M[y]![z']! then
        let ok := fun w => low[w]! && M[x]![w]! && M[y]![w]! && M[w]![z]! && M[w]![z']!
        let easy := ok x || ok y || ok z || ok z'
        cnt := cnt + 1
        if !easy || cnt % 40 == 0 then if let some w := (List.range n).find? ok then
          tot := tot + 1; if !easy then hard := hard + 1
          let G := fn (R [("p", vI), ("u", one "F" C[x]!), ("v", one "F" C[y]!)]) (R [("u", one "F" C[z]!), ("v", one "F" C[z']!)])
          if !leU (L3 i) G then
            miss := miss + 1
            let k := s!"x={pp C[x]!}  y={pp C[y]!}"
            hist := match hist.find? (·.1 == k) with | some p => (k, p.2 + 1) :: hist.filter (·.1 != k) | none => (k, 1) :: hist
            if !(seen.contains (x, y)) && shown < 28 then
              seen := (x, y) :: seen; shown := shown + 1
              let one1 := leU (L3 i) (fn (R [("p", vI), ("u", one "F" C[x]!), ("v", one "F" C[y]!)]) (R [("u", one "F" C[z]!), ("v", one "F" C[z]!)]))
              let one2 := leU (L3 i) (fn (R [("p", vI), ("u", one "F" C[x]!), ("v", one "F" C[y]!)]) (R [("u", one "F" C[z']!), ("v", one "F" C[z']!)]))
              IO.println s!"L{i} x={pp C[x]!}\n   y={pp C[y]!}\n   z={pp C[z]!}  z'={pp C[z']!}\n   w={pp C[w]!}   (z alone {one1}, z' alone {one2})"
    IO.println s!"level {i}: {n} candidates, two bounds each side: {tot} solvable tried, {hard} with no end working, {miss} missed"; (← IO.getStdout).flush
  IO.println s!"{hist.length} pairs of lower bounds"
  for p in (hist.toArray.qsort fun a b => a.2 > b.2).toList.take 14 do IO.println s!"{p.2}: {p.1}"
def main₃ : IO Unit := do
  let C := (fresh.filter fun s => s.wfB [] && s.wkB []).eraseDups.toArray; let n := C.size
  let M := C.map fun a => C.map fun b => leU a b
  for i in [0, 1, 2] do
    let mut tot := 0; let mut hard := 0; let mut miss := 0; let mut shown := 0; let mut cnt := 0
    let low := C.map fun c => c.lvLeB [] i
    for x in [0:n] do for z in [0:n] do if M[x]![z]! then for z2 in [z:n] do if M[x]![z2]! then for z3 in [z2:n] do
      if M[x]![z3]! then
        let ok := fun w => low[w]! && M[x]![w]! && M[w]![z]! && M[w]![z2]! && M[w]![z3]!
        let easy := ok x || ok z || ok z2 || ok z3
        cnt := cnt + 1
        if !easy || cnt % 30 == 0 then if let some w := (List.range n).find? ok then
          tot := tot + 1; if !easy then hard := hard + 1
          if !leU (FL i) (fn (R [("p", vI), ("F", C[x]!)]) (R [("u", one "F" C[z]!), ("v", one "F" C[z2]!), ("w", one "F" C[z3]!)])) then
            miss := miss + 1
            if shown < 8 && miss % 7 == 1 then
              shown := shown + 1
              IO.println s!"L{i} x={pp C[x]!}\n   z={pp C[z]!}\n   z2={pp C[z2]!}\n   z3={pp C[z3]!}\n   w={pp C[w]!}"
    IO.println s!"level {i}: {n} candidates, three upper bounds: {tot} solvable tried, {hard} with no end working, {miss} missed"; (← IO.getStdout).flush
def main : IO Unit := do main₂; main₃
end Interp
def main := Interp.main
