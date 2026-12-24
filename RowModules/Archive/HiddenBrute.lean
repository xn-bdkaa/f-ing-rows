import RowModules.Official

/-!
# Hidden rows used inside a functor of the result, against brute force (2026-12-24)

`∀ρ̄. Σ → C ≤ Σ' → ∃ρ'. C'`, where `C'` uses the hidden row `ρ'` in a record and as the argument of a functor.
Then a demand on `ρ` may come through `ρ'`. For fixed families, all rows from a pool are tried for `ρ̄` and
`ρ'`. The problems left have no binders inside, where the checker is proved complete (`leT_iff_mono`). A problem
that some choice solves must be accepted.

    lake env lean --run RowModules/Archive/HiddenBrute.lean

Result: 3,979 + 282 solvable problems, none missed. On the first four families the checker without `solveHid` (before
2026-12-23) misses 414; its first version, without rounds, 18; its second none, though it was incomplete: `nested`, added
afterwards, finds 2 misses there, and three more were found by hand (`HidMiss` in `InterpHid.lean`). `leT_fct_least` is
the proof for the present version.

A test, not a proof: a problem counts as solvable only when the pool has a solution.
-/
open RowModules
namespace Hid

def R (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def I : Sig2 := .val .int
def Id0 : Sig2 := .fct [.row ⟨[], 0⟩] (R [] (some 0)) (.ex [] (R [] (some 0)))
def le (a b : Sig2) : Bool := Interp.leT [] a b

/-- Types of a field: `lo ≤ mid ≤ hi`, where `lo` has level 1 and the others level 0, and an unrelated one. -/
def lo : Sig2 := fn (R []) (R [("G", Id0), ("a", I)])
def mid : Sig2 := fn (R []) (R [("a", I)])
def hi : Sig2 := fn (R []) (R [])
def tys : List Sig2 := [lo, mid, hi, I]

def rowsOf (ts : List Sig2) : List (List (Label × Sig2)) :=
  let one := fun l => [] :: ts.map fun t => [(l, t)]
  (one "x").flatMap fun a => (one "y").map (a ++ ·)
def pool : List (List (Label × Sig2)) := rowsOf tys
def tailOf (r : List (Label × Sig2)) : Tail2 := .nest (Row2.ofFlat r none)

/-- Results over `n` parameters: a record `H` and functors with arguments of the given shapes. -/
def args (n : Nat) : List Sig2 :=
  ((List.range n).map fun j => R [] (some j)) ++ [R [("x", mid)], R [("x", hi), ("y", I)]]
def results (n : Nat) : List Sig2 :=
  (List.range n).flatMap fun j =>
    ((args n).map fun a => R [("H", R [] (some j)), ("R", fn a (R []))]) ++
    ((args n).flatMap fun a => (args n).map fun b => R [("H", R [] (some j)), ("R", fn a (R [])), ("Q", fn b (R []))])
/-- What hides: `ρ'` in `H`, and in one or two functors. -/
def hidden : List Sig2 :=
  [R [("H", R [] (some 0)), ("R", fn (R [] (some 0)) (R []))],
   R [("H", R [] (some 0)), ("R", fn (R [] (some 0)) (R [])), ("Q", fn (R [] (some 0)) (R []))],
   R [("H", R [] (some 0)), ("R", fn (R [] (some 0)) (R [])), ("Q", fn (R [("x", mid)]) (R []))]]

def fits (i : Nat) (r : List (Label × Sig2)) : Bool := r.all fun p => p.2.lvLeB [] i

structure Out where
  all : Nat := 0
  solvable : Nat := 0
  noExact : Nat := 0
  missed : Nat := 0

/-- One parameter: `∀ρ@i#p. {p, ..ρ} → C`. -/
def one (i j : Nat) (show_ : Bool) : IO Out := do
  let mut o : Out := {}
  let F := fun C => Sig2.fct [.row ⟨["p"], i⟩] (R [("p", I)] (some 0)) (.ex [] C)
  for C in results 1 do for C' in hidden do for a in pool do
    let G := Sig2.fct [] (R (("p", I) :: a)) (.ex [.row ⟨[], j⟩] C')
    o := { o with all := o.all + 1 }
    let ok := fun (w : List (Label × Sig2)) => fits i w && le (R a) (R w) &&
      let C₁ := C.subst (Subst2.inst 1 0 (fun _ => .int) fun _ => tailOf w)
      pool.any fun v => fits j v && le C₁ (C'.subst (Subst2.inst 1 0 (fun _ => .int) fun _ => tailOf v))
    if pool.any ok then
      o := { o with solvable := o.solvable + 1, noExact := o.noExact + if ok a then 0 else 1 }
      if !le (F C) G then
        if show_ && o.missed < 3 then IO.println s!"  missed: {repr C}\n  ≤ {repr C'}\n  arg {repr (a.map (·.1))}"
        o := { o with missed := o.missed + 1 }
  return o

/-- Two parameters: `∀ρ₀ρ₁. {u : {..ρ₀}, v : {..ρ₁}} → C`; one may be linked to the other through `ρ'`. -/
def two (i j : Nat) (show_ : Bool) : IO Out := do
  let mut o : Out := {}
  let small := rowsOf [lo, mid] |>.filter fun r => r.all (·.1 == "x") || r.length < 2
  let F := fun C => Sig2.fct [.row ⟨[], i⟩, .row ⟨[], i⟩] (R [("u", R [] (some 0)), ("v", R [] (some 1))]) (.ex [] C)
  for C in results 2 do for C' in hidden do for a in small do for b in small do
    let G := Sig2.fct [] (R [("u", R a), ("v", R b)]) (.ex [.row ⟨[], j⟩] C')
    o := { o with all := o.all + 1 }
    let ok := fun (w w' : List (Label × Sig2)) => fits i w && fits i w' && le (R a) (R w) && le (R b) (R w') &&
      let C₁ := C.subst (Subst2.inst 2 0 (fun _ => .int) fun k => tailOf (if k = 0 then w else w'))
      pool.any fun v => fits j v && le C₁ (C'.subst (Subst2.inst 1 0 (fun _ => .int) fun _ => tailOf v))
    if pool.any fun w => pool.any (ok w) then
      o := { o with solvable := o.solvable + 1, noExact := o.noExact + if ok a b then 0 else 1 }
      if !le (F C) G then
        if show_ && o.missed < 3 then IO.println s!"  missed: {repr C}\n  ≤ {repr C'}\n  args {repr (a.map (·.1))} {repr (b.map (·.1))}"
        o := { o with missed := o.missed + 1 }
  return o

/-- Two parameters linked through the hidden row, with a demand on one: `ρ₀ ≤ ρ' ≤ ρ₁`, and `K` shows one of
them, below `k`. -/
def chain (i j : Nat) (show_ : Bool) : IO Out := do
  let mut o : Out := {}
  let rows := rowsOf [lo, mid] |>.filter fun r => r.all (·.1 == "x") || r.length < 2
  let F := fun C => Sig2.fct [.row ⟨[], i⟩, .row ⟨[], i⟩] (R [("u", R [] (some 0)), ("v", R [] (some 1))]) (.ex [] C)
  for shown in [0, 1] do for k in [[("x", mid)], [("x", hi)], [("x", lo)], [("y", mid)], []] do
   for a in rows do for b in rows do
    let C := R [("H", R [] (some 0)), ("R", fn (R [] (some 1)) (R [])), ("K", R [] (some shown))]
    let C' := R [("H", R [] (some 0)), ("R", fn (R [] (some 0)) (R [])), ("K", R k)]
    let G := Sig2.fct [] (R [("u", R a), ("v", R b)]) (.ex [.row ⟨[], j⟩] C')
    o := { o with all := o.all + 1 }
    let ok := fun (w w' : List (Label × Sig2)) => fits i w && fits i w' && le (R a) (R w) && le (R b) (R w') &&
      let C₁ := C.subst (Subst2.inst 2 0 (fun _ => .int) fun k => tailOf (if k = 0 then w else w'))
      pool.any fun v => fits j v && le C₁ (C'.subst (Subst2.inst 1 0 (fun _ => .int) fun _ => tailOf v))
    if pool.any fun w => pool.any (ok w) then
      o := { o with solvable := o.solvable + 1, noExact := o.noExact + if ok a b then 0 else 1 }
      if !le (F C) G then
        if show_ && o.missed < 4 then
          IO.println s!"  missed: K shows {shown}, demands {repr (k.map (·.1))}, u {repr (a.map (·.1))}, v {repr (b.map (·.1))}, k mid {k.any (·.2 = mid)} hi {k.any (·.2 = hi)}"
        o := { o with missed := o.missed + 1 }
  return o

/-- Bounds that mention a parameter, or are met inside a parameter's own field: `C'` uses `ρ'` in a functor and
inside what is demanded of `ρ₁`. The rows tried are nested, one level deep. -/
def nested (i j : Nat) (show_ : Bool) : IO Out := do
  let mut o : Out := {}
  let flat : List (List (Label × Sig2)) := [[], [("x", mid)], [("y", I)], [("x", mid), ("y", I)]]
  let flatLo : List (List (Label × Sig2)) := [[], [("x", lo)], [("y", I)], [("x", lo), ("y", I)]]
  let deep := fun (fs : List (List (Label × Sig2))) =>
    fs ++ fs.map (fun r => [("h", R r)]) ++ fs.map (fun r => [("h", R [("G", R r)])]) ++ fs.map (fun r => [("k", fn (R r) (R []))])
  let args := deep flatLo
  let sols := deep flat
  let F := fun C => Sig2.fct [.row ⟨[], i⟩, .row ⟨[], i⟩] (R [("u", R [] (some 0)), ("v", R [] (some 1))]) (.ex [] C)
  let r0 := R [] (some 0)
  -- the argument of the functor `R` in `C`, and what `K`, `L` show
  let doms : List Sig2 := [R [("G", r0)], r0, R [("G", R []), ("y", I)], R [("G", R [("x", mid)] )]]
  let hids : List (List (Label × Sig2)) := [[("h", r0)], [("k", fn r0 (R []))], [("h", R [("G", r0)])], [("h", r0), ("x", mid)]]
  let ks : List (List (Label × Sig2)) := [[], [("x", mid)], [("y", I)]]
  for d in doms do for hd in hids do for k in ks do for withH in [true, false] do
   let H := if withH then [("H", r0)] else []
   let C := R (H ++ [("R", fn d (R [])), ("K", R [] (some 1)), ("L", r0)])
   let C' := R (H ++ [("R", fn r0 (R [])), ("K", R hd), ("L", R k)])
   if (Sig2.fct [] (R []) (.ex [.row ⟨[], j⟩] C')).wfB [] then
    for a in flatLo do for b in args do
     let G := Sig2.fct [] (R [("u", R a), ("v", R b)]) (.ex [.row ⟨[], j⟩] C')
     o := { o with all := o.all + 1 }
     let ok := fun (w w' : List (Label × Sig2)) => fits i w && fits i w' && le (R a) (R w) && le (R b) (R w') &&
       let C₁ := C.subst (Subst2.inst 2 0 (fun _ => .int) fun k => tailOf (if k = 0 then w else w'))
       sols.any fun v => fits j v && le C₁ (C'.subst (Subst2.inst 1 0 (fun _ => .int) fun _ => tailOf v))
     if sols.any fun w => sols.any (ok w) then
       o := { o with solvable := o.solvable + 1, noExact := o.noExact + if ok a b then 0 else 1 }
       if !le (F C) G then
         if show_ && o.missed < 3 then IO.println s!"  missed: {repr C}\n  ≤ {repr C'}\n  args {repr (a.map (·.1))} {repr (b.map (·.1))}"
         o := { o with missed := o.missed + 1 }
  return o

def report (n : String) (o : Out) : IO Unit := do
  IO.println s!"{n}: {o.all} problems, {o.solvable} solvable, {o.noExact} of them not by the argument's own rows, {o.missed} missed"
  (← IO.getStdout).flush

def main : IO Unit := do
  for (i, j) in [(0, 0), (0, 1), (1, 0), (1, 1)] do report s!"one parameter, levels {i} {j}" (← one i j true)
  for (i, j) in [(0, 0), (1, 1)] do report s!"two parameters, levels {i} {j}" (← two i j true)
  for (i, j) in [(0, 0), (1, 0), (1, 1)] do report s!"linked parameters, levels {i} {j}" (← chain i j true)
  for (i, j) in [(0, 0), (1, 1)] do report s!"bounds with parameters, levels {i} {j}" (← nested i j true)
end Hid
def main := Hid.main
