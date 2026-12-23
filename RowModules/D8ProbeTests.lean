import RowModules.Match2GenSolver
import RowModules.Solve2
open RowModules

/-!
# M4 probe: D8's solver against brute force (2026-12-19)

Small-scope check of spec M4: whenever some row witness passes (fct)'s premises (checked by
the checker itself), `genSolver` (D8 here) finds one. Candidates are all rows over the problem's
labels and components, with or without the rigid tail. Known limit (proviso, user decision
2026-12-19): upper bounds that mention a variable bound inside are dropped (`Probe2`, shape
(1, 2)).
-/

namespace Probe

def rec (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def vI : Sig2 := .val .int
def vB : Sig2 := .val (.base "b")
def fuel : Nat := 40

/-- Components for fields. -/
def comps : List Sig2 := [vI, vB, rec [], rec [("x", vI)]]

/-- All partial maps from labels to components. -/
def rows (ls : List Label) (cs : List Sig2) : List (List (Label × Sig2)) :=
  ls.foldr (fun l acc => acc ++ (cs.flatMap fun c => acc.map fun fs => (l, c) :: fs)) [[]]

/-- Left functor bodies (ρ = var 0): domain and codomain shapes. -/
def leftDoms : List Sig2 :=
  (rows ["a"] [vI, vB]).map fun fs => rec fs (some 0)

def leftCods : List Sig2 :=
  [ rec [] (some 0), rec [], rec [("a", vI)] (some 0),
    rec [("f", .fct [] (rec [] (some 0)) (.ex [] (rec [])))],          -- contravariant use
    rec [("g", .rcomp (Row2.ofFlat [] (some 0)))],                     -- invariant use
    rec [("h", rec [] (some 0))] ]                                     -- nested covariant use

/-- Right functors: no binder, or one rigid row π = var 0. -/
def rightDoms (tail : Option Nat) : List Sig2 :=
  (rows ["a", "b", "c"] [vI, vB, rec [("x", vI)]]).map fun fs => rec fs tail

def rightCods (tail : Option Nat) : List Sig2 :=
  [ rec [], rec [("b", vI)], rec [("b", vI), ("c", vB)], rec [] tail,
    rec [("f", .fct [] (rec [("b", vI)] tail) (.ex [] (rec [])))],
    rec [("h", rec [("b", vI)])], rec [("g", .rcomp (Row2.ofFlat [("b", vI)] tail))] ]

/-- Candidate witnesses: rows over the problem's labels and components, with or without π. -/
def cands (hasPi : Bool) : List Tail2 :=
  let fss := rows ["a", "b", "c"] comps
  let tails : List (Option Nat) := if hasPi then [none, some 0] else [none]
  tails.flatMap fun t => fss.map fun fs => Tail2.nest (Row2.ofFlat fs t)

/-- Some witness passes the premises of (fct). -/
def bruteOk (L : List Label) (ks' : List Kind2) (D C D' C' : Sig2) : Bool :=
  (cands (!ks'.isEmpty)).any fun w =>
    let σ := Subst2.inst 1 ks'.length (fun _ => .int) (fun _ => w)
    witFitsB ks' [.row ⟨L, 0⟩] (fun _ => w) &&
      subA genSolver fuel ks' D' (D.subst σ) &&
      asubA genSolver fuel ks' ((ASig2.ex [] C).subst σ) (.ex [] C')

structure Bad where
  L : List Label
  L' : Option (List Label)
  D : Sig2
  C : Sig2
  D' : Sig2
  C' : Sig2
  deriving Repr

def problems : List (List Label × Option (List Label) × Sig2 × Sig2 × Sig2 × Sig2) :=
  let Ls : List (List Label) := [["a"], ["a", "b"]]
  let L's : List (Option (List Label)) := [none, some ["a"], some ["a", "b"], some ["a", "c"]]
  Ls.flatMap fun L => L's.flatMap fun L' =>
    let t : Option Nat := L'.map fun _ => 0
    leftDoms.flatMap fun D => leftCods.flatMap fun C =>
      (rightDoms t).flatMap fun D' => (rightCods t).map fun C' => (L, L', D, C, D', C')

def run (lo hi : Nat) : Nat × Nat × List Bad := Id.run do
  let mut n := 0
  let mut solved := 0
  let mut bad : List Bad := []
  for ((L, L', D, C, D', C'), k) in ((problems.drop lo).take (hi - lo)).zipIdx do
    if k % 16 != 0 then continue
    let ks' : List Kind2 := match L' with | some l => [.row ⟨l, 0⟩] | none => []
    let F := Sig2.fct [.row ⟨L, 0⟩] D (.ex [] C)
    let G := Sig2.fct ks' D' (.ex [] C')
    if bruteOk L ks' D C D' C' then
      n := n + 1
      if subA genSolver fuel [] F G then solved := solved + 1
      else bad := ⟨L, L', D, C, D', C'⟩ :: bad
  return (n, solved, bad)

end Probe

namespace Probe2
open Probe
def fE : Sig2 := .fct [] (rec []) (.ex [] (rec []))
def comps2 : List Sig2 := [vI, rec [], fE]
def cands2 (hasPi : Bool) : List Tail2 :=
  let fss := rows ["a", "b", "l"] comps2
  let tails : List (Option Nat) := if hasPi then [none, some 0] else [none]
  tails.flatMap fun t => fss.map fun fs => Tail2.nest (Row2.ofFlat fs t)
def leftCods : List Sig2 :=
  [ rec [("s", .sig (.ex [] (rec [] (some 0))))],
    rec [("k", .fct [.ty] (rec [("y", .val (.var 0))]) (.ex [] (rec [] (some 1))))] ]
def rightCods (t : Option Nat) : List Sig2 :=
  [ rec [("s", .sig (.ex [] (rec [("b", vI)] t)))],
    rec [("s", .sig (.ex [] (rec [] t)))],
    rec [("k", .fct [.ty] (rec [("y", .val (.var 0))])
      (.ex [] (rec [("l", .fct [] (rec [("y", .val (.var 0))]) (.ex [] (rec [])))])))],
    rec [("k", .fct [.ty] (rec [("y", .val (.var 0))]) (.ex [] (rec [("b", vI)])))] ]
def bruteOk (L : List Label) (ks' : List Kind2) (D C D' C' : Sig2) : Bool :=
  (cands2 (!ks'.isEmpty)).any fun w =>
    let σ := Subst2.inst 1 ks'.length (fun _ => .int) (fun _ => w)
    witFitsB ks' [.row ⟨L, 0⟩] (fun _ => w) &&
      subA genSolver fuel ks' D' (D.subst σ) &&
      asubA genSolver fuel ks' ((ASig2.ex [] C).subst σ) (.ex [] C')
def run : List (Nat × Nat × Bool) := Id.run do
  let mut out := []
  for L in [["a"], ["a", "b"]] do
    for L' in [none, some ["a"]] do
      let t : Option Nat := L'.map fun _ => 0
      let ks' : List Kind2 := match L' with | some l => [.row ⟨l, 0⟩] | none => []
      for D in leftDoms do
        for (C, i) in leftCods.zipIdx do
          for D' in (rows ["a", "b", "l"] [vI, fE]).map (fun fs => rec fs t) do
            for (C', j) in (rightCods t).zipIdx do
              if bruteOk L ks' D C D' C' then
                let ok := subA genSolver fuel [] (.fct [.row ⟨L, 0⟩] D (.ex [] C)) (.fct ks' D' (.ex [] C'))
                out := (i, j, ok) :: out
  return out
end Probe2

-- every sampled problem with a witness is solved
#guard let r := Probe.run 0 70000; r.1 > 400 && r.1 == r.2.1

-- invariant components and closed bounds under binders: all solved
#guard Probe2.run.all fun x => x.2.2 || (x.1, x.2.1) == (1, 2)

-- the proviso: bounds mentioning a variable bound inside are dropped
#guard Probe2.run.any fun x => (x.1, x.2.1) == (1, 2) && !x.2.2

/-! ## The limit of the glb (2026-12-19)

`c = ∀ρ'. {..ρ'} → {..ρ'}` is below `{a} → {a}` and `{b} → {b}` but not below their ⊓
`{} → {a, b}`; so `F ≤ G` below has the witness `ρ := {l : c}`, yet the solver proposes
`ρ := {l : {} → {a, b}}` and the checker rejects. M4 holds only where the glbs are greatest. -/

namespace GlbLimit
open Probe
def c : Sig2 := .fct [.row ⟨[], 0⟩] (rec [] (some 0)) (.ex [] (rec [] (some 0)))
def U₁ : Sig2 := .fct [] (rec [("a", vI)]) (.ex [] (rec [("a", vI)]))
def U₂ : Sig2 := .fct [] (rec [("b", vI)]) (.ex [] (rec [("b", vI)]))
def C : Sig2 := rec [("u", rec [] (some 0)), ("v", rec [] (some 0))]
def D' : Sig2 := rec [("l", c), ("m", vI)]
def C' : Sig2 := rec [("u", rec [("l", U₁)]), ("v", rec [("l", U₂)])]
def w : Tail2 := .nest (Row2.ofFlat [("l", c)] none)
def σ : Subst2 := Subst2.inst 1 0 (fun _ => .int) (fun _ => w)
end GlbLimit

open Probe GlbLimit in
#guard subA genSolver fuel [] c U₁ && subA genSolver fuel [] c U₂

-- the witness passes the premises
open Probe GlbLimit in
#guard witFitsB [] [.row ⟨["m"], 1⟩] (fun _ => w) &&
  subA genSolver fuel [] D' ((rec [] (some 0)).subst σ) &&
  asubA genSolver fuel [] ((ASig2.ex [] C).subst σ) (.ex [] C')

-- but the checker rejects F ≤ G
open Probe GlbLimit in
#guard !subA genSolver fuel [] (.fct [.row ⟨["m"], 1⟩] (rec [] (some 0)) (.ex [] C)) (.fct [] D' (.ex [] C'))

/-! ## Levels: neither the largest nor the smallest row always works (2026-12-23)

`F = ∀ρ@i # p. {..ρ} → {..ρ}` against `{p : int, F : X} → {F : U}` with `X ≤ U`. The exact
remainder contains `p` and does not fit, so the solver is asked. Every row `{F : W}` with
`X ≤ W ≤ U` passes the premises, but at level `i` only those of level at most `i` are allowed.
D8's solver proposes the largest, `W = U`. -/

namespace LevelLimit
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def one (l : Label) (s : Sig2) : Sig2 := .str (.cons l s .nil)
def IdL (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
def F (i : Nat) : Sig2 := .fct [.row ⟨["p"], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
def G (x u : Sig2) : Sig2 := fn (.str (.cons "p" (.val .int) (.cons "F" x .nil))) (one "F" u)
/-- `{F : w}` passes the premises of (fct) at level `i`. -/
def works (i : Nat) (w x u : Sig2) : Bool :=
  let rs := fun _ => Tail2.nest (.cons "F" w .nil)
  let r := (Sig2.str (.tail (.var 0))).subst (Subst2.inst 1 0 (fun _ => .int) rs)
  witFitsB [] [.row ⟨["p"], i⟩] rs &&
    subA genSolver 40 [] (.str (.cons "p" (.val .int) (.cons "F" x .nil))) r &&
    subA genSolver 40 [] r (one "F" u)

/-- `X` has level 0, `U` level 1. -/
def X : Sig2 := fn (.str .nil) (.str .nil)
def U : Sig2 := fn (one "G" (IdL 0)) (.str .nil)
-- the smallest row works at level 0, the largest does not, and the checker misses the pair
#guard works 0 X X U && !works 0 U X U
#guard !subA genSolver 40 [] (F 0) (G X U)
-- raising the annotation helps
#guard subA genSolver 40 [] (F 1) (G X U)

/-- The other way round: `IdL 0` has level 1 and is below `M`, of level 0. -/
def M : Sig2 := fn (one "a" (.val .int)) (one "a" (.val .int))
-- here only the largest works
#guard !works 0 (IdL 0) (IdL 0) M && works 0 M (IdL 0) M
#guard subA genSolver 40 [] (F 0) (G (IdL 0) M)
end LevelLimit
