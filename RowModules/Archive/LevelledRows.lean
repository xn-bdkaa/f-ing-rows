import RowModules.Match2GenSolver
import RowModules.StratRows
/-!
# Prototype: levelled row kinds (2026-12-23)

Tests the design of `docs/levels.md`. Row kinds get a level; a row fits a variable of level `i`
when everything in it, free row variables included, is at level `i` or below. Levels are encoded
by phantom lacks labels `@k`, so no definition changes. Each pool is checked for transitivity
exhaustively, which covers chains of any length inside the pool. Modes: 0 no levels, 1 binder
count (`stdLvl`), 2 levelled kinds. Run with

    lake env lean --run RowModules/Archive/LevelledRows.lean

Result: mode 1 fails on 1,665 of 32,562 chains, modes 0 and 2 on none (mode 2: 31,054 chains).
A test, not a proof.
-/

open RowModules
namespace LevProto

/-! Level i of a row kind is encoded by phantom lacks labels `@k`, k ≥ i. -/
def ph (i : Nat) : List Label := (List.range 3).filterMap fun k => if k ≥ i then some s!"@{k}" else none
def rk (i : Nat) (L : List Label := []) : Kind2 := .row (L ++ ph i)
def klev : Kind2 → Nat
  | .ty => 0
  | .row L => 3 - (L.filter (·.startsWith "@")).length
def bindLv (ks : List Kind2) : Nat := if hasRow ks then (ks.map klev).foldl max 0 + 1 else 0

mutual
  def lS (Γ : Ctx2) : Sig2 → Nat
    | .val _ | .typ _ => 0
    | .sig x => lA Γ x
    | .str r | .rcomp r => lR Γ r
    | .fct ks s x => max (bindLv ks) (max (lS (ks ++ Γ) s) (lA (ks ++ Γ) x))
  def lA (Γ : Ctx2) : ASig2 → Nat
    | .ex ks s => max (bindLv ks) (lS (ks ++ Γ) s)
  def lR (Γ : Ctx2) : Row2 → Nat
    | .nil => 0
    | .cons _ s r => max (lS Γ s) (lR Γ r)
    | .tail t => lT Γ t
  def lT (Γ : Ctx2) : Tail2 → Nat
    | .var k => (Γ[k]?.map klev).getD 0
    | .nest r => lR Γ r
end

/-- 0 = no level check, 1 = binder count (official), 2 = levelled kinds -/
def witLev (mode : Nat) (Γ : Ctx2) (ks : List Kind2) (rs : Nat → Tail2) : Bool :=
  match mode with
  | 0 => true
  | 1 => lvlWitsB List.length ks rs
  | _ => (List.range ks.length).all fun i => match ks[i]? with
      | some (.row L) => lT Γ (rs i) ≤ klev (.row L)
      | _ => true

mutual
  partial def subL (m : Nat) (Γ : Ctx2) (s t : Sig2) : Bool :=
    if s = t then true else
    match s, t with
    | .str r, .str r' => recL m Γ r r'
    | .rcomp r, .rcomp r' => recL m Γ r r' && recL m Γ r' r
    | .sig x, .sig y => asubL m Γ x y && asubL m Γ y x
    | .fct ks s x, .fct ks' s' x' =>
      let try_ := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
        let σ := Subst2.inst ks.length ks'.length w.1 w.2
        witLev m (ks' ++ Γ) ks w.2 && witFitsB (ks' ++ Γ) ks w.2 && subL m (ks' ++ Γ) s' (s.subst σ) &&
          asubL m (ks' ++ Γ) (x.subst σ) x'
      ((wits ks s' s).map try_).getD false ||
        ((genSolver 40 (ks' ++ Γ) ks (fctProbs ks ks' s x s' x')).map try_).getD false
    | _, _ => false
  partial def recL (m : Nat) (Γ : Ctx2) (r r' : Row2) : Bool :=
    r.tailLeB r' && r'.fields.all fun (l, s₂) => match r.lookup l with
      | some s₁ => subL m Γ s₁ s₂ | none => false
  partial def asubL (m : Nat) (Γ : Ctx2) : ASig2 → ASig2 → Bool
    | .ex ks s, .ex ks' s' =>
      let try_ := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
        witLev m (ks ++ Γ) ks' w.2 && witFitsB (ks ++ Γ) ks' w.2 &&
          subL m (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length w.1 w.2))
      ((wits ks' s s').map try_).getD false ||
        ((genSolver 40 (ks ++ Γ) ks' (exProbs ks ks' s s')).map try_).getD false
end

local instance : Monad List where
  pure a := [a]
  bind l f := l.flatMap f

def cx (s : Sig2) : ASig2 := .ex [] s
def E : Sig2 := .str .nil
def flds (fs : List (Label × Sig2)) (t : Row2 := .nil) : Row2 := fs.foldr (fun p r => .cons p.1 p.2 r) t
def mono : Sig2 := .fct [] E (cx E)
def idL (i : Nat) : Sig2 := .fct [rk i] (.str (.tail (.var 0))) (cx (.str (.tail (.var 0))))
def exL (i : Nat) : Sig2 := .fct [] E (.ex [rk i ["h"]] (.str (.cons "h" (.rcomp (.tail (.var 0))) (.tail (.var 0)))))

/-- shapes in a tail `t`: positive, negative, invariant -/
def shapes : List (Row2 → Sig2) :=
  [ fun t => .str t,
    fun t => .str (.cons "G" (.fct [] (.str t) (cx E)) .nil),
    fun t => .str (.cons "G" (.fct [] E (cx (.str t))) .nil),
    fun t => .str (.cons "p" (.rcomp t) t) ]
def cods : List (Row2 → Sig2) := (fun _ => E) :: shapes
def polys : List Sig2 := do
  let i ← [0,1,2]; let d ← shapes; let c ← cods
  [.fct [rk i ["F","G","p"]] (d (.tail (.var 0))) (cx (c (.tail (.var 0))))]
def rows : List Row2 := [.nil, flds [("a", .val .int)], flds [("a", mono)], flds [("a", idL 0)], flds [("a", idL 1)], flds [("a", exL 0)], flds [("a", exL 1)], flds [("a", mono), ("b", idL 0)]]
def insts : List Sig2 := do
  let r ← rows; let d ← shapes; let c ← cods
  [.fct [] (d r) (cx (c r))]
/-- two binders, mixed levels: ρ (0) and ρ' (1) -/
def twos : List Sig2 := do
  let i ← [0,1,2]; let j ← [0,1,2]
  let t0 := Row2.tail (.var 0); let t1 := Row2.tail (.var 1)
  [ .fct [rk i ["A","B"], rk j ["A","B"]] (.str (flds [("A", .str t0), ("B", .str t1)])) (cx (.str (flds [("A", .str t0), ("B", .str t1)]))),
    .fct [.ty, rk j ["t"]] (.str (.cons "t" (.typ (.var 0)) t1)) (cx (.str t1)) ]
def twoI : List Sig2 := do
  let r ← rows; let q ← rows
  [.fct [] (.str (flds [("A", .str r), ("B", .str q)])) (cx (.str (flds [("A", .str r), ("B", .str q)])))]
def ids : List Sig2 := [idL 0, idL 1, idL 2] ++ rows.map (fun r => .fct [] (.str r) (cx (.str r)))
  ++ rows.map (fun r => .fct [] (.str (.cons "t" (.typ .int) r)) (cx (.str r)))
def exs : List Sig2 := [exL 0, exL 1, exL 2] ++ rows.map fun r => .fct [] E (cx (.str (.cons "h" (.rcomp r) r)))
def base := polys ++ insts ++ exs
def wrapN (s : Sig2) : Sig2 := .fct [] (.str (.cons "W" s .nil)) (cx E)
def pool2 := twos ++ twoI ++ ids ++ exs
def pool3 := (twos ++ ids ++ exs).map wrapN

/-- mixed levels nested: ρ' bound under ρ, in domain and codomain -/
def nests : List Sig2 := do
  let i ← [0,1,2]; let j ← [0,1,2]
  let t0 := Row2.tail (.var 0); let t1 := Row2.tail (.var 1)
  [ .fct [rk i] (.str t0) (cx (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str (flds [("A", .str t1), ("B", .str t0)])))) .nil))),
    .fct [rk i] (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str t1))) .nil)) (cx (.str t0)),
    .fct [rk i] (.str t0) (.ex [rk j] (.str (flds [("A", .str t1), ("B", .str t0), ("p", .rcomp t0)]))) ]
def nestI : List Sig2 := do
  let r ← rows; let j ← [0,1,2]
  let t0 := Row2.tail (.var 0)
  [ .fct [] (.str r) (cx (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str (flds [("A", .str r), ("B", .str t0)])))) .nil))),
    .fct [] (.str (.cons "K" (.fct [rk j] (.str t0) (cx (.str r))) .nil)) (cx (.str r)) ]
def pool4 := nests ++ nestI ++ ids
def pool5 := pool4.map wrapN

def run (name : String) (m : Nat) (P : List Sig2) : IO Unit := do
  let P := P.filter fun s => s.wfB [] && s.wkB []
  let A := P.toArray; let n := A.size
  let M := A.map fun a => A.map fun b => subL m [] a b
  let mut acc := 0; let mut tri := 0; let mut bad := 0; let mut lev := 0
  let mut ex : Array (Nat × Nat × Nat) := #[]
  for i in [0:n] do for j in [0:n] do
    if M[i]![j]! then
      acc := acc + 1
      if i != j then for k in [0:n] do
        if j != k && M[j]![k]! then
          tri := tri + 1
          if !M[i]![k]! then
            bad := bad + 1
            if m != 0 && subL 0 [] A[i]! A[k]! then
              lev := lev + 1
              if ex.size < 3 then ex := ex.push (i,j,k)
  IO.println s!"{name} mode {m}: pool {n}, accepted {acc}, chains {tri}, not transitive {bad}, accepted without levels {lev}"; (← IO.getStdout).flush
end LevProto
open LevProto

def main : IO Unit := do
  for m in [0,1,2] do run "pool2" m pool2; run "pool3(contra)" m pool3; run "nested" m pool4; run "nested(contra)" m pool5; run "base" m base
