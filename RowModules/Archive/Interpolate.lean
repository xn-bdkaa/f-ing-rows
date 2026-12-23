import RowModules.Official

/-!
# Prototype: rows by interpolation (step 2 of `docs/levels.md`, 2026-12-23)

When the exact remainder does not fit, a field of the solved row must be some `W` with
`a ≤ W ≤ b` and level at most `n`, where `a` is the argument's field and `b` the demand. Neither end
need work: `a = Id@0`, `b = (X : {a, G : Id@0}) → {a}` and `n = 0` have the witness `{a} → {a}`.
`interp` builds one along the derivation of `a ≤ b`: records field by field, functors with
domain and codomain interpolated, and a binder of `b` that is too high eliminated.

    lake env lean --run RowModules/Archive/Interpolate.lean

Against brute force over the pool: with `n = 0`, 2,280 pairs have a witness, in 741 neither end
works, and `interp` solves all; with `n = 1`, 2,699 and 140, all solved. No answer was wrong.
Limits: one upper bound per field, no `∃` in codomains, a fixed pool. A test, not a proof.
-/

open RowModules
namespace Interp
def E : Sig2 := .str .nil
def R (fs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat fs none)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def Id (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
def Dr (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] E)
def vI : Sig2 := .val .int
def le (Γ : Ctx2) (a b : Sig2) : Bool := subtypeB Γ a b
def lv (Γ : Ctx2) (n : Nat) (s : Sig2) : Bool := s.lvLeB Γ n

/-- Drop fields too high for `n` and a tail too high, from a row witness. `Λ` is Γ with the levels
of eliminated binders raised. -/
def cutTail (Λ : Ctx2) (n : Nat) (t : Tail2) : Tail2 :=
  .nest (Row2.ofFlat (t.fields.filter fun p => lv Λ n p.2)
    (t.tailVar.bind fun k => if (Tail2.var k).lvLeB Λ n then some k else none))

/-- Something between `a` and `b` (given `a ≤ b` in Γ) of level at most `n` in Λ. -/
partial def interp (n : Nat) (Γ Λ : Ctx2) (a b : Sig2) : Option Sig2 :=
  if lv Λ n b then some b else if lv Λ n a then some a else
  match a, b with
  | .str r, .str r' => do
      let fs ← r'.fields.mapM fun (l, t) => do let s ← r.lookup l; return (l, ← interp n Γ Λ s t)
      let w := Sig2.str (Row2.ofFlat fs r'.tailVar)
      if lv Λ n w then some w else none
  | .fct ks s (.ex kx x), .fct ks' s' (.ex kx' x') =>
      if !(kx.isEmpty && kx'.isEmpty) then none else
      let keep := kindsLtB ks' n
      let Δ := ks' ++ Γ
      -- eliminated binders count as too high
      let Λ' := (if keep then ks' else ks'.map fun k => match k with | .row K => .row ⟨K.lacks, n + 1⟩ | k => k) ++ Λ
      let go := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
        let σ := Subst2.inst ks.length ks'.length w.1 w.2
        if witFitsB Δ ks w.2 && le Δ s' (s.subst σ) && le Δ (x.subst σ) x' then do
          let d ← interp n Δ Λ' s' (s.subst σ)
          let c ← interp n Δ Λ' (x.subst σ) x'
          if keep then some (Sig2.fct ks' d (.ex [] c)) else do
            let d ← d.unshift? ks'.length
            let c ← c.unshift? ks'.length
            some (Sig2.fct [] d (.ex [] c))
        else none
      let ws := (wits ks s' s).toList ++ (genSolver 40 Δ ks (fctProbs ks ks' s (.ex [] x) s' (.ex [] x'))).toList
      let ws := ws ++ ws.map fun w => (w.1, fun i => if i < ks.length then cutTail Λ' n (w.2 i) else w.2 i)
      ws.findSome? go
  | _, _ => none

-- the pool: functors over small records, two layers
def c0 : List Sig2 := [E, R [("a", vI)], R [("b", vI)], R [("a", vI), ("b", vI)]]
def f1 : List Sig2 := c0.flatMap (fun a => c0.map (fn a)) ++ [Id 0, Id 1, Dr 0, Dr 1]
def c1 : List Sig2 := c0 ++ [Id 0, fn (R [("a", vI)]) (R [("a", vI)]), fn E E].flatMap fun g => [R [("G", g)], R [("a", vI), ("G", g)]]
def under (i : Nat) : List Sig2 :=   -- ∀ρ@i with extra functor fields in domain and codomain
  let t := fun fs => Sig2.str (Row2.ofFlat fs (some 0))
  let ds := [t [], t [("G", Id 0)], t [("a", vI)]]
  let cs := [t [], R [], t [("G", Id 0)], R [("a", vI)], fn (t []) E |> fun g => R [("H", g)]]
  ds.flatMap fun d => cs.map fun c => .fct [.row ⟨["G", "a"], i⟩] d (.ex [] c)
def pool : List Sig2 := f1 ++ c1.flatMap (fun a => c1.map (fn a)) ++ under 0 ++ under 1
  ++ [Dr 0, Dr 1, Id 1].flatMap fun g => (c0 ++ [R [("G", g)]]).flatMap fun a => [fn a (R [("G", g)]), fn (R [("G", g)]) a]

def main : IO Unit := do
  let P := (pool.map fun s => if s.wfB [] && s.wkB [] then [s] else []).flatten.eraseDups.toArray
  let n := P.size
  let M := P.map fun a => P.map fun b => le [] a b
  for i in [0,1] do
    let L := P.map (lv [] i)
    let mut both := 0; let mut need := 0; let mut miss := 0; let mut wrong := 0; let mut upper := 0; let mut lower := 0
    let mut exs : List (Sig2 × Sig2 × Sig2) := []
    for a in [0:n] do for b in [0:n] do if M[a]![b]! then
      let some w := (List.range n).find? (fun w => L[w]! && M[a]![w]! && M[w]![b]!) | continue
      need := need + 1
      if L[b]! then upper := upper + 1
      if L[a]! then lower := lower + 1
      if !L[a]! && !L[b]! then
        both := both + 1
        match interp i [] [] P[a]! P[b]! with
        | some r => if !(lv [] i r && le [] P[a]! r && le [] r P[b]!) then wrong := wrong + 1
        | none => miss := miss + 1; if exs.length < 3 then exs := (P[a]!, P[w]!, P[b]!) :: exs
    IO.println s!"level {i}: pool {n}; pairs with a witness {need}: largest works {upper}, smallest works {lower}, NEITHER {both}; interpolation missed {miss}, wrong {wrong}"
    for (a, w, b) in exs do IO.println s!"  a={repr a}\n  w={repr w}\n  b={repr b}\n"
end Interp

def main := Interp.main
