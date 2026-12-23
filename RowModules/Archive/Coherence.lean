import RowModules.Abstraction

/-!
# Coherence, tested (step 4 of `docs/levels.md`, 2026-12-23)

`∀ks. Σ → Ξ ≤ ∀ks'. Σ' → Ξ'` may hold with different rows for `ks`, and each choice gives a coercion. For
pairs from a fixed family, every row of a family of rows that passes the premises is taken. All the
coercions are applied to the same functor, and the results are compared: records by their fields,
functors by applying them, packages with their hidden parts left out.

    lake env lean --run RowModules/Archive/Coherence.lean

The functors and arguments are inhabitants built from the signature (`inh`), which return what their
arguments provide, or a constant; four variants. A test, not a proof.
-/
open RowModules
namespace Coh

/-! ## A big-step evaluator -/
partial def eval : ETm → ETm
  | .app f a => match eval f with | .lam b => eval (b.sub1 (eval a)) | _ => .var 900
  | .tapp e => match eval e with | .tlam b => eval b | _ => .var 901
  | .pack e => .pack (eval e)
  | .unpack a b => match eval a with | .pack v => eval (b.sub1 v) | _ => .var 902
  | .rcons l a r => .rcons l (eval a) (eval r)
  | .proj e l => ((eval e).get l).getD (.var 903)
  | e => e

def projs (e : ETm) (p : List Label) : ETm := p.foldl .proj e

/-! ## Inhabitants: values are closed, and abstract rows are found in the context -/
/-- What is in scope: a signature and a value of it. Type and row variables are numbered from the
outside, by `depth - 1 - index`. -/
abbrev Scope := List (Nat × Sig2 × ETm)

mutual
/-- All ways to get the rigid tail `k` (an outer number), or an `int`, from the scope. -/
partial def tails (d : Nat) (s : Sig2) (v : ETm) : List (Nat × ETm) :=
  match s with
  | .str r => (match r.tailAccess with | some (p, j) => if j < d then [(d - 1 - j, projs v p)] else [] | none => []) ++
      r.fields.flatMap fun (p : Label × Sig2) => match r.access p.1 with
        | some (q, c) => tails d c (projs v q)
        | none => []
  | _ => []
partial def ints (d : Nat) (s : Sig2) (v : ETm) : List ETm :=
  match s with
  | .val .int => [v]
  | .str r => r.fields.flatMap fun (p : Label × Sig2) => match r.access p.1 with
        | some (q, c) => ints d c (projs v q)
        | none => []
  | _ => []
partial def tyvars (d : Nat) (s : Sig2) (v : ETm) : List (Nat × ETm) :=
  match s with
  | .val (.var j) => if j < d then [(d - 1 - j, v)] else []
  | .str r => r.fields.flatMap fun (p : Label × Sig2) => match r.access p.1 with
        | some (q, c) => tyvars d c (projs v q)
        | none => []
  | _ => []
end

/-- An inhabitant of `s`; `use`: take from the arguments when possible; `n`: seed of the constants. Open
terms are avoided by building functions as closures evaluated later: `lam` bodies mention the argument by
its de Bruijn index, through `lv`, the number of enclosing `lam`s. -/
partial def inh (use : Bool) (n : Nat) (d lv : Nat) (Θ : List (Nat × Sig2 × Nat)) : Sig2 → Option ETm
  | .val .int =>
      let xs := Θ.flatMap fun (d', s, l) => ints d' s (.var (lv - 1 - l))
      some (match use, xs with | true, x :: _ => x | _, _ => .lit n)
  | .val (.var j) =>
      ((Θ.flatMap fun (d', s, l) => tyvars d' s (.var (lv - 1 - l))).find? (·.1 == d - 1 - j)).map (·.2)
  | .val (.arr _ b) => (inh use (n + 1) d (lv + 1) Θ (.val b)).map .lam
  | .val (.base _) => none
  | .typ _ => some (.lam (.var 0))
  | .sig _ => some (.lam (.var 0))
  | .rcomp _ => some (.lam (.var 0))
  | .str r => inhR use n d lv Θ r
  | .fct ks s x => (inhA use (n + 1) (d + ks.length) (lv + 1) ((d + ks.length, s, lv) :: Θ) x).map fun e => .tlam (.lam e)
where
  inhR (use : Bool) (n : Nat) (d lv : Nat) (Θ : List (Nat × Sig2 × Nat)) : Row2 → Option ETm
    | .nil => some .rnil
    | .cons l s r => do return .rcons l (← inh use (n * 3 + 1) d lv Θ s) (← inhR use (n * 3 + 2) d lv Θ r)
    | .tail (.var j) => do
        let t ← (Θ.flatMap fun (d', s, l) => tails d' s (.var (lv - 1 - l))).find? (·.1 == d - 1 - j)
        return .rcons tailLabel t.2 .rnil
    | .tail (.nest r) => do return .rcons tailLabel (← inhR use n d lv Θ r) .rnil
  /-- hidden types become `int`, hidden rows `{}` -/
  inhA (use : Bool) (n : Nat) (d lv : Nat) (Θ : List (Nat × Sig2 × Nat)) : ASig2 → Option ETm
    | .ex [] s => (inh use n d lv Θ s)|>.map .pack
    | .ex ks s => (inh use n d lv Θ (s.subst (Subst2.inst ks.length 0 (fun _ => .int) nilRows'))).map .pack
  nilRows' : Nat → Tail2 := fun _ => .nest .nil

/-! ## Observation -/
/-- What can be seen of the value `v` of signature `s`. Under binders of `s`, arguments are inhabitants of
the domain at `int` and at rows of one marked field, in all variants. -/
partial def obs (fuel : Nat) (s : Sig2) (v : ETm) : String :=
  if fuel = 0 then "…" else
  let fuel := fuel - 1
  match s with
  | .val .int => match v with | .lit k => toString k | _ => "?"
  | .val _ => "·"
  | .str r => "{" ++ ", ".intercalate (r.fields.map fun (p : Label × Sig2) => match r.access p.1 with
      | some (q, c) => p.1 ++ "=" ++ obs fuel c (eval (projs v q))
      | none => "!") ++ "}"
  | .fct ks a (.ex ky b) =>
      let σ := Subst2.inst ks.length 0 (fun _ => .int) fun i => match ks[i]? with
        | some (.row K) => if "z" ∈ K.lacks then .nest .nil else .nest (.cons "z" (.val .int) .nil)
        | _ => .nest .nil
      let bσ := (ASig2.ex ky b).subst σ
      ";".intercalate ([(true, 5), (false, 50)].map fun (u, n) => match inh u n 0 0 [] (a.subst σ), bσ with
        | some y, .ex ky b' => match eval (.app (.tapp v) y) with
          | .pack w =>
            -- hidden parts are not observed: hidden types stay variables, hidden rows give no fields
            "⟦" ++ obs fuel (if ky.isEmpty then b' else b') w ++ "⟧"
          | _ => "stuck"
        | none, _ => "none")
  | _ => "·"

/-! ## All coercions of a pair -/
def coeWith (Γ : Ctx2) (ks : List Kind2) (s₀ : Sig2) (x : ASig2) (ks' : List Kind2) (s' : Sig2) (x' : ASig2)
    (w : (Nat → Ty) × (Nat → Tail2)) : Option ETm :=
  let Δ := ks' ++ Γ; let σ := Subst2.inst ks.length ks'.length w.1 w.2
  if witFitsB Δ ks w.2 && witWKB Δ ks w.1 w.2 then
    match Interp.coeT Δ s' (s₀.subst σ), Interp.coeAT Δ (x.subst σ) x' with
    | some cd, some cc => some (.lam (.tlam (.lam (.app cc.erase (.app (.tapp (.var 1)) (.app cd.erase (.var 0)))))))
    | _, _ => none
  else none

def R (fs : List (Label × Sig2)) (t : Option Nat := none) : Sig2 := .str (Row2.ofFlat fs t)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def Id (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (R [] (some 0)) (.ex [] (R [] (some 0)))
def vI : Sig2 := .val .int
def E : Sig2 := R []
def K (i : Nat) := [Kind2.row ⟨["p", "h"], i⟩]
def T : Sig2 := R [] (some 0)
def lefts : List Sig2 :=
  [ .fct (K 2) T (.ex [] T), .fct (K 2) T (.ex [] (R [("u", T), ("v", T)])),
    .fct (K 2) T (.ex [] (R [("u", T), ("f", fn T T)])), .fct (K 2) T (.ex [.ty] (R [("h", .typ (.var 0))] (some 1))),
    .fct (K 2) (R [("p", vI), ("u", T), ("v", T)]) (.ex [] (R [("u", T), ("v", T)])),
    .fct (K 2) (R [("p", vI), ("u", T), ("g", fn T vI)]) (.ex [] (R [("k", vI), ("u", T)])),
    .fct (K 2) (R [("p", vI), ("u", T), ("g", fn T T)]) (.ex [] (R [("m", fn T T), ("u", T)])),
    .fct (K 2) T (.ex [] (R [("i", .fct [.row ⟨[], 0⟩] (R [("q", T), ("w", R [] (some 1))]) (.ex [] (R [("q", T), ("w", R [] (some 1))])))])) ]
def comps : List Sig2 := [vI, E, R [("a", vI)], R [("a", vI), ("b", vI)], fn E E, fn E (R [("a", vI)]), fn (R [("a", vI)]) (R [("a", vI)]),
  fn (R [("a", vI)]) E, Id 0, Id 1, fn E (R [("a", vI), ("b", vI)]), fn (R [("a", vI), ("b", vI)]) (R [("a", vI)]),
  .fct [.row ⟨["a"], 0⟩] (R [("a", vI)] (some 0)) (.ex [] (R [("a", vI)] (some 0))), fn (R [("a", vI)]) (R [("a", vI), ("b", vI)]),
  fn (R [("G", fn E (R [("a", vI)]))]) (R [("a", vI)]), fn (R [("G", fn (R [("a", vI)]) (R [("a", vI)]))]) (R [("a", vI)])]
def rows : List (List (Label × Sig2)) := [] :: ((comps.map fun c => [("F", c)]) ++ comps.map fun c => [("F", c), ("a", vI)])
/-- right functors: arguments and results for each left one -/
def rights (i : Nat) : List (Sig2 × ASig2) :=
  let c := comps
  let p := fun fs => R (("p", vI) :: fs)
  match i with
  | 0 => c.flatMap fun x => c.flatMap fun z => [(p [("F", x), ("a", vI)], .ex [] (R [("F", z)])), (p [("F", x)], .ex [.ty] (R [("F", z)]))]
  | 1 => c.flatMap fun x => c.flatMap fun z => [(p [("F", x), ("a", vI)], .ex [] (R [("u", R [("F", z)]), ("v", R [("a", vI)])]))]
  | 2 => c.flatMap fun x => c.flatMap fun z => [(p [("F", x), ("a", vI)], .ex [] (R [("u", R [("F", z)]), ("f", fn (R [("F", x), ("a", vI)]) (R [("F", z)]))]))]
  | 3 => c.flatMap fun x => c.flatMap fun z => [(p [("F", x), ("a", vI)], .ex [.ty] (R [("h", .typ (.var 0)), ("F", z)]))]
  | 4 => c.flatMap fun x => c.flatMap fun z => [(p [("u", R [("F", x), ("a", vI)]), ("v", R [("F", x), ("a", vI), ("b", vI)])], .ex [] (R [("u", R [("F", z)]), ("v", R [("a", vI)])]))]
  | 5 => c.flatMap fun x => c.flatMap fun z => [(p [("u", R [("F", x), ("a", vI)]), ("g", fn (R [("F", z)]) vI)], .ex [] (R [("k", vI), ("u", R [("F", z)])])),
      (p [("u", R [("F", x), ("a", vI)]), ("g", fn (R [("a", vI)]) vI)], .ex [] (R [("k", vI), ("u", R [("F", z)])]))]
  | 6 => c.flatMap fun x => c.flatMap fun z => [(p [("u", R [("F", x), ("a", vI)]), ("g", fn (R [("F", z)]) (R [("F", x), ("a", vI)]))], .ex [] (R [("m", fn (R [("F", x), ("a", vI)]) (R [("F", z)])), ("u", R [("F", z)])]))]
  | _ => c.flatMap fun x => c.flatMap fun z => [(p [("F", x), ("a", vI)], .ex [] (R [("i", fn (R [("q", R [("b", vI)]), ("w", R [("F", x), ("a", vI)])]) (R [("q", R [("b", vI)]), ("w", R [("F", z)])]))]))]

/-- For the control: all constants changed. -/
partial def bump : ETm → ETm
  | .lit k => .lit (k + 1)
  | .lam e => .lam (bump e) | .app a b => .app (bump a) (bump b) | .tlam e => .tlam (bump e) | .tapp e => .tapp (bump e)
  | .pack e => .pack (bump e) | .unpack a b => .unpack (bump a) (bump b) | .rcons l a b => .rcons l (bump a) (bump b)
  | .proj e l => .proj (bump e) l | e => e
def main : IO Unit := do
  let mut ctl := 0; let mut seen := 0
  let mut pairs := 0; let mut many := 0; let mut runs := 0; let mut bad := 0; let mut visible := 0
  for (F, i) in lefts.zipIdx do
    let mut p0 := 0; let mut m0 := 0; let mut b0 := 0
    if let .fct ks s x := F then
      for (s', x') in rights i do
        let G := Sig2.fct [] s' x'
        if G.wfB [] && G.wkB [] && Interp.leT [] F G then
          let cs := rows.filterMap fun r => coeWith [] ks s x [] s' x' (fun _ => .int, fun _ => .nest (Row2.ofFlat r none))
          p0 := p0 + 1
          if cs.length > 1 then
            m0 := m0 + 1
            for (u, n) in [(true, 1), (true, 7), (false, 1), (false, 7)] do
              if let some f := inh u n 0 0 [] F then
                let os := cs.map fun c => obs 12 G (eval (.app c f))
                runs := runs + os.length
                -- control: the functor's own constants or its argument's are changed
                let c := cs.headD .rnil
                if os.head!.any Char.isDigit then
                  ctl := ctl + 1
                  let y := (match G with | .fct _ a _ => inh true 5 0 0 [] a | _ => none).getD .rnil
                  let run := fun (f y : ETm) => match eval (.app (.tapp (eval (.app c f))) y) with
                    | .pack w => (match G with | .fct _ _ (.ex _ b) => obs 12 b w | _ => "") | _ => "stuck"
                  if run f y != run (bump f) y || run f y != run f (bump y) then seen := seen + 1
                if os.any fun o => ((o.splitOn "?").length > 1) || ((o.splitOn "stuck").length > 1) || ((o.splitOn "!").length > 1) then IO.println s!"observer problem {os.head!}"
                if os.head!.any Char.isDigit then visible := visible + 1
                if os.eraseDups.length > 1 then
                  b0 := b0 + 1
                  if bad + b0 ≤ 3 then IO.println s!"DIFFERENT {i} {os.eraseDups}"
    pairs := pairs + p0; many := many + m0; bad := bad + b0
    IO.println s!"left functor {i}: {p0} pairs, {m0} with several rows, {b0} differences"
  IO.println s!"{pairs} pairs, {many} with several rows, {runs} runs, {visible} comparisons with an integer to see, {bad} differences"
  IO.println s!"control: of {ctl} comparisons, a changed constant in the functor or its argument is seen in {seen}"
end Coh
def main := Coh.main
