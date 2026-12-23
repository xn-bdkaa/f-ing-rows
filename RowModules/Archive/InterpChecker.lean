import RowModules.Official
import RowModules.TermLoop

/-!
# Prototype: a checker with rows by interpolation (step 2 of `docs/levels.md`, 2026-12-23)

`Interp.le` is the subtyping checker with a third candidate for row witnesses: when the exact
remainder and D8's row fail, each field is interpolated between its lower and upper bounds
(`Interpolate.lean`). Interpolation uses the same checker for its own subproblems. Witnesses are
always re-checked, so whatever it accepts should be derivable in `Sub2`; that is not proved here.

    lake env lean --run RowModules/Archive/InterpChecker.lean      (about 80 s)

* The two known misses (`LevelLimit`, `GlbLimit` in `D8ProbeTests.lean`) are accepted, and the loop
  of `TermLoop.lean` is still rejected.
* Transitivity on four pools of whole functor problems: `subtypeB` breaks 177 of 71,197 chains, this
  checker none of 71,491, and it accepts everything `subtypeB` does.

It is `partial`: termination is not established. A test, not a proof.
-/
open RowModules
set_option maxRecDepth 2000
namespace Interp
def E : Sig2 := .str .nil
def R (fs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat fs none)
def fn (a b : Sig2) : Sig2 := .fct [] a (.ex [] b)
def Id (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] (.str (.tail (.var 0))))
def Dr (i : Nat) : Sig2 := .fct [.row ⟨[], i⟩] (.str (.tail (.var 0))) (.ex [] E)
def vI : Sig2 := .val .int
def ASig2.beq (x y : ASig2) : Bool := decide (Sig2.sig x = Sig2.sig y)
def lv (Γ : Ctx2) (n : Nat) (s : Sig2) : Bool := s.lvLeB Γ n
def cutTail (Λ : Ctx2) (n : Nat) (t : Tail2) : Tail2 :=
  .nest (Row2.ofFlat (t.fields.filter fun p => lv Λ n p.2)
    (t.tailVar.bind fun k => if (Tail2.var k).lvLeB Λ n then some k else none))
def raise (n : Nat) (ks : List Kind2) : List Kind2 := ks.map fun k => match k with | .row K => .row ⟨K.lacks, n + 1⟩ | k => k
def ASig2.unshift? (d : Nat) (x : ASig2) : Option ASig2 :=
  (Sig2.unshift? d (.sig x)).bind fun | .sig y => some y | _ => none
/-- under `off` inner and `post` outer blocks: weaken from Γ' (its own binders at 0) into a joint context -/
def shiftBlock (own before after : Nat) (s : Sig2) : Sig2 :=
  -- own binders 0..own-1 ↦ +before ; outer i ↦ i + before + after
  s.rename fun i => if i < own then i + before else i + before + after
def shiftBlockA (own before after : Nat) (x : ASig2) : ASig2 :=
  match shiftBlock own before after (.sig x) with | .sig y => y | _ => x

mutual
/-- The checker, with rows by interpolation when the exact and D8 candidates fail. -/
partial def le (Γ : Ctx2) (s t : Sig2) : Bool :=
  if s = t then true else
  match s, t with
  | .str r, .str r' => leR Γ r r'
  | .rcomp r, .rcomp r' => leR Γ r r' && leR Γ r' r
  | .sig x, .sig y => leA Γ x y && leA Γ y x
  | .fct ks s₀ x, .fct ks' s' x' =>
    let Δ := ks' ++ Γ
    let try_ := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
      let σ := Subst2.inst ks.length ks'.length w.1 w.2
      witFitsB Δ ks w.2 && le Δ s' (s₀.subst σ) && leA Δ (x.subst σ) x'
    (cands Δ ks (wits ks s' s₀) (fctProbs ks ks' s₀ x s' x')).any fun w => try_ (w ())
  | _, _ => false
partial def leR (Γ : Ctx2) (r r' : Row2) : Bool :=
  r.tailLeB r' && r'.fields.all fun (l, t) => match r.lookup l with | some s => le Γ s t | none => false
partial def leA (Γ : Ctx2) (x y : ASig2) : Bool :=
  if ASig2.beq x y then true else
  match x, y with
  | .ex ks s, .ex ks' s' =>
    let Δ := ks ++ Γ
    (cands Δ ks' (wits ks' s s') (exProbs ks ks' s s')).any fun w' =>
      let w := w' ()
      witFitsB Δ ks' w.2 && le Δ s (s'.subst (Subst2.inst ks'.length ks.length w.1 w.2))
/-- Candidate witnesses, computed on demand: exact, D8 or the generator, interpolated. -/
partial def cands (Δ : Ctx2) (ks : List Kind2) (w₀ : Option ((Nat → Ty) × (Nat → Tail2))) (probs : List Prob) :
    List (Unit → (Nat → Ty) × (Nat → Tail2)) :=
  let bad : (Nat → Ty) × (Nat → Tail2) := (fun _ => .int, fun _ => .nest (.cons "@none" E .nil))
  (match w₀ with | some w => [fun _ => w] | none => []) ++
  [fun _ => (genSolver 40 Δ ks probs).getD bad,
   fun _ => (solveI Δ ks probs ((w₀.orElse fun _ => genSolver 40 Δ ks probs).map (·.1))).getD bad]
/-- Rows from lower and upper bounds, by interpolation. -/
partial def solveI (Δ : Ctx2) (ks : List Kind2) (probs : List Prob) (ts : Option (Nat → Ty)) :
    Option ((Nat → Ty) × (Nat → Tail2)) := do
  let n := ks.length
  let B : Bounds := probs.foldl (init := ([], [])) fun acc (a, b, pos) =>
    let (u, t) := collectA n 40 0 0 pos a b; (acc.1 ++ u, acc.2 ++ t)
  let Lo : Bounds := probs.foldl (init := ([], [])) fun acc (a, b, pos) =>
    let (u, t) := collectA n 40 0 0 (!pos) a b; (acc.1 ++ u, acc.2 ++ t)
  let rs ← (List.range n).mapM fun i => match (ks[i]? : Option Kind2) with
    | some (Kind2.row K) => do
      let up := B.1.filter (·.1 == i); let lo := Lo.1.filter (·.1 == i)
      let ls := (up.map (·.2.1)).eraseDups
      let fs ← ls.mapM fun l => do
        let us := (up.filter (·.2.1 == l)).map (·.2.2); let os := (lo.filter (·.2.1 == l)).map (·.2.2)
        return (l, ← interp K.lv Δ Δ os us)
      match ((B.2.filter (·.1 == i)).map (·.2)).eraseDups with
      | [] => some (Tail2.nest (Row2.ofFlat fs none))
      | [π] => some (.nest (Row2.ofFlat fs (some π)))
      | _ => none
    | _ => some (.nest .nil)
  return (ts.getD fun _ => .int, fun i => rs.getD i (.nest .nil))
/-- Something above all `as` and below all `bs`, of level at most `n` in Λ; `as` nonempty or `bs` nonempty. -/
partial def interp (n : Nat) (Γ Λ : Ctx2) (as bs : List Sig2) : Option Sig2 :=
  let ok := fun w => lv Λ n w && as.all (le Γ · w) && bs.all (le Γ w ·)
  match (bs ++ as).find? ok with
  | some w => some w
  | none =>
  match ((bs ++ as).map Sig2.nf).find? ok with
  | some w => some w
  | none =>
  match as, bs with
  | .str _ :: _, .str _ :: _ => do
      let ra ← as.mapM fun | .str r => some r | _ => none
      let rb ← bs.mapM fun | .str r => some r | _ => none
      let ls := (rb.flatMap Row2.labels).eraseDups
      let fs ← ls.mapM fun l => do
        let lo ← ra.mapM (·.lookup l)
        let w ← interp n Γ Λ lo (rb.filterMap (·.lookup l)); return (l, w)
      let w := Sig2.str (Row2.ofFlat fs (rb.findSome? Row2.tailVar))
      if ok w then some w else none
  | .fct ks s x :: as', .fct ks' s' x' :: bs' =>
      -- (1) keep the binders of the upper bounds, if they agree and are low
      let same := bs'.all fun | .fct k _ _ => k == ks' | _ => false
      let r1 := if same && kindsLtB ks' n then do
          let Δ := ks' ++ Γ
          let ub := (s', x') :: bs'.filterMap fun | .fct _ s x => some (s, x) | _ => none
          fctUnder n Δ (ks' ++ Λ) ks'.length (.fct ks s x :: as') ub fun d c => some (.fct ks' d c)
        else none
      match r1.filter ok with
      | some w => some w
      | none =>
      -- (2) eliminate them: all upper bounds in one joint context, a monomorphic result
      let blocks := (.fct ks' s' x' :: bs').filterMap fun | .fct k s x => some (k, s, x) | _ => none
      let tot := (blocks.map (·.1.length)).sum
      let rec place (before : Nat) : List (List Kind2 × Sig2 × ASig2) → List (Sig2 × ASig2)
        | [] => []
        | (k, s, x) :: r => (shiftBlock k.length before (tot - before - k.length) s,
            shiftBlockA k.length before (tot - before - k.length) x) :: place (before + k.length) r
      let kall := blocks.flatMap (·.1)
      let r2 := fctUnder n (kall ++ Γ) (raise n kall ++ Λ) tot (.fct ks s x :: as') (place 0 blocks)
        fun d c => do return .fct [] (← d.unshift? tot) (← ASig2.unshift? tot c)
      match r2.filter ok with
      | some w => some w
      | none =>
      -- (3) keep the lower bound's binder, its levels lowered to fit, and coarsen what is too high
      if as'.isEmpty && (n > 0 || Kind2.allTy ks) then
        let ks₀ := ks.map fun k => match k with | .row K => .row ⟨K.lacks, min K.lv (n - 1)⟩ | k => k
        let w := Sig2.fct ks₀ s (coarsenA n (ks₀ ++ Λ) x)
        if ok w then some w else
        -- (4) also name, in place of each row, the fields too high for it that every bound provides
        let insts := bs.filterMap fun
          | .fct k s' x' =>
            let sΔ := s.rename (Ren.lift (· + k.length) ks.length)
            let xΔ := x.rename (Ren.lift (· + k.length) ks.length)
            ((wits ks s' sΔ).toList ++ (genSolver 40 (k ++ Γ) ks [(xΔ, x', true), (.ex [] sΔ, .ex [] s', false)]).toList).head?.map
              fun w => (k.length, w)
          | _ => none
        if insts.length != bs.length then none else
        let named : Nat → List (Label × Sig2) := fun i => match insts with
          | [] => []
          | (d, w) :: rest => ((w.2 i).fields.filterMap fun (p : Label × Sig2) =>
              -- the field's type: above what every bound provides, below what every result demands
              match (Sig2.unshift? d p.2), rest.mapM (fun ((d', w') : Nat × (Nat → Ty) × (Nat → Tail2)) =>
                  ((w'.2 i).fields.lookup p.1).bind (Sig2.unshift? d')) with
              | some t, some ts =>
                let lo := t :: ts
                let up := bs.filterMap fun
                  | .fct k _ (.ex k' (.str r')) => (r'.lookup p.1).bind (Sig2.unshift? (k.length + k'.length))
                  | _ => none
                if lo.all (lv Λ (n - 1)) then none else
                ((interp n Γ Λ lo up).orElse fun _ => interp n Γ Λ lo []).map (p.1, ·)
              | _, _ => none)
        let ks₁ := ks₀.mapIdx fun i k => match k with
          | .row K => .row ⟨K.lacks ++ (named i).map Prod.fst, K.lv⟩ | k => k
        let σ := Subst2.inst ks.length ks.length Ty.var fun i =>
          .nest (Row2.ofFlat ((named i).map fun (p : Label × Sig2) => (p.1, p.2.rename (· + ks.length))) (some i))
        let σ : Subst2 := ⟨σ.ty, fun i => if i < ks.length ∧ (named i).isEmpty then .var i else σ.row i⟩
        let w := Sig2.fct ks₁ (s.subst σ) (coarsenA n (ks₁ ++ Λ) (x.subst σ))
        if ok w && w.wfB Γ then some w else none
      else none
  | _, _ => none
/-- Domain and codomain of the result, under `m` binders already in Δ. `ub`: the upper bounds there. -/
partial def fctUnder (n : Nat) (Δ Λ : Ctx2) (m : Nat) (as : List Sig2) (ub : List (Sig2 × ASig2))
    (k : Sig2 → ASig2 → Option Sig2) : Option Sig2 := do
  -- instantiate each lower bound against all upper bounds at once
  let inst ← as.mapM fun
    | .fct ks s x =>
      let sΔ := s.rename (Ren.lift (· + m) ks.length)
      let xΔ := x.rename (Ren.lift (· + m) ks.length)
      let good := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
        let σ := Subst2.inst ks.length 0 w.1 w.2
        witFitsB Δ ks w.2 && ub.all fun (d, c) => le Δ d (sΔ.subst σ) && leA Δ (xΔ.subst σ) c
      let c1 := ub.filterMap fun (d, _) => wits ks d sΔ
      let probs := ub.flatMap fun (d, c) => [(xΔ, c, true), (.ex [] sΔ, .ex [] d, false)]
      let c2 := (d8Solver 40 Δ ks probs).toList
      let c3 := ub.filterMap fun (d, c) => genSolver 40 Δ ks [(xΔ, c, true), (.ex [] sΔ, .ex [] d, false)]
      let ws := c1 ++ c2 ++ c3
      let nl : (Nat → Ty) × (Nat → Tail2) := ((ws.head?.map (·.1)).getD fun _ => .int, fun _ => .nest .nil)
      let ws := ws ++ ws.map (fun w => (w.1, fun i => cutTail Λ n (w.2 i))) ++ [nl]
      let gs := ws.filter good
      if gs.isEmpty then none else some (gs.map fun w =>
        let σ := Subst2.inst ks.length 0 w.1 w.2; (sΔ.subst σ, xΔ.subst σ))
    | _ => none
  -- try the combinations (one choice per lower bound)
  let combos := inst.foldr (fun cs acc => cs.flatMap fun c => acc.map (c :: ·)) [[]]
  combos.findSome? fun cb => do
    let d ← interp n Δ Λ (ub.map (·.1)) (cb.map (·.1))
    let c ← interpA n Δ Λ (cb.map (·.2)) (ub.map (·.2))
    k d c
/-- The same for abstract signatures. -/
partial def interpA (n : Nat) (Γ Λ : Ctx2) (as bs : List ASig2) : Option ASig2 :=
  let ok := fun (w : ASig2) => w.lvLeB Λ n && as.all (leA Γ · w) && bs.all (leA Γ w ·)
  match (bs ++ as ++ (bs ++ as).map ASig2.nf).find? ok with
  | some w => some w
  | none =>
  match as, bs with
  | [.ex ks s], .ex ks' s' :: bs' =>
      -- under the lower bound's binders, against the instantiated upper bounds
      let go := fun (keep : Bool) => do
        let Δ := ks ++ Γ
        let Λ' := (if keep then ks else raise n ks) ++ Λ
        let ub ← (.ex ks' s' :: bs').mapM fun
          | .ex k t =>
            let tΔ := t.rename (Ren.lift (· + ks.length) k.length)
            let good := fun (w : (Nat → Ty) × (Nat → Tail2)) =>
              witFitsB Δ k w.2 && le Δ s (tΔ.subst (Subst2.inst k.length 0 w.1 w.2))
            let ws := (wits k s tΔ).toList ++ (genSolver 40 Δ k [(.ex [] tΔ, .ex [] s, false)]).toList
            (ws.find? good).map fun w => tΔ.subst (Subst2.inst k.length 0 w.1 w.2)
        let w ← interp n Δ Λ' [s] ub
        if keep then some (.ex ks w) else (w.unshift? ks.length).map (.ex [])
      match ((if kindsLtB ks n then go true else none).filter ok).orElse fun _ => (go false).filter ok with
      | some w => some w
      | none =>
        -- keep the upper bound's binders and coarsen nothing: its own body, if some field is too high
        none
  | _, _ => none
/-- Drop covariant fields of level above `n`. -/
partial def coarsen (n : Nat) (Λ : Ctx2) : Sig2 → Sig2
  | .str r => .str (Row2.ofFlat (r.fields.filterMap fun p =>
      let q := coarsen n Λ p.2; if lv Λ n q then some (p.1, q) else none) r.tailVar)
  | .fct ks s x => .fct ks s (coarsenA n (ks ++ Λ) x)
  | s => s
partial def coarsenA (n : Nat) (Λ : Ctx2) : ASig2 → ASig2
  | .ex ks s => .ex ks (coarsen n (ks ++ Λ) s)
end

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
def prep (P : List Sig2) : Array Sig2 := (P.filter fun s => s.wfB [] && s.wkB []).eraseDups.toArray

def broken (M : Array (Array Bool)) : Nat × Nat × List (Nat × Nat × Nat) := Id.run do
  let n := M.size; let mut c := 0; let mut b := 0; let mut ex := []
  for i in [0:n] do for j in [0:n] do if i != j && M[i]![j]! then for k in [0:n] do
    if j != k && M[j]![k]! then
      c := c + 1
      if !M[i]![k]! then b := b + 1; if ex.length < 2 then ex := (i, j, k) :: ex
  return (c, b, ex)
def runW (name : String) (P : Array Sig2) : IO Unit := do
  let M := P.map fun a => P.map fun b => subtypeB [] a b
  let N := P.map fun a => P.map fun b => le [] a b
  let cnt := fun (M : Array (Array Bool)) => M.foldl (fun a r => a + (r.filter id).size) 0
  let lost := (List.range P.size).foldl (fun a i => a + ((List.range P.size).filter fun j => M[i]![j]! && !N[i]![j]!).length) 0
  let (c, b, _) := broken M; let (c', b', ex) := broken N
  IO.println s!"{name}: {P.size} signatures. official: accepts {cnt M}, chains {c}, broken {b}. with interpolation: accepts {cnt N} (lost {lost}), chains {c'}, broken {b'}"
  for (i, j, k) in ex do IO.println s!"  A={reprStr P[i]!}\n  B={reprStr P[j]!}\n  C={reprStr P[k]!}"
  (← IO.getStdout).flush
def main : IO Unit := do
  let F := fun i => Sig2.fct [.row ⟨["p"], i⟩] (.str tl) (.ex [] (.str tl))
  let G := fun x u => fn (.str (.cons "p" vI (Row2.ofFlat [("F", x)] none))) (one "F" u)
  IO.println s!"level example: official {subtypeB [] (F 0) (G (fn E E) (fn (one "G" (Id 0)) E))}, new {le [] (F 0) (G (fn E E) (fn (one "G" (Id 0)) E))}"
  let H := Sig2.fct [.row ⟨["p"], 1⟩] (.str tl) (.ex [] (R [("u", .str tl), ("v", .str tl)]))
  let H' := fn (.str (.cons "p" vI (Row2.ofFlat [("F", Id 0)] none))) (R [("u", one "F" (fn (one "a" vI) (one "a" vI))), ("v", one "F" (fn (one "b" vI) (one "b" vI)))])
  IO.println s!"glb example: official {subtypeB [] H H'}, new {le [] H H'}"
  IO.println s!"loop: {(List.range 3).map fun i => le [] (TermLoop.N i) (TermLoop.M i)}"
  runW "one demand" (prep (polys ++ insts1))
  runW "two demands" (prep (polys ++ insts2))
  runW "opposite uses" (prep hard1)
  runW "polymorphic both sides" (prep hard2)
end Interp
def main := Interp.main
