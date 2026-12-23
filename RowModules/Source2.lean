import RowModules.Coerce2
import RowModules.Match2GenSolver
import RowModules.Join2b
import RowModules.ElabCore

/-!
# Source language and elaboration with rows (spec §7), kernel E2a

Generalizes Layer 1's `Source.lean` to Layer 2's semantic signatures:

    S ::= X.p | sig D̄ ; ..ρ end | [ρ̄ # L̄] (X : S) → S | S + S | S − p | S \\ S | S // S
    M ::= X.p | struct B̄ end | fun [ρ̄ # L̄] (X : S) ⇒ M | X₁ X₂ | M :> S

Rows are never applied explicitly: application matches (`matchApp`, exact remainder), and
sealing coerces (`coeA2`, exact remainder first, then `genSolver`: D8, or unification when a type
variable is unrooted).

**State.** `Cx` carries the kinds context (`Ctx2`), a name for each kind position (row variables
from functor headers are named, the rest anonymous), and the environment of term variables
(`Env2`, as Layer 1's `Env`). Binders prepend to the kinds and names, and shift the environment.

**Checks.** Before building a coercion, elaboration checks (decidably) that the signatures
involved are well-kinded, which C2 needs; this holds for every program that elaborates.

**Also (E2b):** module-level `+`, `−`, `//`, `with`; signature `with`; `include` of open
signatures and structures (sequences carry a tail, D4: at most one). Records are assembled by one
builder (`Tm.buildR`). `with` is not normalised (no `nf` for Layer 2 yet).

**Stage 2b:** `row r # L` (an abstract row, hoisted like `type t`), `row r = S` (manifest, in
signatures and structures), `S where row p = S'` (§7.2, normalised), and signature `join` with
row sharing (`Join2b.lean`).

Signature `where type p = T` instantiates an abstract type component (as Layer 1's
`ASig.whereType`); the dropped binder is collected by `nf`.

Layer 1's target-level helpers (`repack1`, `repack2`, `Tm.under`) are reused; they mention no
signatures and move to a shared file when Layer 1 is retired.
-/

namespace RowModules

/-! ## Syntax -/

/-- A row annotation, `# L` or `# L @ i`. This is the only place with a default level: a row
without an annotation has level 0 (user decision, 2026-12-23). -/
structure RowE where
  lacks : List Label
  lv : Nat := 0
  deriving Repr, DecidableEq, Inhabited

instance : Coe (List Label) RowE := ⟨fun L => { lacks := L }⟩

/-- The kind an annotation stands for. -/
def RowE.kind (a : RowE) : RowK := ⟨a.lacks, a.lv⟩

mutual
  inductive SigE2 where
    | path : SPath → SigE2
    /-- `sig D₁ … Dₙ ; ..ρ end` (tail optional) -/
    | decls : Decls2 → Option String → SigE2
    /-- `[ρ̄ # L̄] (X : S₁) → S₂` -/
    | fct : List (String × RowE) → String → SigE2 → SigE2 → SigE2
    | ext : SigE2 → SigE2 → SigE2
    | remove : SigE2 → SPath → SigE2
    | diff : SigE2 → SigE2 → SigE2
    | over : SigE2 → SigE2 → SigE2
    /-- `S with D₁ … Dₙ` (dependent override; not normalised) -/
    | with_ : SigE2 → Decls2 → SigE2
    /-- `S₁ \\/ S₂`: the join (with row sharing, `ASig2.joinB`) -/
    | join : SigE2 → SigE2 → SigE2
    /-- `S where row p = S'` [2b] -/
    | whereRow : SigE2 → SPath → SigE2 → SigE2
    /-- `S where type p = T` -/
    | whereType : SigE2 → SPath → TyE → SigE2
  inductive DeclE2 where
    | val : String → TyE → DeclE2
    | typ : String → DeclE2
    | typEq : String → TyE → DeclE2
    | module : String → SigE2 → DeclE2
    | sig : String → SigE2 → DeclE2
    | include : SigE2 → DeclE2
    /-- `row r # L`: an abstract row component [2b] -/
    | rowAbs : String → RowE → DeclE2
    /-- `row r = S`: a manifest row component [2b] -/
    | rowEq : String → SigE2 → DeclE2
  inductive Decls2 where
    | nil : Decls2
    | cons : DeclE2 → Decls2 → Decls2
end

mutual
  inductive ModE2 where
    | path : SPath → ModE2
    | struct : Binds2 → ModE2
    /-- `fun [ρ̄ # L̄] (X : S) ⇒ M` -/
    | fct : List (String × RowE) → String → SigE2 → ModE2 → ModE2
    | app : SPath → SPath → ModE2
    | seal : ModE2 → SigE2 → ModE2
    | ext : ModE2 → ModE2 → ModE2
    | remove : ModE2 → SPath → ModE2
    | over : ModE2 → ModE2 → ModE2
    /-- `M with B₁ … Bₙ` (not normalised) -/
    | with_ : ModE2 → Binds2 → ModE2
  inductive BindE2 where
    | val : String → ExpE → BindE2
    | typ : String → TyE → BindE2
    | module : String → ModE2 → BindE2
    | sig : String → SigE2 → BindE2
    | include : ModE2 → BindE2
    /-- `row r = S`: a row binding [2b] -/
    | row : String → SigE2 → BindE2
  inductive Binds2 where
    | nil : Binds2
    | cons : BindE2 → Binds2 → Binds2
end

/-! ## Contexts -/

structure Entry2 where
  name : Option String
  sig : Sig2

abbrev Env2 := List Entry2

def Env2.tr (E : Env2) : List FTy := E.map (·.sig.tr)

/-- Go under `n` binders. -/
def Env2.shift (n : Nat) (E : Env2) : Env2 := E.map fun e => { e with sig := e.sig.rename (· + n) }

/-! ## Determined applications

At an application `F A` with `F : ∀ks. Σ → Ξ`, a type parameter is *determined* by the argument
when it occurs in Σ in a `val` or `type` component reached through records only: the argument's
component there fixes its witness. A parameter that `Ξ` uses must be determined; otherwise
(e.g. it occurs in Σ only inside a nested functor) the application is rejected (user decision
2026-12-17, M1.3 step 1b; the matcher would ground it to `int`). -/

mutual
  /-- Type variables at determining positions (`val`/`type` components through records). -/
  def Sig2.detVars : Sig2 → List Nat
    | .val t => t.fvs
    | .typ t => t.fvs
    | .str r => r.detVars
    | _ => []
  def Row2.detVars : Row2 → List Nat
    | .cons _ c r => c.detVars ++ r.detVars
    | _ => []
end

/-- Application's row witnesses are the exact remainders (D1, checked explicitly). -/
def exactRowsB (s₂ s : Sig2) (ks : List Kind2) (rs : Nat → Tail2) : Bool :=
  (List.range ks.length).all fun i => match ks[i]? with
    | some (.row _) => match rowWit s₂ s i with
      | some w => decide (Sig2.str (.tail w) = .str (.tail (rs i)))  -- `Sig2` has `DecidableEq`
      | none => false
    | _ => true

/-- Every parameter among `ks` that the codomain `x` uses is determined in the domain `s`. -/
def appDetB (ks : List Kind2) (s : Sig2) (x : ASig2) : Bool :=
  x.tyFv.all fun i => decide (i < ks.length → i ∈ s.detVars)

/-- Default fuel for the checker and the coercion generator. -/
def elabFuel : Nat := 256

structure Cx where
  kinds : Ctx2
  names : List (Option String)
  env : Env2
  /-- Fuel for the checker and the coercion generator (a parameter, so that completeness can
  pick enough of it, M1.3). -/
  fuel : Nat := elabFuel

/-- Under binders `ks` (anonymous unless named). -/
def Cx.bind (C : Cx) (ks : List Kind2) (ns : List (Option String)) : Cx where
  kinds := ks ++ C.kinds
  names := ns ++ C.names
  env := C.env.shift ks.length
  fuel := C.fuel

def anon (n : Nat) : List (Option String) := List.replicate n none

def Cx.push (C : Cx) (e : Entry2) : Cx := { C with env := e :: C.env }

/-- The index of a named row variable. -/
def Cx.rowIdx (C : Cx) (ρ : String) : Option Nat := C.names.idxOf? (some ρ)

/-- Follow a path through records, through nested tails. -/
def walkPath2 : SPath → Tm × Sig2 → Option (Tm × Sig2)
  | [], ts => some ts
  | l :: p, (t, .str r) =>
      match r.access l with
      | some (q, c) => walkPath2 p (t.projs q, c)
      | none => none
  | _ :: _, _ => none

def Env2.find (x : String) : Env2 → Nat → Option (Tm × Sig2)
  | [], _ => none
  | e :: E, k =>
      match e.name with
      | some y => if y = x then some (.var k, e.sig) else Env2.find x E (k + 1)
      | none =>
          match e.sig with
          | .str r =>
              match r.access x with
              | some (q, c) => some ((Tm.var k).projs q, c)
              | none => Env2.find x E (k + 1)
          | _ => Env2.find x E (k + 1)

def Env2.resolve (E : Env2) : SPath → Option (Tm × Sig2)
  | [] => none
  | x :: p => (E.find x 0).bind (walkPath2 p)

/-- A tail `..t` (§7.1): a row variable from a functor header, or a row component by path
(`P.r`, written with dots), whose row must be a bare variable. -/
def Cx.tailIdx (C : Cx) (t : String) : Option Nat :=
  match C.rowIdx t with
  | some j => some j
  | none =>
      match C.env.resolve (t.splitOn ".") with
      | some (_, .rcomp rr) => if rr.fields.isEmpty then rr.tailVar else none
      | _ => none

/-! ## Core types and expressions -/

def elabTy2 (E : Env2) : TyE → Option Ty
  | .path p => match E.resolve p with
      | some (_, .typ τ) => some τ
      | _ => none
  | .int => some .int
  | .base b => some (.base b)
  | .arr a b => do return .arr (← elabTy2 E a) (← elabTy2 E b)

def elabE2 (E : Env2) : ExpE → Option (Ty × Tm)
  | .lit k => some (.int, .lit k)
  | .path p => match E.resolve p with
      | some (t, .val τ) => some (τ, t)
      | _ => none
  | .lam x T e =>
      match elabTy2 E T with
      | some τ =>
          match elabE2 ({ name := some x, sig := .val τ } :: E) e with
          | some (τ', b) => some (.arr τ τ', .lam τ.toF b)
          | none => none
      | none => none
  | .app f a =>
      match elabE2 E f, elabE2 E a with
      | some (.arr τ₁ τ₂, tf), some (τ₁', ta) => if τ₁' = τ₁ then some (τ₂, .app tf ta) else none
      | _, _ => none

/-! ## Atomic signatures -/

/-- A single anonymous value, type, signature or row, not a module: `[τ]`, `[= τ]`, `[= Ξ]`,
`row r`. A `module` binding rejects these, as F-ing's rule B-MOD does (JFP 2014, Fig. 14:
"Σ not atomic"). -/
def Sig2.atomic : Sig2 → Bool
  | .str _ | .fct _ _ _ => false
  | .val _ | .typ _ | .sig _ | .rcomp _ => true

/-! ## Signatures -/

/-- The kinds of a functor header. -/
def rowKinds (rows : List (String × RowE)) : List Kind2 := rows.map fun r => .row r.2.kind

def closedRec (fs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat fs none)

/-- Append a block `∃kb.{rB}` after the current record `cur` (already moved under kb, `curS`),
in the combined context `Γc`. `ovr`: later fields shadow earlier ones (else labels must be
disjoint). At most one tail, which must lack the other part's labels (spec §5.1, `ext`). -/
def seqRow (Γc : Ctx2) (ovr : Bool) (curS rB : Row2) : Option Row2 :=
  let fsY := curS.fields.filter (·.1 ∉ rB.labels)
  -- the reserved label `•` (nested tails in the translation) is not a source label
  if (ovr || fsY.length = curS.fields.length) && !(rB.labels.contains tailLabel) then
    let tl : Option (Option Nat) := match curS.tailVar, rB.tailVar with
      | none, none => some none
      | some k, none => if Ctx2.lacksB Γc k rB.labels then some (some k) else none
      | none, some k => if Ctx2.lacksB Γc k (fsY.map Prod.fst) then some (some k) else none
      | some _, some _ => none
    tl.map (Row2.ofFlat (fsY ++ rB.fields))
  else none

/-- Substitute the row `r` for row variable `j` (`where row`). -/
def rowAt (j : Nat) (r : Row2) : Subst2 := ⟨Ty.var, fun i => if i = j then .nest r else .var i⟩

/-- Substitute the type `τ` for type variable `k` (`where type`). -/
def tyAt (k : Nat) (τ : Ty) : Subst2 := ⟨fun i => if i = k then τ else .var i, Tail2.var⟩

mutual
  def elabS2 (C : Cx) : SigE2 → Option ASig2
    | .path p => match C.env.resolve p with
        | some (_, .sig x) => some x
        | _ => none
    | .decls Ds tl =>
        match elabDs2 C false [] .nil Ds with
        | some (.ex ks (.str r)) =>
            match tl with
            | none => some (.ex ks (.str r))
            | some ρ =>
                match C.tailIdx ρ with
                | some j =>
                    let k := j + ks.length
                    if r.tailVar = none ∧ Ctx2.lacksB (ks ++ C.kinds) k r.labels then
                      some (.ex ks (.str (Row2.ofFlat r.fields (some k))))
                    else none
                | none => none
        | _ => none
    | .fct rows X S₁ S₂ =>
        let C₁ := C.bind (rowKinds rows) (rows.map fun r => some r.1)
        match elabS2 C₁ S₁ with
        | some (.ex ks s) =>
            let C₂ := (C₁.bind ks (anon ks.length)).push { name := some X, sig := s }
            (elabS2 C₂ S₂).bind fun x =>
              let ks' := ks ++ rowKinds rows
              if s.rootsAllB ks' then some (.ex [] (.fct ks' s x)) else none
        | none => none
    | .ext S₁ S₂ => do ASig2.ext C.kinds (← elabS2 C S₁) (← elabS2 C S₂)
    | .remove S p => do ASig2.remove p (← elabS2 C S)
    | .diff S₁ S₂ => do ASig2.diff (← elabS2 C S₁) (← elabS2 C S₂)
    | .over S₁ S₂ => do ASig2.override C.kinds (← elabS2 C S₁) (← elabS2 C S₂)
    | .with_ S Ds =>
        match elabS2 C S with
        | some (.ex ks (.str r)) =>
            -- shadowing may leave binders unused or unrooted: collect and check (`close`)
            (elabDs2 C true ks r Ds).bind fun | .ex ks' s' => (ASig2.close ks' s').map ASig2.nf
        | _ => none
    | .join S₁ S₂ => do ASig2.joinB C.kinds (← elabS2 C S₁) (← elabS2 C S₂)
    | .whereRow S p S' =>
        match elabS2 C S, elabS2 C S' with
        | some (.ex ks s), some (.ex [] (.str r)) =>
            match s.lookupPath p with
            | some (.rcomp rc) =>
                match rc.fields, rc.tailVar with
                | [], some j =>
                    match ks[j]? with
                    | some (.row L) =>
                        if (Tail2.nest r).fitsKB C.kinds L then
                          some (ASig2.ex ks (s.subst (rowAt j (r.rename (· + ks.length))))).nf
                        else none
                    | _ => none
                | _, _ => none
            | _ => none
        | _, _ => none
    | .whereType S p T =>
        match elabS2 C S, elabTy2 C.env T with
        | some (.ex ks s), some τ =>
            match s.lookupPath p with
            | some (.typ (.var k)) =>
                match ks[k]? with
                -- substitute and drop the binder, keeping binder and field order (as F-ing, M1.4)
                | some .ty => ASig2.close ks (s.subst (tyAt k (τ.rename (· + ks.length))))
                | _ => none
            | _ => none
        | _, _ => none
  def elabD2 (C : Cx) : DeclE2 → Option ASig2
    | .val l T => (elabTy2 C.env T).map fun τ => .ex [] (closedRec [(l, .val τ)])
    | .typ l => some (.ex [.ty] (closedRec [(l, .typ (.var 0))]))
    | .typEq l T => (elabTy2 C.env T).map fun τ => .ex [] (closedRec [(l, .typ τ)])
    | .module l S => (elabS2 C S).map fun | .ex ks s => .ex ks (closedRec [(l, s)])
    | .sig l S => (elabS2 C S).map fun x => .ex [] (closedRec [(l, .sig x)])
    | .include S => elabS2 C S
    | .rowAbs l L => some (.ex [.row L.kind] (closedRec [(l, .rcomp (.tail (.var 0)))]))
    | .rowEq l S => match elabS2 C S with
        | some (.ex [] (.str r)) => some (.ex [] (closedRec [(l, .rcomp r)]))
        | _ => none
  /-- Declarations after `∃ks.{cur}`; each one sees the earlier components. -/
  def elabDs2 (C : Cx) (ovr : Bool) (ks : List Kind2) (cur : Row2) : Decls2 → Option ASig2
    | .nil => some (.ex ks (.str cur))
    | .cons D Ds =>
        match elabD2 ((C.bind ks (anon ks.length)).push { name := none, sig := .str cur }) D with
        | some (.ex kd (.str rD)) =>
            match seqRow (kd ++ ks ++ C.kinds) ovr (cur.rename (· + kd.length)) rD with
            | some cur' => elabDs2 C ovr (kd ++ ks) cur' Ds
            | none => none
        | _ => none
end

/-! ## Building records -/

/-- Build the record `R` from source records `srcs` (each term typed by its row's translation):
a field is taken from `ovr` if listed there, else from the first source that has it (by access
path); the tail from the first source whose tail it is; nested tails are rebuilt. Each found
component must be the one `R` expects. -/
def Tm.buildR (ovr : List (Label × Tm × Sig2)) (srcs : List (Tm × Row2)) : Row2 → Option Tm
  | .nil => some .rnil
  | .cons l c rest =>
      let found : Option Tm := match ovr.find? (·.1 = l) with
        | some (_, t, c') => if c' = c then some t else none
        | none => srcs.findSome? fun (y, r) => match r.access l with
            | some (q, c') => if c' = c then some (y.projs q) else none
            | none => none
      match found, Tm.buildR ovr srcs rest with
      | some t, some tr => some (.rcons l t tr)
      | _, _ => none
  | .tail (.var j) => srcs.findSome? fun (y, r) => match r.tailAccess with
      | some (q, j') => if j' = j then some (.rcons tailLabel (y.projs q) .rnil) else none
      | none => none
  | .tail (.nest r) => (Tm.buildR ovr srcs r).map fun t => .rcons tailLabel t .rnil

/-- Remove the component at a path from `y : ⟦s⟧`; returns the term and the resulting
signature (mirrors `Sig2.removePath`). -/
def Tm.removePath2 : SPath → Sig2 → Tm → Option (Tm × Sig2)
  | [l], .str r, y =>
      let R := Row2.ofFlat (r.fields.filter (·.1 ≠ l)) r.tailVar
      (Tm.buildR [] [(y, r)] R).map fun t => (t, .str R)
  | l :: p@(_ :: _), .str r, y =>
      match r.access l with
      | some (q, c) =>
          match Tm.removePath2 p c (y.projs q) with
          | some (t, c') =>
              let R := Row2.ofFlat (r.fields.map fun f => if f.1 = l then (l, c') else f) r.tailVar
              (Tm.buildR [(l, t, c')] [(y, r)] R).map fun t' => (t', .str R)
          | none => none
      | none => none
  | _, _, _ => none

/-! ## Modules -/

/-- The coercion `∃ks. Σ → ∃ks'. Σ'` for `∃ks'. Σ' = gc ks Σ` (binders that do not occur
dropped, the others renamed in order): unpack, and pack again with the kept binders as
witnesses. No subtyping check is needed. -/
def gcCoe (kt : Bool) (ks : List Kind2) (s : Sig2) : Tm :=
  let order := gcOrder ks s kt
  let ks' := nfKinds ks order
  let w : Nat → Ty := fun k => .var (order.getD k 0)
  let wr : Nat → Tail2 := fun k => .var (order.getD k 0)
  .lam (ASig2.ex ks s).tr (.unpack ks.length (.var 0)
    (.pack (Subst2.witTys ks' w wr) (.var 0)
      ((s.subst (canon2 ks.length order)).tr.subst ((Subst.shiftBy ks.length).lift ks'.length))))

/-- After a module operation: collect the binders that no longer occur and check rooting
(`ASig2.close`). When binders were dropped, the term is repacked (`gcCoe`). -/
def finishM (kt : Bool) (C : Cx) : ASig2 → Tm → Option (ASig2 × Tm)
  | .ex ks s, e =>
      match ASig2.close ks s kt with
      | some (.ex ks' s') =>
          if ks' = ks ∧ s' = s then some (.ex ks s, e)
          else if (ASig2.ex ks s).wkB C.kinds then some (.ex ks' s', .app (gcCoe kt ks s) e)
          else none
      | none => none

mutual
  def elabM2 (C : Cx) : ModE2 → Option (ASig2 × Tm)
    | .path p => (C.env.resolve p).map fun (t, s) => (.ex [] s, .pack [] t s.tr)
    | .struct Bs =>
        -- shadowing may leave binders unused or unrooted: finish as module operations do
        (elabBs2 C [] .nil (.pack [] .rnil .rnil) Bs).bind fun (x, e) => finishM true C x e
    | .fct rows X S M =>
        let C₁ := C.bind (rowKinds rows) (rows.map fun r => some r.1)
        match elabS2 C₁ S with
        | some (.ex ks s) =>
            let C₂ := (C₁.bind ks (anon ks.length)).push { name := some X, sig := s }
            (elabM2 C₂ M).bind fun (x, e) =>
              let ks' := ks ++ rowKinds rows
              if s.rootsAllB ks' then
                some (.ex [] (.fct ks' s x),
                  .pack [] (.tlam ks'.length (.lam s.tr e)) (Sig2.fct ks' s x).tr)
              else none
        | none => none
    | .app P₁ P₂ =>
        match C.env.resolve P₁, C.env.resolve P₂ with
        | some (t₁, .fct ks s x), some (t₂, s₂) =>
            match matchApp genSolver C.fuel C.kinds s₂ ks s with
            | some (ts, rs) =>
                let σ := Subst2.inst ks.length 0 ts rs
                if s₂.wkB C.kinds && s.wkB (ks ++ C.kinds) && x.wkB (ks ++ C.kinds) &&
                    witWKB C.kinds ks ts rs && appDetB ks s x &&
                    exactRowsB s₂ s ks rs then
                  (coe2 genSolver C.fuel C.kinds s₂ (s.subst σ)).map fun c =>
                    (x.subst σ, .app (.tapp t₁ (Subst2.witTys ks ts rs)) (.app c t₂))
                else none
            | none => none
        | _, _ => none
    | .seal M S =>
        match elabM2 C M, elabS2 C S with
        | some (x, e), some y =>
            if x.wkB C.kinds && y.wkB C.kinds then
              (coeA2 genSolver C.fuel C.kinds x y).map fun c => (y, .app c e)
            else none
        | _, _ => none
    | .ext M₁ M₂ =>
        match elabM2 C M₁, elabM2 C M₂ with
        | some (.ex ks₁ (.str r₁), e₁), some (.ex ks₂ (.str r₂), e₂) =>
            match ASig2.ext C.kinds (.ex ks₁ (.str r₁)) (.ex ks₂ (.str r₂)) with
            | some (.ex ks (.str R)) =>
                if ks.length = ks₁.length + ks₂.length then
                  (Tm.buildR [] [(.var 1, ASig2.left ks₂.length r₁),
                      (.var 0, ASig2.right ks₁.length ks₂.length r₂)] R).map fun body =>
                    (.ex ks (.str R),
                     repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body R.tr)
                else none
            | _ => none
        | _, _ => none
    | .over M₁ M₂ =>
        match elabM2 C M₁, elabM2 C M₂ with
        | some (.ex ks₁ (.str r₁), e₁), some (.ex ks₂ (.str r₂), e₂) =>
            match ASig2.overrideWith (fun ks s => some (.ex ks s)) C.kinds (.ex ks₁ (.str r₁))
                (.ex ks₂ (.str r₂)) with
            | some (.ex ks (.str R)) =>
                if ks.length = ks₁.length + ks₂.length then
                  (Tm.buildR [] [(.var 1, ASig2.left ks₂.length r₁),
                      (.var 0, ASig2.right ks₁.length ks₂.length r₂)] R).bind fun body =>
                    finishM false C (.ex ks (.str R))
                      (repack2 ks₁.length ks₂.length e₁ (e₂.under ks₁.length) body R.tr)
                else none
            | _ => none
        | _, _ => none
    | .remove M p =>
        match elabM2 C M with
        | some (.ex ks s, e) =>
            match s.removePath p, Tm.removePath2 p s (.var 0) with
            | some s', some (t, s'') =>
                if s'' = s' then finishM false C (.ex ks s') (repack1 ks.length e t s'.tr) else none
            | _, _ => none
        | none => none
    | .with_ M Bs =>
        match elabM2 C M with
        | some (.ex ks (.str r), e) => (elabBs2 C ks r e Bs).bind fun (x, e') => finishM true C x e'
        | _ => none
  def elabB2 (C : Cx) : BindE2 → Option (ASig2 × Tm)
    | .val l E => (elabE2 C.env E).map fun (τ, t) =>
        (.ex [] (closedRec [(l, .val τ)]), .pack [] (.rcons l t .rnil) (closedRec [(l, .val τ)]).tr)
    | .typ l T => (elabTy2 C.env T).map fun τ =>
        (.ex [] (closedRec [(l, .typ τ)]),
         .pack [] (.rcons l (.lam τ.toF .rnil) .rnil) (closedRec [(l, .typ τ)]).tr)
    | .module l M =>
        match elabM2 C M with
        | some (.ex ks s, e) =>
            if s.atomic then none else some (.ex ks (closedRec [(l, s)]),
              repack1 ks.length e (.rcons l (.var 0) .rnil) (closedRec [(l, s)]).tr)
        | none => none
    | .sig l S => (elabS2 C S).map fun x =>
        (.ex [] (closedRec [(l, .sig x)]),
         .pack [] (.rcons l (.lam x.tr .rnil) .rnil) (closedRec [(l, .sig x)]).tr)
    | .include M => elabM2 C M
    | .row l S => match elabS2 C S with
        | some (.ex [] (.str r)) =>
            some (.ex [] (closedRec [(l, .rcomp r)]),
              .pack [] (.rcons l (.lam r.tr .rnil) .rnil) (closedRec [(l, .rcomp r)]).tr)
        | _ => none
  /-- Bindings after a structure `e : ∃ks.{cur}`; later bindings shadow earlier ones. -/
  def elabBs2 (C : Cx) (ks : List Kind2) (cur : Row2) (e : Tm) : Binds2 → Option (ASig2 × Tm)
    | .nil => some (.ex ks (.str cur), e)
    | .cons B Bs =>
        match elabB2 ((C.bind ks (anon ks.length)).push { name := none, sig := .str cur }) B with
        | some (.ex kb (.str rB), eB) =>
            let curS := cur.rename (· + kb.length)
            match seqRow (kb ++ ks ++ C.kinds) true curS rB with
            | some R =>
                match Tm.buildR [] [(.var 0, rB), (.var 1, curS)] R with
                | some body => elabBs2 C (kb ++ ks) R (repack2 ks.length kb.length e eB body R.tr) Bs
                | none => none
            | none => none
        | _ => none
end

end RowModules
