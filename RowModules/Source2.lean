import RowModules.Coerce2
import RowModules.ElabSound

/-!
# Source language and elaboration with rows (spec §7), kernel E2a

Generalizes Layer 1's `Source.lean` to Layer 2's semantic signatures:

    S ::= X.p | sig D̄ ; ..ρ end | [ρ̄ # L̄] (X : S) → S | S + S | S − p | S \\ S | S // S
    M ::= X.p | struct B̄ end | fun [ρ̄ # L̄] (X : S) ⇒ M | X₁ X₂ | M :> S

Rows are never applied explicitly: application matches (`matchApp`, exact remainder), and
sealing coerces (`coeA2`, exact remainder first, then D8's solver).

**State.** `Cx` carries the kinds context (`Ctx2`), a name for each kind position (row variables
from functor headers are named, the rest anonymous), and the environment of term variables
(`Env2`, as Layer 1's `Env`). Binders prepend to the kinds and names, and shift the environment.

**Checks.** Before building a coercion, elaboration checks (decidably) that the signatures
involved are well-kinded, which C2 needs; this holds for every program that elaborates.

**Not yet (E2b):** module-level `+`, `−`, `//`, `with`; signature `join`, `with`, `where`;
stage 2b declarations (`row r # L`, `row r = S`, `where row`); `include` of an open signature or
structure.

Layer 1's target-level helpers (`repack1`, `repack2`, `Tm.under`) are reused; they mention no
signatures and move to a shared file when Layer 1 is retired.
-/

namespace RowModules

/-! ## Syntax -/

mutual
  inductive SigE2 where
    | path : SPath → SigE2
    /-- `sig D₁ … Dₙ ; ..ρ end` (tail optional) -/
    | decls : Decls2 → Option String → SigE2
    /-- `[ρ̄ # L̄] (X : S₁) → S₂` -/
    | fct : List (String × List Label) → String → SigE2 → SigE2 → SigE2
    | ext : SigE2 → SigE2 → SigE2
    | remove : SigE2 → SPath → SigE2
    | diff : SigE2 → SigE2 → SigE2
    | over : SigE2 → SigE2 → SigE2
  inductive DeclE2 where
    | val : String → TyE → DeclE2
    | typ : String → DeclE2
    | typEq : String → TyE → DeclE2
    | module : String → SigE2 → DeclE2
    | sig : String → SigE2 → DeclE2
    | include : SigE2 → DeclE2
  inductive Decls2 where
    | nil : Decls2
    | cons : DeclE2 → Decls2 → Decls2
end

mutual
  inductive ModE2 where
    | path : SPath → ModE2
    | struct : Binds2 → ModE2
    /-- `fun [ρ̄ # L̄] (X : S) ⇒ M` -/
    | fct : List (String × List Label) → String → SigE2 → ModE2 → ModE2
    | app : SPath → SPath → ModE2
    | seal : ModE2 → SigE2 → ModE2
  inductive BindE2 where
    | val : String → ExpE → BindE2
    | typ : String → TyE → BindE2
    | module : String → ModE2 → BindE2
    | sig : String → SigE2 → BindE2
    | include : ModE2 → BindE2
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

structure Cx where
  kinds : Ctx2
  names : List (Option String)
  env : Env2

/-- Under binders `ks` (anonymous unless named). -/
def Cx.bind (C : Cx) (ks : List Kind2) (ns : List (Option String)) : Cx where
  kinds := ks ++ C.kinds
  names := ns ++ C.names
  env := C.env.shift ks.length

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

/-! ## Signatures -/

/-- Fuel for the checker and the coercion generator. -/
def elabFuel : Nat := 256

/-- The kinds of a functor header. -/
def rowKinds (rows : List (String × List Label)) : List Kind2 := rows.map fun r => .row r.2

/-- Append a closed block `∃kd.{fD}` after `∃ks.{fs}` (fields as flat lists, closed). -/
def seqFields2 (ovr : Bool) (fs fD : List (Label × Sig2)) (b : Nat) :
    Option (List (Label × Sig2)) :=
  let keep := if ovr then fs.filter (·.1 ∉ fD.map Prod.fst) else fs
  if ovr || fs.all (·.1 ∉ fD.map Prod.fst) then
    some (keep.map (fun p => (p.1, p.2.rename (· + b))) ++ fD)
  else none

def closedRec (fs : List (Label × Sig2)) : Sig2 := .str (Row2.ofFlat fs none)

mutual
  def elabS2 (C : Cx) : SigE2 → Option ASig2
    | .path p => match C.env.resolve p with
        | some (_, .sig x) => some x
        | _ => none
    | .decls Ds tl =>
        match elabDs2 C false [] [] Ds with
        | some (.ex ks (.str r)) =>
            match tl with
            | none => some (.ex ks (.str r))
            | some ρ =>
                match C.rowIdx ρ with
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
  def elabD2 (C : Cx) : DeclE2 → Option ASig2
    | .val l T => (elabTy2 C.env T).map fun τ => .ex [] (closedRec [(l, .val τ)])
    | .typ l => some (.ex [.ty] (closedRec [(l, .typ (.var 0))]))
    | .typEq l T => (elabTy2 C.env T).map fun τ => .ex [] (closedRec [(l, .typ τ)])
    | .module l S => (elabS2 C S).map fun | .ex ks s => .ex ks (closedRec [(l, s)])
    | .sig l S => (elabS2 C S).map fun x => .ex [] (closedRec [(l, .sig x)])
    | .include S => elabS2 C S
  /-- Declarations after `∃ks.{fs}`; each one sees the earlier components. -/
  def elabDs2 (C : Cx) (ovr : Bool) (ks : List Kind2) (fs : List (Label × Sig2)) :
      Decls2 → Option ASig2
    | .nil => some (.ex ks (closedRec fs))
    | .cons D Ds =>
        match elabD2 ((C.bind ks (anon ks.length)).push { name := none, sig := closedRec fs }) D with
        | some (.ex kd (.str rD)) =>
            if rD.tailVar = none then
              match seqFields2 ovr fs rD.fields kd.length with
              | some fs' => elabDs2 C ovr (kd ++ ks) fs' Ds
              | none => none
            else none
        | _ => none
end

/-! ## Term-building helpers -/

/-- `{l = y.l | (l, _) ∈ fs} ++ tail`, reading `y : ⟦src⟧` by access paths. -/
def Tm.selectR (src : Row2) (y : Tm) : List (Label × Sig2) → Tm → Option Tm
  | [], tail => some tail
  | (l, c) :: fs, tail =>
      match src.access l with
      | some (q, c') => if c' = c then (Tm.selectR src y fs tail).map (.rcons l (y.projs q)) else none
      | none => none

/-! ## Modules -/

mutual
  def elabM2 (C : Cx) : ModE2 → Option (ASig2 × Tm)
    | .path p => (C.env.resolve p).map fun (t, s) => (.ex [] s, .pack [] t s.tr)
    | .struct Bs => elabBs2 C [] [] (.pack [] .rnil .rnil) Bs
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
            match matchApp d8Solver elabFuel C.kinds s₂ ks s with
            | some (ts, rs) =>
                let σ := Subst2.inst ks.length 0 ts rs
                if s₂.wkB C.kinds && s.wkB (ks ++ C.kinds) && x.wkB (ks ++ C.kinds) &&
                    witWKB C.kinds ks ts rs then
                  (coe2 d8Solver elabFuel C.kinds s₂ (s.subst σ)).map fun c =>
                    (x.subst σ, .app (.tapp t₁ (Subst2.witTys ks ts rs)) (.app c t₂))
                else none
            | none => none
        | _, _ => none
    | .seal M S =>
        match elabM2 C M, elabS2 C S with
        | some (x, e), some y =>
            if x.wkB C.kinds && y.wkB C.kinds then
              (coeA2 d8Solver elabFuel C.kinds x y).map fun c => (y, .app c e)
            else none
        | _, _ => none
  def elabB2 (C : Cx) : BindE2 → Option (ASig2 × Tm)
    | .val l E => (elabE2 C.env E).map fun (τ, t) =>
        (.ex [] (closedRec [(l, .val τ)]), .pack [] (.rcons l t .rnil) (closedRec [(l, .val τ)]).tr)
    | .typ l T => (elabTy2 C.env T).map fun τ =>
        (.ex [] (closedRec [(l, .typ τ)]),
         .pack [] (.rcons l (.lam τ.toF .rnil) .rnil) (closedRec [(l, .typ τ)]).tr)
    | .module l M =>
        match elabM2 C M with
        | some (.ex ks s, e) =>
            some (.ex ks (closedRec [(l, s)]),
              repack1 ks.length e (.rcons l (.var 0) .rnil) (closedRec [(l, s)]).tr)
        | none => none
    | .sig l S => (elabS2 C S).map fun x =>
        (.ex [] (closedRec [(l, .sig x)]),
         .pack [] (.rcons l (.lam x.tr .rnil) .rnil) (closedRec [(l, .sig x)]).tr)
    | .include M => elabM2 C M
  /-- Bindings after a structure `e : ∃ks.{fs}`; later bindings shadow earlier ones. -/
  def elabBs2 (C : Cx) (ks : List Kind2) (fs : List (Label × Sig2)) (e : Tm) :
      Binds2 → Option (ASig2 × Tm)
    | .nil => some (.ex ks (closedRec fs), e)
    | .cons B Bs =>
        match elabB2 ((C.bind ks (anon ks.length)).push { name := none, sig := closedRec fs }) B with
        | some (.ex kb (.str rB), eB) =>
            if rB.tailVar = none then
              let fsS := fs.map fun p => (p.1, p.2.rename (· + kb.length))
              let fsY := fsS.filter (·.1 ∉ rB.labels)
              match (Tm.selectR rB (.var 0) rB.fields .rnil).bind
                  (Tm.selectR (Row2.ofFlat fsS none) (.var 1) fsY) with
              | some body =>
                  elabBs2 C (kb ++ ks) (fsY ++ rB.fields)
                    (repack2 ks.length kb.length e eB body (closedRec (fsY ++ rB.fields)).tr) Bs
              | none => none
            else none
        | _ => none
end

end RowModules
