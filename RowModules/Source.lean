import RowModules.Coerce

/-!
# Source language and elaboration (step 6d)

F-ing's kernel (kind Ω, monomorphic core) with the row operations of spec §6, elaborated
into the System F target of `Target.lean`.

* **Signatures** `SigE` elaborate to semantic signatures (`elabS`); no terms are produced.
* **Modules** `ModE` elaborate to a semantic signature `Ξ` and a target term `e`
  (`elabM`). E1 (`ElabSound.lean`) states `infer ⟦Γ⟧ e = some ⟦Ξ⟧`.
* **Core expressions** `ExpE` (literals, paths, `λ`, application) elaborate to a core type
  and a term. A core variable is a context entry with signature `[τ]`.

The context `Env` is a list of entries, one per target term variable. An entry is either a
named module (or core) variable, or an *opened* structure whose labels are visible as names.
This is how bindings and declarations see earlier components (`X̄ : r` in spec §7).

Module rules (spec §7.2) all follow one pattern: unpack the operands, build the result record
from projections (`Tm.select`, `Tm.removePath`), and repack with the identity witnesses
(`repack1`, `repack2`). Where the spec applies `nf`, the term is passed through the coercion
`coeA Ξ (nf Ξ)` (`nfStep`).
-/

namespace RowModules

/-! ## Syntax -/

abbrev SPath := List String

inductive TyE where
  | path : SPath → TyE
  | int : TyE
  | base : String → TyE
  | arr : TyE → TyE → TyE

inductive ExpE where
  | lit : Int → ExpE
  | path : SPath → ExpE
  | lam : String → TyE → ExpE → ExpE
  | app : ExpE → ExpE → ExpE

mutual
  inductive SigE where
    /-- A signature component `X.p.S` (of signature `[= Ξ]`). -/
    | path : SPath → SigE
    /-- `sig D₁ … Dₙ end` -/
    | decls : Decls → SigE
    /-- `(X : S₁) → S₂` -/
    | fct : String → SigE → SigE → SigE
    | ext : SigE → SigE → SigE
    | remove : SigE → SPath → SigE
    | diff : SigE → SigE → SigE
    | over : SigE → SigE → SigE
    | join : SigE → SigE → SigE
    /-- `S with D₁ … Dₙ` (dependent extension/override, normalised). -/
    | with_ : SigE → Decls → SigE
    | whereType : SigE → SPath → TyE → SigE
  inductive DeclE where
    | val : String → TyE → DeclE
    | typ : String → DeclE
    | typEq : String → TyE → DeclE
    | module : String → SigE → DeclE
    | sig : String → SigE → DeclE
    | include : SigE → DeclE
  inductive Decls where
    | nil : Decls
    | cons : DeclE → Decls → Decls
end

mutual
  inductive ModE where
    | path : SPath → ModE
    /-- `struct B₁ … Bₙ end` -/
    | struct : Binds → ModE
    /-- `fun (X : S) => M` -/
    | fct : String → SigE → ModE → ModE
    /-- `P₁ P₂` (paths, as in F-ing's kernel) -/
    | app : SPath → SPath → ModE
    /-- `M :> S` -/
    | seal : ModE → SigE → ModE
    | ext : ModE → ModE → ModE
    | remove : ModE → SPath → ModE
    | over : ModE → ModE → ModE
    /-- `M with B₁ … Bₙ` -/
    | with_ : ModE → Binds → ModE
  inductive BindE where
    | val : String → ExpE → BindE
    | typ : String → TyE → BindE
    | module : String → ModE → BindE
    | sig : String → SigE → BindE
    | include : ModE → BindE
  inductive Binds where
    | nil : Binds
    | cons : BindE → Binds → Binds
end

/-! ## Contexts -/

structure Entry where
  /-- `some x`: a variable named `x`; `none`: an opened structure. -/
  name : Option String
  sig : Sig

abbrev Env := List Entry

/-- The target context `⟦Γ⟧`. -/
def Env.tr (Γ : Env) : List FTy := Γ.map (·.sig.tr)

/-- Go under `n` type binders. -/
def Env.shift (n : Nat) (Γ : Env) : Env := Γ.map fun e => { e with sig := e.sig.subst (Subst.shiftBy n) }

/-- Resolve a name; `k` is the index of the head entry. -/
def Env.find (x : String) : Env → Nat → Option (Tm × Sig)
  | [], _ => none
  | e :: Γ, k =>
      match e.name with
      | some y => if y = x then some (.var k, e.sig) else Env.find x Γ (k + 1)
      | none =>
          match e.sig with
          | .str r =>
              match r.lookup x with
              | some s => some (.proj (.var k) x, s)
              | none => Env.find x Γ (k + 1)
          | _ => Env.find x Γ (k + 1)

/-- Follow a path into a structure. -/
def walkPath : SPath → Tm × Sig → Option (Tm × Sig)
  | [], ts => some ts
  | l :: p, (t, .str r) =>
      match r.lookup l with
      | some s => walkPath p (.proj t l, s)
      | none => none
  | _ :: _, _ => none

def Env.resolve (Γ : Env) : SPath → Option (Tm × Sig)
  | [] => none
  | x :: p => (Γ.find x 0).bind (walkPath p)

/-! ## Core types and expressions -/

def elabTy (Γ : Env) : TyE → Option Ty
  | .path p => match Γ.resolve p with
      | some (_, .typ τ) => some τ
      | _ => none
  | .int => some .int
  | .base b => some (.base b)
  | .arr a b => do return .arr (← elabTy Γ a) (← elabTy Γ b)

def elabE (Γ : Env) : ExpE → Option (Ty × Tm)
  | .lit k => some (.int, .lit k)
  | .path p => match Γ.resolve p with
      | some (t, .val τ) => some (τ, t)
      | _ => none
  | .lam x T e =>
      match elabTy Γ T with
      | some τ =>
          match elabE ({ name := some x, sig := .val τ } :: Γ) e with
          | some (τ', b) => some (.arr τ τ', .lam τ.toF b)
          | none => none
      | none => none
  | .app f a =>
      match elabE Γ f, elabE Γ a with
      | some (.arr τ₁ τ₂, tf), some (τ₁', ta) => if τ₁' = τ₁ then some (τ₂, .app tf ta) else none
      | _, _ => none

/-! ## Signatures -/

def single (l : Label) (s : Sig) : Fields := .cons l s .nil

/-- Append a block of declarations/bindings `∃b.{r_D}`, elaborated after `∃a.{r}`.
`ovr`: later fields override earlier ones (else labels must be disjoint). -/
def seqFields (ovr : Bool) (r rD : Fields) (b : Nat) : Option Fields :=
  if ovr then some (((r.removeAll rD.labels).subst (Subst.shiftBy b)).append rD)
  else if r.disjoint rD then some ((r.subst (Subst.shiftBy b)).append rD) else none

mutual
  def elabS (Γ : Env) : SigE → Option ASig
    | .path p => match Γ.resolve p with
        | some (_, .sig x) => some x
        | _ => none
    | .decls Ds => elabDs Γ false 0 .nil Ds
    | .fct X S₁ S₂ =>
        match elabS Γ S₁ with
        | some (.ex n s) =>
            (elabS ({ name := some X, sig := s } :: Γ.shift n) S₂).map fun x => .ex 0 (.fct n s x)
        | none => none
    | .ext S₁ S₂ => do ASig.ext (← elabS Γ S₁) (← elabS Γ S₂)
    | .remove S p => do ASig.remove p (← elabS Γ S)
    | .diff S₁ S₂ => do ASig.diff (← elabS Γ S₁) (← elabS Γ S₂)
    | .over S₁ S₂ => do ASig.override (← elabS Γ S₁) (← elabS Γ S₂)
    | .join S₁ S₂ => do ASig.join (← elabS Γ S₁) (← elabS Γ S₂)
    | .with_ S Ds =>
        match elabS Γ S with
        | some (.ex a (.str r)) => (elabDs Γ true a r Ds).map ASig.nf
        | _ => none
    | .whereType S p T => do ASig.whereType p (← elabTy Γ T) (← elabS Γ S)
  def elabD (Γ : Env) : DeclE → Option ASig
    | .val l T => (elabTy Γ T).map fun τ => .ex 0 (.str (single l (.val τ)))
    | .typ l => some (.ex 1 (.str (single l (.typ (.var 0)))))
    | .typEq l T => (elabTy Γ T).map fun τ => .ex 0 (.str (single l (.typ τ)))
    | .module l S => (elabS Γ S).map fun | .ex n s => .ex n (.str (single l s))
    | .sig l S => (elabS Γ S).map fun x => .ex 0 (.str (single l (.sig x)))
    | .include S => elabS Γ S
  /-- Declarations after `∃a.{r}`; each one sees the earlier components. -/
  def elabDs (Γ : Env) (ovr : Bool) (a : Nat) (r : Fields) : Decls → Option ASig
    | .nil => some (.ex a (.str r))
    | .cons D Ds =>
        match elabD ({ name := none, sig := .str r } :: Γ.shift a) D with
        | some (.ex b (.str rD)) =>
            match seqFields ovr r rD b with
            | some r' => elabDs Γ ovr (a + b) r' Ds
            | none => none
        | _ => none
end

/-! ## Term-building helpers -/

/-- The identity witnesses `0 … n-1`. -/
def idTs (n : Nat) : List Ty := (List.range n).map Ty.var

/-- `pack ⟨0 … n-1, body⟩ as ∃n.R`, where `body : R` lives under the `n` binders. -/
def repackId (n : Nat) (body : Tm) (R : FTy) : Tm :=
  .pack ((idTs n).map Ty.toF) body (R.subst ((Subst.shiftBy n).lift n))

/-- `unpack ⟨a, y⟩ = e in pack ⟨ᾱ, body⟩`. -/
def repack1 (a : Nat) (e body : Tm) (R : FTy) : Tm := .unpack a e (repackId a body R)

/-- `unpack ⟨a, y⟩ = e₁ in unpack ⟨b, z⟩ = e₂ in pack ⟨ᾱβ̄, body⟩`. -/
def repack2 (a b : Nat) (e₁ e₂ body : Tm) (R : FTy) : Tm :=
  .unpack a e₁ (.unpack b e₂ (repackId (a + b) body R))

/-- Put a term elaborated in `Γ` under `unpack ⟨a, y⟩`. -/
def Tm.under (a : Nat) (e : Tm) : Tm := (e.tsubst (Subst.toF (Subst.shiftBy a))).wk 0

/-- Apply `nf` to a module: coerce to the normal form. -/
def nfStep (x : ASig) (e : Tm) : Option (ASig × Tm) :=
  (coeA x x.nf).map fun c => (x.nf, .app c e)

/-- `concat(y, z)` restricted to `ry`'s and `rz`'s fields; `y` is variable 1, `z` variable 0. -/
def concatTm (srcY rY srcZ rZ : Fields) : Option Tm :=
  (Tm.select srcZ (.var 0) rZ .rnil).bind (Tm.select srcY (.var 1) rY)

/-! ## Modules -/

mutual
  def elabM (Γ : Env) : ModE → Option (ASig × Tm)
    | .path p => (Γ.resolve p).map fun (t, s) => (.ex 0 s, .pack [] t s.tr)
    | .struct Bs => elabBs Γ 0 .nil (.pack [] .rnil .rnil) Bs
    | .fct X S M =>
        match elabS Γ S with
        | some (.ex n s) =>
            (elabM ({ name := some X, sig := s } :: Γ.shift n) M).map fun (x, e) =>
              (.ex 0 (.fct n s x), .pack [] (.tlam n (.lam s.tr e)) (Sig.fct n s x).tr)
        | none => none
    | .app P₁ P₂ =>
        match Γ.resolve P₁, Γ.resolve P₂ with
        | some (t₁, .fct n s x), some (t₂, s₂) =>
            match ASig.matchG (.ex 0 s₂) (.ex n s) with
            | some ts =>
                (coe s₂ (s.subst (Subst.inst n 0 ts))).map fun c =>
                  (x.subst (Subst.inst n 0 ts), .app (.tapp t₁ (((List.range n).map ts).map Ty.toF)) (.app c t₂))
            | none => none
        | _, _ => none
    | .seal M S =>
        match elabM Γ M, elabS Γ S with
        | some (x, e), some y => (coeA x y).map fun c => (y, .app c e)
        | _, _ => none
    | .ext M₁ M₂ =>
        match elabM Γ M₁, elabM Γ M₂ with
        | some (.ex a (.str r₁), e₁), some (.ex b (.str r₂), e₂) =>
            if r₁.disjoint r₂ then
              let r₁' := r₁.subst (Subst.shiftBy b)
              let r₂' := r₂.subst (Subst.liftShift b a)
              (concatTm r₁' r₁' r₂' r₂').map fun body =>
                (.ex (a + b) (.str (r₁'.append r₂')),
                 repack2 a b e₁ (e₂.under a) body (r₁'.append r₂').tr)
            else none
        | _, _ => none
    | .remove M p =>
        match elabM Γ M with
        | some (.ex a s, e) =>
            match s.removePath p, Tm.removePath p s (.var 0) with
            | some s', some t => nfStep (.ex a s') (repack1 a e t s'.tr)
            | _, _ => none
        | none => none
    | .over M₁ M₂ =>
        match elabM Γ M₁, elabM Γ M₂ with
        | some (.ex a (.str r₁), e₁), some (.ex b (.str r₂), e₂) =>
            let r₁' := r₁.subst (Subst.shiftBy b)
            let r₂' := r₂.subst (Subst.liftShift b a)
            let r₂'' := r₂'.removeAll r₁'.labels
            match concatTm r₁' r₁' r₂' r₂'' with
            | some body =>
                nfStep (.ex (a + b) (.str (r₁'.append r₂'')))
                  (repack2 a b e₁ (e₂.under a) body (r₁'.append r₂'').tr)
            | none => none
        | _, _ => none
    | .with_ M Bs =>
        match elabM Γ M with
        | some (.ex a (.str r), e) =>
            match elabBs Γ a r e Bs with
            | some (x, e') => nfStep x e'
            | none => none
        | _ => none
  def elabB (Γ : Env) : BindE → Option (ASig × Tm)
    | .val l E => (elabE Γ E).map fun (τ, t) =>
        (.ex 0 (.str (single l (.val τ))), .pack [] (.rcons l t .rnil) (single l (.val τ)).tr)
    | .typ l T => (elabTy Γ T).map fun τ =>
        (.ex 0 (.str (single l (.typ τ))), .pack [] (.rcons l (.lam τ.toF .rnil) .rnil) (single l (.typ τ)).tr)
    | .module l M =>
        match elabM Γ M with
        | some (.ex a s, e) =>
            some (.ex a (.str (single l s)), repack1 a e (.rcons l (.var 0) .rnil) (single l s).tr)
        | none => none
    | .sig l S => (elabS Γ S).map fun x =>
        (.ex 0 (.str (single l (.sig x))), .pack [] (.rcons l (.lam x.tr .rnil) .rnil) (single l (.sig x)).tr)
    | .include M => elabM Γ M
  /-- Bindings after a structure `e : ∃a.{r}`; later bindings shadow earlier ones. -/
  def elabBs (Γ : Env) (a : Nat) (r : Fields) (e : Tm) : Binds → Option (ASig × Tm)
    | .nil => some (.ex a (.str r), e)
    | .cons B Bs =>
        match elabB ({ name := none, sig := .str r } :: Γ.shift a) B with
        | some (.ex b (.str rB), eB) =>
            let rY := (r.removeAll rB.labels).subst (Subst.shiftBy b)
            match concatTm (r.subst (Subst.shiftBy b)) rY rB rB with
            | some body => elabBs Γ (a + b) (rY.append rB) (repack2 a b e eB body (rY.append rB).tr) Bs
            | none => none
        | _ => none
end

/-! ## Tests -/

namespace SourceTests

def decls : List DeclE → Decls
  | [] => .nil
  | d :: ds => .cons d (decls ds)

def binds : List BindE → Binds
  | [] => .nil
  | b :: bs => .cons b (binds bs)

/-- Elaborate a closed module and type-check the result against its signature. -/
def check (M : ModE) : Bool :=
  match elabM [] M with
  | some (x, e) => Tm.infer [] e == some x.tr
  | none => false

/-- `struct type t = int; val x = 3; val f = λy:t. y end` -/
def M₀ : ModE := .struct (binds [.typ "t" .int, .val "x" (.lit 3),
  .val "f" (.lam "y" (.path ["t"]) (.path ["y"]))])
#guard check M₀

/-- `sig type t; val x : t; val f : t → t end` -/
def S₀ : SigE := .decls (decls [.typ "t", .val "x" (.path ["t"]),
  .val "f" (.arr (.path ["t"]) (.path ["t"]))])

-- sealing
#guard check (.seal M₀ S₀)
-- sealing at a wrong type fails
#guard (elabM [] (.seal M₀ (.decls (decls [.val "x" (.base "b")])))).isNone

-- functor and application: (fun (X : S₀) => struct val y = X.f X.x end) applied to (M₀ :> S₀)
def F₀ : ModE := .fct "X" S₀ (.struct (binds [.val "y" (.app (.path ["X", "f"]) (.path ["X", "x"]))]))
#guard check F₀
#guard check (.struct (binds [.module "F" F₀, .module "A" (.seal M₀ S₀), .include (.app ["F"] ["A"])]))

-- extension, removal, override, with
def M₁ : ModE := .struct (binds [.val "z" (.lit 1)])
#guard check (.ext M₀ M₁)
#guard (elabM [] (.ext M₀ M₀)).isNone
#guard check (.remove M₀ ["x"])
#guard check (.over M₀ (.struct (binds [.val "x" (.lit 4), .val "w" (.lit 5)])))
#guard check (.with_ (.seal M₀ S₀) (binds [.val "g" (.app (.path ["f"]) (.path ["x"]))]))
-- nested removal
#guard check (.remove (.struct (binds [.module "A" M₀, .val "v" (.lit 0)])) ["A", "f"])

-- signature operations used for sealing: S₀ + {z : int}, then remove f
#guard check (.seal (.ext M₀ M₁) (.remove (.ext S₀ (.decls (decls [.val "z" .int]))) ["f"]))

end SourceTests

end RowModules
