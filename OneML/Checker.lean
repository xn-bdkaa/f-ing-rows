import OneML.Weight

/-!
# OneML: the subtyping checker

`sub Γ Σ Σ'` decides `Σ ≤ Σ'` and returns the coercion, a System F function. The choices for bound
variables are read off the other side first (`wits`): a type variable from the matching `type`
component, a row variable as **exactly the fields left over**. Then everything is checked with the
choices filled in. The rules (`OneML/Rules.lean`) allow any valid choice, so this checker can miss
some valid pairs; see `Examples.lean`.

The checker always stops. `OneML/Weight.lean` says why; `termination_by` below is the proof.
-/

namespace OneML

open RowModules (Label FTy Tm)

def projs (e : Tm) : List Label → Tm
  | [] => e
  | l :: p => projs (.proj e l) p

/-! ## Reading off the choices -/

/-- The fields of `r` that are neither in `r'` nor excluded by `L`. -/
def Row.leftover (r r' : Row) (L : List Label) : Tail :=
  let fs := r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1)
  match fs, r.rest with
  | [], some j => .var j
  | _, t => .nest (Row.ofFlat fs t)

mutual
  /-- The choice for type variable `i` of the right side: where it is a `type` component. -/
  def STy.findTy (i : Nat) : STy → STy → Option STy
    | s, .typ (.ex [] (.var j)) =>
        match s with
        | .typ (.ex [] a) => if j = i then some a else none
        | _ => none
    | .str r, .str r' => Row.findTy i r r'
    | _, _ => none
  def Row.findTy (i : Nat) (r : Row) : Row → Option STy
    | .nil => none
    | .cons l s' rest =>
        (match r.access l with
          | some (_, s) => STy.findTy i s s'
          | none => none) <|> Row.findTy i r rest
    | .tail t => Tail.findTy i r t
  def Tail.findTy (i : Nat) (r : Row) : Tail → Option STy
    | .var _ => none
    | .nest r' => Row.findTy i r r'
end

mutual
  /-- The choice for row variable `i` of the right side: the fields left over where it is a rest. -/
  def STy.findRow (i : Nat) (L : List Label) : STy → STy → Option Tail
    | .str r, .str r' =>
        if r'.rest = some i then some (r.leftover r' L) else Row.findRow i L r r'
    | _, _ => none
  def Row.findRow (i : Nat) (L : List Label) (r : Row) : Row → Option Tail
    | .nil => none
    | .cons l s' rest =>
        (match r.access l with
          | some (_, s) => STy.findRow i L s s'
          | none => none) <|> Row.findRow i L r rest
    | .tail t => Tail.findRow i L r t
  def Tail.findRow (i : Nat) (L : List Label) (r : Row) : Tail → Option Tail
    | .var _ => none
    | .nest r' => Row.findRow i L r r'
end

/-- Is this a valid choice for a variable of this kind? -/
def Wits.okAt (Γ : KCtx) (w : Wits) (i : Nat) : Kind → Bool
  | .ty => (w.ty i).small
  | .row L => (w.row i).plain && (Row.tail (w.row i)).lacksB Γ L

def Wits.ok (Γ : KCtx) (w : Wits) (ks : List Kind) : Bool :=
  (List.range ks.length).all fun i => match ks[i]? with
    | some k => w.okAt Γ i k
    | none => false

/-- The choices for the variables `ks` bound on the right, if all are determined and valid. -/
def wits (Γ : KCtx) (ks : List Kind) (s s' : STy) : Option Wits :=
  let found := (List.range ks.length).all fun i => match ks[i]? with
    | some .ty => (STy.findTy i s s').isSome
    | some (.row L) => (STy.findRow i L s s').isSome
    | none => false
  let w : Wits :=
    { ty := fun i => match ks[i]? with
        | some .ty => (STy.findTy i s s').getD .int
        | _ => .int
      row := fun i => match ks[i]? with
        | some (.row L) => (STy.findRow i L s s').getD (.nest .nil)
        | _ => .nest .nil }
  if found && w.ok Γ ks then some w else none

theorem wits_ok {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (h : wits Γ ks s s' = some w) :
    w.ok Γ ks = true := by
  simp only [wits] at h
  split at h
  · rename_i hc; cases h; exact (Bool.and_eq_true _ _ ▸ hc).2
  · cases h

theorem Wits.ok_at {Γ : KCtx} {ks : List Kind} {w : Wits} (h : w.ok Γ ks = true) {i : Nat} {k : Kind}
    (hi : ks[i]? = some k) : w.okAt Γ i k = true := by
  have hlt : i < ks.length := (List.getElem?_eq_some_iff.mp hi).1
  have := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  simpa [hi] using this

theorem wits_tame {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (h : wits Γ ks s s' = some w) :
    w.Tame ks := by
  have hok := wits_ok h
  simp only [wits] at h
  split at h
  · cases h
    refine ⟨fun i => ?_, fun i => ?_, fun h0 i => ?_⟩
    · cases hi : ks[i]? with
      | none => simp [hi, STy.small]
      | some k => cases k with
        | ty => simpa [Wits.okAt, hi] using Wits.ok_at hok hi
        | row L => simp [hi, STy.small]
    · cases hi : ks[i]? with
      | none => simp [hi, Tail.plain, Row.plain]
      | some k => cases k with
        | ty => simp [hi, Tail.plain, Row.plain]
        | row L =>
          have := Wits.ok_at hok hi
          simp only [Wits.okAt, Bool.and_eq_true] at this
          exact this.1
    · cases hi : ks[i]? with
      | none => simp [hi]
      | some k => cases k with
        | ty => simp [hi]
        | row L =>
          have := List.all_eq_true.mp h0 _ (List.mem_of_getElem? hi)
          simp [Kind.isRow] at this
  · cases h

/-! ## The checker -/

mutual
  def sub (Γ : KCtx) (s t : STy) : Option Tm :=
    match s, t with
    | .var i, .var j => if i = j then some (.lam (.var i) (.var 0)) else none
    | .int, .int => some (.lam .int (.var 0))
    | .bool, .bool => some (.lam boolF (.var 0))
    | .typ x, .typ y =>
        match subA Γ x y, subA Γ y x with
        | some _, some _ => some (.lam (STy.typ x).tr (.lam y.tr .rnil))
        | _, _ => none
    | .str r, .str r' => (subR Γ r r').map (.lam r.tr)
    | .fn ks s₀ x, .fn ks' s' x' =>
        match _h : wits (ks' ++ Γ) ks s' s₀ with
        | none => none
        | some w =>
          match sub (ks' ++ Γ) s' (s₀.subst (w.inst ks.length ks'.length)),
              subA (ks' ++ Γ) (x.subst (w.inst ks.length ks'.length)) x' with
          | some cd, some cc => some (.lam (STy.fn ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
              (.app cc (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0)))))))
          | _, _ => none
    | _, _ => none
  termination_by add3 s.w3 t.w3
  decreasing_by
    · exact dec_typ x y
    · exact dec_typ' x y
    · exact dec_str r r'
    · exact dec_dom ((wits_tame _h).fills _) s₀ x ks' s' x'
    · exact dec_cod ((wits_tame _h).fills _) s₀ x ks' s' x'
  /-- The record of type `r'` built from the one of type `r` in term variable 0. -/
  def subR (Γ : KCtx) (r r' : Row) : Option Tm :=
    match r' with
    | .nil => some .rnil
    | .cons l t rest =>
        match _h : r.access l with
        | none => none
        | some (p, s) =>
          match sub Γ s t, subR Γ r rest with
          | some c, some e => some (.rcons l (.app c (projs (.var 0) p)) e)
          | _, _ => none
    | .tail (.var j) =>
        match r.restAccess with
        | some (p, j') => if j' = j then some (.rcons restLabel (projs (.var 0) p) .rnil) else none
        | none => none
    | .tail (.nest r'') => (subR Γ r r'').map fun e => .rcons restLabel e .rnil
  termination_by add3 r.w3 r'.w3
  decreasing_by
    · exact dec_field _h t rest
    · exact dec_rest r l t rest
    · exact dec_nest r r''
  def subA (Γ : KCtx) (x y : ATy) : Option Tm :=
    match x, y with
    | .ex ks s, .ex ks' s' =>
      match _h : wits (ks ++ Γ) ks' s s' with
      | none => none
      | some w =>
        match sub (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length)) with
        | some c => some (.lam (ATy.ex ks s).tr (.unpack ks.length (.var 0)
            (.pack (w.trs ks') (.app c (.var 0))
              (s'.tr.subst ((RowModules.Subst.shiftBy ks.length).lift ks'.length)))))
        | none => none
  termination_by add3 x.w3 y.w3
  decreasing_by exact dec_ex ((wits_tame _h).fills _) ks s s'
end

end OneML
