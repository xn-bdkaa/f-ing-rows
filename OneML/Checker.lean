import OneML.Syntax

/-!
# OneML: the subtyping checker

`sub Γ s t` decides `Γ ⊢ s ≤ t` and returns the coercion. Where the rules (`OneML/Rules.lean`) allow any valid choice for
a bound variable, the checker reads one off the other side: the type opposite a `type` component, or the fields left
over where a rest occurs.

**Constructors are looked up under pure functions** (`find`). To match

    {list : ∀α. [= α] ⇒ [= σ]}   against   ∃β. {list : ∀α. [= α] ⇒ [= β α]}

the search enters both functions, finds `σ` opposite `β α`, and answers `β := λα. σ`. What it finds may
depend on the types the functions take, and on nothing else they bind: a rest or a constructor parameter in
`σ` makes the search fail. Hidden types are resolved in the order they were declared (`wits`), each with the
earlier ones filled in. What is found is stored in canonical form.

**Termination.** The search and the choice of parameters call each other, on types with choices filled in. Each
such step computes the weight of its new problem (row binders, all binders, size) and goes on only if that is smaller
(`Lt3`). The variables still to be found count too: filling one in may make types
larger, but leaves one variable less. Well-formed problems are never cut off (`OneML/Budget.lean`).

**Alignment.** Two types can only be compared in the same context. A signature under `ks` that is matched under
the binders `ks'` of the other side is first moved under them (`STy.under`).
-/

namespace OneML

open Fw (FTy FTys Tm)

/-! ## Weights -/

def ksum (b : Kind → Nat) (ks : List Kind) : Nat := (ks.map b).sum

mutual
  def STy.wt (b : Kind → Nat) (u : Nat) : STy → Nat
    | .var _ as => u + as.wt b u
    | .int | .bool => u
    | .typ x => u + x.wt b u
    | .str r => u + r.wt b u
    | .fn ks s x => u + ksum b ks + s.wt b u + x.wt b u
    | .mu _ c as => u + c.wt b u + as.wt b u
    | .sum r => u + r.wt b u
    | .pfn ks s t => u + ksum b ks + s.wt b u + t.wt b u
  def STys.wt (b : Kind → Nat) (u : Nat) : STys → Nat
    | .nil => 0
    | .cons a as => a.wt b u + as.wt b u
  def ATy.wt (b : Kind → Nat) (u : Nat) : ATy → Nat
    | .ex ks s => u + ksum b ks + s.wt b u
  def Row.wt (b : Kind → Nat) (u : Nat) : Row → Nat
    | .nil => u
    | .cons _ s r => u + s.wt b u + r.wt b u
    | .tail t => u + t.wt b u
  def Tail.wt (b : Kind → Nat) (u : Nat) : Tail → Nat
    | .var _ => u
    | .nest r => u + r.wt b u
end

def rowOne : Kind → Nat
  | .ty _ => 0
  | .row _ => 1

/-- Row binders, all binders, size. -/
abbrev W3 := Nat × Nat × Nat

def STy.w3 (s : STy) : W3 := (s.wt rowOne 0, s.wt (fun _ => 1) 0, s.wt (fun _ => 0) 1)
def ATy.w3 (x : ATy) : W3 := (x.wt rowOne 0, x.wt (fun _ => 1) 0, x.wt (fun _ => 0) 1)
def Row.w3 (r : Row) : W3 := (r.wt rowOne 0, r.wt (fun _ => 1) 0, r.wt (fun _ => 0) 1)

def add3 (a b : W3) : W3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- The weight of finding choices for `ks` in `s'`, given `s`. -/
def pw (ks : List Kind) (s s' : STy) : W3 :=
  (ksum rowOne ks + (s.wt rowOne 0 + s'.wt rowOne 0),
   ksum (fun _ => 1) ks + (s.wt (fun _ => 1) 0 + s'.wt (fun _ => 1) 0),
   s.wt (fun _ => 0) 1 + s'.wt (fun _ => 0) 1)

/-- Lexicographic order. -/
def Lt3 (a b : W3) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

instance (a b : W3) : Decidable (Lt3 a b) := by unfold Lt3; infer_instance

theorem Lt3.lex {a b : W3} (h : Lt3 a b) : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) a b := by
  obtain ⟨a₁, a₂, a₃⟩ := a; obtain ⟨b₁, b₂, b₃⟩ := b
  unfold Lt3 at h; dsimp only at h
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact .left _ _ h
  · exact .right _ (.left _ _ h)
  · exact .right _ (.right _ h)

/-! ## Reading off the choices -/

/-- The fields of `r` that are neither in `r'` nor excluded by `L`, in canonical form. -/
def Row.leftover (r r' : Row) (L : List Label) : Tail :=
  let fs := r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1)
  match (Row.ofFlat fs none).canon, r.rest with
  | [], some j => .var j
  | fs, t => .nest (Row.ofFlat fs t)

mutual
  /-- The fields left over where row variable `i` is the rest of the right side. Rests are never hidden by
  pure functions, so the search goes through records only. -/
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

/-- The variables `is`, as arguments. -/
def varArgs (is : List Nat) : STys := STys.ofList (is.map fun i => .var i .nil)

/-- The type variables without parameters among `ks`: what a type hidden by a pure function depends on. -/
def params (ks : List Kind) : List Nat := (List.range ks.length).filter fun i => ks[i]? == some (.ty 0)

/-- Parameter `v` of a constructor `λ ps. …`, or a variable outside it, seen under the `d` binders of `ps`. -/
def argR (ps : List Nat) (d v : Nat) : Nat := if v < ps.length then ps.getD v 0 else v - ps.length + d

/-- The other way round. -/
def unArg (ps : List Nat) (d v : Nat) : Nat := match ps.idxOf? v with
  | some k => k
  | none => v - d + ps.length

/-- `λ ps. a`, moved out of `d` binders, in canonical form; fails if `a` mentions another of these binders. -/
def abstractOver (ps : List Nat) (d : Nat) (a : STy) : Option Con :=
  let body := a.canon.rename (unArg ps d)
  if body.rename (argR ps d) = a.canon then some ⟨ps.length, body⟩ else none

/-- Move out of the `u` binders that are outside `d` others, if none of their variables is used. -/
def STy.drop (d u : Nat) (s : STy) : Option STy :=
  let s' := s.rename (liftR d (· - u))
  if s'.rename (liftR d (· + u)) = s then some s' else none

/-- Move a type under `ks` under the binders `ks'` as well, outside `ks`. -/
def STy.under (ks ks' : List Kind) (s : STy) : STy := s.rename (liftR ks.length (· + ks'.length))

/-- Fill in variable `m` only, and close the gap. -/
def fillOne (m : Nat) (c : Con) (t : Tail) : Subst where
  ty i := if i < m then .ren i else if i = m then .con c else .ren (i - 1)
  row i := if i < m then .var i else if i = m then t else .var (i - 1)

/-- One choice, a constructor or a rest. -/
structure Choice where
  con : Con
  row : Tail

def Wits.ofList (cs : List Choice) : Wits where
  ty i := ((cs[i]?).getD ⟨⟨0, .int⟩, .nest .nil⟩).con
  row i := ((cs[i]?).getD ⟨⟨0, .int⟩, .nest .nil⟩).row

mutual
  /-- The constructor for variable `i` of the right side: what stands opposite `[= i ps]`. Here `ps` are the
  type parameters of the pure functions entered so far, outermost first, and `d` counts their binders. The right side
  is also under `u` variables that are not yet found, outside these binders; `s : Γ` is not. What a function takes may
  not mention them. The budget `b` bounds the weight of what is still to be compared. -/
  def find (b : W3) (Γ : KCtx) (i u d : Nat) (ps : List Nat) (s s' : STy) : Option Con :=
    match s' with
    | .typ (.ex [] (.var j as)) =>
        match s with
        | .typ (.ex [] a) => if j = i ∧ as = varArgs ps then abstractOver ps d a else none
        | _ => none
    | .str r' =>
        match s with
        | .str r => findR b Γ i u d ps r r'
        | _ => none
    | .pfn ks' s₂' t₂ =>
        match s with
        | .pfn ks s₁ t₁ =>
            let n := ks'.length
            match s₂'.drop (n + d) u with
            | none => none
            | some s₂ =>
              let s₁' := s₁.under ks ks'
              if _h : Lt3 (pw ks s₂ s₁') b then
                match witsAt (pw ks s₂ s₁') (ks' ++ Γ) ks s₂ ks.length s₁' with
                | some cs =>
                  let t := t₁.subst ((Wits.ofList cs).inst ks.length n)
                  if _h : Lt3 (add3 t.w3 t₂.w3) b then
                    find (add3 t.w3 t₂.w3) (ks' ++ Γ) (i + n) u (n + d) (ps.map (· + n) ++ params ks') t t₂
                  else none
                | none => none
              else none
        | _ => none
    | _ => none
  termination_by (b, 0, sizeOf s')
  decreasing_by
    · exact .right _ (.right _ (by simp))
    · exact .left _ _ _h.lex
    · exact .left _ _ _h.lex
  def findR (b : W3) (Γ : KCtx) (i u d : Nat) (ps : List Nat) (r r' : Row) : Option Con :=
    match r' with
    | .nil => none
    | .cons l s' rest =>
        (match r.access l with
          | some (_, s) => find b Γ i u d ps s s'
          | none => none) <|> findR b Γ i u d ps r rest
    | .tail (.var _) => none
    | .tail (.nest r'') => findR b Γ i u d ps r r''
  termination_by (b, 0, sizeOf r')
  decreasing_by
    · exact .right _ (.right _ (by simp; omega))
    · exact .right _ (.right _ (by simp; omega))
    · exact .right _ (.right _ (by simp; omega))
  /-- The choices for the first `m` variables of `ks`, outermost first: `s'` is under these, the others are filled
  in. Each choice is checked before it is used. -/
  def witsAt (b : W3) (Γ : KCtx) (ks : List Kind) (s : STy) (m : Nat) (s' : STy) : Option (List Choice) :=
    match m with
    | 0 => some []
    | m + 1 =>
      match ks[m]? with
      | some (.ty n) =>
          match find b Γ m (m + 1) 0 [] s s' with
          | some c =>
            if c.okAt Γ n then
              let t := s'.subst (fillOne m (c.rename (· + m)) (.nest .nil))
              if _h : Lt3 (pw (ks.take m) s t) b then
                (witsAt (pw (ks.take m) s t) Γ ks s m t).map (· ++ [⟨c, .nest .nil⟩])
              else none
            else none
          | none => none
      | some (.row L) =>
          match STy.findRow m L s s' with
          | some r =>
            if r.okAt Γ L then
              let t := s'.subst (fillOne m ⟨0, .int⟩ (r.rename (· + m)))
              if _h : Lt3 (pw (ks.take m) s t) b then
                (witsAt (pw (ks.take m) s t) Γ ks s m t).map (· ++ [⟨⟨0, .int⟩, r⟩])
              else none
            else none
          | none => none
      | none => none
  termination_by (b, 1, m)
  decreasing_by
    · exact .right _ (.left _ _ (by omega))
    · exact .left _ _ _h.lex
    · exact .left _ _ _h.lex
end

/-- Choices for the variables `ks` bound in `s'`, read off `s`, if all are determined and valid. Here `s : Γ` and
`s' : ks ++ Γ`. -/
def choose (Γ : KCtx) (ks : List Kind) (s s' : STy) : Option Wits :=
  (witsAt (pw ks s s') Γ ks s ks.length s').map Wits.ofList

/-! ## The checker -/

/-- `λᾱ. β_i ᾱ`, with `n` parameters. -/
def Con.eta (i n : Nat) : Con := ⟨n, .var (i + n) (varArgs (List.range n))⟩

/-- The variables `ks`, as choices for themselves. -/
def Wits.self (ks : List Kind) : Wits where
  ty i := match ks[i]? with
    | some (.ty n) => .eta i n
    | _ => ⟨0, .int⟩
  row i := .var i


def projs (e : Tm) : List Label → Tm
  | [] => e
  | l :: p => projs (.proj e l) p

mutual
  theorem Row.access_size {b : Kind → Nat} {u : Nat} {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → s.wt b u + u ≤ r.wt b u
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · split at h
          · cases h; simp only [Row.wt]; omega
          · have := Row.access_size (b := b) (u := u) h; simp only [Row.wt]; omega
    | .tail t, _, _, h => by
        have := Tail.access_size (b := b) (u := u) (t := t) (by simpa [Row.access] using h)
        simp only [Row.wt]; omega
  theorem Tail.access_size {b : Kind → Nat} {u : Nat} {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → s.wt b u + u ≤ t.wt b u
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h
        have := Row.access_size (b := b) (u := u) hq
        simp only [Tail.wt]; omega
end

/-- From `∃ks. s` to `∃ks'. s'`, with the choices `w` and the coercion `c` from `s`. -/
def packA (ks : List Kind) (s : STy) (ks' : List Kind) (s' : STy) (w : Wits) (c : Tm) : Tm :=
  .lam (ATy.ex ks s).tr (.unpack ks.length (.var 0)
    (.pack (w.trs ks') (.app c (.var 0)) (s'.tr.rename (Fw.liftR ks'.length (· + ks.length)))))

mutual
  def sub (Γ : KCtx) (s t : STy) : Option Tm :=
    match s, t with
    | .var i as, .var j bs => if i = j ∧ as = bs then some (.lam (STy.var i as).tr (.var 0)) else none
    | .mu n b as, .mu m c bs => if n = m ∧ b = c ∧ as = bs then some (.lam (STy.mu n b as).tr (.var 0)) else none
    | .int, .int => some (.lam .int (.var 0))
    | .bool, .bool => some (.lam boolF (.var 0))
    | .typ x, .typ y =>
        match subA Γ x y, subA Γ y x with
        | some _, some _ => some (.lam (STy.typ x).tr (.lam y.tr .rnil))
        | _, _ => none
    | .str r, .str r' => (subR Γ r r').map (.lam r.tr)
    | .sum r, .sum r' =>
        (subV Γ r r').map fun h => .lam (STy.sum r).tr (.case_ (.var 0) h (STy.sum r').tr)
    | .fn ks s₀ x, .fn ks' s' x' =>
        match choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
        | none => none
        | some w =>
          let d := s₀.subst (w.inst ks.length ks'.length)
          let y := x.subst (w.inst ks.length ks'.length)
          if _h : Lt3 (add3 s'.w3 d.w3) (add3 (STy.fn ks s₀ x).w3 (STy.fn ks' s' x').w3) ∧
              Lt3 (add3 y.w3 x'.w3) (add3 (STy.fn ks s₀ x).w3 (STy.fn ks' s' x').w3) then
            match sub (ks' ++ Γ) s' d, subA (ks' ++ Γ) y x' with
            | some cd, some cc => some (.lam (STy.fn ks s₀ x).tr (.tlam ks'.length (.lam s'.tr
                (.app cc (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0)))))))
            | _, _ => none
          else none
    | .pfn ks s₀ t₀, .pfn ks' s' t' =>
        match choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
        | none => none
        | some w =>
          let d := s₀.subst (w.inst ks.length ks'.length)
          let y := t₀.subst (w.inst ks.length ks'.length)
          if _h : Lt3 (add3 s'.w3 d.w3) (add3 (STy.pfn ks s₀ t₀).w3 (STy.pfn ks' s' t').w3) ∧
              Lt3 (add3 y.w3 t'.w3) (add3 (STy.pfn ks s₀ t₀).w3 (STy.pfn ks' s' t').w3) then
            match sub (ks' ++ Γ) s' d, sub (ks' ++ Γ) y t' with
            | some cd, some cc => some (.lam (STy.pfn ks s₀ t₀).tr (.tlam ks'.length (.lam s'.tr
                (.app cc (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0)))))))
            | _, _ => none
          else none
    -- a pure function where an impure one is expected
    | .pfn ks s₀ t₀, .fn ks' s' x' =>
        match choose (ks' ++ Γ) ks s' (s₀.under ks ks') with
        | none => none
        | some w =>
          let d := s₀.subst (w.inst ks.length ks'.length)
          let y := t₀.subst (w.inst ks.length ks'.length)
          if _h : Lt3 (add3 s'.w3 d.w3) (add3 (STy.pfn ks s₀ t₀).w3 (STy.fn ks' s' x').w3) ∧
              Lt3 (add3 (ATy.ex [] y).w3 x'.w3) (add3 (STy.pfn ks s₀ t₀).w3 (STy.fn ks' s' x').w3) then
            match sub (ks' ++ Γ) s' d, subA (ks' ++ Γ) (.ex [] y) x' with
            | some cd, some cc => some (.lam (STy.pfn ks s₀ t₀).tr (.tlam ks'.length (.lam s'.tr
                (.app cc (.pack [] (.app (.tapp (.var 1) (w.trs ks)) (.app cd (.var 0))) y.tr)))))
            | _, _ => none
          else none
    | _, _ => none
  termination_by add3 s.w3 t.w3
  decreasing_by
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, ATy.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, ATy.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, STy.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, STy.wt]; omega)
    · exact _h.1.lex
    · exact _h.2.lex
    · exact _h.1.lex
    · exact _h.2.lex
    · exact _h.1.lex
    · exact _h.2.lex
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
    · have h1 := Row.access_size (b := rowOne) (u := 0) _h
      have h2 := Row.access_size (b := fun _ => 1) (u := 0) _h
      have h3 := Row.access_size (b := fun _ => 0) (u := 1) _h
      exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt, Tail.wt]; omega)
  /-- What turns each alternative of `r` into one of `⟨r'⟩`. -/
  def subV (Γ : KCtx) (r r' : Row) : Option Tm :=
    match r with
    | .nil => some .rnil
    | .cons l s rest =>
        match _h : r'.access l with
        | none => none
        | some (p, t) =>
          match sub Γ s t, subV Γ rest r' with
          | some c, some e => some (.rcons l (.tlam 0 (.lam s.tr (.inj l (.app c (.var 0)) r'.tr))) e)
          | _, _ => none
    | .tail _ => none
  termination_by add3 r.w3 r'.w3
  decreasing_by
    · have h1 := Row.access_size (b := rowOne) (u := 0) _h
      have h2 := Row.access_size (b := fun _ => 1) (u := 0) _h
      have h3 := Row.access_size (b := fun _ => 0) (u := 1) _h
      exact Lt3.lex (by simp only [Lt3, add3, STy.w3, Row.w3, Row.wt]; omega)
    · exact Lt3.lex (by simp only [Lt3, add3, Row.w3, Row.wt]; omega)
  /-- If the hidden types cannot be read off, but both sides are the same type up to the order of fields, each hidden
  type stands for itself. This is needed for functions whose result hides a type that nothing names: such a type is
  not in any signature, but can be part of a rest. -/
  def subA (Γ : KCtx) (x y : ATy) : Option Tm :=
    match x, y with
    | .ex ks s, .ex ks' s' =>
      (match choose (ks ++ Γ) ks' s (s'.under ks' ks) with
      | none => none
      | some w =>
        let t := s'.subst (w.inst ks'.length ks.length)
        if _h : Lt3 (add3 s.w3 t.w3) (add3 (ATy.ex ks s).w3 (ATy.ex ks' s').w3) then
          (sub (ks ++ Γ) s t).map (packA ks s ks' s' w)
        else none) <|>
      (if ks = ks' ∧ s.canon = s'.canon ∧ (Wits.self ks').ok (ks ++ Γ) ks' then
        let t := s'.subst ((Wits.self ks').inst ks'.length ks.length)
        if _h : Lt3 (add3 s.w3 t.w3) (add3 (ATy.ex ks s).w3 (ATy.ex ks' s').w3) then
          (sub (ks ++ Γ) s t).map (packA ks s ks' s' (.self ks'))
        else none
      else none)
  termination_by add3 x.w3 y.w3
  decreasing_by all_goals exact _h.lex
end

end OneML
