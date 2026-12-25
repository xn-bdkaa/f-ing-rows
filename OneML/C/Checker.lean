import OneML.C.Syntax

/-!
# OneML with type constructors: the subtyping checker

As `OneML/Checker.lean`, with two additions.

**Constructors are looked up under pure functions** (`find`). To match

    {list : ∀α. [= α] ⇒ [= σ]}   against   ∃β. {list : ∀α. [= α] ⇒ [= β α]}

the search enters both functions, finds `σ` opposite `β α`, and answers `β := λα. σ`. What it finds may
depend on the types the functions take, and on nothing else they bind: a rest or a constructor parameter in
`σ` makes the search fail. Hidden types are resolved in the order they were declared (`wits`), each with the
earlier ones filled in. What is found is stored in canonical form.

**Termination.** The search and the choice of parameters call each other, on types with choices filled in. Each
such step computes the weight of its new problem and goes on only if that is smaller (`Lt3`); see
`OneML/Weight.lean` for the weight. That well-formed problems are never cut off is a separate statement.
-/

namespace OneML.C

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

/-- The fields of `r` that are neither in `r'` nor excluded by `L`. -/
def Row.leftover (r r' : Row) (L : List Label) : Tail :=
  let fs := r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1)
  match fs, r.rest with
  | [], some j => .var j
  | _, t => .nest (Row.ofFlat fs t)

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

/-- `λ ps. a`, moved out of `d` binders; fails if `a` mentions another of these binders. -/
def abstractOver (ps : List Nat) (d : Nat) (a : STy) : Option Con :=
  let n := ps.length
  let body := a.rename fun v => match ps.idxOf? v with
    | some k => k
    | none => v - d + n
  if body.rename (fun k => if k < n then ps.getD k 0 else k - n + d) = a then some ⟨n, body.canon⟩ else none

/-- Move out of `n` binders, if none of their variables is used. -/
def STy.unshift (n : Nat) (s : STy) : Option STy :=
  let s' := s.rename (· - n)
  if s'.rename (· + n) = s then some s' else none
def ATy.unshift (n : Nat) (x : ATy) : Option ATy :=
  let x' := x.rename (· - n)
  if x'.rename (· + n) = x then some x' else none
def Tail.unshift (n : Nat) (t : Tail) : Option Tail :=
  let t' := t.rename (· - n)
  if t'.rename (· + n) = t then some t' else none
def Con.unshift (n : Nat) (c : Con) : Option Con :=
  let c' := c.rename (· - n)
  if c'.rename (· + n) = c then some c' else none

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
  type parameters of the pure functions entered so far, outermost first, and `d` counts their binders. The
  budget `b` bounds the weight of what is still to be compared. -/
  def find (b : W3) (Γ : KCtx) (i : Nat) (ps : List Nat) (d : Nat) (s s' : STy) : Option Con :=
    match s' with
    | .typ (.ex [] (.var j as)) =>
        match s with
        | .typ (.ex [] a) => if j = i ∧ as = varArgs ps then abstractOver ps d a else none
        | _ => none
    | .str r' =>
        match s with
        | .str r => findR b Γ i ps d r r'
        | _ => none
    | .pfn ks' s₂ t₂ =>
        match s with
        | .pfn ks s₁ t₁ =>
            if _h : Lt3 (add3 s₂.w3 s₁.w3) b then
              match wits (add3 s₂.w3 s₁.w3) (ks' ++ Γ) ks s₂ s₁ with
              | some w =>
                let t := t₁.subst (w.inst ks.length ks'.length)
                let n := ks'.length
                if _h : Lt3 (add3 t.w3 t₂.w3) b then
                  find (add3 t.w3 t₂.w3) (ks' ++ Γ) (i + n) (ps.map (· + n) ++ params ks') (d + n) t t₂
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
  def findR (b : W3) (Γ : KCtx) (i : Nat) (ps : List Nat) (d : Nat) (r r' : Row) : Option Con :=
    match r' with
    | .nil => none
    | .cons l s' rest =>
        (match r.access l with
          | some (_, s) => find b Γ i ps d s s'
          | none => none) <|> findR b Γ i ps d r rest
    | .tail (.var _) => none
    | .tail (.nest r'') => findR b Γ i ps d r r''
  termination_by (b, 0, sizeOf r')
  decreasing_by
    · exact .right _ (.right _ (by simp; omega))
    · exact .right _ (.right _ (by simp; omega))
    · exact .right _ (.right _ (by simp; omega))
  /-- The choices for `ks`, outermost first: `s'` is under the first `m` of them, the others are filled in. -/
  def witsAt (b : W3) (Γ : KCtx) (ks : List Kind) (s : STy) (m : Nat) (s' : STy) : Option (List Choice) :=
    match m with
    | 0 => some []
    | m + 1 =>
      let Γ' := ks.take (m + 1) ++ Γ
      let s₀ := s.rename (· + (m + 1))
      match ks[m]? with
      | some (.ty _) =>
          match (find b Γ' m [] 0 s₀ s').bind (Con.unshift (m + 1)) with
          | some c =>
            (witsAt b Γ ks s m (s'.subst (fillOne m (c.rename (· + m)) (.nest .nil)))).map
              (· ++ [⟨c, .nest .nil⟩])
          | none => none
      | some (.row L) =>
          match (STy.findRow m L s₀ s').bind (Tail.unshift (m + 1)) with
          | some t =>
            (witsAt b Γ ks s m (s'.subst (fillOne m ⟨0, .int⟩ (t.rename (· + m))))).map
              (· ++ [⟨⟨0, .int⟩, t⟩])
          | none => none
      | none => none
  termination_by (b, 1, m)
  decreasing_by
    · exact .right _ (.left _ _ (by omega))
    · exact .right _ (.right _ (by omega))
    · exact .right _ (.right _ (by omega))
  /-- The choices for the variables `ks` bound on the right, if all are determined and valid. -/
  def wits (b : W3) (Γ : KCtx) (ks : List Kind) (s s' : STy) : Option Wits :=
    match witsAt b Γ ks s ks.length s' with
    | some cs => let w := Wits.ofList cs; if w.ok Γ ks then some w else none
    | none => none
  termination_by (b, 2, 0)
  decreasing_by exact .right _ (.left _ _ (by omega))
end

/-- Choices for `ks` in `s'`, read off `s`. -/
def choose (Γ : KCtx) (ks : List Kind) (s s' : STy) : Option Wits := wits (add3 s.w3 s'.w3) Γ ks s s'

/-! ## The checker -/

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

mutual
  def sub (Γ : KCtx) (s t : STy) : Option Tm :=
    match s, t with
    | .var i as, .var j bs => if i = j ∧ as = bs then some (.lam (STy.var i as).tr (.var 0)) else none
    | .int, .int => some (.lam .int (.var 0))
    | .bool, .bool => some (.lam boolF (.var 0))
    | .typ x, .typ y =>
        match subA Γ x y, subA Γ y x with
        | some _, some _ => some (.lam (STy.typ x).tr (.lam y.tr .rnil))
        | _, _ => none
    | .str r, .str r' => (subR Γ r r').map (.lam r.tr)
    | .fn ks s₀ x, .fn ks' s' x' =>
        match choose (ks' ++ Γ) ks s' s₀ with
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
        match choose (ks' ++ Γ) ks s' s₀ with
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
        match choose (ks' ++ Γ) ks s' s₀ with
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
  def subA (Γ : KCtx) (x y : ATy) : Option Tm :=
    match x, y with
    | .ex ks s, .ex ks' s' =>
      match choose (ks ++ Γ) ks' s s' with
      | none => none
      | some w =>
        let t := s'.subst (w.inst ks'.length ks.length)
        if _h : Lt3 (add3 s.w3 t.w3) (add3 (ATy.ex ks s).w3 (ATy.ex ks' s').w3) then
          match sub (ks ++ Γ) s t with
          | some c => some (.lam (ATy.ex ks s).tr (.unpack ks.length (.var 0)
              (.pack (w.trs ks') (.app c (.var 0)) (s'.tr.rename (Fw.liftR ks'.length (· + ks.length))))))
          | none => none
        else none
  termination_by add3 x.w3 y.w3
  decreasing_by exact _h.lex
end

end OneML.C
