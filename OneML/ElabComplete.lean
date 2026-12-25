import OneML.RestFree

/-!
# OneML: without rests, the elaborator accepts whatever the rules allow

`elabE_complete`: if the rules give a program a type, the elaborator accepts it, with the same type up to
the order of fields. The programs are those of `Exp.Plain`: no rests. Every type written in a program is
explicit; the restriction on `(= E)` is needed for that.
-/

namespace OneML

open RowModules (Label Tm)

/-! ## The programs -/

mutual
  def Ty.Plain : Ty → Prop
    | .path e => e.Plain
    | .int | .bool | .type => True
    | .rcd Ds => Ds.Plain
    | .open_ _ _ | .openAs _ _ _ => False
    | .fn _ T U => T.Plain ∧ U.Plain
    | .eqTy T => T.Plain
    | .eqAnn e T => e.Plain ∧ T.Plain
  def Decs.Plain : Decs → Prop
    | .nil => True
    | .field _ T Ds => T.Plain ∧ Ds.Plain
    | .incl T Ds => T.Plain ∧ Ds.Plain
  def Exp.Plain : Exp → Prop
    | .var _ | .lit _ | .true | .false | .app _ _ => True
    | .ite _ e₁ e₂ T => e₁.Plain ∧ e₂.Plain ∧ T.Plain
    | .ty T => T.Plain
    | .rcd Bs => Bs.Plain
    | .dot e _ => e.Plain
    | .fn _ T e => T.Plain ∧ e.Plain
    | .seal _ T => T.Plain
  def Binds.Plain : Binds → Prop
    | .nil => True
    | .field _ e Bs => e.Plain ∧ Bs.Plain
    | .incl e Bs => e.Plain ∧ Bs.Plain
end

/-! ## Moving into and out of binders -/

theorem ren_valid (ks : List Kind) (Γ : KCtx) : (Subst.ren (· + ks.length)).Valid Γ (ks ++ Γ) where
  ty i hi := ⟨rfl, by simp only [Subst.ren, STy.WK]; rw [getElem?_append_add]; exact hi, trivial⟩
  row i L hi := Tail.var_fits (by rw [getElem?_append_add]; exact hi)

theorem STy.Expl.shift {Γ : KCtx} (ks : List Kind) {s : STy} (h : s.Expl) (hk : s.WK Γ) :
    (s.rename (· + ks.length)).Expl := by rw [STy.rename_eq]; exact h.subst (ren_valid ks Γ) hk
theorem STy.Given.shift {Γ : KCtx} (ks : List Kind) {s : STy} (h : s.Given) (hk : s.WK Γ) :
    (s.rename (· + ks.length)).Given := by rw [STy.rename_eq]; exact h.subst (ren_valid ks Γ) hk

theorem STy.at_rename_eq (f : Nat → Nat) : ∀ (p : List Label) (s : STy),
    (s.rename f).at p = (s.at p).map (·.rename f)
  | [], _ => rfl
  | l :: p, s => by
      cases s <;> simp only [STy.rename, STy.at, Option.map_none]
      rename_i r
      rw [Row.look_rename]
      cases r.look l with
      | none => rfl
      | some c => exact STy.at_rename_eq f p c

theorem Roots.of_rename {ks : List Kind} {s : STy} {f : Nat → Nat}
    (h : Roots ks (s.rename (liftRen ks.length f))) : Roots ks s := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨p, hp⟩ := h.2 i hi
  rw [STy.at_rename_eq, Option.map_eq_some_iff] at hp
  obtain ⟨u, hu, e⟩ := hp
  refine ⟨p, ?_⟩
  rw [hu]
  cases u with
  | typ x =>
    obtain ⟨ks', c⟩ := x
    simp only [STy.rename, ATy.rename, STy.typ.injEq, ATy.ex.injEq] at e
    obtain ⟨rfl, e⟩ := e
    cases c with
    | var j =>
      simp only [STy.rename, liftRen, List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero, Nat.add_zero,
        STy.var.injEq] at e
      by_cases hj : j < ks.length
      · simp only [hj, ite_true] at e; rw [e]
      · simp only [hj, ite_false] at e; omega
    | _ => simp [STy.rename] at e
  | _ => simp [STy.rename] at e

mutual
  theorem STy.Expl.of_rename : ∀ {s : STy} {f : Nat → Nat}, (s.rename f).Expl → s.Expl
    | .var _, _, _ | .int, _, _ | .bool, _, _ => trivial
    | .typ x, _, h => ATy.Expl.of_rename (x := x) h
    | .str r, _, h => Row.Expl.of_rename (r := r) h
    | .fn _ s x, _, h => ⟨h.1.of_rename, STy.Expl.of_rename (s := s) h.2.1, ATy.Expl.of_rename (x := x) h.2.2⟩
  theorem ATy.Expl.of_rename : ∀ {x : ATy} {f : Nat → Nat}, (x.rename f).Expl → x.Expl
    | .ex _ s, _, h => ⟨h.1.of_rename, STy.Expl.of_rename (s := s) h.2⟩
  theorem Row.Expl.of_rename : ∀ {r : Row} {f : Nat → Nat}, (r.rename f).Expl → r.Expl
    | .nil, _, _ => trivial
    | .cons _ s r, _, h => ⟨STy.Expl.of_rename (s := s) h.1, Row.Expl.of_rename (r := r) h.2⟩
    | .tail t, _, h => Tail.Expl.of_rename (t := t) h
  theorem Tail.Expl.of_rename : ∀ {t : Tail} {f : Nat → Nat}, (t.rename f).Expl → t.Expl
    | .var _, _, h => h.elim
    | .nest r, _, h => Row.Expl.of_rename (r := r) h
end

mutual
  theorem STy.Given.of_rename : ∀ {s : STy} {f : Nat → Nat}, (s.rename f).Given → s.Given
    | .var _, _, _ | .int, _, _ | .bool, _, _ => trivial
    | .typ x, _, h => ATy.Expl.of_rename (x := x) h
    | .str r, _, h => Row.Given.of_rename (r := r) h
    | .fn _ s x, _, h => ⟨h.1.of_rename, STy.Expl.of_rename (s := s) h.2.1, ATy.Given.of_rename (x := x) h.2.2⟩
  theorem ATy.Given.of_rename : ∀ {x : ATy} {f : Nat → Nat}, (x.rename f).Given → x.Given
    | .ex _ s, _, h => ⟨h.1, STy.Given.of_rename (s := s) h.2⟩
  theorem Row.Given.of_rename : ∀ {r : Row} {f : Nat → Nat}, (r.rename f).Given → r.Given
    | .nil, _, _ => trivial
    | .cons _ s r, _, h => ⟨STy.Given.of_rename (s := s) h.1, Row.Given.of_rename (r := r) h.2⟩
    | .tail t, _, h => Tail.Given.of_rename (t := t) h
  theorem Tail.Given.of_rename : ∀ {t : Tail} {f : Nat → Nat}, (t.rename f).Given → t.Given
    | .var _, _, h => h.elim
    | .nest r, _, h => Row.Given.of_rename (r := r) h
end

theorem STy.unshift_some {n : Nat} {s s' : STy} (h : s.unshift n = some s') : s'.rename (· + n) = s := by
  simp only [STy.unshift] at h
  split at h
  · rename_i e; cases h; exact e
  · cases h
theorem ATy.unshift_some {n : Nat} {s s' : ATy} (h : s.unshift n = some s') : s'.rename (· + n) = s := by
  simp only [ATy.unshift] at h
  split at h
  · rename_i e; cases h; exact e
  · cases h

mutual
  theorem Row.rename_fixed (f : Nat → Nat) : ∀ r : Row, (∀ g ∈ r.fields, g.2.rename f = g.2) →
      (∀ j, r.rest = some j → f j = j) → r.rename f = r
    | .nil, _, _ => rfl
    | .cons l s r, h, h' => by
        simp only [Row.rename, h (l, s) (List.mem_cons_self ..),
          Row.rename_fixed f r (fun g hg => h g (List.mem_cons_of_mem _ hg)) h']
    | .tail t, h, h' => by simp only [Row.rename, Tail.rename_fixed f t h h']
  theorem Tail.rename_fixed (f : Nat → Nat) : ∀ t : Tail, (∀ g ∈ t.fields, g.2.rename f = g.2) →
      (∀ j, t.rest = some j → f j = j) → t.rename f = t
    | .var j, _, h' => by simp only [Tail.rename, h' j rfl]
    | .nest r, h, h' => by simp only [Tail.rename, Row.rename_fixed f r h h']
end

mutual
  /-- What a renaming leaves alone, it leaves alone in every equivalent type. -/
  theorem Eqv.fixed : ∀ {s t : STy} {Γ : KCtx} {f : Nat → Nat}, Eqv s t → t.WF Γ → s.rename f = s →
      t.rename f = t
    | _, _, _, _, .var, _, h => h
    | _, _, _, _, .int, _, _ => rfl
    | _, _, _, _, .bool, _, _ => rfl
    | _, _, _, _, .typ e, ht, h => by
        simp only [STy.rename, STy.typ.injEq] at h ⊢; exact e.fixed ht h
    | _, _, _, f, .str (r := r) (r' := r') h₁ h₂ h₃, ht, h => by
        simp only [STy.rename, STy.str.injEq] at h ⊢
        refine Row.rename_fixed f r' (fun g hg => ?_) (fun j hj => ?_)
        · have hl := ht.1.look hg
          obtain ⟨c, hc⟩ := look_partner (fun l => (h₂ l).symm) hl
          have : (r.rename f).look g.1 = some (c.rename f) := by rw [Row.look_rename, hc]; rfl
          rw [h, hc] at this
          exact (h₃ _ _ _ hc hl).fixed ((Row.wf_iff _ r').mp ht.2 g hg) (Option.some.inj this).symm
        · have : (r.rename f).rest = some (f j) := by rw [Row.rename_rest, h₁, hj]; rfl
          rw [h, h₁, hj] at this; exact (Option.some.inj this).symm
    | _, _, _, _, .fn e e', ht, h => by
        simp only [STy.rename, STy.fn.injEq, true_and] at h ⊢
        exact ⟨e.fixed ht.1 h.1, e'.fixed ht.2 h.2⟩
  theorem EqvA.fixed : ∀ {x y : ATy} {Γ : KCtx} {f : Nat → Nat}, EqvA x y → y.WF Γ → x.rename f = x →
      y.rename f = y
    | _, _, _, _, .ex e, ht, h => by
        simp only [ATy.rename, ATy.ex.injEq, true_and] at h ⊢; exact e.fixed ht h
end

theorem ATy.rename_rename (f g : Nat → Nat) (x : ATy) :
    (x.rename f).rename g = x.rename fun i => g (f i) := by
  obtain ⟨ks, s⟩ := x
  simp only [ATy.rename, STy.rename_rename]
  congr 2
  funext i; simp only [liftRen]
  by_cases h : i < ks.length
  · simp [h]
  · simp [h, show ¬ (f (i - ks.length) + ks.length < ks.length) by omega]

theorem STy.unshift_eqv {Γ : KCtx} {n : Nat} {s s₁ s' : STy} (e : Eqv s s₁) (h₁ : s₁.WF Γ)
    (h : s.unshift n = some s') : ∃ s₁', s₁.unshift n = some s₁' ∧ Eqv s' s₁' := by
  simp only [STy.unshift] at h ⊢
  split at h
  · rename_i hf
    cases h
    rw [STy.rename_rename] at hf
    have := e.fixed h₁ hf
    rw [STy.rename_rename, ite_eq_left this]
    exact ⟨_, rfl, e.rename _⟩
  · cases h
theorem ATy.unshift_eqv {Γ : KCtx} {n : Nat} {s s₁ s' : ATy} (e : EqvA s s₁) (h₁ : s₁.WF Γ)
    (h : s.unshift n = some s') : ∃ s₁', s₁.unshift n = some s₁' ∧ EqvA s' s₁' := by
  simp only [ATy.unshift] at h ⊢
  split at h
  · rename_i hf
    cases h
    rw [ATy.rename_rename] at hf
    have := e.fixed h₁ hf
    rw [ATy.rename_rename, ite_eq_left this]
    exact ⟨_, rfl, e.rename _⟩
  · cases h

/-! ## Contexts up to the order of fields -/

inductive EnvEqv : List Entry → List Entry → Prop
  | nil : EnvEqv [] []
  | cons {n s s₁ E E₁} : Eqv s s₁ → EnvEqv E E₁ → EnvEqv (⟨n, s⟩ :: E) (⟨n, s₁⟩ :: E₁)

theorem EnvEqv.refl : ∀ E : List Entry, EnvEqv E E
  | [] => .nil
  | ⟨_, s⟩ :: E => .cons (.refl s) (.refl E)

theorem EnvEqv.shift (n : Nat) {E E₁ : List Entry} (h : EnvEqv E E₁) :
    EnvEqv (E.map fun e => { e with sig := e.sig.rename (· + n) })
      (E₁.map fun e => { e with sig := e.sig.rename (· + n) }) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.rename _) ih

theorem find_eqv (x : String) {E E₁ : List Entry} (h : EnvEqv E E₁) : ∀ {k : Nat} {s : STy} {t : Tm},
    findVar x E k = some (s, t) → ∃ s₁ t₁, findVar x E₁ k = some (s₁, t₁) ∧ Eqv s s₁ := by
  induction h with
  | nil => intro k s t h; simp [findVar] at h
  | @cons n s₀ s₁ E E₁ e _ ih =>
    intro k s t h
    simp only [findVar] at h ⊢
    cases n with
    | some y =>
      dsimp only at h ⊢
      split at h
      · rename_i hy; cases h; simp only [hy, ite_true]; exact ⟨_, _, rfl, e⟩
      · rename_i hy; simp only [hy, ite_false]; exact ih h
    | none =>
      cases e with
      | str h₁ h₂ h₃ =>
        rename_i r r'
        dsimp only at h ⊢
        cases ha : r.access x with
        | some a =>
          obtain ⟨p, c⟩ := a
          rw [ha] at h; cases h
          have hl : r.look x = some s := by simp [Row.look, ha]
          obtain ⟨c', hc'⟩ := look_partner h₂ hl
          obtain ⟨q, hq⟩ := Row.look_some hc'
          rw [hq]; exact ⟨_, _, rfl, h₃ x _ _ hl hc'⟩
        | none =>
          rw [ha] at h
          have : r'.access x = none := by
            have := h₂ x
            simp only [Row.look, ha, Option.map_none, Option.isSome_none, Option.isSome_map] at this
            exact Option.not_isSome_iff_eq_none.mp (by rw [← this]; exact Bool.false_ne_true)
          rw [this]; exact ih h
      | _ => exact ih h

/-- Types in a context: well-formed, and with everything on the left explicit. -/
def Ctx.Good (C : Ctx) : Prop := ∀ e ∈ C.env, e.sig.Fine C.kinds ∧ e.sig.Given

theorem Ctx.Good.fine {C : Ctx} (h : C.Good) : C.Fine := fun e he => (h e he).1

theorem Ctx.Good.bind {C : Ctx} (h : C.Good) (ks : List Kind) : (C.bind ks).Good := by
  intro e he
  simp only [Ctx.bind, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact ⟨(h e' he').1.shift ks, (h e' he').2.shift ks (h e' he').1.1⟩

theorem Ctx.Good.push {C : Ctx} (h : C.Good) (x : Option String) {s : STy} (hs : s.Fine C.kinds)
    (hg : s.Given) : (C.push x s).Good := by
  intro e he
  simp only [Ctx.push, List.mem_cons] at he
  rcases he with rfl | he
  · exact ⟨hs, hg⟩
  · exact h e he

theorem find_good {C : Ctx} {x : String} {s : STy} (hC : C.Good) (h : C.Has x s) :
    s.Fine C.kinds ∧ s.Given := by
  obtain ⟨t, h⟩ := h
  refine ⟨find_fine hC.fine h, ?_⟩
  have : ∀ (E : List Entry) (k : Nat) (t : Tm), (∀ e ∈ E, e.sig.Given) → findVar x E k = some (s, t) →
      s.Given := by
    intro E
    induction E with
    | nil => intro k t _ h; simp [findVar] at h
    | cons e E ih =>
      intro k t hE h
      have he := hE e (List.mem_cons_self ..)
      have hrec := ih (k + 1) t fun e' h => hE e' (List.mem_cons_of_mem _ h)
      simp only [findVar] at h
      split at h
      · split at h
        · cases h; exact he
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i p c hac
            cases h; rw [hr] at he
            exact Row.Given.look (r := r) (l := x) he (by simp [Row.look, hac])
          · exact hrec h
        · exact hrec h
  exact this C.env 0 t (fun e he => (hC e he).2) h

/-! ## Sequences of fields -/

theorem seqRow_inv {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h : seqRow Γ ovr r₁ r₂ = some r) :
    restLabel ∉ r₁.labels ∧ restLabel ∉ r₂.labels ∧
      r.fields = r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields ∧
      (ovr = false → ∀ l ∈ r₁.labels, l ∉ r₂.labels) := by
  simp only [seqRow] at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    have hb : restLabel ∉ r₁.labels ++ r₂.labels := by simpa using hc.2
    rw [List.mem_append, not_or] at hb
    refine ⟨hb.1, hb.2, ?_, fun ho l hl => ?_⟩
    · split at h
      · cases h; exact Row.ofFlat_fields _ _
      · split at h
        · cases h; exact Row.ofFlat_fields _ _
        · cases h
      · split at h
        · cases h; exact Row.ofFlat_fields _ _
        · cases h
      · cases h
    · have hc := hc.1
      simp only [ho, Bool.false_or, decide_eq_true_eq] at hc
      rw [List.length_filter_eq_length_iff] at hc
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hl
      simpa using hc f hf
  · cases h

theorem Row.Pre.ok {Γ : KCtx} {r : Row} (h : r.Pre Γ) (hn : restLabel ∉ r.labels) : r.Ok Γ := ⟨h.1, hn, h.2⟩

/-- A field of `{r₁; r₂}` is `r₂`'s if it has one, else `r₁`'s. -/
theorem seqRow_look {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (p₁ : r₁.Pre Γ) (w₁ : r₁.WF Γ) (p₂ : r₂.Pre Γ)
    (w₂ : r₂.WF Γ) (h : seqRow Γ ovr r₁ r₂ = some r) (l : Label) :
    r.look l = match r₂.look l with | some c => some c | none => r₁.look l := by
  obtain ⟨n₁, n₂, hf, -⟩ := seqRow_inv h
  have o₁ := p₁.ok n₁
  have o₂ := p₂.ok n₂
  have o := (seqRow_wf p₁ w₁ p₂ w₂ h).1
  cases h₂ : r₂.look l with
  | some c => exact o.look (by rw [hf]; exact List.mem_append_right _ (Row.look_mem h₂))
  | none =>
    dsimp only
    have hn := o₂.look_none.mp h₂
    cases h₁ : r₁.look l with
    | some c =>
      refine o.look ?_
      rw [hf]
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨Row.look_mem h₁, by simpa using hn⟩)
    | none =>
      rw [o.look_none]
      intro hl
      obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hl
      rw [hf, List.mem_append, List.mem_filter] at hm
      rcases hm with hm | hm
      · exact o₁.look_none.mp h₁ (List.mem_map_of_mem hm.1)
      · exact hn (List.mem_map_of_mem hm)

theorem seqRow_rest {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (e₁ : r₁.rest = none) (e₂ : r₂.rest = none)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.rest = none := by
  simp only [seqRow, e₁, e₂] at h
  split at h
  · cases h; exact Row.ofFlat_rest _ _
  · cases h

theorem seqRow_some {Γ : KCtx} {ovr : Bool} {r₁ r₂ : Row} (e₁ : r₁.rest = none) (e₂ : r₂.rest = none)
    (n₁ : restLabel ∉ r₁.labels) (n₂ : restLabel ∉ r₂.labels)
    (h : ovr = false → ∀ l ∈ r₁.labels, l ∉ r₂.labels) : ∃ r, seqRow Γ ovr r₁ r₂ = some r := by
  simp only [seqRow, e₁, e₂]
  refine ⟨_, ite_eq_left ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨?_, by simp [n₁, n₂]⟩
  cases ovr with
  | true => rfl
  | false =>
    simp only [Bool.false_or, decide_eq_true_eq]
    rw [List.length_filter_eq_length_iff]
    intro f hf
    simpa using h rfl f.1 (List.mem_map_of_mem hf)

/-- Two rows with the same labels and equivalent fields. -/
structure Row.Same (r r' : Row) : Prop where
  rest : r.rest = none
  rest' : r'.rest = none
  labels : ∀ l, l ∈ r.labels ↔ l ∈ r'.labels
  some : ∀ l, (r.look l).isSome = (r'.look l).isSome
  eqv : ∀ l c c', r.look l = Option.some c → r'.look l = Option.some c' → Eqv c c'

theorem Eqv.same {Γ : KCtx} {r r' : Row} (e : Eqv (.str r) (.str r')) (hr : r.rest = none) (h : r.Ok Γ)
    (h' : r'.Ok Γ) : r.Same r' := by
  cases e with
  | str h₁ h₂ h₃ => exact ⟨hr, h₁ ▸ hr, labels_eqv h h' h₂, h₂, h₃⟩

theorem Row.Same.one {l : Label} {s s' : STy} (e : Eqv s s') : (Row.cons l s .nil).Same (.cons l s' .nil) where
  rest := rfl
  rest' := rfl
  labels k := by simp [Row.labels, Row.fields]
  some k := by simp only [Row.look, Row.access]; split <;> (try split) <;> rfl
  eqv k c c' h h' := by
    simp only [Row.look, Row.access] at h h'
    split at h
    · cases h
    · rename_i hk
      simp only [hk, ite_false] at h'
      split at h
      · rename_i hk'; simp only [hk', ite_true] at h'; cases h; cases h'; exact e
      · cases h

theorem Row.Same.rename {r r' : Row} (f : Nat → Nat) (h : r.Same r') : (r.rename f).Same (r'.rename f) where
  rest := by rw [Row.rename_rest, h.rest]; rfl
  rest' := by rw [Row.rename_rest, h.rest']; rfl
  labels l := by rw [Row.rename_labels, Row.rename_labels]; exact h.labels l
  some l := by rw [Row.look_rename, Row.look_rename, Option.isSome_map, Option.isSome_map]; exact h.some l
  eqv l c c' hc hc' := by
    rw [Row.look_rename, Option.map_eq_some_iff] at hc hc'
    obtain ⟨d, hd, rfl⟩ := hc; obtain ⟨d', hd', rfl⟩ := hc'
    exact (h.eqv l d d' hd hd').rename f

theorem seqRow_eqv {Γ : KCtx} {ovr : Bool} {r₁ r₂ r s₁ s₂ : Row} (p₁ : r₁.Pre Γ) (w₁ : r₁.WF Γ)
    (p₂ : r₂.Pre Γ) (w₂ : r₂.WF Γ) (q₁ : s₁.Pre Γ) (v₁ : s₁.WF Γ) (q₂ : s₂.Pre Γ) (v₂ : s₂.WF Γ)
    (e₁ : r₁.Same s₁) (e₂ : r₂.Same s₂) (h : seqRow Γ ovr r₁ r₂ = some r) :
    ∃ s, seqRow Γ ovr s₁ s₂ = some s ∧ Eqv (.str r) (.str s) := by
  obtain ⟨n₁, n₂, -, hd⟩ := seqRow_inv h
  obtain ⟨s, hs⟩ := seqRow_some (Γ := Γ) (ovr := ovr) e₁.rest' e₂.rest' (fun h => n₁ ((e₁.labels _).mpr h))
    (fun h => n₂ ((e₂.labels _).mpr h))
    (fun ho l hl hl' => hd ho l ((e₁.labels l).mpr hl) ((e₂.labels l).mpr hl'))
  refine ⟨s, hs, .str ?_ (fun l => ?_) (fun l c c' hc hc' => ?_)⟩
  · rw [seqRow_rest e₁.rest e₂.rest h, seqRow_rest e₁.rest' e₂.rest' hs]
  · rw [seqRow_look p₁ w₁ p₂ w₂ h, seqRow_look q₁ v₁ q₂ v₂ hs]
    have := e₂.some l
    cases a : r₂.look l <;> cases b : s₂.look l <;> simp only [a, b] at this ⊢
    · exact e₁.some l
    · cases this
    · cases this
    · rfl
  · rw [seqRow_look p₁ w₁ p₂ w₂ h] at hc
    rw [seqRow_look q₁ v₁ q₂ v₂ hs] at hc'
    have := e₂.some l
    cases a : r₂.look l <;> cases b : s₂.look l <;> simp only [a, b] at this hc hc'
    · exact e₁.eqv l c c' hc hc'
    · cases this
    · cases this
    · cases hc; cases hc'; exact e₂.eqv l _ _ a b

/-- The record of a sequence can be built from its two parts. -/
theorem buildRow_some {srcs : List (Tm × Row)} : ∀ (r : Row), r.rest = none →
    (∀ f ∈ r.fields, ∃ src ∈ srcs, src.2.look f.1 = some f.2) → (∀ t, r ≠ .tail t) →
      (∃ fs, r = Row.ofFlat fs none) → ∃ e, buildRow srcs r = some e
  | .nil, _, _, _, _ => ⟨_, rfl⟩
  | .tail t, _, _, h, _ => absurd rfl (h t)
  | .cons l s r, hr, h, _, ⟨fs, hfs⟩ => by
      obtain ⟨gs, rfl⟩ : ∃ gs, r = Row.ofFlat gs none := by
        cases fs with
        | nil => cases hfs
        | cons f fs => obtain ⟨k, u⟩ := f; simp only [Row.ofFlat, Row.cons.injEq] at hfs; exact ⟨fs, hfs.2.2⟩
      have hne : ∀ t, Row.ofFlat gs none ≠ .tail t := by
        intro t; cases gs with
        | nil => simp [Row.ofFlat]
        | cons f fs => obtain ⟨k, u⟩ := f; simp [Row.ofFlat]
      obtain ⟨e', he'⟩ := buildRow_some (srcs := srcs) (Row.ofFlat gs none) hr
        (fun f hf => h f (List.mem_cons_of_mem _ hf)) hne ⟨gs, rfl⟩
      obtain ⟨src, hm, hl⟩ := h (l, s) (List.mem_cons_self ..)
      obtain ⟨p, hp⟩ := Row.look_some hl
      apply Option.isSome_iff_exists.mp
      simp only [buildRow]
      have : (srcs.findSome? fun (e, r) => match r.access l with
          | some (p, s') => if s' = s then some (projs e p) else none
          | none => none).isSome := by
        rw [List.findSome?_isSome_iff]
        refine ⟨src, hm, ?_⟩
        dsimp only at hp ⊢
        rw [hp]; simp
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp this
      split
      · rfl
      · rename_i hn; exact (hn _ _ he he').elim

theorem seqRow_flat {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (e₁ : r₁.rest = none) (e₂ : r₂.rest = none)
    (h : seqRow Γ ovr r₁ r₂ = some r) : ∃ fs, r = Row.ofFlat fs none := by
  simp only [seqRow, e₁, e₂] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem seqBs_some {C : Ctx} {ks ks₂ : List Kind} {r r₂ r' : Row} {mk : Tm → Tm} {t t₂ : Tm}
    (p : r.Pre (ks ++ C.kinds)) (w : r.WF (ks ++ C.kinds)) (e : r.rest = none)
    (h₂ : (STy.str r₂).WF (ks₂ ++ (ks ++ C.kinds))) (e₂ : r₂.rest = none)
    (h : seqRow (ks₂ ++ ks ++ C.kinds) true (r.rename (· + ks₂.length)) r₂ = some r') :
    ∃ b, seqBs C ks r mk t (some (.ex ks₂ (.str r₂), t₂)) = some (.ex (ks₂ ++ ks) (.str r'), b) := by
  have e' : (r.rename (· + ks₂.length)).rest = none := by rw [Row.rename_rest, e]; rfl
  have hl := h
  rw [List.append_assoc] at hl
  have look := seqRow_look (p.shift ks₂) (Row.wf_rename r (shift_kinds ks₂ _) w) h₂.1.pre h₂.2 hl
  have ok := (seqRow_wf (p.shift ks₂) (Row.wf_rename r (shift_kinds ks₂ _) w) h₂.1.pre h₂.2 hl).1
  obtain ⟨fs, hfs⟩ := seqRow_flat e' e₂ h
  obtain ⟨b, hb⟩ := buildRow_some (srcs := [(.var 0, r₂), (mk (.var 1), r.rename (· + ks₂.length))]) r'
    (seqRow_rest e' e₂ h) (fun f hf => by
      have := ok.look hf
      rw [look] at this
      cases hc : r₂.look f.1 with
      | some c => rw [hc] at this; exact ⟨_, List.mem_cons_self .., by rw [hc]; exact this⟩
      | none => rw [hc] at this; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), this⟩)
    (fun t ht => by
      subst hfs; cases fs with
      | nil => cases ht
      | cons f fs => obtain ⟨k, u⟩ := f; cases ht) ⟨fs, hfs⟩
  exact ⟨_, by simp only [seqBs, h, hb]; rfl⟩

/-! ## Results of sequences are explicit -/

theorem seqRow_expl {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h₁ : r₁.Expl) (h₂ : r₂.Expl)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.Expl := by
  obtain ⟨-, -, hf, -⟩ := seqRow_inv h
  refine (Row.expl_iff r).mpr ⟨fun f hm => ?_,
    seqRow_rest ((Row.expl_iff r₁).mp h₁).2 ((Row.expl_iff r₂).mp h₂).2 h⟩
  rw [hf, List.mem_append, List.mem_filter] at hm
  exact hm.elim (fun h => ((Row.expl_iff r₁).mp h₁).1 f h.1) (((Row.expl_iff r₂).mp h₂).1 f)

theorem seqRow_given {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h₁ : r₁.Given) (h₂ : r₂.Given)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.Given := by
  obtain ⟨-, -, hf, -⟩ := seqRow_inv h
  refine (Row.given_iff r).mpr ⟨fun f hm => ?_,
    seqRow_rest ((Row.given_iff r₁).mp h₁).2 ((Row.given_iff r₂).mp h₂).2 h⟩
  rw [hf, List.mem_append, List.mem_filter] at hm
  exact hm.elim (fun h => ((Row.given_iff r₁).mp h₁).1 f h.1) (((Row.given_iff r₂).mp h₂).1 f)

/-- The binders of declarations are components of them, also after more declarations. -/
theorem seqRow_roots {Γ : KCtx} {ks k : List Kind} {r r₂ r' : Row} (hr : Roots ks (.str r))
    (hk : ∀ x ∈ k, x = .ty) (h₂ : ∀ i, i < k.length → (STy.str r₂).Root i)
    (p₁ : (r.rename (· + k.length)).Pre Γ) (w₁ : (r.rename (· + k.length)).WF Γ) (p₂ : r₂.Pre Γ) (w₂ : r₂.WF Γ)
    (h : seqRow Γ false (r.rename (· + k.length)) r₂ = some r') : Roots (k ++ ks) (.str r') := by
  have look := seqRow_look p₁ w₁ p₂ w₂ h
  obtain ⟨n₁, n₂, -, hd⟩ := seqRow_inv h
  have hd := hd rfl
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (hk x) (hr.1 x), fun i hi => ?_⟩
  by_cases hlt : i < k.length
  · obtain ⟨p, hp⟩ := h₂ i hlt
    cases p with
    | nil => simp [STy.at] at hp
    | cons l p =>
      simp only [STy.at, Option.bind_eq_some_iff] at hp
      obtain ⟨c, hc, hp⟩ := hp
      exact ⟨l :: p, by simp only [STy.at, look, hc, Option.bind_some, hp]⟩
  · obtain ⟨p, hp⟩ := hr.2 (i - k.length) (by simp at hi; omega)
    have hp' : (STy.str (r.rename (· + k.length))).at p = some (tyIs (.var i)) := by
      have := STy.at_rename (· + k.length) hp
      simp only [STy.rename, ATy.rename, liftRen, List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero,
        Nat.add_zero, show i - k.length + k.length = i by omega] at this
      exact this
    cases p with
    | nil => simp [STy.at] at hp'
    | cons l p =>
      simp only [STy.at, Option.bind_eq_some_iff] at hp'
      obtain ⟨c, hc, hp'⟩ := hp'
      have : r₂.look l = none := (p₂.ok n₂).look_none.mpr (hd l (List.mem_map_of_mem (Row.look_mem hc)))
      exact ⟨l :: p, by simp only [STy.at, look, this, hc, Option.bind_some, hp']⟩

theorem Row.nil_fine (Γ : KCtx) : (STy.str .nil).Fine Γ := ⟨trivial, Row.nil_wf Γ⟩

/-! ## Checks -/

/-- The checker accepts what the rules allow, also between equivalent types. -/
theorem subA_some {Γ : KCtx} {x y x₁ y₁ : ATy} (h : SubA Γ x y) (hx : x.Given) (hy : y.Expl)
    (e : EqvA x x₁) (e' : EqvA y y₁) (fx : x.Fine Γ) (fy : y.Fine Γ) (fx₁ : x₁.Fine Γ) (fy₁ : y₁.Fine Γ) :
    ∃ c, subA Γ x₁ y₁ = some c := (h.exact hx hy fx fy).complete e e' fx fy fx₁ fy₁

/-- Application, between equivalent types. -/
theorem app_some {Γ : KCtx} {ks : List Kind} {s s' s₁ s₁' : STy} {w : Wits} (hw : w.Valid Γ ks)
    (h : Sub Γ s' (s.subst (w.inst ks.length 0))) (hr : Roots ks s) (hs : s.Expl) (hs' : s'.Given)
    (e : Eqv s s₁) (e' : Eqv s' s₁') (fs : s.Fine (ks ++ Γ)) (fs₁ : s₁.Fine (ks ++ Γ)) (fs' : s'.Fine Γ)
    (fs₁' : s₁'.Fine Γ) : ∃ w₁, wits Γ ks s₁' s₁ = some w₁ ∧ (∃ c, sub Γ s₁' (s₁.subst (w₁.inst ks.length 0)) =
      some c) ∧ (w.inst ks.length 0).EqvOn (w₁.inst ks.length 0) (ks ++ Γ) ∧
      (w.inst ks.length 0).Valid (ks ++ Γ) Γ ∧ (w₁.inst ks.length 0).Valid (ks ++ Γ) Γ := by
  obtain ⟨w₁, hw₁, ew, ew'⟩ := wits_find hw (exact_restFree hw hr hs' h) e' e fs' fs₁' fs fs₁
  have hv₁ := wits_valid fs₁' hw₁
  have v : (w.inst ks.length 0).Valid (ks ++ Γ) Γ := Wits.Valid.inst (ks' := []) hw
  have v₁ : (w₁.inst ks.length 0).Valid (ks ++ Γ) Γ := Wits.Valid.inst (ks' := []) hv₁
  have hσ := inst_eqvOn Γ 0 ew ew'
  exact ⟨w₁, hw₁, (h.exact hs' (hs.subst v fs.1) fs' (fs.subst v)).complete e' (e.subst hσ v v₁ fs fs₁) fs'
    (fs.subst v) fs₁' (fs₁.subst v₁), hσ, v, v₁⟩

/-! ## Completeness -/

mutual
  theorem elabT_complete : ∀ {C : Ctx} {T : Ty} {x : ATy}, ElabT C T x → T.Plain → C.Good →
      (x.Fine C.kinds ∧ x.Expl) ∧ ∀ E₁, EnvEqv C.env E₁ → (Ctx.mk C.kinds E₁).Fine →
        ∃ x₁, elabT ⟨C.kinds, E₁⟩ T = some x₁ ∧ EqvA x x₁
    | _, _, _, .int, _, _ => ⟨⟨⟨trivial, trivial⟩, ⟨by simp, by simp⟩, trivial⟩,
        fun _ _ _ => ⟨_, by simp only [elabT], .refl _⟩⟩
    | _, _, _, .bool, _, _ => ⟨⟨⟨trivial, trivial⟩, ⟨by simp, by simp⟩, trivial⟩,
        fun _ _ _ => ⟨_, by simp only [elabT], .refl _⟩⟩
    | _, _, _, .type, _, _ => by
        refine ⟨⟨⟨rfl, trivial⟩, ⟨by simp, fun i hi => ⟨[], ?_⟩⟩, ⟨by simp, by simp⟩, trivial⟩,
          fun _ _ _ => ⟨_, by simp only [elabT], .refl _⟩⟩
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hi
        subst hi; rfl
    | C, _, _, .path (ks := ks) (x := z) (y := y) he hu, hp, hC => by
        obtain ⟨⟨fz, gz⟩, hz⟩ := elabE_complete he hp hC
        have fy : y.Fine C.kinds := ⟨ATy.unshift_wk ks fz.1 hu, ATy.unshift_wf ks fz.2 hu⟩
        have ey : y.Expl := by
          have := ATy.unshift_some hu
          exact ATy.Expl.of_rename (f := (· + ks.length)) (by rw [this]; exact gz.2)
        refine ⟨⟨fy, ey⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨x₁, t, hx₁, e⟩ := hz E₁ hE hF
        cases e with | ex e => cases e with
          | typ e =>
            obtain ⟨y₁, hy₁, ey₁⟩ := ATy.unshift_eqv (Γ := ks ++ C.kinds) e
              (show ATy.WF C.kinds _ from elabE_wf ⟨C.kinds, E₁⟩ _ _ _ hF hx₁) hu
            exact ⟨y₁, by simp only [elabT, hx₁, hy₁], ey₁⟩
    | C, _, _, .rcd (ks := ks) (r := r) hD, hp, hC => by
        obtain ⟨⟨f, ro, ex⟩, h⟩ := elabDs_complete hD hp hC (Row.nil_fine _) ⟨by simp, by simp⟩ trivial
        refine ⟨⟨f, ro, ex⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨r₁, h₁, e⟩ := h E₁ .nil hE hF (Row.nil_fine _) (.refl _)
        exact ⟨_, by simp only [elabT, h₁, Option.map_some], .ex e⟩
    | _, _, _, .open_ _ _, hp, _ => hp.elim
    | _, _, _, .openAs _ _ _ _ _, hp, _ => hp.elim
    | C, _, _, .fn (x := x) (ks := ks) (s := s) h₁ h₂, hp, hC => by
        obtain ⟨⟨f₁, e₁⟩, k₁⟩ := elabT_complete h₁ hp.1 hC
        obtain ⟨⟨f₂, e₂⟩, k₂⟩ := elabT_complete h₂ hp.2 ((hC.bind ks).push (some x) f₁ e₁.2.given)
        refine ⟨⟨⟨⟨f₁.1, f₂.1⟩, f₁.2, f₂.2⟩, ⟨by simp, by simp⟩, e₁.1, e₁.2, e₂⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨a, ha, ea⟩ := k₁ E₁ hE hF
        cases ea with
        | @ex _ _ s₁ ea =>
          obtain ⟨b, hb, eb⟩ := k₂ _ (.cons ea (hE.shift _)) ((hF.bind ks).push (some x) (elabT_fine hF ha))
          refine ⟨_, ?_, .ex (.fn ea eb)⟩
          simp only [elabT, ha]
          exact (congrArg (Option.map _) hb).trans rfl
    | C, _, _, .eqTy h, hp, hC => by
        obtain ⟨⟨f, e⟩, k⟩ := elabT_complete h hp hC
        refine ⟨⟨f, ⟨by simp, by simp⟩, e⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨y, hy, ey⟩ := k E₁ hE hF
        exact ⟨_, by simp only [elabT, hy, Option.map_some], .ex (.typ ey)⟩
    | C, _, _, .eqAnn (ks' := ks') (s' := s') (s₁ := s₁) (ks := ks) (s := s) w he hu hT hw hs, hp, hC => by
        obtain ⟨⟨fe, ge⟩, ke⟩ := elabE_complete he hp.1 hC
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp.2 hC
        have fT : s.Fine (ks ++ C.kinds) := fT
        have f₁ : s₁.Fine C.kinds := ⟨STy.unshift_wk ks' fe.1 hu, STy.unshift_wf ks' fe.2 hu⟩
        have g₁ : s₁.Given := by
          have := STy.unshift_some hu
          exact STy.Given.of_rename (f := (· + ks'.length)) (by rw [this]; exact ge.2)
        have v : (w.inst ks.length 0).Valid (ks ++ C.kinds) C.kinds := Wits.Valid.inst (ks' := []) hw
        refine ⟨⟨fT.subst v, ⟨by simp, by simp⟩, eT.2.subst v fT.1⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨x, t, hx, ex⟩ := ke E₁ hE hF
        obtain ⟨y, hy, ey⟩ := kT E₁ hE hF
        cases ex with
        | @ex _ _ a ea => cases ey with
          | @ex _ _ b eb =>
            have fa := elabE_fine hF hx
            have fb : b.Fine (ks ++ C.kinds) := elabT_fine hF hy
            obtain ⟨a₁, ha₁, ea₁⟩ := STy.unshift_eqv (Γ := ks' ++ C.kinds) ea fa.2 hu
            have fa₁ : a₁.Fine C.kinds := ⟨STy.unshift_wk ks' fa.1 ha₁, STy.unshift_wf ks' fa.2 ha₁⟩
            obtain ⟨w₁, hw₁, ⟨c, hc⟩, hσ, -, v₁⟩ := app_some hw hs eT.1 eT.2 g₁ eb ea₁ fT fb f₁ fa₁
            exact ⟨_, by simp only [elabT, hx, hy, ha₁, hw₁, hc, Option.map_some], .ex (eb.subst hσ v v₁ fT fb)⟩
  theorem elabDs_complete : ∀ {C : Ctx} {ks : List Kind} {r : Row} {Ds : Decs} {ks' : List Kind} {r' : Row},
      ElabDs C ks r Ds ks' r' → Ds.Plain → C.Good → (STy.str r).Fine (ks ++ C.kinds) → Roots ks (.str r) →
      r.Expl → ((STy.str r').Fine (ks' ++ C.kinds) ∧ Roots ks' (.str r') ∧ r'.Expl) ∧
        ∀ E₁ r₁, EnvEqv C.env E₁ → (Ctx.mk C.kinds E₁).Fine → (STy.str r₁).Fine (ks ++ C.kinds) →
          Eqv (.str r) (.str r₁) → ∃ r₁', elabDs ⟨C.kinds, E₁⟩ ks r₁ Ds = some (ks', r₁') ∧
            Eqv (.str r') (.str r₁')
    | _, _, _, _, _, _, .nil, _, _, hr, ho, he => ⟨⟨hr, ho, he⟩,
        fun _ _ _ _ _ e => ⟨_, by simp only [elabDs], e⟩⟩
    | C, ks, r, _, _, _, .field (l := l) (k := k) (s := s) (r₁ := q) hT hs hD, hp, hC, hr, ho, he => by
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp.1 ((hC.bind ks).push none hr (STy.Expl.given (s := .str r) he))
        have hs' := hs
        rw [List.append_assoc] at hs'
        have p₁ := hr.2.1.pre.shift k
        have w₁ := Row.wf_rename r (shift_kinds k _) hr.2.2
        have p₂ := Row.one_pre (k ++ (ks ++ C.kinds)) l s
        have w₂ : (Row.cons l s .nil).WF (k ++ (ks ++ C.kinds)) := ⟨fT.2, trivial⟩
        have fq : (STy.str q).Fine (k ++ ks ++ C.kinds) := by
          rw [List.append_assoc]
          exact ⟨seqRow_wk (r₂ := .cons l s .nil) (Row.wk_shift k hr.1) ⟨fT.1, trivial⟩ hs',
            seqRow_wf p₁ w₁ p₂ w₂ hs'⟩
        have hnl : l ≠ restLabel := by
          have := (seqRow_inv hs').2.1
          simp only [Row.labels, Row.fields, List.map_cons, List.map_nil, List.mem_singleton] at this
          exact fun e => this e.symm
        have ro : Roots (k ++ ks) (.str q) := seqRow_roots ho eT.1.1 (fun i hi => by
            obtain ⟨p, hp⟩ := eT.1.2 i hi
            exact ⟨l :: p, by simp [STy.at, Row.look, Row.access, hnl, hp]⟩) p₁ w₁ p₂ w₂ hs'
        have eq : q.Expl := seqRow_expl (STy.Expl.shift (s := .str r) k he hr.1)
          (r₂ := .cons l s .nil) ⟨eT.2, trivial⟩ hs'
        obtain ⟨g, kD⟩ := elabDs_complete hD hp.2 hC fq ro eq
        refine ⟨g, fun E₁ r₁ hE hF hr₁ e => ?_⟩
        have hF' := (hF.bind ks).push none hr₁
        obtain ⟨a, ha, ea⟩ := kT _ (.cons e (hE.shift _)) hF'
        cases ea with
        | @ex _ _ s₁ ea =>
          have fa : ATy.Fine (ks ++ C.kinds) (.ex k s₁) := elabT_fine hF' ha
          have same := (e.same ((Row.expl_iff r).mp he).2 hr.2.1 hr₁.2.1).rename (· + k.length)
          obtain ⟨q₁, hq₁, eq₁⟩ := seqRow_eqv p₁ w₁ p₂ w₂ (hr₁.2.1.pre.shift k)
            (Row.wf_rename r₁ (shift_kinds k _) hr₁.2.2) (Row.one_pre _ l s₁) ⟨fa.2, trivial⟩ same
            (Row.Same.one ea) hs'
          have fq₁ : (STy.str q₁).Fine (k ++ ks ++ C.kinds) := by
            rw [List.append_assoc]
            exact ⟨seqRow_wk (r₂ := .cons l s₁ .nil) (Row.wk_shift k hr₁.1) ⟨fa.1, trivial⟩ hq₁,
              seqRow_wf (hr₁.2.1.pre.shift k) (Row.wf_rename r₁ (shift_kinds k _) hr₁.2.2)
                (Row.one_pre _ l s₁) ⟨fa.2, trivial⟩ hq₁⟩
          obtain ⟨r', hr', er'⟩ := kD E₁ q₁ hE hF fq₁ eq₁
          rw [← List.append_assoc] at hq₁
          have ha' : elabT (((Ctx.mk C.kinds E₁).bind ks).push none (.str r₁)) _ = some (.ex k s₁) := ha
          exact ⟨r', by simp only [elabDs, ha', hq₁, hr'], er'⟩
    | C, ks, r, _, _, _, .incl (k := k) (r₂ := r₂) (r₁ := q) hT hs hD, hp, hC, hr, ho, he => by
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp.1 ((hC.bind ks).push none hr (STy.Expl.given (s := .str r) he))
        have fT : (STy.str r₂).Fine (k ++ (ks ++ C.kinds)) := fT
        have hs' := hs
        rw [List.append_assoc] at hs'
        have p₁ := hr.2.1.pre.shift k
        have w₁ := Row.wf_rename r (shift_kinds k _) hr.2.2
        have fq : (STy.str q).Fine (k ++ ks ++ C.kinds) := by
          rw [List.append_assoc]
          exact ⟨seqRow_wk (Row.wk_shift k hr.1) fT.1 hs', seqRow_wf p₁ w₁ fT.2.1.pre fT.2.2 hs'⟩
        have ro : Roots (k ++ ks) (.str q) := seqRow_roots ho eT.1.1 eT.1.2 p₁ w₁ fT.2.1.pre fT.2.2 hs'
        have eq : q.Expl := seqRow_expl (STy.Expl.shift (s := .str r) k he hr.1) eT.2 hs'
        obtain ⟨g, kD⟩ := elabDs_complete hD hp.2 hC fq ro eq
        refine ⟨g, fun E₁ r₁ hE hF hr₁ e => ?_⟩
        have hF' := (hF.bind ks).push none hr₁
        obtain ⟨a, ha, ea⟩ := kT _ (.cons e (hE.shift _)) hF'
        cases ea with
        | ex ea =>
          have ea' := ea
          cases ea with
          | @str _ s₂ a₁ a₂ a₃ =>
            have fa : (STy.str s₂).Fine (k ++ (ks ++ C.kinds)) := elabT_fine hF' ha
            have same := (e.same ((Row.expl_iff r).mp he).2 hr.2.1 hr₁.2.1).rename (· + k.length)
            obtain ⟨q₁, hq₁, eq₁⟩ := seqRow_eqv p₁ w₁ fT.2.1.pre fT.2.2 (hr₁.2.1.pre.shift k)
              (Row.wf_rename r₁ (shift_kinds k _) hr₁.2.2) fa.2.1.pre fa.2.2 same
              (ea'.same ((Row.expl_iff r₂).mp eT.2).2 fT.2.1 fa.2.1) hs'
            have fq₁ : (STy.str q₁).Fine (k ++ ks ++ C.kinds) := by
              rw [List.append_assoc]
              exact ⟨seqRow_wk (Row.wk_shift k hr₁.1) fa.1 hq₁,
                seqRow_wf (hr₁.2.1.pre.shift k) (Row.wf_rename r₁ (shift_kinds k _) hr₁.2.2) fa.2.1.pre
                  fa.2.2 hq₁⟩
            obtain ⟨r', hr', er'⟩ := kD E₁ q₁ hE hF fq₁ eq₁
            rw [← List.append_assoc] at hq₁
            have ha' : elabT (((Ctx.mk C.kinds E₁).bind ks).push none (.str r₁)) _ = some (.ex k (.str s₂)) := ha
            exact ⟨r', by simp only [elabDs, ha', hq₁, hr'], er'⟩
  theorem elabE_complete : ∀ {C : Ctx} {E : Exp} {x : ATy}, ElabE C E x → E.Plain → C.Good →
      (x.Fine C.kinds ∧ x.Given) ∧ ∀ E₁, EnvEqv C.env E₁ → (Ctx.mk C.kinds E₁).Fine →
        ∃ x₁ e, elabE ⟨C.kinds, E₁⟩ E = some (x₁, e) ∧ EqvA x x₁
    | C, _, _, .var h, _, hC => by
        obtain ⟨f, g⟩ := find_good hC h
        refine ⟨⟨f, by simp, g⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨t, h⟩ := h
        obtain ⟨s₁, t₁, h₁, e⟩ := find_eqv _ hE h
        exact ⟨_, _, by simp only [elabE, h₁, Option.map_some]; rfl, .ex e⟩
    | _, _, _, .lit, _, _ => ⟨⟨⟨trivial, trivial⟩, by simp, trivial⟩,
        fun _ _ _ => ⟨_, _, by simp only [elabE]; rfl, .refl _⟩⟩
    | _, _, _, .true, _, _ => ⟨⟨⟨trivial, trivial⟩, by simp, trivial⟩,
        fun _ _ _ => ⟨_, _, by simp only [elabE]; rfl, .refl _⟩⟩
    | _, _, _, .false, _, _ => ⟨⟨⟨trivial, trivial⟩, by simp, trivial⟩,
        fun _ _ _ => ⟨_, _, by simp only [elabE]; rfl, .refl _⟩⟩
    | C, _, _, .ite hx hT h₁ h₂ s₁ s₂, hp, hC => by
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp.2.2 hC
        have hC' : (C.push none (.str .nil)).Good := hC.push none (Row.nil_fine _) trivial
        obtain ⟨⟨f₁, g₁⟩, k₁⟩ := elabE_complete h₁ hp.1 hC'
        obtain ⟨⟨f₂, g₂⟩, k₂⟩ := elabE_complete h₂ hp.2.1 hC'
        refine ⟨⟨fT, eT.given⟩, fun E₁ hE hF => ?_⟩
        have hF' : (Ctx.push ⟨C.kinds, E₁⟩ none (.str .nil)).Fine := hF.push none (Row.nil_fine _)
        obtain ⟨y, hy, ey⟩ := kT E₁ hE hF
        obtain ⟨a, ta, ha, ea⟩ := k₁ _ (.cons (.refl _) hE) hF'
        obtain ⟨b, tb, hb, eb⟩ := k₂ _ (.cons (.refl _) hE) hF'
        obtain ⟨t, hx⟩ := hx
        obtain ⟨s, t', hx', es⟩ := find_eqv _ hE hx
        cases es
        have fa := elabE_fine hF' ha
        have fb := elabE_fine hF' hb
        have fy := elabT_fine hF hy
        obtain ⟨c₁, hc₁⟩ := subA_some s₁ g₁ eT ea ey f₁ fT fa fy
        obtain ⟨c₂, hc₂⟩ := subA_some s₂ g₂ eT eb ey f₂ fT fb fy
        have ha' : elabE (Ctx.push ⟨C.kinds, E₁⟩ none (.str .nil)) _ = some (a, ta) := ha
        have hb' : elabE (Ctx.push ⟨C.kinds, E₁⟩ none (.str .nil)) _ = some (b, tb) := hb
        exact ⟨y, _, by simp only [elabE, hx', hy, ha', hb', hc₁, hc₂]; rfl, ey⟩
    | C, _, _, .ty hT, hp, hC => by
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp hC
        refine ⟨⟨fT, by simp, eT⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨y, hy, ey⟩ := kT E₁ hE hF
        exact ⟨_, _, by simp only [elabE, hy, Option.map_some]; rfl, .ex (.typ ey)⟩
    | C, _, _, .rcd h, hp, hC => by
        obtain ⟨g, k⟩ := elabBs_complete h hp hC
        refine ⟨g, fun E₁ hE hF => ?_⟩
        obtain ⟨y, t, hy, ey⟩ := k E₁ hE hF
        exact ⟨y, t, by simp only [elabE, hy], ey⟩
    | C, _, _, .dot (l := l) (ks := ks) (r := r) (p := p) (s := s) h hac, hp, hC => by
        obtain ⟨⟨f, g⟩, k⟩ := elabE_complete h hp hC
        have hl : r.look l = some s := by simp [Row.look, hac]
        refine ⟨⟨Row.look_fine (Γ := ks ++ C.kinds) f hl, g.1, Row.Given.look (r := r) g.2 hl⟩,
          fun E₁ hE hF => ?_⟩
        obtain ⟨y, t, hy, ey⟩ := k E₁ hE hF
        cases ey with | ex ey => cases ey with
          | str _ h₂ h₃ =>
            obtain ⟨c, hc⟩ := look_partner h₂ hl
            obtain ⟨q, hq⟩ := Row.look_some hc
            exact ⟨_, _, by simp only [elabE, hy, hq]; rfl, .ex (h₃ _ _ _ hl hc)⟩
    | C, _, _, .fn (x := x) (ks := ks) (s := s) hT h, hp, hC => by
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp.1 hC
        obtain ⟨⟨f, g⟩, k⟩ := elabE_complete h hp.2 ((hC.bind ks).push (some x) fT eT.2.given)
        refine ⟨⟨⟨⟨fT.1, f.1⟩, fT.2, f.2⟩, by simp, eT.1, eT.2, g⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨a, ha, ea⟩ := kT E₁ hE hF
        cases ea with
        | @ex _ _ s₁ ea =>
          obtain ⟨b, t, hb, eb⟩ := k _ (.cons ea (hE.shift _)) ((hF.bind ks).push (some x) (elabT_fine hF ha))
          have hb' : elabE (((Ctx.mk C.kinds E₁).bind ks).push (some x) s₁) _ = some (b, t) := hb
          exact ⟨_, _, by simp only [elabE, ha, hb', Option.map_some]; rfl, .ex (.fn ea eb)⟩
    | C, _, _, .app (ks := ks) (s := s) (y := y) w hf hx hw hs, _, hC => by
        obtain ⟨ff, gf⟩ := find_good hC hf
        obtain ⟨fx, gx⟩ := find_good hC hx
        have fs : s.Fine (ks ++ C.kinds) := ⟨ff.1.1, ff.2.1⟩
        have fy : y.Fine (ks ++ C.kinds) := ⟨ff.1.2, ff.2.2⟩
        have v : (w.inst ks.length 0).Valid (ks ++ C.kinds) C.kinds := Wits.Valid.inst (ks' := []) hw
        refine ⟨⟨fy.subst v, gf.2.2.subst v fy.1⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨t, hf⟩ := hf
        obtain ⟨t', hx⟩ := hx
        obtain ⟨a, ta, ha, ea⟩ := find_eqv _ hE hf
        obtain ⟨b, tb, hb, eb⟩ := find_eqv _ hE hx
        cases ea with
        | @fn _ _ s₁ _ y₁ e₁ e₂ =>
          have fa := find_fine hF ha
          have fb := find_fine hF hb
          have fy₁ : y₁.Fine (ks ++ C.kinds) := ⟨fa.1.2, fa.2.2⟩
          obtain ⟨w₁, hw₁, ⟨c, hc⟩, hσ, -, v₁⟩ := app_some hw hs gf.1 gf.2.1 gx e₁ eb fs ⟨fa.1.1, fa.2.1⟩ fx fb
          exact ⟨_, _, by simp only [elabE, ha, hb, hw₁, hc, Option.map_some]; rfl, e₂.subst hσ v v₁ fy fy₁⟩
    | C, _, _, .seal hx hT hs, hp, hC => by
        obtain ⟨⟨fT, eT⟩, kT⟩ := elabT_complete hT hp hC
        obtain ⟨fx, gx⟩ := find_good hC hx
        refine ⟨⟨fT, eT.given⟩, fun E₁ hE hF => ?_⟩
        obtain ⟨t, hx⟩ := hx
        obtain ⟨a, ta, ha, ea⟩ := find_eqv _ hE hx
        obtain ⟨y, hy, ey⟩ := kT E₁ hE hF
        have fa := find_fine hF ha
        have fy := elabT_fine hF hy
        obtain ⟨c, hc⟩ := subA_some hs ⟨by simp, gx⟩ eT (.ex ea) ey fx fT fa fy
        exact ⟨y, _, by simp only [elabE, ha, hy, hc, Option.map_some]; rfl, ey⟩
  theorem elabBs_complete : ∀ {C : Ctx} {Bs : Binds} {x : ATy}, ElabBs C Bs x → Bs.Plain → C.Good →
      (x.Fine C.kinds ∧ x.Given) ∧ ∀ E₁, EnvEqv C.env E₁ → (Ctx.mk C.kinds E₁).Fine →
        ∃ x₁ e, elabBs ⟨C.kinds, E₁⟩ Bs = some (x₁, e) ∧ EqvA x x₁
    | _, _, _, .nil, _, _ => ⟨⟨Row.nil_fine _, by simp, trivial⟩,
        fun _ _ _ => ⟨_, _, by simp only [elabBs]; rfl, .refl _⟩⟩
    | C, _, _, .field (l := l) (ks := ks) (s := s) (ks₂ := ks₂) (r₂ := r₂) (r' := r') he hB hs, hp, hC => by
        obtain ⟨⟨fe, ge⟩, ke⟩ := elabE_complete he hp.1 hC
        obtain ⟨⟨fB, gB⟩, kB⟩ := elabBs_complete hB hp.2 ((hC.bind ks).push (some l) fe ge.2)
        have fB : (STy.str r₂).Fine (ks₂ ++ (ks ++ C.kinds)) := fB
        have hs' := hs
        rw [List.append_assoc] at hs'
        have p₁ := (Row.one_pre (ks ++ C.kinds) l s).shift ks₂
        have w₀ : (Row.cons l s .nil).WF (ks ++ C.kinds) := ⟨fe.2, trivial⟩
        have w₁ := Row.wf_rename _ (shift_kinds ks₂ _) w₀
        refine ⟨⟨?_, fun k hk => (List.mem_append.mp hk).elim (gB.1 k) (ge.1 k), ?_⟩, fun E₁ hE hF => ?_⟩
        · show (STy.str r').Fine (ks₂ ++ ks ++ C.kinds)
          rw [List.append_assoc]
          exact ⟨seqRow_wk (Row.wk_shift (r := .cons l s .nil) ks₂ ⟨fe.1, trivial⟩) fB.1 hs',
            seqRow_wf p₁ w₁ fB.2.1.pre fB.2.2 hs'⟩
        · exact seqRow_given (STy.Given.shift (s := .str (.cons l s .nil)) (Γ := ks ++ C.kinds) ks₂
            ⟨ge.2, trivial⟩ ⟨fe.1, trivial⟩) gB.2 hs'
        · obtain ⟨a, ta, ha, ea⟩ := ke E₁ hE hF
          cases ea with
          | @ex _ _ s₁ ea =>
            have fa : s₁.Fine (ks ++ C.kinds) := elabE_fine hF ha
            have hF' := (hF.bind ks).push (some l) (s := s₁) fa
            obtain ⟨b, tb, hb, eb⟩ := kB _ (.cons ea (hE.shift _)) hF'
            cases eb with | ex eb =>
              have eb' := eb
              cases eb with
              | @str _ q₂ b₁ b₂ b₃ =>
                have fb : (STy.str q₂).Fine (ks₂ ++ (ks ++ C.kinds)) := elabBs_fine hF' hb
                obtain ⟨q, hq, eq⟩ := seqRow_eqv p₁ w₁ fB.2.1.pre fB.2.2
                  ((Row.one_pre (ks ++ C.kinds) l s₁).shift ks₂)
                  (Row.wf_rename (.cons l s₁ .nil) (shift_kinds ks₂ _) ⟨fa.2, trivial⟩) fb.2.1.pre fb.2.2
                  ((Row.Same.one ea).rename _) (eb'.same ((Row.given_iff r₂).mp gB.2).2 fB.2.1 fb.2.1) hs'
                rw [← List.append_assoc] at hq
                obtain ⟨c, hc⟩ := seqBs_some (C := ⟨C.kinds, E₁⟩) (mk := (.rcons l · .rnil)) (t := ta) (t₂ := tb)
                  (Row.one_pre _ l s₁) ⟨fa.2, trivial⟩ rfl fb.2 (b₁ ▸ ((Row.given_iff r₂).mp gB.2).2) hq
                have hb' : elabBs (((Ctx.mk C.kinds E₁).bind ks).push (some l) s₁) _ =
                  some (.ex ks₂ (.str q₂), tb) := hb
                exact ⟨_, c, by simp only [elabBs, ha, hb']; exact hc, .ex eq⟩
    | C, _, _, .incl (ks := ks) (r := r) (ks₂ := ks₂) (r₂ := r₂) (r' := r') he hB hs, hp, hC => by
        obtain ⟨⟨fe, ge⟩, ke⟩ := elabE_complete he hp.1 hC
        obtain ⟨⟨fB, gB⟩, kB⟩ := elabBs_complete hB hp.2 ((hC.bind ks).push none fe ge.2)
        have fe : (STy.str r).Fine (ks ++ C.kinds) := fe
        have fB : (STy.str r₂).Fine (ks₂ ++ (ks ++ C.kinds)) := fB
        have hs' := hs
        rw [List.append_assoc] at hs'
        have p₁ := fe.2.1.pre.shift ks₂
        have w₁ := Row.wf_rename _ (shift_kinds ks₂ _) fe.2.2
        have hr := ((Row.given_iff r).mp ge.2).2
        refine ⟨⟨?_, fun k hk => (List.mem_append.mp hk).elim (gB.1 k) (ge.1 k), ?_⟩, fun E₁ hE hF => ?_⟩
        · show (STy.str r').Fine (ks₂ ++ ks ++ C.kinds)
          rw [List.append_assoc]
          exact ⟨seqRow_wk (Row.wk_shift ks₂ fe.1) fB.1 hs', seqRow_wf p₁ w₁ fB.2.1.pre fB.2.2 hs'⟩
        · exact seqRow_given (STy.Given.shift (s := .str r) ks₂ ge.2 fe.1) gB.2 hs'
        · obtain ⟨a, ta, ha, ea⟩ := ke E₁ hE hF
          cases ea with | ex ea =>
            have ea' := ea
            cases ea with
            | @str _ q₁ a₁ a₂ a₃ =>
              have fa : (STy.str q₁).Fine (ks ++ C.kinds) := elabE_fine hF ha
              have hF' := (hF.bind ks).push none (s := .str q₁) fa
              obtain ⟨b, tb, hb, eb⟩ := kB _ (.cons ea' (hE.shift _)) hF'
              cases eb with | ex eb =>
                have eb' := eb
                cases eb with
                | @str _ q₂ b₁ b₂ b₃ =>
                  have fb : (STy.str q₂).Fine (ks₂ ++ (ks ++ C.kinds)) := elabBs_fine hF' hb
                  obtain ⟨q, hq, eq⟩ := seqRow_eqv p₁ w₁ fB.2.1.pre fB.2.2 (fa.2.1.pre.shift ks₂)
                    (Row.wf_rename q₁ (shift_kinds ks₂ _) fa.2.2) fb.2.1.pre fb.2.2
                    ((ea'.same hr fe.2.1 fa.2.1).rename _)
                    (eb'.same ((Row.given_iff r₂).mp gB.2).2 fB.2.1 fb.2.1) hs'
                  rw [← List.append_assoc] at hq
                  obtain ⟨c, hc⟩ := seqBs_some (C := ⟨C.kinds, E₁⟩) (mk := id) (t := ta) (t₂ := tb)
                    fa.2.1.pre fa.2.2 (a₁ ▸ hr) fb.2 (b₁ ▸ ((Row.given_iff r₂).mp gB.2).2) hq
                  have hb' : elabBs (((Ctx.mk C.kinds E₁).bind ks).push none (.str q₁)) _ =
                    some (.ex ks₂ (.str q₂), tb) := hb
                  exact ⟨_, c, by simp only [elabBs, ha, hb']; exact hc, .ex eq⟩
end

end OneML
