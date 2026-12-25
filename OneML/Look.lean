import OneML.WellFormed

/-!
# OneML: looking up fields, and types equal up to the order of fields

`r.look l` is the type of field `l`, wherever it sits in `r`. `Eqv s t` says that `s` and `t` differ only
in the order and nesting of record fields.
-/

namespace OneML

open RowModules (Label)

def Row.look (l : Label) (r : Row) : Option STy := (r.access l).map Prod.snd

theorem Row.look_some {l : Label} {r : Row} {s : STy} (h : r.look l = some s) :
    ∃ p, r.access l = some (p, s) := by
  simp only [Row.look, Option.map_eq_some_iff] at h
  obtain ⟨⟨p, s'⟩, h, rfl⟩ := h; exact ⟨p, h⟩

theorem Row.look_mem {l : Label} {r : Row} {s : STy} (h : r.look l = some s) : (l, s) ∈ r.fields :=
  (Row.look_some h).elim fun _ h => Row.access_mem h

theorem Row.Ok.look {Γ : KCtx} {l : Label} {r : Row} {s : STy} (hr : r.Ok Γ) (h : (l, s) ∈ r.fields) :
    r.look l = some s := by
  obtain ⟨p, hp⟩ := Row.access_of_mem hr.1 hr.2.1 h
  simp [Row.look, hp]

theorem Row.look_wt (b : Kind → Nat) (u : Nat) {l : Label} {r : Row} {s : STy} (h : r.look l = some s) :
    s.wt b u + u ≤ r.wt b u := (Row.look_some h).elim fun _ h => Row.access_wt b u h

theorem Row.look_fine {Γ : KCtx} {l : Label} {r : Row} {s : STy} (hr : (STy.str r).Fine Γ)
    (h : r.look l = some s) : s.Fine Γ :=
  (Row.look_some h).elim fun _ h => ⟨Row.access_wk hr.1 h, (Row.wf_iff Γ r).mp hr.2.2 _ (Row.access_mem h)⟩

/-- No label is found exactly when it is not there. -/
theorem Row.Ok.look_none {Γ : KCtx} {l : Label} {r : Row} (hr : r.Ok Γ) : r.look l = none ↔ l ∉ r.labels := by
  constructor
  · intro h hl
    obtain ⟨⟨k, s⟩, hf, rfl⟩ := List.mem_map.mp hl
    rw [hr.look hf] at h; cases h
  · intro h
    cases hs : r.look l with
    | none => rfl
    | some s => exact absurd (List.mem_map_of_mem (f := Prod.fst) (Row.look_mem hs)) h

mutual
  theorem Row.access_rename (f : Nat → Nat) (l : Label) : ∀ r : Row,
      (r.rename f).access l = (r.access l).map fun a => (a.1, a.2.rename f)
    | .nil => rfl
    | .cons k s r => by
        simp only [Row.rename, Row.access]
        split
        · rfl
        · split
          · rfl
          · exact Row.access_rename f l r
    | .tail t => Tail.access_rename f l t
  theorem Tail.access_rename (f : Nat → Nat) (l : Label) : ∀ t : Tail,
      (t.rename f).access l = (t.access l).map fun a => (a.1, a.2.rename f)
    | .var _ => rfl
    | .nest r => by simp [Tail.rename, Tail.access, Row.access_rename f l r, Function.comp_def]
end

theorem Row.look_rename (f : Nat → Nat) (l : Label) (r : Row) :
    (r.rename f).look l = (r.look l).map (·.rename f) := by
  simp [Row.look, Row.access_rename, Function.comp_def]

/-- Where a rest is filled in, its fields are found after those of the record. -/
theorem Row.look_subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {r : Row} (hr : (STy.str r).Fine Γ)
    (l : Label) : (r.subst σ).look l =
      match r.look l with
      | some s => some (s.subst σ)
      | none => match r.rest with
        | some j => (Row.tail (σ.row j)).look l
        | none => none := by
  have hs : (STy.str (r.subst σ)).Fine Δ := STy.Fine.subst h hr
  cases hl : r.look l with
  | some s =>
    apply hs.2.1.look
    rw [Row.subst_fields]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, Row.look_mem hl, rfl⟩)
  | none =>
    have hn := hr.2.1.look_none.mp hl
    cases hj : r.rest with
    | none =>
      dsimp only
      rw [hs.2.1.look_none, Row.subst_labels, hj]; simpa [restFields] using hn
    | some j =>
      dsimp only
      obtain ⟨L, hL, -⟩ := hr.2.1.2.2 j hj
      have ht := (h.row j L hL).fine
      cases hk : (Row.tail (σ.row j)).look l with
      | some s =>
        apply hs.2.1.look
        rw [Row.subst_fields, hj]; exact List.mem_append_right _ (Row.look_mem hk)
      | none =>
        have hk' := ht.2.1.look_none.mp hk
        rw [hs.2.1.look_none, Row.subst_labels, hj, List.mem_append]
        exact fun h => h.elim hn hk'

/-! ## Equal up to the order of fields -/

mutual
  inductive Eqv : STy → STy → Prop
    | var {i} : Eqv (.var i) (.var i)
    | int : Eqv .int .int
    | bool : Eqv .bool .bool
    | typ {x y} : EqvA x y → Eqv (.typ x) (.typ y)
    | str {r r'} : r.rest = r'.rest → (∀ l, (r.look l).isSome = (r'.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → Eqv c c') → Eqv (.str r) (.str r')
    | fn {ks s s' x x'} : Eqv s s' → EqvA x x' → Eqv (.fn ks s x) (.fn ks s' x')
  inductive EqvA : ATy → ATy → Prop
    | ex {ks s s'} : Eqv s s' → EqvA (.ex ks s) (.ex ks s')
end

/-- The same for what stands for a rest. -/
def EqvT (t t' : Tail) : Prop := Eqv (.str (.tail t)) (.str (.tail t'))

mutual
  theorem Eqv.refl : ∀ s : STy, Eqv s s
    | .var _ => .var
    | .int => .int
    | .bool => .bool
    | .typ x => .typ (EqvA.refl x)
    | .str r => .str rfl (fun _ => rfl) (fun l c c' h h' => by
        rw [h] at h'; cases h'
        have := Row.look_wt (fun _ => 0) 1 h
        exact Eqv.refl c)
    | .fn ks s x => .fn (Eqv.refl s) (EqvA.refl x)
  termination_by s => s.wt (fun _ => 0) 1
  decreasing_by all_goals simp only [STy.wt]; omega
  theorem EqvA.refl : ∀ x : ATy, EqvA x x
    | .ex ks s => .ex (Eqv.refl s)
  termination_by x => x.wt (fun _ => 0) 1
  decreasing_by simp only [ATy.wt]; omega
end

mutual
  theorem Eqv.symm : ∀ {s t : STy}, Eqv s t → Eqv t s
    | _, _, .var => .var
    | _, _, .int => .int
    | _, _, .bool => .bool
    | _, _, .typ h => .typ h.symm
    | _, _, .str h₁ h₂ h₃ => .str h₁.symm (fun l => (h₂ l).symm) (fun l c c' h h' => (h₃ l c' c h' h).symm)
    | _, _, .fn h h' => .fn h.symm h'.symm
  theorem EqvA.symm : ∀ {x y : ATy}, EqvA x y → EqvA y x
    | _, _, .ex h => .ex h.symm
end

/-- The field of one side has a partner on the other. -/
theorem look_partner {r r' : Row} (h : ∀ l, (r.look l).isSome = (r'.look l).isSome) {l : Label} {c : STy}
    (hc : r.look l = some c) : ∃ c', r'.look l = some c' := by
  have := h l; rw [hc] at this
  exact Option.isSome_iff_exists.mp this.symm

mutual
  theorem Eqv.trans : ∀ {s t u : STy}, Eqv s t → Eqv t u → Eqv s u
    | _, _, _, .var, .var => .var
    | _, _, _, .int, .int => .int
    | _, _, _, .bool, .bool => .bool
    | _, _, _, .typ h, .typ h' => .typ (h.trans h')
    | _, _, _, .str h₁ h₂ h₃, .str k₁ k₂ k₃ => .str (h₁.trans k₁) (fun l => (h₂ l).trans (k₂ l))
        (fun l c c' h h' => (look_partner h₂ h).elim fun d hd => (h₃ l c d h hd).trans (k₃ l d c' hd h'))
    | _, _, _, .fn h h', .fn k k' => .fn (h.trans k) (h'.trans k')
  theorem EqvA.trans : ∀ {x y z : ATy}, EqvA x y → EqvA y z → EqvA x z
    | _, _, _, .ex h, .ex h' => .ex (h.trans h')
end

mutual
  theorem Eqv.rename : ∀ {s t : STy} (f : Nat → Nat), Eqv s t → Eqv (s.rename f) (t.rename f)
    | _, _, _, .var => .var
    | _, _, _, .int => .int
    | _, _, _, .bool => .bool
    | _, _, f, .typ h => .typ (h.rename f)
    | _, _, f, .str h₁ h₂ h₃ => .str (by rw [Row.rename_rest, Row.rename_rest, h₁])
        (fun l => by rw [Row.look_rename, Row.look_rename, Option.isSome_map, Option.isSome_map, h₂ l])
        (fun l c c' h h' => by
          rw [Row.look_rename, Option.map_eq_some_iff] at h h'
          obtain ⟨d, hd, rfl⟩ := h; obtain ⟨d', hd', rfl⟩ := h'
          exact (h₃ l d d' hd hd').rename f)
    | _, _, f, .fn h h' => .fn (h.rename _) (h'.rename _)
  theorem EqvA.rename : ∀ {x y : ATy} (f : Nat → Nat), EqvA x y → EqvA (x.rename f) (y.rename f)
    | _, _, _, .ex h => .ex (h.rename _)
end

/-- Substitutions with equivalent images, read at the kinds of Γ. -/
structure Subst.EqvOn (σ τ : Subst) (Γ : KCtx) : Prop where
  ty : ∀ i, Γ[i]? = some .ty → OneML.Eqv (σ.ty i) (τ.ty i)
  row : ∀ i L, Γ[i]? = some (.row L) → EqvT (σ.row i) (τ.row i)

theorem Subst.EqvOn.lift {σ τ : Subst} {Γ : KCtx} (h : σ.EqvOn τ Γ) (ks : List Kind) :
    (σ.lift ks.length).EqvOn (τ.lift ks.length) (ks ++ Γ) where
  ty i hi := by
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]; exact .var
    · simp only [hlt, ite_false]; rw [List.getElem?_append_right (by omega)] at hi
      exact (h.ty _ hi).rename _
  row i L hi := by
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]; exact Eqv.refl _
    · simp only [hlt, ite_false]; rw [List.getElem?_append_right (by omega)] at hi
      exact (h.row _ _ hi).rename _

/-- Equivalent types, filled in with equivalent things, are equivalent. -/
theorem eqv_str_subst {σ τ : Subst} {Γ Δ : KCtx} (h : σ.EqvOn τ Γ) (hσ : σ.Valid Γ Δ) (hτ : τ.Valid Γ Δ)
    {r r' : Row} (hr : (STy.str r).Fine Γ) (hr' : (STy.str r').Fine Γ) (h₁ : r.rest = r'.rest)
    (h₂ : ∀ l, (r.look l).isSome = (r'.look l).isSome)
    (h₃ : ∀ l c c', r.look l = some c → r'.look l = some c' → Eqv (c.subst σ) (c'.subst τ)) :
    Eqv (.str (r.subst σ)) (.str (r'.subst τ)) := by
  have hrow : ∀ j, r'.rest = some j → EqvT (σ.row j) (τ.row j) := fun j hj => by
    obtain ⟨L, hL, -⟩ := hr'.2.1.2.2 j hj; exact h.row j L hL
  refine .str ?_ (fun l => ?_) (fun l c c' hc hc' => ?_)
  · rw [Row.subst_rest, Row.subst_rest, h₁]
    cases hj : r'.rest with
    | none => rfl
    | some j => cases hrow j hj with | str h _ _ => exact h
  · rw [Row.look_subst hσ hr, Row.look_subst hτ hr']
    have := h₂ l
    cases hc : r.look l <;> cases hc' : r'.look l <;> simp only [hc, hc'] at this ⊢
    · rw [h₁]
      cases hj : r'.rest with
      | none => rfl
      | some j => cases hrow j hj with | str _ h _ => exact h l
    · cases this
    · cases this
    · rfl
  · rw [Row.look_subst hσ hr] at hc
    rw [Row.look_subst hτ hr'] at hc'
    have := h₂ l
    cases hd : r.look l <;> cases hd' : r'.look l <;> simp only [hd, hd'] at this hc hc'
    · rw [h₁] at hc
      cases hj : r'.rest with
      | none => rw [hj] at hc; cases hc
      | some j =>
        rw [hj] at hc hc'
        cases hrow j hj with | str _ _ h => exact h l c c' hc hc'
    · cases this
    · cases this
    · cases hc; cases hc'; exact h₃ l _ _ hd hd'

mutual
  theorem Eqv.subst : ∀ {s t : STy} {σ τ : Subst} {Γ Δ : KCtx}, Eqv s t → σ.EqvOn τ Γ → σ.Valid Γ Δ →
      τ.Valid Γ Δ → s.Fine Γ → t.Fine Γ → Eqv (s.subst σ) (t.subst τ)
    | _, _, _, _, _, _, .var, h, _, _, hs, _ => h.ty _ hs.1
    | _, _, _, _, _, _, .int, _, _, _, _, _ => .int
    | _, _, _, _, _, _, .bool, _, _, _, _, _ => .bool
    | _, _, _, _, _, _, .typ e, h, hσ, hτ, hs, ht => .typ (EqvA.subst e h hσ hτ hs ht)
    | _, _, _, _, _, _, .str h₁ h₂ h₃, h, hσ, hτ, hs, ht =>
        eqv_str_subst h hσ hτ hs ht h₁ h₂ (fun l c c' hc hc' =>
          Eqv.subst (h₃ l c c' hc hc') h hσ hτ (Row.look_fine hs hc) (Row.look_fine ht hc'))
    | _, _, _, _, _, _, .fn (ks := ks) e e', h, hσ, hτ, hs, ht =>
        .fn (Eqv.subst e (h.lift ks) (hσ.lift ks) (hτ.lift ks) ⟨hs.1.1, hs.2.1⟩ ⟨ht.1.1, ht.2.1⟩)
          (EqvA.subst e' (h.lift ks) (hσ.lift ks) (hτ.lift ks) ⟨hs.1.2, hs.2.2⟩ ⟨ht.1.2, ht.2.2⟩)
  theorem EqvA.subst : ∀ {x y : ATy} {σ τ : Subst} {Γ Δ : KCtx}, EqvA x y → σ.EqvOn τ Γ → σ.Valid Γ Δ →
      τ.Valid Γ Δ → x.Fine Γ → y.Fine Γ → EqvA (x.subst σ) (y.subst τ)
    | _, _, _, _, _, _, .ex (ks := ks) e, h, hσ, hτ, hs, ht =>
        .ex (Eqv.subst e (h.lift ks) (hσ.lift ks) (hτ.lift ks) hs ht)
end

/-! ## Small and plain, by fields -/

mutual
  theorem Row.small_iff : ∀ r : Row, r.small = true ↔ (∀ f ∈ r.fields, f.2.small = true) ∧ r.rest = none
    | .nil => by simp [Row.small, Row.fields, Row.rest]
    | .cons l s r => by simp [Row.small, Row.fields, Row.rest, Row.small_iff r, and_assoc]
    | .tail t => by simpa [Row.small, Row.fields, Row.rest] using Tail.small_iff t
  theorem Tail.small_iff : ∀ t : Tail, t.small = true ↔ (∀ f ∈ t.fields, f.2.small = true) ∧ t.rest = none
    | .var _ => by simp [Tail.small, Tail.fields, Tail.rest]
    | .nest r => by simpa [Tail.small, Tail.fields, Tail.rest] using Row.small_iff r
end

mutual
  theorem Row.plain_iff : ∀ r : Row, r.plain = true ↔ ∀ f ∈ r.fields, f.2.plain = true
    | .nil => by simp [Row.plain, Row.fields]
    | .cons l s r => by simp [Row.plain, Row.fields, Row.plain_iff r]
    | .tail t => by simpa [Row.plain, Row.fields] using Tail.plain_iff t
  theorem Tail.plain_iff : ∀ t : Tail, t.plain = true ↔ ∀ f ∈ t.fields, f.2.plain = true
    | .var _ => by simp [Tail.plain, Tail.fields]
    | .nest r => by simpa [Tail.plain, Tail.fields] using Row.plain_iff r
end

mutual
  theorem Eqv.small : ∀ {s t : STy} {Γ : KCtx}, Eqv s t → t.WF Γ → s.small = true → t.small = true
    | _, _, _, .var, _, _ | _, _, _, .int, _, _ | _, _, _, .bool, _, _ => rfl
    | _, _, _, .typ e, ht, h => EqvA.small e ht h
    | _, _, _, .str (r := r) (r' := r') h₁ h₂ h₃, ht, h => by
        have h : r.small = true := h
        obtain ⟨hf, hr⟩ := (Row.small_iff r).mp h
        refine (Row.small_iff r').mpr ⟨fun f hm => ?_, h₁ ▸ hr⟩
        have hl := ht.1.look hm
        obtain ⟨c, hc⟩ := look_partner (fun l => (h₂ l).symm) hl
        exact Eqv.small (h₃ _ _ _ hc hl) ((Row.wf_iff _ r').mp ht.2 f hm) (hf _ (Row.look_mem hc))
    | _, _, _, .fn e e', ht, h => by
        simp only [STy.small, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, Eqv.small e ht.1 h.1.2⟩, EqvA.small e' ht.2 h.2⟩
  theorem EqvA.small : ∀ {x y : ATy} {Γ : KCtx}, EqvA x y → y.WF Γ → x.small = true → y.small = true
    | _, _, _, .ex e, ht, h => by
        simp only [ATy.small, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, Eqv.small e ht h.2⟩
end

mutual
  theorem Eqv.plain : ∀ {s t : STy} {Γ : KCtx}, Eqv s t → t.WF Γ → s.plain = true → t.plain = true
    | _, _, _, .var, _, _ | _, _, _, .int, _, _ | _, _, _, .bool, _, _ => rfl
    | _, _, _, .typ e, ht, h => EqvA.plain e ht h
    | _, _, _, .str (r := r) (r' := r') h₁ h₂ h₃, ht, h => by
        have h : r.plain = true := h
        have hf := (Row.plain_iff r).mp h
        refine (Row.plain_iff r').mpr fun f hm => ?_
        have hl := ht.1.look hm
        obtain ⟨c, hc⟩ := look_partner (fun l => (h₂ l).symm) hl
        exact Eqv.plain (h₃ _ _ _ hc hl) ((Row.wf_iff _ r').mp ht.2 f hm) (hf _ (Row.look_mem hc))
    | _, _, _, .fn e e', ht, h => by
        simp only [STy.plain, Bool.and_eq_true] at h ⊢
        exact ⟨⟨h.1.1, Eqv.plain e ht.1 h.1.2⟩, EqvA.plain e' ht.2 h.2⟩
  theorem EqvA.plain : ∀ {x y : ATy} {Γ : KCtx}, EqvA x y → y.WF Γ → x.plain = true → y.plain = true
    | _, _, _, .ex e, ht, h => by
        simp only [ATy.plain, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, Eqv.plain e ht h.2⟩
end

end OneML
