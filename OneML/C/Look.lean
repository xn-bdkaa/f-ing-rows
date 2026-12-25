import OneML.C.WellFormed
import OneML.C.Stable

/-!
# OneML with type constructors: looking up fields, and canonical forms

`r.look l` is the type of field `l`, wherever it sits in `r`. The canonical form of a record only depends on what its
fields are, not on their order (`Row.canon_ext`).
-/

namespace OneML.C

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

theorem Row.look_size (b : Kind → Nat) (u : Nat) {l : Label} {r : Row} {s : STy} (h : r.look l = some s) :
    s.wt b u + u ≤ r.wt b u := (Row.look_some h).elim fun _ h => Row.access_size h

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

theorem Row.look_subst_hit (σ : Subst) {l : Label} {r : Row} {c : STy} (h : r.look l = some c) :
    (r.subst σ).look l = some (c.subst σ) := by
  obtain ⟨p, hp⟩ := Row.look_some h
  simp [Row.look, Row.access_subst σ hp]

/-! ## Canonical forms -/

theorem insertField_mem {f x : Label × STy} : ∀ {fs : List (Label × STy)},
    x ∈ insertField f fs ↔ x = f ∨ x ∈ fs
  | [] => by simp [insertField]
  | g :: gs => by
      simp only [insertField]
      split
      · simp
      · simp only [List.mem_cons, insertField_mem (fs := gs)]
        exact ⟨fun h => h.elim (.inr ∘ .inl) (·.elim .inl (.inr ∘ .inr)),
          fun h => h.elim (.inr ∘ .inl) (·.elim .inl (.inr ∘ .inr))⟩

mutual
  theorem Row.canon_mem {x : Label × STy} : ∀ r : Row, x ∈ r.canon ↔ ∃ f ∈ r.fields, x = (f.1, f.2.canon)
    | .nil => by simp [Row.canon, Row.fields]
    | .cons l s r => by
        simp only [Row.canon, Row.fields, insertField_mem, Row.canon_mem r, List.mem_cons]
        constructor
        · rintro (h | ⟨f, hf, h⟩)
          · exact ⟨_, .inl rfl, h⟩
          · exact ⟨f, .inr hf, h⟩
        · rintro ⟨f, rfl | hf, h⟩
          · exact .inl h
          · exact .inr ⟨f, hf, h⟩
    | .tail t => Tail.canon_mem t
  theorem Tail.canon_mem {x : Label × STy} : ∀ t : Tail, x ∈ t.canon ↔ ∃ f ∈ t.fields, x = (f.1, f.2.canon)
    | .var _ => by simp [Tail.canon, Tail.fields]
    | .nest r => Row.canon_mem r
end

abbrev Strict (fs : List (Label × STy)) : Prop := fs.Pairwise fun a b => a.1 < b.1

theorem insertField_strict {f : Label × STy} : ∀ {fs : List (Label × STy)}, Strict fs → (∀ g ∈ fs, g.1 ≠ f.1) →
    Strict (insertField f fs)
  | [], _, _ => by simp [insertField, Strict]
  | g :: gs, h, hn => by
      simp only [Strict, List.pairwise_cons] at h
      simp only [insertField]
      split
      · rename_i hle
        have hlt : f.1 < g.1 := by
          rcases Classical.em (g.1 ≤ f.1) with k | k
          · exact absurd (Std.le_antisymm k hle) (hn g (List.mem_cons_self ..))
          · exact Std.not_le.mp k
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hlt
        · exact Std.lt_trans hlt (h.1 x hx)
      · rename_i hle
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
          insertField_strict h.2 fun x hx => hn x (List.mem_cons_of_mem _ hx)⟩
        rcases insertField_mem.mp hx with rfl | hx
        · exact Std.not_le.mp hle
        · exact h.1 x hx

mutual
  theorem Row.canon_strict : ∀ r : Row, (r.fields.map Prod.fst).Nodup → Strict r.canon
    | .nil, _ => .nil
    | .cons l s r, h => by
        simp only [Row.fields, List.map_cons, List.nodup_cons] at h
        refine insertField_strict (Row.canon_strict r h.2) fun g hg e => h.1 ?_
        obtain ⟨f, hf, rfl⟩ := (Row.canon_mem r).mp hg
        exact List.mem_map.mpr ⟨f, hf, e⟩
    | .tail t, h => Tail.canon_strict t h
  theorem Tail.canon_strict : ∀ t : Tail, (t.fields.map Prod.fst).Nodup → Strict t.canon
    | .var _, _ => .nil
    | .nest r, h => Row.canon_strict r h
end

theorem Strict.ext : ∀ {fs gs : List (Label × STy)}, Strict fs → Strict gs → (∀ x, x ∈ fs ↔ x ∈ gs) → fs = gs
  | [], [], _, _, _ => rfl
  | [], g :: _, _, _, h => by have := (h g).mpr (List.mem_cons_self ..); cases this
  | f :: _, [], _, _, h => by have := (h f).mp (List.mem_cons_self ..); cases this
  | f :: fs, g :: gs, hf, hg, h => by
      have pf := List.pairwise_cons.mp hf
      have pg := List.pairwise_cons.mp hg
      have e : f = g := by
        rcases List.mem_cons.mp ((h f).mp (List.mem_cons_self ..)) with e | hm
        · exact e
        · rcases List.mem_cons.mp ((h g).mpr (List.mem_cons_self ..)) with e | hm'
          · exact e.symm
          · exact absurd (Std.lt_trans (pf.1 g hm') (pg.1 f hm)) (Std.lt_irrefl)
      subst e
      congr 1
      refine Strict.ext pf.2 pg.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
      · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with rfl | hm
        · exact absurd (pf.1 _ hx) (Std.lt_irrefl)
        · exact hm
      · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with rfl | hm
        · exact absurd (pg.1 _ hx) (Std.lt_irrefl)
        · exact hm

/-- Records with the same fields, up to canonical form, have the same canonical form. -/
theorem Row.canon_ext {Γ : KCtx} {r r' : Row} (hr : r.Ok Γ) (hr' : r'.Ok Γ)
    (h : ∀ l c, r.look l = some c → ∃ c', r'.look l = some c' ∧ c.canon = c'.canon)
    (h' : ∀ l c, r'.look l = some c → ∃ c', r.look l = some c' ∧ c.canon = c'.canon) : r.canon = r'.canon := by
  refine Strict.ext (Row.canon_strict r hr.1) (Row.canon_strict r' hr'.1) fun x => ?_
  rw [Row.canon_mem, Row.canon_mem]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨c, hc, e⟩ := h f.1 f.2 (hr.look hf)
    exact ⟨(f.1, c), Row.look_mem hc, by rw [e]⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨c, hc, e⟩ := h' f.1 f.2 (hr'.look hf)
    exact ⟨(f.1, c), Row.look_mem hc, by rw [e]⟩

end OneML.C
