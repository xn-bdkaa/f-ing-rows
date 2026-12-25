import OneML.CheckerSound
import OneML.Look

/-!
# OneML: the checker accepts everything that works with exact choices (theorem 3, second half)

`Opp s s' u u'`: `s` and `s'` have `u` and `u'` at the same place, reached through record fields.

`Exact ks s s' w`: each variable of `ks` occurs in `s'`, and *wherever* it occurs, its choice is what `s`
has there: the type itself for a `type` component, the fields left over for a rest.

`SubX` are the rules with exact choices only. `sub_complete`: whatever they allow, the checker accepts.
This does not mention how the checker looks for its choices.
-/

namespace OneML

open RowModules (Label Tm)

inductive Opp : STy → STy → STy → STy → Prop
  | here {s s'} : Opp s s' s s'
  | field {l r r' c c' u u'} : r.look l = some c → r'.look l = some c' → Opp c c' u u' →
      Opp (.str r) (.str r') u u'

/-- `[= a]`, a type component. -/
abbrev tyIs (a : STy) : STy := .typ (.ex [] a)

structure Exact (ks : List Kind) (s s' : STy) (w : Wits) : Prop where
  ty : ∀ i, ks[i]? = some .ty → (∃ a, Opp s s' (tyIs a) (tyIs (.var i))) ∧
    ∀ a, Opp s s' (tyIs a) (tyIs (.var i)) → Eqv (w.ty i) a
  row : ∀ i L, ks[i]? = some (.row L) →
    (∃ r r', Opp s s' (.str r) (.str r') ∧ r'.rest = some i) ∧
    ∀ r r', Opp s s' (.str r) (.str r') → r'.rest = some i → EqvT (w.row i) (r.leftover r' L)

mutual
  /-- `Γ ⊢ Σ ≤ Σ'` with exact choices. -/
  inductive SubX : KCtx → STy → STy → Prop
    | var {Γ i} : SubX Γ (.var i) (.var i)
    | int {Γ} : SubX Γ .int .int
    | bool {Γ} : SubX Γ .bool .bool
    | typ {Γ x y} : SubXA Γ x y → SubXA Γ y x → SubX Γ (.typ x) (.typ y)
    | str {Γ r r'} : (∀ l c', r'.look l = some c' → (r.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → SubX Γ c c') →
        (∀ j, r'.rest = some j → r.rest = some j) → SubX Γ (.str r) (.str r')
    | fn {Γ ks s x ks' s' x'} (w : Wits) : w.Valid (ks' ++ Γ) ks → Exact ks s' s w →
        SubX (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubXA (ks' ++ Γ) (x.subst (w.inst ks.length ks'.length)) x' →
        SubX Γ (.fn ks s x) (.fn ks' s' x')
  inductive SubXA : KCtx → ATy → ATy → Prop
    | ex {Γ ks s ks' s'} (w : Wits) : w.Valid (ks ++ Γ) ks' → Exact ks' s s' w →
        SubX (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length)) → SubXA Γ (.ex ks s) (.ex ks' s')
end

/-! ## Exact derivations are derivations -/

/-- `r ≤ r'` by looking up each field. -/
theorem SubR.of_look {Γ : KCtx} {r : Row} : ∀ (r' : Row),
    (∀ f ∈ r'.fields, ∃ c, r.look f.1 = some c ∧ Sub Γ c f.2) →
      (∀ j, r'.rest = some j → r.rest = some j) → SubR Γ r r'
  | .nil, _, _ => .nil
  | .cons l s r₂, h, ht => by
      obtain ⟨c, hc, hs⟩ := h (l, s) (List.mem_cons_self ..)
      obtain ⟨p, hp⟩ := Row.look_some hc
      exact .cons hp hs (SubR.of_look r₂ (fun f hf => h f (List.mem_cons_of_mem _ hf)) ht)
  | .tail (.var j), _, ht => .rest (ht j rfl)
  | .tail (.nest r₂), h, ht => .nest (SubR.of_look r₂ h ht)

mutual
  theorem SubX.sub : ∀ {Γ : KCtx} {s t : STy}, SubX Γ s t → t.Fine Γ → s.Fine Γ → Sub Γ s t
    | _, _, _, .var, _, _ => .var
    | _, _, _, .int, _, _ => .int
    | _, _, _, .bool, _, _ => .bool
    | _, _, _, .typ h h', ht, hs => .typ (SubXA.sub h ht hs) (SubXA.sub h' hs ht)
    | _, _, _, .str h₁ h₂ h₃, ht, hs => .str (.of_look _ (fun f hf => by
        have hl := ht.2.1.look hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
        exact ⟨c, hc, SubX.sub (h₂ _ _ _ hc hl) (Row.look_fine ht hl) (Row.look_fine hs hc)⟩) h₃)
    | _, _, _, .fn w hw _ h h', ht, hs => .fn w hw
        (SubX.sub h (STy.Fine.subst hw.inst ⟨hs.1.1, hs.2.1⟩) ⟨ht.1.1, ht.2.1⟩)
        (SubXA.sub h' ⟨ht.1.2, ht.2.2⟩ (ATy.Fine.subst hw.inst ⟨hs.1.2, hs.2.2⟩))
  theorem SubXA.sub : ∀ {Γ : KCtx} {x y : ATy}, SubXA Γ x y → y.Fine Γ → x.Fine Γ → SubA Γ x y
    | _, _, _, .ex w hw _ h, hy, hx => .ex w hw (SubX.sub h (STy.Fine.subst hw.inst hy) hx)
end

/-! ## What the checker's search finds -/

mutual
  theorem Row.findTy_found {i : Nat} {r : Row} {a : STy} : ∀ (r' : Row), Row.findTy i r r' = some a →
      ∃ l c c', (l, c') ∈ r'.fields ∧ r.look l = some c ∧ STy.findTy i c c' = some a
    | .nil, h => by simp [Row.findTy] at h
    | .cons l s' r₂, h => by
        simp only [Row.findTy] at h
        rcases orElse_some h with h | h
        · split at h
          · rename_i p s hac
            exact ⟨l, s, s', List.mem_cons_self .., by simp [Row.look, hac], h⟩
          · cases h
        · obtain ⟨k, c, c', hm, hl, hf⟩ := Row.findTy_found r₂ h
          exact ⟨k, c, c', List.mem_cons_of_mem _ hm, hl, hf⟩
    | .tail t, h => Tail.findTy_found t (by simpa [Row.findTy] using h)
  theorem Tail.findTy_found {i : Nat} {r : Row} {a : STy} : ∀ (t : Tail), Tail.findTy i r t = some a →
      ∃ l c c', (l, c') ∈ t.fields ∧ r.look l = some c ∧ STy.findTy i c c' = some a
    | .var _, h => by simp [Tail.findTy] at h
    | .nest r', h => Row.findTy_found r' (by simpa [Tail.findTy] using h)
end

mutual
  theorem Row.findRow_found {i : Nat} {L : List Label} {r : Row} {a : Tail} : ∀ (r' : Row),
      Row.findRow i L r r' = some a →
      ∃ l c c', (l, c') ∈ r'.fields ∧ r.look l = some c ∧ STy.findRow i L c c' = some a
    | .nil, h => by simp [Row.findRow] at h
    | .cons l s' r₂, h => by
        simp only [Row.findRow] at h
        rcases orElse_some h with h | h
        · split at h
          · rename_i p s hac
            exact ⟨l, s, s', List.mem_cons_self .., by simp [Row.look, hac], h⟩
          · cases h
        · obtain ⟨k, c, c', hm, hl, hf⟩ := Row.findRow_found r₂ h
          exact ⟨k, c, c', List.mem_cons_of_mem _ hm, hl, hf⟩
    | .tail t, h => Tail.findRow_found t (by simpa [Row.findRow] using h)
  theorem Tail.findRow_found {i : Nat} {L : List Label} {r : Row} {a : Tail} : ∀ (t : Tail),
      Tail.findRow i L r t = some a →
      ∃ l c c', (l, c') ∈ t.fields ∧ r.look l = some c ∧ STy.findRow i L c c' = some a
    | .var _, h => by simp [Tail.findRow] at h
    | .nest r', h => Row.findRow_found r' (by simpa [Tail.findRow] using h)
end

theorem orElse_isSome {α} {a b : Option α} (h : a.isSome ∨ b.isSome) : (a <|> b).isSome := by
  cases a <;> simp_all

mutual
  theorem Row.findTy_some {i : Nat} {r : Row} {l : Label} {c c' : STy} : ∀ (r' : Row),
      (l, c') ∈ r'.fields → r.look l = some c → (STy.findTy i c c').isSome → (Row.findTy i r r').isSome
    | .nil, h, _, _ => by simp [Row.fields] at h
    | .cons k s' r₂, h, hl, hf => by
        simp only [Row.findTy]
        apply orElse_isSome
        simp only [Row.fields, List.mem_cons] at h
        rcases h with h | h
        · cases h
          obtain ⟨p, hp⟩ := Row.look_some hl
          left; simp only [hp]; exact hf
        · exact .inr (Row.findTy_some r₂ h hl hf)
    | .tail t, h, hl, hf => by simpa [Row.findTy] using Tail.findTy_some t h hl hf
  theorem Tail.findTy_some {i : Nat} {r : Row} {l : Label} {c c' : STy} : ∀ (t : Tail),
      (l, c') ∈ t.fields → r.look l = some c → (STy.findTy i c c').isSome → (Tail.findTy i r t).isSome
    | .var _, h, _, _ => by simp [Tail.fields] at h
    | .nest r', h, hl, hf => by simpa [Tail.findTy] using Row.findTy_some r' h hl hf
end

mutual
  theorem Row.findRow_some {i : Nat} {L : List Label} {r : Row} {l : Label} {c c' : STy} : ∀ (r' : Row),
      (l, c') ∈ r'.fields → r.look l = some c → (STy.findRow i L c c').isSome → (Row.findRow i L r r').isSome
    | .nil, h, _, _ => by simp [Row.fields] at h
    | .cons k s' r₂, h, hl, hf => by
        simp only [Row.findRow]
        apply orElse_isSome
        simp only [Row.fields, List.mem_cons] at h
        rcases h with h | h
        · cases h
          obtain ⟨p, hp⟩ := Row.look_some hl
          left; simp only [hp]; exact hf
        · exact .inr (Row.findRow_some r₂ h hl hf)
    | .tail t, h, hl, hf => by simpa [Row.findRow] using Tail.findRow_some t h hl hf
  theorem Tail.findRow_some {i : Nat} {L : List Label} {r : Row} {l : Label} {c c' : STy} : ∀ (t : Tail),
      (l, c') ∈ t.fields → r.look l = some c → (STy.findRow i L c c').isSome → (Tail.findRow i L r t).isSome
    | .var _, h, _, _ => by simp [Tail.fields] at h
    | .nest r', h, hl, hf => by simpa [Tail.findRow] using Row.findRow_some r' h hl hf
end

/-- What is found for a type variable is opposite an occurrence of it. -/
theorem findTy_opp {i : Nat} {Γ : KCtx} : ∀ (s s' : STy) {a : STy}, s'.WF Γ → STy.findTy i s s' = some a →
    Opp s s' (tyIs a) (tyIs (.var i))
  | s, .typ (.ex ks t), a, _, h => by
      unfold STy.findTy at h
      split at h
      · rename_i heq
        cases heq
        split at h
        · split at h
          · rename_i e; cases h; subst e; exact .here
          · cases h
        · cases h
      · rename_i heq; cases heq
      · cases h
  | s, .str r', a, hs', h => by
      cases s with
      | str r =>
        obtain ⟨l, c, c', hm, hl, hf⟩ := Row.findTy_found r' (by simpa [STy.findTy] using h)
        have hl' := hs'.1.look hm
        have := Row.look_wt (fun _ => 0) 1 hl'
        exact .field hl hl' (findTy_opp c c' ((Row.wf_iff Γ r').mp hs'.2 _ hm) hf)
      | _ => simp [STy.findTy] at h
  | s, .var _, _, _, h => by cases s <;> simp [STy.findTy] at h
  | s, .int, _, _, h => by cases s <;> simp [STy.findTy] at h
  | s, .bool, _, _, h => by cases s <;> simp [STy.findTy] at h
  | s, .fn _ _ _, _, _, h => by cases s <;> simp [STy.findTy] at h
termination_by _ s' => s'.wt (fun _ => 0) 1
decreasing_by simp only [STy.wt]; omega

theorem opp_findTy {i : Nat} {s s' u u' : STy} (h : Opp s s' u u') : ∀ {a : STy}, u = tyIs a →
    u' = tyIs (.var i) → (STy.findTy i s s').isSome := by
  induction h with
  | here => rintro a rfl rfl; simp [STy.findTy]
  | field hl hl' _ ih =>
    intro a e e'
    simpa [STy.findTy] using Row.findTy_some _ (Row.look_mem hl') hl (ih e e')

/-- What is found for a rest is what is left over at an occurrence of it. -/
theorem findRow_opp {i : Nat} {L : List Label} {Γ : KCtx} : ∀ (s s' : STy) {a : Tail}, s'.WF Γ →
    STy.findRow i L s s' = some a →
    ∃ r r', Opp s s' (.str r) (.str r') ∧ r'.rest = some i ∧ a = r.leftover r' L
  | s, .str r', a, hs', h => by
      cases s with
      | str r =>
        simp only [STy.findRow] at h
        split at h
        · rename_i hr; cases h; exact ⟨r, r', .here, hr, rfl⟩
        · obtain ⟨l, c, c', hm, hl, hf⟩ := Row.findRow_found r' h
          have hl' := hs'.1.look hm
          have := Row.look_wt (fun _ => 0) 1 hl'
          obtain ⟨q, q', ho, hq⟩ := findRow_opp c c' ((Row.wf_iff Γ r').mp hs'.2 _ hm) hf
          exact ⟨q, q', .field hl hl' ho, hq⟩
      | _ => simp [STy.findRow] at h
  | s, .typ _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .var _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .int, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .bool, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .fn _ _ _, _, _, h => by cases s <;> simp [STy.findRow] at h
termination_by _ s' => s'.wt (fun _ => 0) 1
decreasing_by simp only [STy.wt]; omega

theorem opp_findRow {i : Nat} {L : List Label} {s s' u u' : STy} (h : Opp s s' u u') : ∀ {r r' : Row},
    u = .str r → u' = .str r' → r'.rest = some i → (STy.findRow i L s s').isSome := by
  induction h with
  | here => rintro r r' rfl rfl hr; simp [STy.findRow, hr]
  | field hl hl' _ ih =>
    intro q q' e e' hr
    simp only [STy.findRow]
    split
    · rfl
    · exact Row.findRow_some _ (Row.look_mem hl') hl (ih e e' hr)

/-! ## Occurrences and leftovers, up to the order of fields -/

theorem Opp.eqv {s₁ s₁' u₁ u₁' : STy} (h : Opp s₁ s₁' u₁ u₁') : ∀ {s s' : STy}, Eqv s s₁ → Eqv s' s₁' →
    ∃ u u', Opp s s' u u' ∧ Eqv u u₁ ∧ Eqv u' u₁' := by
  induction h with
  | here => exact fun e e' => ⟨_, _, .here, e, e'⟩
  | field hl hl' _ ih =>
    intro s s' e e'
    cases e with
    | str _ h₂ h₃ => cases e' with
      | str _ k₂ k₃ =>
        obtain ⟨c, hc⟩ := look_partner (fun l => (h₂ l).symm) hl
        obtain ⟨c', hc'⟩ := look_partner (fun l => (k₂ l).symm) hl'
        obtain ⟨u, u', ho, hu, hu'⟩ := ih (h₃ _ _ _ hc hl) (k₃ _ _ _ hc' hl')
        exact ⟨u, u', .field hc hc' ho, hu, hu'⟩

theorem Opp.fine {Γ : KCtx} {s s' u u' : STy} (h : Opp s s' u u') : (s.Fine Γ → u.Fine Γ) := by
  induction h with
  | here => exact id
  | field hl _ _ ih => exact fun hs => ih (Row.look_fine hs hl)

theorem Row.leftover_fields (r r' : Row) (L : List Label) : (Row.tail (r.leftover r' L)).fields =
    r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1) := by
  unfold Row.leftover
  dsimp only
  split
  · rename_i h _; rw [h]; rfl
  · exact Row.ofFlat_fields _ _

theorem Row.leftover_rest (r r' : Row) (L : List Label) : (Row.tail (r.leftover r' L)).rest = r.rest := by
  unfold Row.leftover
  dsimp only
  split
  · rename_i h; rw [h]; rfl
  · exact Row.ofFlat_rest _ _

theorem Row.leftover_look {Γ : KCtx} {r r' : Row} {L : List Label} (hr : (STy.str r).WF Γ) {l : Label}
    {c : STy} : (Row.tail (r.leftover r' L)).look l = some c ↔ r.look l = some c ∧ l ∉ r'.labels ∧ l ∉ L := by
  have hw := (Row.leftover_wf r' L hr.1 hr.2).1
  constructor
  · intro h
    have := Row.look_mem h
    rw [Row.leftover_fields, List.mem_filter] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨hr.1.look this.1, this.2⟩
  · rintro ⟨h, h₁, h₂⟩
    apply hw.look
    rw [Row.leftover_fields, List.mem_filter]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨Row.look_mem h, h₁, h₂⟩

theorem labels_eqv {Γ : KCtx} {r r₁ : Row} (hr : r.Ok Γ) (hr₁ : r₁.Ok Γ)
    (h : ∀ l, (r.look l).isSome = (r₁.look l).isSome) (l : Label) : l ∈ r.labels ↔ l ∈ r₁.labels := by
  have := h l
  constructor
  · intro hl
    apply Classical.byContradiction; intro hn
    rw [hr₁.look_none.mpr hn] at this
    exact hr.look_none.mp (by simpa using this) hl
  · intro hl
    apply Classical.byContradiction; intro hn
    rw [hr.look_none.mpr hn] at this
    exact hr₁.look_none.mp (by simpa using this.symm) hl

theorem leftover_eqv {Γ Δ : KCtx} {r r' r₁ r₁' : Row} (L : List Label) (hr : (STy.str r).WF Γ)
    (hr₁ : (STy.str r₁).WF Γ) (hr' : r'.Ok Δ) (hr₁' : r₁'.Ok Δ) (e : Eqv (.str r) (.str r₁))
    (e' : Eqv (.str r') (.str r₁')) : EqvT (r.leftover r' L) (r₁.leftover r₁' L) := by
  cases e with
  | str h₁ h₂ h₃ => cases e' with
    | str _ k₂ _ =>
      have hm := labels_eqv hr' hr₁' k₂
      refine .str (by rw [Row.leftover_rest, Row.leftover_rest, h₁]) (fun l => ?_) (fun l c c' hc hc' =>
        h₃ l c c' ((Row.leftover_look hr).mp hc).1 ((Row.leftover_look hr₁).mp hc').1)
      rw [Bool.eq_iff_iff, Option.isSome_iff_exists, Option.isSome_iff_exists]
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨a, b, d⟩ := (Row.leftover_look hr).mp hc
        obtain ⟨c', hc'⟩ := look_partner h₂ a
        exact ⟨c', (Row.leftover_look hr₁).mpr ⟨hc', fun h => b ((hm l).mpr h), d⟩⟩
      · rintro ⟨c, hc⟩
        obtain ⟨a, b, d⟩ := (Row.leftover_look hr₁).mp hc
        obtain ⟨c', hc'⟩ := look_partner (fun l => (h₂ l).symm) a
        exact ⟨c', (Row.leftover_look hr).mpr ⟨hc', fun h => b ((hm l).mp h), d⟩⟩

/-! ## The checker finds exact choices -/

theorem KCtx.Lacks.eqv {Γ : KCtx} {t t' : Tail} {L : List Label} (e : EqvT t t')
    (ht : (STy.str (.tail t)).WF Γ) (ht' : (STy.str (.tail t')).WF Γ) (h : (Row.tail t).Lacks Γ L) :
    (Row.tail t').Lacks Γ L := by
  cases e with
  | str h₁ h₂ _ =>
    exact ⟨fun l hl => h.1 l ((labels_eqv ht.1 ht'.1 h₂ l).mpr hl), fun j hj => h.2 j (h₁.trans hj)⟩

theorem wits_find {Γ Δ : KCtx} {ks : List Kind} {s s' s₁ s₁' : STy} {w : Wits} (hw : w.Valid Γ ks)
    (hx : Exact ks s s' w) (e : Eqv s s₁) (e' : Eqv s' s₁') (hs : s.Fine Γ) (hs₁ : s₁.Fine Γ)
    (hs' : s'.Fine Δ) (hs₁' : s₁'.Fine Δ) : ∃ w₁, wits Γ ks s₁ s₁' = some w₁ ∧
      (∀ i, ks[i]? = some .ty → Eqv (w.ty i) (w₁.ty i)) ∧
      ∀ i L, ks[i]? = some (.row L) → EqvT (w.row i) (w₁.row i) := by
  -- each type variable
  have hty : ∀ i, ks[i]? = some .ty → ∃ a, STy.findTy i s₁ s₁' = some a ∧ Eqv (w.ty i) a ∧ a.small = true := by
    intro i hi
    obtain ⟨⟨a, ha⟩, hall⟩ := hx.ty i hi
    obtain ⟨u, u', ho, hu, hu'⟩ := ha.eqv e.symm e'.symm
    have : (STy.findTy i s₁ s₁').isSome := by
      cases hu with | typ hu => cases hu with | ex hu => cases hu' with | typ hu' => cases hu' with
        | ex hu' => cases hu' with | var => exact opp_findTy ho rfl rfl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
    obtain ⟨v, v', hv, ev, ev'⟩ := (findTy_opp s₁ s₁' hs₁'.2 hb).eqv e e'
    cases ev with | typ ev => cases ev with | ex ev => cases ev' with | typ ev' => cases ev' with
      | ex ev' => cases ev' with
        | var =>
          have eb := (hall _ hv).trans ev
          exact ⟨b, hb, eb, eb.small (STy.findTy_wf s₁' s₁ hs₁.2 hb) (hw.ty i hi).1⟩
  -- each rest
  have hrow : ∀ i L, ks[i]? = some (.row L) → ∃ a, STy.findRow i L s₁ s₁' = some a ∧ EqvT (w.row i) a ∧
      a.plain = true ∧ (Row.tail a).lacksB Γ L = true := by
    intro i L hi
    obtain ⟨⟨r, r', ha, hr'⟩, hall⟩ := hx.row i L hi
    obtain ⟨u, u', ho, hu, hu'⟩ := ha.eqv e.symm e'.symm
    have : (STy.findRow i L s₁ s₁').isSome := by
      cases hu with | str => cases hu' with
        | str h => exact opp_findRow ho rfl rfl (h.trans hr')
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
    obtain ⟨q, q', hq, hqr, rfl⟩ := findRow_opp s₁ s₁' hs₁'.2 hb
    obtain ⟨v, v', hv, ev, ev'⟩ := hq.eqv e e'
    have hq₁ : (STy.str q).Fine Γ := hq.fine hs₁
    have hv₁ : v.Fine Γ := hv.fine hs
    have oppR : ∀ {a a' b b' : STy}, Opp a a' b b' → a'.Fine Δ → b'.Fine Δ := by
      intro a a' b b' h
      induction h with
      | here => exact id
      | field _ hl _ ih => exact fun hs => ih (Row.look_fine hs hl)
    have hq₂ := oppR hq hs₁'
    have hv₂ := oppR hv hs'
    cases ev with
    | str h₁ h₂ h₃ => cases ev' with
      | str k₁ k₂ k₃ =>
        have eb : EqvT (w.row i) (q.leftover q' L) := (hall _ _ hv (k₁.trans hqr)).trans
          (leftover_eqv L hv₁.2 hq₁.2 hv₂.2.1 hq₂.2.1 (.str h₁ h₂ h₃) (.str k₁ k₂ k₃))
        have hf := hw.row i L hi
        have hwf := STy.findRow_wf s₁' s₁ hs₁.2 hb
        exact ⟨_, hb, eb, Eqv.plain eb hwf hf.plain,
          Row.lacksB_iff.mpr (KCtx.Lacks.eqv eb hf.fine.2 hwf hf.lacks)⟩
  -- so the search succeeds
  have hget : ∀ i, i < ks.length → ∃ k, ks[i]? = some k := fun i hi => ⟨ks[i], List.getElem?_eq_getElem hi⟩
  let w₁ : Wits :=
    { ty := fun i => match ks[i]? with
        | some .ty => (STy.findTy i s₁ s₁').getD .int
        | _ => .int
      row := fun i => match ks[i]? with
        | some (.row L) => (STy.findRow i L s₁ s₁').getD (.nest .nil)
        | _ => .nest .nil }
  have h₁ : ∀ i, ks[i]? = some .ty → ∀ a, STy.findTy i s₁ s₁' = some a → w₁.ty i = a := by
    intro i hi a ha; simp [w₁, hi, ha]
  have h₂ : ∀ i L, ks[i]? = some (.row L) → ∀ a, STy.findRow i L s₁ s₁' = some a → w₁.row i = a := by
    intro i L hi a ha; simp [w₁, hi, ha]
  refine ⟨w₁, ?_, fun i hi => ?_, fun i L hi => ?_⟩
  · have hc : ((List.range ks.length).all fun i => match ks[i]? with
        | some .ty => (STy.findTy i s₁ s₁').isSome
        | some (.row L) => (STy.findRow i L s₁ s₁').isSome
        | none => false) = true := by
      refine List.all_eq_true.mpr fun i hi => ?_
      obtain ⟨k, hk⟩ := hget i (List.mem_range.mp hi)
      cases k with
      | ty => obtain ⟨a, ha, -⟩ := hty i hk; simp [hk, ha]
      | row L => obtain ⟨a, ha, -⟩ := hrow i L hk; simp [hk, ha]
    have ho : w₁.ok Γ ks = true := by
      refine List.all_eq_true.mpr fun i hi => ?_
      obtain ⟨k, hk⟩ := hget i (List.mem_range.mp hi)
      cases k with
      | ty => obtain ⟨a, ha, -, hs⟩ := hty i hk; simp only [hk, Wits.okAt, h₁ i hk a ha]; exact hs
      | row L =>
        obtain ⟨a, ha, -, hp, hl⟩ := hrow i L hk
        simp only [hk, Wits.okAt, h₂ i L hk a ha, Bool.and_eq_true]; exact ⟨hp, hl⟩
    simp only [wits]
    exact ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨hc, ho⟩)
  · obtain ⟨a, ha, hea, -⟩ := hty i hi; rw [h₁ i hi a ha]; exact hea
  · obtain ⟨a, ha, hea, -⟩ := hrow i L hi; rw [h₂ i L hi a ha]; exact hea

theorem inst_eqvOn {w w₁ : Wits} {ks : List Kind} (Γ : KCtx) (m : Nat)
    (h : ∀ i, ks[i]? = some .ty → Eqv (w.ty i) (w₁.ty i))
    (h' : ∀ i L, ks[i]? = some (.row L) → EqvT (w.row i) (w₁.row i)) :
    (w.inst ks.length m).EqvOn (w₁.inst ks.length m) (ks ++ Γ) where
  ty i hi := by
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]; rw [List.getElem?_append_left hlt] at hi; exact h i hi
    · simp only [hlt, ite_false]; exact .var
  row i L hi := by
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]; rw [List.getElem?_append_left hlt] at hi; exact h' i L hi
    · simp only [hlt, ite_false]; exact Eqv.refl _

/-! ## Completeness -/

mutual
  theorem Row.restAccess_of_rest : ∀ {r : Row} {j : Nat}, restLabel ∉ r.labels → r.rest = some j →
      ∃ p, r.restAccess = some (p, j)
    | .nil, _, _, h => by simp [Row.rest] at h
    | .cons k s r, _, hn, h => by
        simp only [Row.labels, Row.fields, List.map_cons, List.mem_cons, not_or] at hn
        simp only [Row.restAccess, show k ≠ restLabel from fun e => hn.1 e.symm, ite_false]
        exact Row.restAccess_of_rest (r := r) hn.2 h
    | .tail t, _, hn, h => by
        obtain ⟨p, hp⟩ := Tail.restAccess_of_rest (t := t) hn h
        exact ⟨p, by simpa [Row.restAccess] using hp⟩
  theorem Tail.restAccess_of_rest : ∀ {t : Tail} {j : Nat}, restLabel ∉ t.fields.map Prod.fst →
      t.rest = some j → ∃ p, t.restAccess = some (p, j)
    | .var i, _, _, h => by simp only [Tail.rest] at h; cases h; exact ⟨_, rfl⟩
    | .nest r, _, hn, h => by
        obtain ⟨p, hp⟩ := Row.restAccess_of_rest (r := r) hn h
        exact ⟨restLabel :: p, by simp [Tail.restAccess, hp]⟩
end

theorem subR_some {Γ : KCtx} {r : Row} (hn : restLabel ∉ r.labels) : ∀ (r' : Row),
    (∀ f ∈ r'.fields, ∃ c, r.look f.1 = some c ∧ ∃ e, sub Γ c f.2 = some e) →
      (∀ j, r'.rest = some j → r.rest = some j) → ∃ e, subR Γ r r' = some e
  | .nil, _, _ => ⟨_, by rw [subR]⟩
  | .cons l t r₂, h, ht => by
      obtain ⟨c, hc, e, he⟩ := h (l, t) (List.mem_cons_self ..)
      obtain ⟨p, hp⟩ := Row.look_some hc
      obtain ⟨e', he'⟩ := subR_some hn r₂ (fun f hf => h f (List.mem_cons_of_mem _ hf)) ht
      dsimp only at he hp
      apply Option.isSome_iff_exists.mp
      rw [subR]
      split
      · rename_i hac; rw [hp] at hac; cases hac
      · rename_i q s hac
        rw [hp] at hac; cases hac
        rw [he, he']; rfl
  | .tail (.var j), _, ht => by
      obtain ⟨p, hp⟩ := Row.restAccess_of_rest hn (ht j rfl)
      exact ⟨.rcons restLabel (projs (.var 0) p) .rnil, by rw [subR, hp]; simp⟩
  | .tail (.nest r₂), h, ht => by
      obtain ⟨e, he⟩ := subR_some hn r₂ h ht
      exact ⟨_, by rw [subR, he]; rfl⟩

mutual
  theorem SubX.complete : ∀ {Γ : KCtx} {s t s₁ t₁ : STy}, SubX Γ s t → Eqv s s₁ → Eqv t t₁ →
      s.Fine Γ → t.Fine Γ → s₁.Fine Γ → t₁.Fine Γ → ∃ e, sub Γ s₁ t₁ = some e
    | _, _, _, _, _, .var, .var, .var, _, _, _, _ => ⟨_, by rw [sub]; exact ite_eq_left rfl⟩
    | _, _, _, _, _, .int, .int, .int, _, _, _, _ => ⟨_, by rw [sub]⟩
    | _, _, _, _, _, .bool, .bool, .bool, _, _, _, _ => ⟨_, by rw [sub]⟩
    | _, _, _, _, _, .typ h h', .typ e, .typ e', hs, ht, hs₁, ht₁ => by
        obtain ⟨a, ha⟩ := SubXA.complete h e e' hs ht hs₁ ht₁
        obtain ⟨b, hb⟩ := SubXA.complete h' e' e ht hs ht₁ hs₁
        exact ⟨_, by rw [sub, ha, hb]⟩
    | Γ, _, _, _, _, .str (r := r) (r' := r') h₁ h₂ h₃, .str (r' := r₁) e₁ e₂ e₃,
        .str (r' := r₁') k₁ k₂ k₃, hs, ht, hs₁, ht₁ => by
        have : ∃ e, subR Γ r₁ r₁' = some e := by
          refine subR_some hs₁.2.1.2.1 r₁' (fun f hf => ?_) (fun j hj => ?_)
          · have hl' := ht₁.2.1.look hf
            obtain ⟨c', hc'⟩ := look_partner (fun l => (k₂ l).symm) hl'
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hc')
            obtain ⟨d, hd⟩ := look_partner e₂ hc
            exact ⟨d, hd, SubX.complete (h₂ _ _ _ hc hc') (e₃ _ _ _ hc hd) (k₃ _ _ _ hc' hl')
              (Row.look_fine hs hc) (Row.look_fine ht hc') (Row.look_fine hs₁ hd) (Row.look_fine ht₁ hl')⟩
          · rw [← e₁]; exact h₃ j (k₁.trans hj)
        obtain ⟨e, he⟩ := this
        exact Option.isSome_iff_exists.mp (by rw [sub, he]; rfl)
    | Γ, _, _, _, _, .fn (ks := ks) (ks' := ks') w hw hx h h', .fn e e', .fn k k', hs, ht, hs₁, ht₁ => by
        have fs : STy.Fine (ks ++ Γ) _ := ⟨hs.1.1, hs.2.1⟩
        have fs₁ : STy.Fine (ks ++ Γ) _ := ⟨hs₁.1.1, hs₁.2.1⟩
        have fx : ATy.Fine (ks ++ Γ) _ := ⟨hs.1.2, hs.2.2⟩
        have fx₁ : ATy.Fine (ks ++ Γ) _ := ⟨hs₁.1.2, hs₁.2.2⟩
        have ft : STy.Fine (ks' ++ Γ) _ := ⟨ht.1.1, ht.2.1⟩
        have ft₁ : STy.Fine (ks' ++ Γ) _ := ⟨ht₁.1.1, ht₁.2.1⟩
        obtain ⟨w₁, hw₁, ew, ew'⟩ := wits_find hw hx k e ft ft₁ fs fs₁
        have hv₁ := wits_valid ft₁ hw₁
        have hσ := inst_eqvOn Γ ks'.length ew ew'
        obtain ⟨a, ha⟩ := SubX.complete h k (Eqv.subst e hσ hw.inst hv₁.inst fs fs₁) ft
          (STy.Fine.subst hw.inst fs) ft₁ (STy.Fine.subst hv₁.inst fs₁)
        obtain ⟨b, hb⟩ := SubXA.complete h' (EqvA.subst e' hσ hw.inst hv₁.inst fx fx₁) k'
          (ATy.Fine.subst hw.inst fx) ⟨ht.1.2, ht.2.2⟩ (ATy.Fine.subst hv₁.inst fx₁) ⟨ht₁.1.2, ht₁.2.2⟩
        apply Option.isSome_iff_exists.mp
        rw [sub]
        split
        · rename_i hn; rw [hw₁] at hn; cases hn
        · rename_i w₂ hn
          rw [hw₁] at hn; cases hn
          rw [ha, hb]; rfl
  theorem SubXA.complete : ∀ {Γ : KCtx} {x y x₁ y₁ : ATy}, SubXA Γ x y → EqvA x x₁ → EqvA y y₁ →
      x.Fine Γ → y.Fine Γ → x₁.Fine Γ → y₁.Fine Γ → ∃ e, subA Γ x₁ y₁ = some e
    | Γ, _, _, _, _, .ex (ks := ks) w hw hx h, .ex e, .ex k, fx, fy, fx₁, fy₁ => by
        obtain ⟨w₁, hw₁, ew, ew'⟩ := wits_find hw hx e k (s := _) fx fx₁ fy fy₁
        have hv₁ := wits_valid (s := _) fx₁ hw₁
        have hσ := inst_eqvOn Γ ks.length ew ew'
        obtain ⟨a, ha⟩ := SubX.complete h e (Eqv.subst k hσ hw.inst hv₁.inst fy fy₁) fx
          (STy.Fine.subst hw.inst fy) fx₁ (STy.Fine.subst hv₁.inst fy₁)
        apply Option.isSome_iff_exists.mp
        rw [subA]
        split
        · rename_i hn; rw [hw₁] at hn; cases hn
        · rename_i w₂ hn
          rw [hw₁] at hn; cases hn
          rw [ha]; rfl
end

/-- **Whatever the rules allow with exact choices, the checker accepts.** -/
theorem sub_complete {Γ : KCtx} {s t : STy} (hs : s.Fine Γ) (ht : t.Fine Γ) (h : SubX Γ s t) :
    ∃ e, sub Γ s t = some e := h.complete (.refl s) (.refl t) hs ht hs ht

end OneML
