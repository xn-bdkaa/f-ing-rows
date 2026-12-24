import RowModules.LogRel
import RowModules.InterpCoe
import RowModules.InterpMono
import RowModules.MonoR

/-!
# Coherence without binders (step 4 of `docs/levels.md`, 2026-12-23)

A *conversion* from `s` to `t` is a relation between values (`Conv`): what a coercion does, or several in a
row. For signatures without binders:
* `Conv.coherent`: two conversions from `s` to `t` take related values to related values, whatever
  signatures they pass through;
* `Conv.comp`, `Conv.refl`: conversions compose, and the identity is one.
* `cfns_conv`: the coercions the official checker generates are conversions. So converting through `m₁` or
  through `m₂` gives related results (`coeT_two_ways`), and sealing in two steps behaves like sealing in
  one (`coeT_trans_coherent`).

So `A → W₁ → U` and `A → W₂ → U` behave alike. This is the step that coherence of rule (fct) needs: a field
of a row is converted into the chosen row, and out of it again. That rule itself is in
`CoherenceRow.lean`.
-/

namespace RowModules
open ETm
open Interp (MonoR msz tag tag_le msz_le)

/-! ## Fields of values -/

/-- The value at a path. -/
def ETm.getP : ETm → List Label → Option ETm
  | v, [] => some v
  | v, l :: p => (v.get l).bind (·.getP p)

theorem V_path {β : String → VRel} {ρ : REnv} : ∀ (p : List Label) {T A : FTy} {v w : ETm},
    T.lookupPath p = some A → T.V β ρ v w → ∃ a a', v.getP p = some a ∧ w.getP p = some a' ∧ A.V β ρ a a'
  | [], _, _, v, w, h, hv => by
      simp only [FTy.lookupPath, Option.some.injEq] at h; subst h; exact ⟨v, w, rfl, rfl, hv⟩
  | l :: p, _, _, _, _, h, hv => by
      simp only [FTy.lookupPath, Option.bind_eq_some_iff] at h
      obtain ⟨B, hB, h⟩ := h
      obtain ⟨b, b', e, e', hb⟩ := V_lookup hB hv
      obtain ⟨a, a', f, f', ha⟩ := V_path p h hb
      exact ⟨a, a', by simp [ETm.getP, e, f], by simp [ETm.getP, e', f'], ha⟩

theorem Row2.tailAccess_tailVar : ∀ {r : Row2} {p : List Label} {j : Nat}, r.tailAccess = some (p, j) →
    r.tailVar = some j
  | .nil, _, _, h => by simp [Row2.tailAccess] at h
  | .cons _ _ r, _, _, h => by
      simp only [Row2.tailAccess] at h; split at h
      · cases h
      · exact Row2.tailAccess_tailVar (r := r) h
  | .tail (.var _), _, _, h => by
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at h
      simp [Row2.tailVar, Tail2.tailVar, h.2]
  | .tail (.nest r), _, _, h => by
      simp only [Row2.tailAccess, Option.map_eq_some_iff] at h
      obtain ⟨⟨_, _⟩, h, e⟩ := h
      simp only [Prod.mk.injEq] at e
      exact e.2 ▸ Row2.tailAccess_tailVar (r := r) h

/-- The value has the record structure of `r`. -/
def Row2.Shape : Row2 → ETm → Prop
  | .nil, w => w = .rnil
  | .cons l _ r, w => ∃ a w', w = .rcons l a w' ∧ r.Shape w'
  | .tail (.var _), w => ∃ a, w = .rcons tailLabel a .rnil
  | .tail (.nest r), w => ∃ a, w = .rcons tailLabel a .rnil ∧ r.Shape a

theorem V_shape {β : String → VRel} {ρ : REnv} : ∀ (r : Row2) {v w : ETm}, r.tr.V β ρ v w →
    r.Shape v ∧ r.Shape w
  | .nil, _, _, ⟨e, e'⟩ => ⟨e, e'⟩
  | .cons _ _ r, _, _, ⟨_, _, _, _, e, e', _, h⟩ =>
      have := V_shape r h; ⟨⟨_, _, e, this.1⟩, ⟨_, _, e', this.2⟩⟩
  | .tail (.var _), _, _, ⟨_, _, _, _, e, e', _, f, f'⟩ => by
      subst f; subst f'; exact ⟨⟨_, e⟩, ⟨_, e'⟩⟩
  | .tail (.nest r), _, _, ⟨_, _, _, _, e, e', h, f, f'⟩ => by
      subst f; subst f'
      have := V_shape r h
      exact ⟨⟨_, e, this.1⟩, ⟨_, e', this.2⟩⟩

/-- Records with related fields and tails are related. -/
theorem V_of_fields {β : String → VRel} {ρ : REnv} : ∀ (r : Row2) {w w' : ETm}, r.Shape w → r.Shape w' →
    r.labels.Nodup → tailLabel ∉ r.labels →
    (∀ l p c, r.access l = some (p, c) → (l, c) ∈ r.fields → ∃ a a', w.getP p = some a ∧
      w'.getP p = some a' ∧ c.tr.V β ρ a a') →
    (∀ p j, r.tailAccess = some (p, j) → ∃ a a', w.getP p = some a ∧ w'.getP p = some a' ∧ ρ j a a') →
    r.tr.V β ρ w w'
  | .nil, _, _, h, h', _, _, _, _ => ⟨h, h'⟩
  | .cons l c r, _, _, ⟨a, w, e, h⟩, ⟨a', w', e', h'⟩, nd, nt, hf, ht => by
      subst e; subst e'
      simp only [Row2.labels, Row2.fields, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd nt
      refine ⟨a, w, a', w', rfl, rfl, ?_, V_of_fields r h h' nd.2 nt.2 (fun k p c' hk hm => ?_) fun p j hj => ?_⟩
      · obtain ⟨b, b', f, f', hb⟩ := hf l [l] c (by simp [Row2.access]) (by simp [Row2.fields])
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some, Option.some.injEq] at f f'
        subst f; subst f'; exact hb
      · have hkl : k ≠ l := fun e => nd.1 (e ▸ List.mem_map.mpr ⟨_, hm, rfl⟩)
        have hac : (Row2.cons l c r).access k = some (p, c') := by
          simp only [Row2.access, Ne.symm hkl, ite_false, Ne.symm nt.1]; exact hk
        obtain ⟨b, b', f, f', hb⟩ := hf k p c' hac (List.mem_cons_of_mem _ hm)
        obtain ⟨q, p', rfl, hq⟩ := Row2.access_shape hk
        have hq : q ≠ l := by rcases hq with rfl | rfl; exact hkl; exact nt.1
        simp only [ETm.getP, ETm.get, hq, ite_false] at f f'
        exact ⟨b, b', by simpa [ETm.getP] using f, by simpa [ETm.getP] using f', hb⟩
      · have hac : (Row2.cons l c r).tailAccess = some (p, j) := by
          simp only [Row2.tailAccess, Ne.symm nt.1, ite_false]; exact hj
        obtain ⟨b, b', f, f', hb⟩ := ht p j hac
        obtain ⟨p', rfl⟩ := Row2.tailAccess_shape hj
        simp only [ETm.getP, ETm.get, nt.1, ite_false] at f f'
        exact ⟨b, b', by simpa [ETm.getP] using f, by simpa [ETm.getP] using f', hb⟩
  | .tail (.var j), _, _, ⟨a, e⟩, ⟨a', e'⟩, _, _, _, ht => by
      subst e; subst e'
      obtain ⟨b, b', f, f', hb⟩ := ht [tailLabel] j rfl
      simp only [ETm.getP, ETm.get, ite_true, Option.bind_some, Option.some.injEq] at f f'
      subst f; subst f'
      exact ⟨a, .rnil, a', .rnil, rfl, rfl, hb, rfl, rfl⟩
  | .tail (.nest r), _, _, ⟨a, e, h⟩, ⟨a', e', h'⟩, nd, nt, hf, ht => by
      subst e; subst e'
      refine ⟨a, .rnil, a', .rnil, rfl, rfl, V_of_fields r h h' nd nt (fun k p c' hk hm => ?_)
        (fun p j hj => ?_), rfl, rfl⟩
      · obtain ⟨b, b', f, f', hb⟩ := hf k (tailLabel :: p) c' (by simp [Row2.access, hk]) hm
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some] at f f'
        exact ⟨b, b', f, f', hb⟩
      · obtain ⟨b, b', f, f', hb⟩ := ht (tailLabel :: p) j (by simp [Row2.tailAccess, hj])
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some] at f f'
        exact ⟨b, b', f, f', hb⟩

/-! ## Functors without binders -/

/-- The value `v` is a functor: its type abstraction evaluates to a function. -/
def IsFct (v : ETm) : Prop := ∃ e f, v = .tlam e ∧ Ev e (.lam f)
/-- Applied to `a`, it returns the package of `r`. -/
def App (v a r : ETm) : Prop := ∃ e f, v = .tlam e ∧ Ev e (.lam f) ∧ Ev (f.sub1 a) (.pack r)

theorem ext_zero (R ρ : REnv) : REnv.ext 0 R ρ = ρ := by funext i; simp [REnv.ext]

theorem V_fct {β : String → VRel} {ρ : REnv} {s x : Sig2} {v w : ETm} :
    (Sig2.fct [] s (.ex [] x)).tr.V β ρ v w ↔ IsFct v ∧ IsFct w ∧ ∀ a a', s.tr.V β ρ a a' →
      ∃ r r', App v a r ∧ App w a' r' ∧ x.tr.V β ρ r r' := by
  simp only [Sig2.tr, ASig2.tr, List.length_nil, FTy.V, ext_zero]
  constructor
  · rintro ⟨e, e', rfl, rfl, h⟩
    obtain ⟨_, _, h₁, h₂, f, f', rfl, rfl, hf⟩ := h REnv.none REnv.none_vals
    refine ⟨⟨_, _, rfl, h₁⟩, ⟨_, _, rfl, h₂⟩, fun a a' ha => ?_⟩
    obtain ⟨_, _, k₁, k₂, r, r', rfl, rfl, R, -, hr⟩ := hf a a' ha
    exact ⟨r, r', ⟨_, _, rfl, h₁, k₁⟩, ⟨_, _, rfl, h₂, k₂⟩, hr⟩
  · rintro ⟨⟨e, f, rfl, h₁⟩, ⟨e', f', rfl, h₂⟩, h⟩
    refine ⟨e, e', rfl, rfl, fun R _ => ⟨_, _, h₁, h₂, f, f', rfl, rfl, fun a a' ha => ?_⟩⟩
    obtain ⟨r, r', ⟨_, _, e₁, k₁, k₁'⟩, ⟨_, _, e₂, k₂, k₂'⟩, hr⟩ := h a a' ha
    cases e₁; cases e₂
    cases h₁.det k₁; cases h₂.det k₂
    exact ⟨_, _, k₁', k₂', r, r', rfl, rfl, REnv.none, REnv.none_vals, hr⟩

theorem App.det {v a r r' : ETm} (h : App v a r) (h' : App v a r') : r = r' := by
  obtain ⟨_, _, rfl, h₁, h₂⟩ := h
  obtain ⟨_, _, e, k₁, k₂⟩ := h'
  cases e; cases h₁.det k₁; cases h₂.det k₂; rfl

/-! ## Conversions -/

/-- What a coercion does to values. -/
abbrev Fn := ETm → ETm → Prop

/-- `v` is a value with the structure of `s`: records have its fields, functors are functions. What the functors do is
not said: a converted functor is a wrapper around the given one, so conversions need no more than this. -/
inductive Inh : Sig2 → ETm → Prop
  | leaf {s v} : (∀ r, s ≠ .str r) → (∀ s' x', s = .fct [] s' (.ex [] x') → IsFct v) → Ev v v → Inh s v
  | str {r : Row2} {v} : Ev v v → r.Shape v → (∀ l q c, r.access l = some (q, c) → ∃ a, v.getP q = some a) →
      (∀ l q c a, r.access l = some (q, c) → v.getP q = some a → Inh c a) →
      (∀ q j, r.tailAccess = some (q, j) → ∃ a, v.getP q = some a) → Inh (.str r) v

theorem Inh.val {s : Sig2} {v : ETm} (h : Inh s v) : Ev v v := by cases h <;> assumption

theorem inh_path {r : Row2} {v : ETm} (h : Inh (.str r) v) {l : Label} {q : List Label} {c : Sig2}
    (ha : r.access l = some (q, c)) : ∃ a, v.getP q = some a ∧ Inh c a := by
  cases h with
  | leaf h => exact absurd rfl (h r)
  | str _ _ e f _ => obtain ⟨a, h⟩ := e l q c ha; exact ⟨a, h, f l q c a ha h⟩

theorem inh_tail {r : Row2} {v : ETm} (h : Inh (.str r) v) {q : List Label} {j : Nat}
    (ha : r.tailAccess = some (q, j)) : ∃ a, v.getP q = some a := by
  cases h with
  | leaf h => exact absurd rfl (h r)
  | str _ _ _ _ t => exact t q j ha

theorem Inh.shape {r : Row2} {v : ETm} (h : Inh (.str r) v) : r.Shape v := by
  cases h with
  | leaf h => exact absurd rfl (h r)
  | str _ h _ _ _ => exact h

/-- Related values have the structure. -/
theorem Inh.of_V {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) : ∀ (N : Nat) {s : Sig2} {v w : ETm},
    s.ssz < N → s.tr.V β ρ v w → Inh s v ∧ Inh s w
  | 0, _, _, _, h, _ => by omega
  | N + 1, s, v, w, hN, h => by
    obtain ⟨ev, ew⟩ := V_vals hβ _ hρ h
    by_cases hs : ∃ r, s = .str r
    · obtain ⟨r, rfl⟩ := hs
      have sh := V_shape r h
      have sm : ∀ {l q c}, r.access l = some (q, c) → c.ssz < N := fun hac => by
        have := (Row2.fields_bound r _ (Row2.access_mem hac)).2
        simp only [Sig2.ssz] at hN this; omega
      refine ⟨.str ev sh.1 (fun l q c hac => ?_) (fun l q c a hac ha => ?_) (fun q j hj => ?_),
        .str ew sh.2 (fun l q c hac => ?_) (fun l q c a hac ha => ?_) (fun q j hj => ?_)⟩
      · obtain ⟨a, a', e, e', -⟩ := V_path q (Row2.access_tr hac) h; exact ⟨a, e⟩
      · obtain ⟨b, b', e, e', hV⟩ := V_path q (Row2.access_tr hac) h
        rw [ha] at e; cases e; exact (Inh.of_V hβ hρ N (sm hac) hV).1
      · obtain ⟨a, a', e, e', -⟩ := V_path q (Row2.tailAccess_tr hj) h; exact ⟨a, e⟩
      · obtain ⟨a, a', e, e', -⟩ := V_path q (Row2.access_tr hac) h; exact ⟨a', e'⟩
      · obtain ⟨b, b', e, e', hV⟩ := V_path q (Row2.access_tr hac) h
        rw [ha] at e'; cases e'; exact (Inh.of_V hβ hρ N (sm hac) hV).2
      · obtain ⟨a, a', e, e', -⟩ := V_path q (Row2.tailAccess_tr hj) h; exact ⟨a', e'⟩
    · exact ⟨.leaf (fun r e => hs ⟨r, e⟩) (fun s' x' e => by subst e; exact (V_fct.mp h).1) ev,
        .leaf (fun r e => hs ⟨r, e⟩) (fun s' x' e => by subst e; exact (V_fct.mp h).2.1) ew⟩

theorem Inh.l {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {s : Sig2} {v w : ETm}
    (h : s.tr.V β ρ v w) : Inh s v := (Inh.of_V hβ hρ _ (Nat.lt_succ_self _) h).1
theorem Inh.r {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {s : Sig2} {v w : ETm}
    (h : s.tr.V β ρ v w) : Inh s w := (Inh.of_V hβ hρ _ (Nat.lt_succ_self _) h).2

/-- A record of values is a value. -/
theorem shape_ev : ∀ (r : Row2) {w : ETm}, r.Shape w → r.labels.Nodup → tailLabel ∉ r.labels →
    (∀ l p c, r.access l = some (p, c) → ∃ a, w.getP p = some a ∧ Ev a a) →
    (∀ p j, r.tailAccess = some (p, j) → ∃ a, w.getP p = some a ∧ Ev a a) → Ev w w
  | .nil, _, h, _, _, _, _ => by cases h; exact .rnil
  | .cons l c r, _, ⟨a, w, e, h⟩, nd, nt, hf, ht => by
      subst e
      simp only [Row2.labels, Row2.fields, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd nt
      refine .rcons ?_ (shape_ev r h nd.2 nt.2 (fun k p c' hk => ?_) fun p j hj => ?_)
      · obtain ⟨b, f, hb⟩ := hf l [l] c (by simp [Row2.access])
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some, Option.some.injEq] at f
        subst f; exact hb
      · have hkl : k ≠ l := fun e => nd.1 (e ▸ List.mem_map.mpr ⟨_, Row2.access_mem hk, rfl⟩)
        have hac : (Row2.cons l c r).access k = some (p, c') := by
          simp only [Row2.access, Ne.symm hkl, ite_false, Ne.symm nt.1]; exact hk
        obtain ⟨b, f, hb⟩ := hf k p c' hac
        obtain ⟨q, p', rfl, hq⟩ := Row2.access_shape hk
        have hq : q ≠ l := by rcases hq with rfl | rfl; exact hkl; exact nt.1
        simp only [ETm.getP, ETm.get, hq, ite_false] at f
        exact ⟨b, by simpa [ETm.getP] using f, hb⟩
      · have hac : (Row2.cons l c r).tailAccess = some (p, j) := by
          simp only [Row2.tailAccess, Ne.symm nt.1, ite_false]; exact hj
        obtain ⟨b, f, hb⟩ := ht p j hac
        obtain ⟨p', rfl⟩ := Row2.tailAccess_shape hj
        simp only [ETm.getP, ETm.get, nt.1, ite_false] at f
        exact ⟨b, by simpa [ETm.getP] using f, hb⟩
  | .tail (.var j), _, ⟨a, e⟩, _, _, _, ht => by
      subst e
      obtain ⟨b, f, hb⟩ := ht [tailLabel] j rfl
      simp only [ETm.getP, ETm.get, ite_true, Option.bind_some, Option.some.injEq] at f
      subst f; exact .rcons hb .rnil
  | .tail (.nest r), _, ⟨a, e, h⟩, nd, nt, hf, ht => by
      subst e
      refine .rcons (shape_ev r h nd nt (fun k p c' hk => ?_) fun p j hj => ?_) .rnil
      · obtain ⟨b, f, hb⟩ := hf k (tailLabel :: p) c' (by simp [Row2.access, hk])
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some] at f
        exact ⟨b, f, hb⟩
      · obtain ⟨b, f, hb⟩ := ht (tailLabel :: p) j (by simp [Row2.tailAccess, hj])
        simp only [ETm.getP, ETm.get, ite_true, Option.bind_some] at f
        exact ⟨b, f, hb⟩

theorem getP_ev : ∀ (p : List Label) {v a : ETm}, Ev v v → v.getP p = some a → Ev a a
  | [], _, _, h, e => by simp only [ETm.getP, Option.some.injEq] at e; exact e ▸ h
  | _ :: p, v, _, h, e => by
      simp only [ETm.getP, Option.bind_eq_some_iff] at e
      obtain ⟨b, hb, e⟩ := e
      have get_ev : ∀ {v : ETm} {l : Label} {a : ETm}, Ev v v → v.get l = some a → Ev a a := by
        intro v l a h
        induction v with
        | rcons k x y _ ih =>
          cases h with | rcons h₁ h₂ =>
          intro e; simp only [ETm.get] at e; split at e
          · cases e; exact h₁
          · exact ih h₂ e
        | _ => intro e; simp [ETm.get] at e
      exact getP_ev p (get_ev h hb) e

/-- Defined on every value of `s`. -/
def Tot (s : Sig2) (g : Fn) : Prop := ∀ v, Inh s v → ∃ w, g v w

/-- `w` is a record of shape `r'` whose fields are those of `v`, of shape `r`, converted, and whose tail is
`v`'s. -/
def RecRel (r r' : Row2) (gl : Label → Fn) (v w : ETm) : Prop :=
  r'.Shape w ∧
  (∀ l q c q' c' a, r.access l = some (q, c) → r'.access l = some (q', c') → v.getP q = some a →
    ∃ b, w.getP q' = some b ∧ gl l a b) ∧
  ∀ j q q' a, r.tailAccess = some (q, j) → r'.tailAccess = some (q', j) → v.getP q = some a → w.getP q' = some a

/-- `w` converts its argument, calls `v`, and converts the result. -/
def FctRel (gd gc : Fn) (v w : ETm) : Prop :=
  IsFct w ∧ ∀ b a q r, gd b a → App v a q → gc q r → App w b r

/-- Conversions from `s` to `t`. -/
inductive Conv : Sig2 → Sig2 → Fn → Prop
  | val {t g} : (∀ v w, g v w → v = w) → Conv (.val t) (.val t) g
  | typ {t g} : (∀ v w, g v w → v = w) → Conv (.typ t) (.typ t) g
  | str {r r' g} (cs : Label → Sig2) (gl : Label → Fn) :
      (∀ p ∈ r'.fields, r.lookup p.1 = some (cs p.1)) → (∀ p ∈ r'.fields, Conv (cs p.1) p.2 (gl p.1)) →
      (∀ p ∈ r'.fields, Tot (cs p.1) (gl p.1)) → r.TailLe r' → (∀ v w, g v w → RecRel r r' gl v w) →
      Conv (.str r) (.str r') g
  /-- A row component carries no data: its value is passed on, or replaced by a dummy. The two rows can be converted
  into each other, as they are subtypes both ways. -/
  | rcomp {r r' g h h'} : Conv (.str r) (.str r') h → Tot (.str r) h → Conv (.str r') (.str r) h' →
      Tot (.str r') h' → (∀ v w, g v w → w = .lam .rnil ∨ (r = r' ∧ v = w)) → Conv (.rcomp r) (.rcomp r') g
  | fct {s x s' x' gd gc g} : Conv s' s gd → Conv x x' gc → Tot s' gd → Tot x gc →
      (∀ v w, g v w → FctRel gd gc v w) → Conv (.fct [] s (.ex [] x)) (.fct [] s' (.ex [] x')) g

/-- Related values of a row component accept related records. -/
theorem V_rcomp {β : String → VRel} {ρ : REnv} {r : Row2} {v w : ETm} : (Sig2.rcomp r).tr.V β ρ v w ↔
    ∃ e e', v = .lam e ∧ w = .lam e' ∧ ∀ a a', (Sig2.str r).tr.V β ρ a a' → Ev (e.sub1 a) .rnil ∧ Ev (e'.sub1 a') .rnil := by
  constructor
  · rintro ⟨e, e', h₁, h₂, h⟩
    refine ⟨e, e', h₁, h₂, fun a a' ha => ?_⟩
    obtain ⟨_, _, k₁, k₂, rfl, rfl⟩ := h a a' ha
    exact ⟨k₁, k₂⟩
  · rintro ⟨e, e', h₁, h₂, h⟩
    exact ⟨e, e', h₁, h₂, fun a a' ha => ⟨_, _, (h a a' ha).1, (h a a' ha).2, rfl, rfl⟩⟩

/-- Two converted values of a row component are related if each accepts the records of its side. -/
theorem V_rcomp_of {β : String → VRel} {ρ : REnv} {r : Row2} {w w' : ETm}
    (h : w = .lam .rnil ∨ ∃ e, w = .lam e ∧ ∀ a a', (Sig2.str r).tr.V β ρ a a' → Ev (e.sub1 a) .rnil)
    (h' : w' = .lam .rnil ∨ ∃ e, w' = .lam e ∧ ∀ a a', (Sig2.str r).tr.V β ρ a a' → Ev (e.sub1 a') .rnil) :
    (Sig2.rcomp r).tr.V β ρ w w' := by
  have k : ∃ e, w = .lam e ∧ ∀ a a', (Sig2.str r).tr.V β ρ a a' → Ev (e.sub1 a) .rnil := by
    rcases h with h | h
    · exact ⟨_, h, fun _ _ _ => .rnil⟩
    · exact h
  have k' : ∃ e, w' = .lam e ∧ ∀ a a', (Sig2.str r).tr.V β ρ a a' → Ev (e.sub1 a') .rnil := by
    rcases h' with h | h
    · exact ⟨_, h, fun _ _ _ => .rnil⟩
    · exact h
  obtain ⟨e, h₁, k⟩ := k
  obtain ⟨e', h₂, k'⟩ := k'
  exact V_rcomp.mpr ⟨e, e', h₁, h₂, fun a a' ha => ⟨k a a' ha, k' a a' ha⟩⟩

/-- **Coherence without binders.** Any two conversions from `s` to `t` take related values to related
values. -/
theorem Conv.coherent {s t : Sig2} {g₁ : Fn} (h₁ : Conv s t g₁) : ∀ {g₂ : Fn}, Conv s t g₂ →
    ∀ {Γ : Ctx2}, s.WF Γ → t.WF Γ → ∀ {β : String → VRel} {ρ : REnv}, (∀ b, (β b).Vals) → ρ.Vals →
    ∀ {v v' w w' : ETm}, s.tr.V β ρ v v' → g₁ v w → g₂ v' w' → t.tr.V β ρ w w' := by
  induction h₁ with
  | val e₁ => intro g₂ h₂ _ _ _ β ρ _ _ v v' w w' hv k₁ k₂; cases h₂ with
    | val e₂ => rw [← e₁ _ _ k₁, ← e₂ _ _ k₂]; exact hv
  | typ e₁ => intro g₂ h₂ _ _ _ β ρ _ _ v v' w w' hv k₁ k₂; cases h₂ with
    | typ e₂ => rw [← e₁ _ _ k₁, ← e₂ _ _ k₂]; exact hv
  | @str r r' _ cs gl hl hc _ ht hg ih =>
    intro g₂ h₂ Γ ws wt β ρ hβ hρ v v' w w' hv k₁ k₂
    cases h₂ with
    | str cs₂ gl₂ hl₂ hc₂ _ _ hg₂ =>
    obtain ⟨sh, fl, tl⟩ := hg _ _ k₁
    obtain ⟨sh', fl', tl'⟩ := hg₂ _ _ k₂
    refine V_of_fields r' sh sh' wt.1.1 wt.1.2 (fun l p c hac hm => ?_) fun p j hj => ?_
    · have h₁ := hl _ hm
      have h₂ := hl₂ _ hm
      simp only at h₁ h₂
      have e : cs₂ l = cs l := by rw [h₁] at h₂; exact (Option.some.inj h₂).symm
      obtain ⟨q, hq⟩ := Row2.access_of_lookup r ws.1.2 h₁
      obtain ⟨a, a', ha, ha', hV⟩ := V_path q (Row2.access_tr hq) hv
      obtain ⟨b, hb, k⟩ := fl _ _ _ _ _ _ hq hac ha
      obtain ⟨b', hb', k'⟩ := fl' _ _ _ _ _ _ hq hac ha'
      have hC := hc₂ _ hm
      simp only [e] at hC
      exact ⟨b, b', hb, hb', ih _ hm hC (Row2.WF_of_fields ws.2.2 _ (List.mem_of_lookup h₁))
        (Row2.WF_of_fields wt.2.2 _ hm) hβ hρ hV k k'⟩
    · have htv := Row2.tailAccess_tailVar hj
      rcases ht with e | e
      · rw [htv] at e; cases e
      · obtain ⟨q, hq⟩ := Row2.tailAccess_of_tailVar r ws.1.2 (e.symm.trans htv)
        obtain ⟨a, a', ha, ha', hV⟩ := V_path q (Row2.tailAccess_tr hq) hv
        exact ⟨a, a', tl _ _ _ _ hq hj ha, tl' _ _ _ _ hq hj ha', hV⟩
  | rcomp _ _ _ _ hg =>
    intro g₂ h₂ Γ ws wt β ρ hβ hρ v v' w w' hv k₁ k₂
    cases h₂ with
    | rcomp _ _ _ _ hg₂ =>
    obtain ⟨e, e', rfl, rfl, h⟩ := V_rcomp.mp hv
    refine V_rcomp_of ?_ ?_
    · rcases hg _ _ k₁ with h' | ⟨rfl, h'⟩
      · exact .inl h'
      · exact .inr ⟨e, h'.symm, fun a a' ha => (h a a' ha).1⟩
    · rcases hg₂ _ _ k₂ with h' | ⟨rfl, h'⟩
      · exact .inl h'
      · exact .inr ⟨e', h'.symm, fun a a' ha => (h a a' ha).2⟩
  | @fct s x s' x' gd gc _ _ _ td tc hg ihd ihc =>
    intro g₂ h₂ Γ ws wt β ρ hβ hρ v v' w w' hv k₁ k₂
    cases h₂ with
    | fct hd₂ hc₂ td₂ tc₂ hg₂ =>
    obtain ⟨-, -, hv⟩ := V_fct.mp hv
    obtain ⟨i₁, a₁⟩ := hg _ _ k₁
    obtain ⟨i₂, a₂⟩ := hg₂ _ _ k₂
    refine V_fct.mpr ⟨i₁, i₂, fun b b' hb => ?_⟩
    obtain ⟨a, ha⟩ := td b (Inh.l hβ hρ hb)
    obtain ⟨a', ha'⟩ := td₂ b' (Inh.r hβ hρ hb)
    obtain ⟨q, q', hq, hq', hQ⟩ := hv a a' (ihd hd₂ wt.2.1 ws.2.1 hβ hρ hb ha ha')
    obtain ⟨r, hr⟩ := tc q (Inh.l hβ hρ hQ)
    obtain ⟨r', hr'⟩ := tc₂ q' (Inh.r hβ hρ hQ)
    exact ⟨r, r', a₁ _ _ _ _ ha hq hr, a₂ _ _ _ _ ha' hq' hr',
      ihc hc₂ ws.2.2.2 wt.2.2.2 hβ hρ hQ hr hr'⟩

/-! ## Conversions compose -/

theorem Conv.weaken {s t : Sig2} {g g' : Fn} (h : Conv s t g) (hg : ∀ v w, g' v w → g v w) :
    Conv s t g' := by
  cases h with
  | val e => exact .val fun v w h => e v w (hg v w h)
  | typ e => exact .typ fun v w h => e v w (hg v w h)
  | str cs gl a b c d e => exact .str cs gl a b c d fun v w h => e v w (hg v w h)
  | rcomp a b c d e => exact .rcomp a b c d fun v w h => e v w (hg v w h)
  | fct a b c d e => exact .fct a b c d fun v w h => e v w (hg v w h)

/-- A conversion gives values of its target. -/
theorem Conv.inh {s t : Sig2} {g : Fn} (h : Conv s t g) (ht : Tot s g) {Γ : Ctx2} (ws : s.WF Γ)
    (wt : t.WF Γ) {v w : ETm} (hv : Inh s v) (k : g v w) : Inh t w := by
  clear ht
  induction h generalizing Γ v w with
  | val e => rw [← e _ _ k]; exact hv
  | typ e => rw [← e _ _ k]; exact hv
  | @str r r' _ cs gl hl hc _ tl hg ih =>
    obtain ⟨sh, fl, tf⟩ := hg _ _ k
    have F : ∀ l q c, r'.access l = some (q, c) → ∃ a, w.getP q = some a ∧ Inh c a := fun l q c hac => by
      have hm := Row2.access_mem hac
      obtain ⟨p, hp⟩ := Row2.access_of_lookup r ws.1.2 (hl _ hm)
      obtain ⟨a, ha, ia⟩ := inh_path hv hp
      obtain ⟨b, hb, kb⟩ := fl _ _ _ _ _ _ hp hac ha
      exact ⟨b, hb, ih _ hm (Row2.WF_of_fields ws.2.2 _ (Row2.access_mem hp)) (Row2.WF_of_fields wt.2.2 _ hm) ia kb⟩
    have T : ∀ q j, r'.tailAccess = some (q, j) → ∃ a, w.getP q = some a ∧ Ev a a := fun q j hj => by
      have tv := Row2.tailAccess_tailVar hj
      rcases tl with e | e
      · rw [tv] at e; cases e
      · obtain ⟨p, hp⟩ := Row2.tailAccess_of_tailVar r ws.1.2 (e.symm.trans tv)
        obtain ⟨a, ha⟩ := inh_tail hv hp
        exact ⟨a, tf _ _ _ _ hp hj ha, getP_ev p hv.val ha⟩
    refine .str (shape_ev r' sh wt.1.1 wt.1.2 (fun l p c h => ?_) T) sh (fun l q c h => ?_) (fun l q c a h ha => ?_)
      fun q j h => ?_
    · obtain ⟨a, ha, ia⟩ := F l p c h; exact ⟨a, ha, ia.val⟩
    · obtain ⟨a, ha, -⟩ := F l q c h; exact ⟨a, ha⟩
    · obtain ⟨a', ha', ia⟩ := F l q c h; rw [ha] at ha'; cases ha'; exact ia
    · obtain ⟨a, ha, -⟩ := T q j h; exact ⟨a, ha⟩
  | rcomp _ _ _ _ hg =>
    refine .leaf (fun _ e => by cases e) (fun _ _ e => by cases e) ?_
    rcases hg _ _ k with rfl | ⟨-, rfl⟩
    · exact .lam
    · exact hv.val
  | fct _ _ _ _ hg =>
    obtain ⟨i, -⟩ := hg _ _ k
    obtain ⟨e, f, rfl, h⟩ := id i
    exact .leaf (fun _ e => by cases e) (fun _ _ _ => i) .tlam

/-- First `g`, then `h`. -/
def Fn.seq (g h : Fn) : Fn := fun v w => ∃ u, g v u ∧ h u w

theorem Tot.seq {s m : Sig2} {g h : Fn} (hg : Conv s m g) (tg : Tot s g) (th : Tot m h) {Γ : Ctx2}
    (ws : s.WF Γ) (wm : m.WF Γ) : Tot s (g.seq h) := fun v hv => by
  obtain ⟨u, k⟩ := tg v hv
  obtain ⟨w, k'⟩ := th u (hg.inh tg ws wm hv k)
  exact ⟨w, u, k, k'⟩

theorem lookup_det {r : Row2} {l : Label} {c c' : Sig2} (h : r.lookup l = some c) (h' : (l, c') ∈ r.fields)
    (nd : r.labels.Nodup) : c' = c := by
  have := Row2.lookup_of_mem nd h'; rw [h] at this; exact (Option.some.inj this).symm

/-- **Conversions compose.** -/
theorem Conv.comp {m : Sig2} (hm : MonoR m) : ∀ {s t : Sig2} {g h : Fn}, Conv s m g → Conv m t h →
    ∀ {Γ : Ctx2}, s.WF Γ → m.WF Γ → t.WF Γ → Conv s t (g.seq h) := by
  induction hm with
  | val => intro s t g h hg hh _ _ _ _; cases hg with
    | val e => cases hh with
      | val e' => exact .val fun v w ⟨u, k, k'⟩ => (e v u k).trans (e' u w k')
  | typ => intro s t g h hg hh _ _ _ _; cases hg with
    | typ e => cases hh with
      | typ e' => exact .typ fun v w ⟨u, k, k'⟩ => (e v u k).trans (e' u w k')
  | @str m nd _ ih =>
    intro s t g h hg hh Γ ws wm wt
    cases hg with
    | @str r _ _ cs gl hl hc ht tl hg =>
    cases hh with
    | @str _ r' _ cs' gl' hl' hc' ht' tl' hh =>
    have mid : ∀ p ∈ r'.fields, (p.1, cs' p.1) ∈ m.fields := fun p hp => List.mem_of_lookup (hl' p hp)
    have lk : ∀ p ∈ r'.fields, r.lookup p.1 = some (cs p.1) := fun p hp => hl (p.1, cs' p.1) (mid p hp)
    have wr : ∀ p ∈ r'.fields, (cs p.1).WF Γ := fun p hp =>
      Row2.WF_of_fields ws.2.2 _ (List.mem_of_lookup (lk p hp))
    have wM : ∀ p ∈ r'.fields, (cs' p.1).WF Γ := fun p hp => Row2.WF_of_fields wm.2.2 _ (mid p hp)
    refine .str cs (fun l => (gl l).seq (gl' l)) lk
      (fun p hp => ih _ (mid p hp) (hc (p.1, cs' p.1) (mid p hp)) (hc' p hp) (wr p hp) (wM p hp)
        (Row2.WF_of_fields wt.2.2 _ hp))
      (fun p hp => Tot.seq (hc (p.1, cs' p.1) (mid p hp)) (ht (p.1, cs' p.1) (mid p hp)) (ht' p hp)
        (wr p hp) (wM p hp)) (tl.trans tl') ?_
    rintro v w ⟨u, k, k'⟩
    obtain ⟨-, f, tf⟩ := hg _ _ k
    obtain ⟨sh, f', tf'⟩ := hh _ _ k'
    refine ⟨sh, fun l q c q' c' a h₁ h₂ ha => ?_, fun j q q' a h₁ h₂ ha => ?_⟩
    · obtain ⟨p, hp⟩ := Row2.access_of_lookup m wm.1.2 (hl' (l, c') (Row2.access_mem h₂))
      obtain ⟨b, hb, kb⟩ := f _ _ _ _ _ _ h₁ hp ha
      obtain ⟨c, hc, kc⟩ := f' _ _ _ _ _ _ hp h₂ hb
      exact ⟨c, hc, b, kb, kc⟩
    · rcases tl' with e | e
      · rw [Row2.tailAccess_tailVar h₂] at e; cases e
      · obtain ⟨p, hp⟩ := Row2.tailAccess_of_tailVar m wm.1.2 (e.symm.trans (Row2.tailAccess_tailVar h₂))
        exact tf' _ _ _ _ hp h₂ (tf _ _ _ _ h₁ hp ha)
  | rcomp _ ih =>
    intro s t g h hg hh Γ ws wm wt
    cases hg with
    | rcomp a₁ t₁ b₁ u₁ hg =>
    cases hh with
    | rcomp a₂ t₂ b₂ u₂ hh =>
    refine .rcomp (ih a₁ a₂ ws wm wt) (Tot.seq a₁ t₁ t₂ ws wm) (ih b₂ b₁ wt wm ws) (Tot.seq b₂ u₂ u₁ wt wm) ?_
    rintro v w ⟨u, k, k'⟩
    rcases hh _ _ k' with h | ⟨rfl, rfl⟩
    · exact .inl h
    · exact hg _ _ k
  | @fct m₀ m₁ _ _ ih₀ ih₁ =>
    intro s t g h hg hh Γ ws wm wt
    cases hg with
    | fct hd hc td tc hg =>
    cases hh with
    | fct hd' hc' td' tc' hh =>
    refine .fct (ih₀ hd' hd wt.2.1 wm.2.1 ws.2.1) (ih₁ hc hc' ws.2.2.2 wm.2.2.2 wt.2.2.2)
      (Tot.seq hd' td' td wt.2.1 wm.2.1) (Tot.seq hc tc tc' ws.2.2.2 wm.2.2.2) ?_
    rintro v w ⟨u, k, k'⟩
    obtain ⟨-, a⟩ := hg _ _ k
    obtain ⟨i, a'⟩ := hh _ _ k'
    exact ⟨i, fun b z q r ⟨c, h₁, h₂⟩ hq ⟨e, h₃, h₄⟩ => a' _ _ _ _ h₁ (a _ _ _ _ h₂ hq h₃) h₄⟩

/-- The identity, on values of `s`. -/
def idR (s : Sig2) : Fn := fun v w => v = w ∧ Inh s v

theorem idR_tot (s : Sig2) : Tot s (idR s) := fun v hv => ⟨v, rfl, hv⟩

/-- **The identity is a conversion.** -/
theorem Conv.refl {s : Sig2} (hs : MonoR s) : ∀ {Γ : Ctx2}, s.WF Γ → Conv s s (idR s) := by
  induction hs with
  | val => exact fun _ => .val fun _ _ h => h.1
  | typ => exact fun _ => .typ fun _ _ h => h.1
  | @str r nd _ ih =>
    intro Γ wf
    let cs : Label → Sig2 := fun l => (r.lookup l).getD (.val .int)
    have hcs : ∀ p ∈ r.fields, r.lookup p.1 = some (cs p.1) := fun p hp => by
      simp only [cs, Row2.lookup_of_mem nd hp, Option.getD_some]
    have e : ∀ p ∈ r.fields, cs p.1 = p.2 := fun p hp => (lookup_det (hcs p hp) hp nd).symm
    refine .str cs (fun l => idR (cs l)) hcs
      (fun p hp => by rw [e p hp]; exact ih p hp (Row2.WF_of_fields wf.2.2 _ hp))
      (fun p _ => idR_tot _) (.inr rfl) ?_
    rintro v _ ⟨rfl, h⟩
    refine ⟨h.shape,
      fun l q c q' c' a h₁ h₂ ha => ?_, fun j q q' a h₁ h₂ ha => ?_⟩
    · rw [h₁] at h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₂
      obtain ⟨rfl, rfl⟩ := h₂
      refine ⟨a, ha, rfl, ?_⟩
      show Inh (cs l) a
      rw [e (l, c) (Row2.access_mem h₁)]
      obtain ⟨b, hb, ib⟩ := inh_path h h₁
      rw [ha] at hb; cases hb; exact ib
    · rw [h₁] at h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h₂
      exact h₂.1 ▸ ha
  | rcomp _ ih =>
    intro Γ wf
    exact .rcomp (ih (Γ := Γ) wf) (idR_tot _) (ih (Γ := Γ) wf) (idR_tot _) fun v w h => .inr ⟨rfl, h.1⟩
  | fct _ _ ih₁ ih₂ =>
    intro Γ wf
    refine .fct (ih₁ wf.2.1) (ih₂ wf.2.2.2) (idR_tot _) (idR_tot _) ?_
    rintro v _ ⟨rfl, h⟩
    refine ⟨by cases h with | leaf _ h _ => exact h _ _ rfl, ?_⟩
    rintro b _ q _ ⟨rfl, -⟩ hq ⟨rfl, -⟩
    exact hq

/-! ## The coercions the checker generates -/

/-- Well-typed closed terms are not changed by substitution. -/
theorem erase_closed : ∀ (e : Tm) {Γ : List FTy} {T : FTy}, Tm.infer Γ e = some T →
    ∀ {γ : Nat → ETm}, (∀ i < Γ.length, γ i = .var i) → e.erase.sub γ = e.erase := by
  have up : ∀ {γ : Nat → ETm} {n : Nat}, (∀ i < n, γ i = .var i) → ∀ i < n + 1, ETm.up γ i = .var i :=
    fun h i hi => by
      cases i with
      | zero => rfl
      | succ i => simp only [ETm.up, h i (by omega), ETm.ren]
  intro e
  induction e with
  | var i =>
    intro Γ T h γ hγ
    simp only [Tm.infer] at h
    exact hγ i (List.getElem?_eq_some_iff.mp h).1
  | lit | rnil => intros; rfl
  | lam a e ih =>
    intro Γ T h γ hγ
    obtain ⟨_, he, -⟩ := Tm.inv_lam h
    simp only [Tm.erase, ETm.sub, ih he (up hγ)]
  | app f e ihf ihe =>
    intro Γ T h γ hγ
    obtain ⟨_, hf, he⟩ := Tm.inv_app h
    simp only [Tm.erase, ETm.sub, ihf hf hγ, ihe he hγ]
  | tlam n e ih =>
    intro Γ T h γ hγ
    obtain ⟨_, he, -⟩ := Tm.inv_tlam h
    simp only [Tm.erase, ETm.sub, ih he (fun i hi => hγ i (by simpa [FCtx.shift] using hi))]
  | tapp e ts ih =>
    intro Γ T h γ hγ
    obtain ⟨_, _, he, -⟩ := Tm.inv_tapp h
    simp only [Tm.erase, ETm.sub, ih he hγ]
  | pack ts e b ih =>
    intro Γ T h γ hγ
    obtain ⟨he, -⟩ := Tm.inv_pack h
    simp only [Tm.erase, ETm.sub, ih he hγ]
  | unpack n a b iha ihb =>
    intro Γ T h γ hγ
    obtain ⟨_, _, ha, hb, -⟩ := Tm.inv_unpack h
    simp only [Tm.erase, ETm.sub, iha ha hγ, ihb hb (up (fun i hi => hγ i (by simpa [FCtx.shift] using hi)))]
  | rcons l a b iha ihb =>
    intro Γ T h γ hγ
    obtain ⟨_, _, ha, hb, -⟩ := Tm.inv_rcons h
    simp only [Tm.erase, ETm.sub, iha ha hγ, ihb hb hγ]
  | proj e l ih =>
    intro Γ T h γ hγ
    obtain ⟨_, he, -⟩ := Tm.inv_proj h
    simp only [Tm.erase, ETm.sub, ih he hγ]

/-- What the coercion `c` does to the values of `s`. -/
def fnOf (s : Sig2) (c : Tm) : Fn := fun v w => Inh s v ∧ Ev (.app c.erase v) w

theorem projs_ev : ∀ (p : List Label) {x v a : ETm}, Ev x v → v.getP p = some a → Ev (p.foldl .proj x) a
  | [], _, _, _, h, e => by simp only [ETm.getP, Option.some.injEq] at e; exact e ▸ h
  | l :: p, x, v, a, h, e => by
      simp only [ETm.getP, Option.bind_eq_some_iff] at e
      obtain ⟨b, hb, e⟩ := e
      exact projs_ev p (.proj h hb) e

theorem projs_erase (γ : Nat → ETm) : ∀ (p : List Label) (e : Tm),
    (Tm.projs e p).erase.sub γ = p.foldl .proj (e.erase.sub γ)
  | [], _ => rfl
  | l :: p, e => by simp only [Tm.projs, List.foldl_cons]; exact projs_erase γ p (.proj e l)

open Interp in
/-- The body of a record coercion builds the converted record. -/
theorem coeRW_conv {C : CFns} {Γ : Ctx2} {r : Row2} {v : ETm} (hv : Inh (.str r) v)
    (gl : Label → Fn) : ∀ (r' : Row2) {b : Tm}, coeRW C Γ r r' = some b → r'.labels.Nodup →
    tailLabel ∉ r'.labels →
    (∀ l c' c q k, (l, c') ∈ r'.fields → r.access l = some (q, c) → C.c Γ c c' = some k →
      (∀ γ, k.erase.sub γ = k.erase) ∧ ∀ a, Inh c a →
        (∃ w, Ev (.app k.erase a) w) ∧ ∀ w, Ev (.app k.erase a) w → gl l a w) →
    (∃ w, Ev (b.erase.sub (ETm.cons v .var)) w) ∧
      ∀ w, Ev (b.erase.sub (ETm.cons v .var)) w → RecRel r r' gl v w
  | .nil, b, h, _, _, _ => by
      simp only [coeRW, Option.some.injEq] at h; subst h
      refine ⟨⟨_, .rnil⟩, fun w hw => ?_⟩
      cases hw
      exact ⟨rfl, fun _ _ _ _ _ _ _ h => by simp [Row2.access] at h, fun _ _ _ _ _ h => by simp [Row2.tailAccess] at h⟩
  | .cons l c' rest, b, h, nd, nt, hk => by
      simp only [Row2.labels, Row2.fields, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at nd nt
      simp only [coeRW] at h
      split at h
      · cases h
      rename_i p c hac
      split at h
      case h_2 => cases h
      rename_i k t hkc ht
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨cl, hf⟩ := hk l c' c p k (by simp [Row2.fields]) hac hkc
      obtain ⟨a, ha, hia⟩ := inh_path hv hac
      obtain ⟨⟨w₁, h₁⟩, g₁⟩ := hf a hia
      obtain ⟨⟨w₂, h₂⟩, g₂⟩ := coeRW_conv hv gl rest ht nd.2 nt.2 fun l c' c q k hm =>
        hk l c' c q k (List.mem_cons_of_mem _ hm)
      -- the argument of the field's coercion evaluates to the field
      have harg : Ev (((Tm.var 0).projs p).erase.sub (ETm.cons v .var)) a := by
        rw [projs_erase]; exact projs_ev p hv.val ha
      have hfield : ∀ {w}, Ev (.app k.erase a) w ↔
          Ev (.app k.erase (((Tm.var 0).projs p).erase.sub (ETm.cons v .var))) w := fun {w} => by
        constructor
        · intro h; cases h with
          | app f x b => cases hia.val.det x; exact .app f harg b
        · intro h; cases h with
          | app f x b => cases harg.det x; exact .app f hia.val b
      simp only [Tm.erase, ETm.sub, cl]
      refine ⟨⟨_, .rcons (hfield.mp h₁) h₂⟩, fun w hw => ?_⟩
      cases hw with
      | rcons e₁ e₂ =>
      rename_i u z
      obtain ⟨sh, fl, tl⟩ := g₂ _ e₂
      have hu := g₁ _ (hfield.mpr e₁)
      refine ⟨⟨_, _, rfl, sh⟩, fun k' q x q' x' a' hq hq' ha' => ?_, fun j q q' a' hq hq' ha' => ?_⟩
      · simp only [Row2.access] at hq'
        split at hq'
        · rename_i e; subst e
          simp only [Option.some.injEq, Prod.mk.injEq] at hq'
          obtain ⟨rfl, rfl⟩ := hq'
          rw [hac] at hq; cases hq
          rw [ha] at ha'; cases ha'
          exact ⟨u, by simp [ETm.getP, ETm.get], hu⟩
        · rename_i hne
          split at hq'
          · cases hq'
          obtain ⟨b', hb', hg⟩ := fl _ _ _ _ _ _ hq hq' ha'
          obtain ⟨m, p', rfl, hm⟩ := Row2.access_shape hq'
          have hm : m ≠ l := by
            rcases hm with rfl | rfl
            · exact Ne.symm hne
            · exact nt.1
          exact ⟨b', by simpa [ETm.getP, ETm.get, hm] using hb', hg⟩
      · simp only [Row2.tailAccess] at hq'
        split at hq'
        · cases hq'
        have hb' := tl _ _ _ _ hq hq' ha'
        obtain ⟨p', rfl⟩ := Row2.tailAccess_shape hq'
        simpa [ETm.getP, ETm.get, nt.1] using hb'
  | .tail (.var j), b, h, _, _, _ => by
      simp only [coeRW] at h
      split at h
      case h_2 => cases h
      rename_i p j' hta
      split at h
      case isFalse => cases h
      rename_i e; subst e
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨a, ha⟩ := inh_tail hv hta
      have harg : Ev (((Tm.var 0).projs p).erase.sub (ETm.cons v .var)) a := by
        rw [projs_erase]; exact projs_ev p hv.val ha
      simp only [Tm.erase, ETm.sub]
      refine ⟨⟨_, .rcons harg .rnil⟩, fun w hw => ?_⟩
      cases hw with
      | rcons e₁ e₂ =>
      cases e₂; cases harg.det e₁
      refine ⟨⟨_, rfl⟩, fun _ _ _ _ _ _ _ h => by simp [Row2.access] at h, fun j q q' a' hq hq' ha' => ?_⟩
      simp only [Row2.tailAccess, Option.some.injEq, Prod.mk.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      rw [hta] at hq; cases hq
      rw [ha] at ha'; cases ha'
      simp [ETm.getP, ETm.get]
  | .tail (.nest r''), b, h, nd, nt, hk => by
      simp only [coeRW] at h
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨⟨w₂, h₂⟩, g₂⟩ := coeRW_conv hv gl r'' ht nd nt hk
      simp only [Tm.erase, ETm.sub]
      refine ⟨⟨_, .rcons h₂ .rnil⟩, fun w hw => ?_⟩
      cases hw with
      | rcons e₁ e₂ =>
      cases e₂
      obtain ⟨sh, fl, tl⟩ := g₂ _ e₁
      refine ⟨⟨_, rfl, sh⟩, fun k' q x q' x' a' hq hq' ha' => ?_, fun j q q' a' hq hq' ha' => ?_⟩
      · simp only [Row2.access, Option.map_eq_some_iff] at hq'
        obtain ⟨⟨q₀, x₀⟩, hq', e⟩ := hq'
        simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        obtain ⟨b', hb', hg⟩ := fl _ _ _ _ _ _ hq hq' ha'
        exact ⟨b', by simpa [ETm.getP, ETm.get] using hb', hg⟩
      · simp only [Row2.tailAccess, Option.map_eq_some_iff] at hq'
        obtain ⟨⟨q₀, x₀⟩, hq', e⟩ := hq'
        simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        simpa [ETm.getP, ETm.get] using tl _ _ _ _ hq hq' ha'
termination_by r' => sizeOf r'

/-- What a coercion between abstract signatures without binders does to the values inside. -/
def fnOfA (s : Sig2) (c : Tm) : Fn := fun v w => Inh s v ∧ Ev (.app c.erase (.pack v)) (.pack w)

theorem id_ev {v w : ETm} (hv : Ev v v) : Ev (.app (.lam (.var 0)) v) w ↔ w = v := by
  constructor
  · intro h; cases h with
    | app f a b => cases f; cases hv.det a; exact (hv.det b).symm
  · rintro rfl; exact .app .lam hv hv

theorem lam_ev {b v w : ETm} (hv : Ev v v) : Ev (.app (.lam b) v) w ↔ Ev (b.sub1 v) w := by
  constructor
  · intro h; cases h with
    | app f a b => cases f; cases hv.det a; exact b
  · exact fun h => .app .lam hv h

open Interp in
theorem coeRW_fields {C : CFns} {Γ : Ctx2} {r : Row2} : ∀ (r' : Row2) {b : Tm},
    coeRW C Γ r r' = some b → (∀ p ∈ r'.fields, ∃ q c k, r.access p.1 = some (q, c) ∧
      C.c Γ c p.2 = some k) ∧ r.TailLe r'
  | .nil, _, _ => ⟨fun _ h => by simp [Row2.fields] at h, .inl rfl⟩
  | .cons l c' rest, b, h => by
      simp only [coeRW] at h
      split at h
      · cases h
      rename_i p c hac
      split at h
      case h_2 => cases h
      rename_i k t hkc ht
      obtain ⟨f, tl⟩ := coeRW_fields rest ht
      refine ⟨fun q hq => ?_, tl⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨p, c, k, hac, hkc⟩
      · exact f q hq
  | .tail (.var j), b, h => by
      simp only [coeRW] at h
      split at h
      case h_2 => cases h
      rename_i p j' hta
      split at h
      case isFalse => cases h
      rename_i e; subst e
      exact ⟨fun _ h => by simp [Row2.fields, Tail2.fields] at h, .inr (Row2.tailAccess_tailVar hta).symm⟩
  | .tail (.nest r''), b, h => by
      simp only [coeRW] at h
      obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.mp h
      exact coeRW_fields r'' ht
termination_by r' => sizeOf r'

/-- The generator does not compare row components, so where there are some, it must be known that they agree. -/
def Fine (Γ : Ctx2) (s t : Sig2) : Prop := (s.Mono ∧ t.Mono) ∨ Sub2 Γ s t

theorem Fine.fld {Γ : Ctx2} {r r' : Row2} (h : Fine Γ (.str r) (.str r')) (nr : r.labels.Nodup) {l : Label}
    {c c' : Sig2} (hc : (l, c) ∈ r.fields) (hc' : (l, c') ∈ r'.fields) : Fine Γ c c' := by
  rcases h with ⟨h₁, h₂⟩ | h
  · cases h₁ with | str _ f => cases h₂ with | str _ f' => exact .inl ⟨f _ hc, f' _ hc'⟩
  · obtain ⟨s₁, hm, d⟩ := (Sub2.str_inv' h).2 hc'
    have := Row2.lookup_of_mem nr hc
    rw [Row2.lookup_of_mem nr hm] at this; cases this
    exact .inr d

theorem Fine.fct {Γ : Ctx2} {s x s' x' : Sig2} (h : Fine Γ (.fct [] s (.ex [] x)) (.fct [] s' (.ex [] x'))) :
    Fine Γ s' s ∧ Fine Γ x x' := by
  rcases h with ⟨h₁, h₂⟩ | h
  · cases h₁ with | fct a b => cases h₂ with | fct c d => exact ⟨.inl ⟨c, a⟩, .inl ⟨b, d⟩⟩
  · have := fct_inv0 h; exact ⟨.inr this.1, .inr this.2⟩

theorem Fine.rcomp {Γ : Ctx2} {r r' : Row2} (h : Fine Γ (.rcomp r) (.rcomp r')) :
    Sub2 Γ (.str r) (.str r') ∧ Sub2 Γ (.str r') (.str r) := by
  rcases h with ⟨h, -⟩ | h
  · cases h
  · exact Interp.rcomp_inv h

/-- Conversions exist along subtyping, for signatures smaller than `N`. -/
def ConvBelow (N : Nat) : Prop := ∀ {Γ : Ctx2} {a b : Sig2}, msz a b < N → MonoR a → MonoR b → a.WK Γ → a.WF Γ →
  b.WK Γ → b.WF Γ → Sub2 Γ a b → ∃ h, Conv a b h ∧ Tot a h

open Interp in
theorem cfns_conv' {K N : Nat} (H : ConvBelow N) : ∀ m₀ : LV K,
    (∀ {Γ s t c}, msz s t ≤ N → MonoR s → MonoR t → s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → Fine Γ s t →
      (cfns m₀).c Γ s t = some c → Conv s t (fnOf s c) ∧ Tot s (fnOf s c)) ∧
    ∀ {Γ x y c}, msz x y ≤ N → MonoR x → MonoR y → x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → Fine Γ x y →
      (cfns m₀).cA Γ (.ex [] x) (.ex [] y) = some c → Conv x y (fnOfA x c) ∧ Tot x (fnOfA x c) := by
  intro m₀
  induction m₀ using (InvImage.wf LV.v (lexF_wf (K + 2))).induction with
  | _ m₀ ih =>
  refine ⟨fun {Γ s t c} sz ms mt sk sw tk tw fi h => ?_, fun {Γ x y c} sz ms mt sk sw tk tw fi h => ?_⟩
  · rw [cfns] at h
    simp only [cS] at h
    split at h
    · rename_i e; subst e
      simp only [Option.some.injEq] at h; subst h
      exact ⟨(Conv.refl ms sw).weaken fun v w ⟨hv, k⟩ => ⟨((id_ev hv.val).mp k).symm, hv⟩,
        fun v hv => ⟨v, hv, (id_ev hv.val).mpr rfl⟩⟩
    split at h
    case isFalse => cases h
    rename_i hm
    have ih' := ih ⟨muS maxLv K s t 1⟩ hm
    have ty := cfns_typed (⟨muS maxLv K s t 1⟩ : LV K)
    generalize cfns (⟨muS maxLv K s t 1⟩ : LV K) = C at h ih' ty
    obtain ⟨ihS, ihA⟩ := ih'
    split at h
    · -- records
      rename_i r r' _
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
      cases ms with
      | str nr fr =>
      cases mt with
      | str nr' fr' =>
      obtain ⟨flds, tl⟩ := coeRW_fields r' hb
      let cs : Label → Sig2 := fun l => (r.lookup l).getD (.val .int)
      let gl : Label → Fn := fun l a w => ∃ c c' k, r.lookup l = some c ∧ r'.lookup l = some c' ∧
        C.c Γ c c' = some k ∧ fnOf c k a w
      have okr : ∀ {l c}, (l, c) ∈ r.fields → c.WK Γ ∧ c.WF Γ := fun h =>
        ⟨((Row2.WK_iff _ _).mp sk).1 _ h, Row2.WF_of_fields sw.2.2 _ h⟩
      have okr' : ∀ {l c}, (l, c) ∈ r'.fields → c.WK Γ ∧ c.WF Γ := fun h =>
        ⟨((Row2.WK_iff _ _).mp tk).1 _ h, Row2.WF_of_fields tw.2.2 _ h⟩
      have small : ∀ {l c c'}, (l, c) ∈ r.fields → (l, c') ∈ r'.fields → msz c c' ≤ N := fun h h' => by
        have b₁ := (Row2.fields_bound r _ h).2
        have b₂ := (Row2.fields_bound r' _ h').2
        simp only [msz, tag, Sig2.ssz] at sz b₁ b₂
        exact Nat.le_trans (msz_le _ _) (by omega)
      -- one field
      have fld : ∀ p ∈ r'.fields, ∃ k, r.lookup p.1 = some (cs p.1) ∧ r'.lookup p.1 = some p.2 ∧
          C.c Γ (cs p.1) p.2 = some k ∧ Conv (cs p.1) p.2 (fnOf (cs p.1) k) ∧
            Tot (cs p.1) (fnOf (cs p.1) k) := fun p hp => by
        obtain ⟨q, c, k, hac, hk⟩ := flds p hp
        have hmem := Row2.access_mem hac
        have hl := Row2.lookup_of_mem nr hmem
        have e : cs p.1 = c := by simp only [cs, hl, Option.getD_some]
        rw [e]
        have := ihS (small hmem hp) (fr _ hmem) (fr' _ hp) (okr hmem).1 (okr hmem).2 (okr' hp).1 (okr' hp).2
          (fi.fld nr hmem hp) hk
        exact ⟨k, hl, Row2.lookup_of_mem nr' hp, hk, this⟩
      have same : ∀ p ∈ r'.fields, ∀ k, r.lookup p.1 = some (cs p.1) → r'.lookup p.1 = some p.2 →
          C.c Γ (cs p.1) p.2 = some k → ∀ a w, gl p.1 a w → fnOf (cs p.1) k a w :=
        fun p _ k h₁ h₂ h₃ a w ⟨c, c', k', e₁, e₂, e₃, h⟩ => by
          rw [h₁] at e₁; cases e₁
          rw [h₂] at e₂; cases e₂
          rw [h₃] at e₃; cases e₃; exact h
      have body : ∀ v, Inh (.str r) v → (∃ w, Ev (b.erase.sub (ETm.cons v .var)) w) ∧
          ∀ w, Ev (b.erase.sub (ETm.cons v .var)) w → RecRel r r' gl v w := fun v hv => by
        refine coeRW_conv hv gl r' hb nr' tw.1.2 fun l c' c q k hm hac hk => ?_
        have hmem := Row2.access_mem hac
        obtain ⟨-, tot⟩ := ihS (small hmem hm) (fr _ hmem) (fr' _ hm) (okr hmem).1 (okr hmem).2 (okr' hm).1 (okr' hm).2
          (fi.fld nr hmem hm) hk
        refine ⟨fun γ => erase_closed k (ty.1 _ _ _ _ [] (okr hmem).1 (okr' hm).1 hk)
          (fun i hi => absurd hi (Nat.not_lt_zero i)), fun a ha => ⟨?_, fun w hw =>
            ⟨c, c', k, Row2.lookup_of_mem nr hmem, Row2.lookup_of_mem nr' hm, hk, ha, hw⟩⟩⟩
        obtain ⟨w, -, hw⟩ := tot a ha
        exact ⟨w, hw⟩
      refine ⟨.str cs gl (fun p hp => (fld p hp).choose_spec.1) (fun p hp => ?_) (fun p hp a ha => ?_) tl
        fun v w ⟨hv, k⟩ => (body v hv).2 w ((lam_ev hv.val).mp k), fun v hv => ?_⟩
      · obtain ⟨k, h₁, h₂, h₃, hC, -⟩ := fld p hp
        exact hC.weaken (same p hp k h₁ h₂ h₃)
      · obtain ⟨k, h₁, h₂, h₃, -, hT⟩ := fld p hp
        obtain ⟨w, hw⟩ := hT a ha
        exact ⟨w, _, _, k, h₁, h₂, h₃, hw⟩
      · obtain ⟨w, hw⟩ := (body v hv).1
        exact ⟨w, hv, (lam_ev hv.val).mpr hw⟩
    · -- row components
      rename_i r r' _
      cases ms with
      | rcomp ms =>
      cases mt with
      | rcomp mt =>
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨d₁, d₂⟩ := fi.rcomp
      simp only [msz, tag, Sig2.ssz] at sz
      obtain ⟨h₁, C₁, T₁⟩ := H (by simp only [msz, tag, Sig2.ssz]; omega) ms mt sk sw tk tw d₁
      obtain ⟨h₂, C₂, T₂⟩ := H (by simp only [msz, tag, Sig2.ssz]; omega) mt ms tk tw sk sw d₂
      exact ⟨.rcomp C₁ T₁ C₂ T₂ fun v w ⟨hv, k⟩ => .inl (((lam_ev hv.val).mp k).det .lam),
        fun v hv => ⟨_, hv, (lam_ev hv.val).mpr .lam⟩⟩
    · cases ms
    · -- functors
      rename_i ks s₀ xA ks' s' xB _
      cases ms with
      | @fct _ x₀ ms mx =>
      cases mt with
      | @fct _ x' ms' mx' =>
      split at h
      · cases h
      rename_i ts rs _
      split at h
      case h_2 => cases h
      rename_i cd cc hcd hcc
      simp only [Option.some.injEq] at h; subst h
      simp only [List.length_nil, List.nil_append, Sig2.subst_inst00] at hcd
      simp only [List.length_nil, List.nil_append, ASig2.subst_inst00] at hcc
      simp only [msz, tag, Sig2.ssz, ASig2.ssz] at sz
      have b₁ := tag_le s'
      have b₂ := tag_le x₀
      obtain ⟨Cd, Td⟩ := ihS (by simp only [msz]; omega) ms' ms tk.1 tw.2.1 sk.1 sw.2.1 fi.fct.1 hcd
      obtain ⟨Cc, Tc⟩ := ihA (by simp only [msz]; omega) mx mx' sk.2 sw.2.2.2 tk.2 tw.2.2.2 fi.fct.2 hcc
      have cld : ∀ γ, cd.erase.sub γ = cd.erase := fun γ =>
        erase_closed cd (ty.1 _ _ _ _ [] tk.1 sk.1 hcd) fun i hi => absurd hi (Nat.not_lt_zero i)
      have clc : ∀ γ, cc.erase.sub γ = cc.erase := fun γ =>
        erase_closed cc (ty.2 _ _ _ _ [] sk.2 tk.2 hcc) fun i hi => absurd hi (Nat.not_lt_zero i)
      -- the converted functor
      have ev : ∀ v, Ev v v → ∀ w, Ev (.app (Tm.erase (.lam (Sig2.fct [] s₀ (.ex [] x₀)).tr
          (.tlam ([] : List Kind2).length (.lam s'.tr (.app cc (.app (.tapp (.var 1) (Subst2.witTys [] ts rs))
            (.app cd (.var 0)))))))) v) w ↔
          w = .tlam (.lam (.app cc.erase (.app (.tapp (v.ren (· + 1))) (.app cd.erase (.var 0))))) := by
        intro v hv w
        simp only [Tm.erase]
        rw [lam_ev hv]
        simp only [ETm.sub1, ETm.sub, cld, clc, ETm.up, ETm.cons]
        constructor
        · intro h; cases h; rfl
        · rintro rfl; exact .tlam
      refine ⟨.fct Cd Cc Td Tc fun v w ⟨hv, k⟩ => ?_, fun v hv => ⟨_, hv, (ev v hv.val _).mpr rfl⟩⟩
      have hw := (ev v hv.val w).mp k
      subst hw
      refine ⟨⟨_, _, rfl, .lam⟩, fun b a q r ⟨hb, ha⟩ ⟨e, f, hve, he, hf⟩ ⟨hq, hr⟩ =>
        ⟨_, _, rfl, .lam, ?_⟩⟩
      simp only [ETm.sub1, ETm.sub, cld, clc, ETm.cons, ETm.ren_sub]
      rw [show (v.sub fun i => ETm.var i) = v from ETm.sub_var v]
      cases hr with
      | app h₁ h₂ h₃ =>
      cases (Ev.pack hq.val).det h₂
      exact .app h₁ (.app (.tapp (hve ▸ hv.val) he) ha hf) h₃
    · cases h
  · rw [cfns] at h
    simp only [cAS] at h
    split at h
    · rename_i e
      have e := beqA_eq e
      simp only [ASig2.ex.injEq, true_and] at e; subst e
      simp only [Option.some.injEq] at h; subst h
      have k' : ∀ {v w}, Inh x v → (Ev (.app (.lam (.var 0)) (.pack v)) (.pack w) ↔ w = v) := fun hv => by
        rw [id_ev (.pack hv.val)]; simp
      exact ⟨(Conv.refl ms sw).weaken fun v w ⟨hv, k⟩ => ⟨((k' hv).mp k).symm, hv⟩,
        fun v hv => ⟨v, hv, (k' hv).mpr rfl⟩⟩
    split at h
    case isFalse => cases h
    rename_i hm
    have ih' := ih ⟨muA maxLv K (.ex [] x) (.ex [] y)⟩ hm
    have ty := cfns_typed (⟨muA maxLv K (.ex [] x) (.ex [] y)⟩ : LV K)
    generalize cfns (⟨muA maxLv K (.ex [] x) (.ex [] y)⟩ : LV K) = C at h ih' ty
    obtain ⟨ihS, -⟩ := ih'
    split at h
    · cases h
    rename_i ts rs _
    split at h
    case h_2 => cases h
    rename_i c₀ hc₀
    simp only [Option.some.injEq] at h; subst h
    simp only [List.length_nil, List.nil_append, Sig2.subst_inst00] at hc₀
    obtain ⟨hC, hT⟩ := ihS sz ms mt sk sw tk tw fi hc₀
    have cl : ∀ γ, c₀.erase.sub γ = c₀.erase := fun γ =>
      erase_closed c₀ (ty.1 _ _ _ _ [] sk tk hc₀) fun i hi => absurd hi (Nat.not_lt_zero i)
    have k' : ∀ {v w}, Inh x v → (Ev (.app (.lam (.unpack (.var 0) (.pack (.app c₀.erase (.var 0)))))
        (.pack v)) (.pack w) ↔ Ev (.app c₀.erase v) w) := fun {v w} hv => by
      rw [lam_ev (.pack hv.val)]
      simp only [ETm.sub1, ETm.sub, cl, ETm.cons]
      constructor
      · intro h
        cases h with
        | unpack h₁ h₂ =>
        cases h₁ with
        | pack h₁ =>
        cases hv.val.det h₁
        simp only [ETm.sub1, ETm.sub, cl, ETm.cons, ETm.up] at h₂
        cases h₂ with
        | pack h => exact h
      · intro h
        refine .unpack (.pack hv.val) ?_
        simp only [ETm.sub1, ETm.sub, cl, ETm.cons, ETm.up]
        exact .pack h
    exact ⟨hC.weaken fun v w ⟨hv, k⟩ => ⟨hv, (k' hv).mp k⟩, fun v hv => by
      obtain ⟨w, -, hw⟩ := hT v hv; exact ⟨w, hv, (k' hv).mpr hw⟩⟩

open Interp in
theorem convBelow : ∀ N : Nat, ConvBelow N
  | 0 => by intro h; omega
  | N + 1 => by
      intro h ha hb ak aw bk bw d
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (coeT_isSome ak aw bk bw (leT_of_monoR ha hb ak aw bk bw d))
      exact ⟨_, (cfns_conv' (convBelow N) _).1 (by omega) ha hb ak aw bk bw (.inr d) hc⟩

open Interp in
/-- **The generated coercions are conversions**, defined on all values. -/
theorem cfns_conv {K : Nat} (m₀ : LV K) :
    (∀ {Γ s t c}, s.Mono → t.Mono → s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → (cfns m₀).c Γ s t = some c →
      Conv s t (fnOf s c) ∧ Tot s (fnOf s c)) ∧
    ∀ {Γ x y c}, x.Mono → y.Mono → x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ →
      (cfns m₀).cA Γ (.ex [] x) (.ex [] y) = some c → Conv x y (fnOfA x c) ∧ Tot x (fnOfA x c) :=
  ⟨fun a b c d e f h => (cfns_conv' (convBelow _) m₀).1 (Nat.le_refl _) (.of a) (.of b) c d e f (.inl ⟨a, b⟩) h,
    fun a b c d e f h => (cfns_conv' (convBelow _) m₀).2 (Nat.le_refl _) (.of a) (.of b) c d e f (.inl ⟨a, b⟩) h⟩

open Interp in
/-- The same with row components, along subtyping. -/
theorem cfns_convR {K : Nat} (m₀ : LV K) {Γ : Ctx2} {s t : Sig2} {c : Tm} (ms : MonoR s) (mt : MonoR t) (sk : s.WK Γ)
    (sw : s.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ) (d : Sub2 Γ s t) (h : (cfns m₀).c Γ s t = some c) :
    Conv s t (fnOf s c) ∧ Tot s (fnOf s c) :=
  (cfns_conv' (convBelow _) m₀).1 (Nat.le_refl _) ms mt sk sw tk tw (.inr d) h

open Interp in
theorem cfns_convAR {K : Nat} (m₀ : LV K) {Γ : Ctx2} {x y : Sig2} {c : Tm} (mx : MonoR x) (my : MonoR y) (xk : x.WK Γ)
    (xw : x.WF Γ) (yk : y.WK Γ) (yw : y.WF Γ) (d : Sub2 Γ x y) (h : (cfns m₀).cA Γ (.ex [] x) (.ex [] y) = some c) :
    Conv x y (fnOfA x c) ∧ Tot x (fnOfA x c) :=
  (cfns_conv' (convBelow _) m₀).2 (Nat.le_refl _) mx my xk xw yk yw (.inr d) h

/-! ## Coherence -/

open Interp in
/-- **The way does not matter.** For signatures without binders, converting related values from `s` to `t`
through `m₁` and through `m₂` gives related values. -/
theorem coeT_two_ways {Γ : Ctx2} {s m₁ m₂ t : Sig2} {c₁ d₁ c₂ d₂ : Tm} (hs : s.Mono) (h₁ : m₁.Mono)
    (h₂ : m₂.Mono) (ht : t.Mono) (sk : s.WK Γ) (sw : s.WF Γ) (k₁ : m₁.WK Γ) (w₁ : m₁.WF Γ) (k₂ : m₂.WK Γ)
    (w₂ : m₂.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ) (e₁ : coeT Γ s m₁ = some c₁) (f₁ : coeT Γ m₁ t = some d₁)
    (e₂ : coeT Γ s m₂ = some c₂) (f₂ : coeT Γ m₂ t = some d₂) {β : String → VRel} {ρ : REnv}
    (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm} (hv : s.tr.V β ρ v v') :
    t.tr.E β ρ (.app d₁.erase (.app c₁.erase v)) (.app d₂.erase (.app c₂.erase v')) := by
  have one : ∀ {a b : Sig2} {c : Tm}, a.Mono → b.Mono → a.WK Γ → a.WF Γ → b.WK Γ → b.WF Γ →
      coeT Γ a b = some c → Conv a b (fnOf a c) ∧ Tot a (fnOf a c) := fun ma mb ak aw bk bw h =>
    (cfns_conv _).1 ma mb ak aw bk bw h
  obtain ⟨C₁, T₁⟩ := one hs h₁ sk sw k₁ w₁ e₁
  obtain ⟨D₁, U₁⟩ := one h₁ ht k₁ w₁ tk tw f₁
  obtain ⟨C₂, T₂⟩ := one hs h₂ sk sw k₂ w₂ e₂
  obtain ⟨D₂, U₂⟩ := one h₂ ht k₂ w₂ tk tw f₂
  obtain ⟨w, hw⟩ := Tot.seq C₁ T₁ U₁ sw w₁ v (Inh.l hβ hρ hv)
  obtain ⟨w', hw'⟩ := Tot.seq C₂ T₂ U₂ sw w₂ v' (Inh.r hβ hρ hv)
  have := (Conv.comp (.of h₁) C₁ D₁ sw w₁ tw).coherent (Conv.comp (.of h₂) C₂ D₂ sw w₂ tw) sw tw hβ hρ hv hw hw'
  have run : ∀ {m : Sig2} {c d : Tm} {v w : ETm}, (Fn.seq (fnOf s c) (fnOf m d)) v w →
      Ev (.app d.erase (.app c.erase v)) w := fun ⟨u, ⟨_, h⟩, ⟨hu, h'⟩⟩ => by
    cases h' with
    | app f a b => cases hu.val.det a; exact .app f h b
  exact ⟨w, w', run hw, run hw', this⟩

open Interp in
/-- **Sealing in two steps behaves like sealing in one**, without binders. -/
theorem coeT_trans_coherent {Γ : Ctx2} {s m t : Sig2} {c d e : Tm} (hs : s.Mono) (hm : m.Mono) (ht : t.Mono)
    (sk : s.WK Γ) (sw : s.WF Γ) (mk : m.WK Γ) (mw : m.WF Γ) (tk : t.WK Γ) (tw : t.WF Γ)
    (hc : coeT Γ s m = some c) (hd : coeT Γ m t = some d) (he : coeT Γ s t = some e)
    {β : String → VRel} {ρ : REnv} (hβ : ∀ b, (β b).Vals) (hρ : ρ.Vals) {v v' : ETm}
    (hv : s.tr.V β ρ v v') : t.tr.E β ρ (.app d.erase (.app c.erase v)) (.app e.erase v') := by
  obtain ⟨C, T⟩ := (cfns_conv _).1 hs hm sk sw mk mw hc
  obtain ⟨D, U⟩ := (cfns_conv _).1 hm ht mk mw tk tw hd
  obtain ⟨E, V⟩ := (cfns_conv _).1 hs ht sk sw tk tw he
  obtain ⟨w, hw⟩ := Tot.seq C T U sw mw v (Inh.l hβ hρ hv)
  obtain ⟨w', hw'⟩ := V v' (Inh.r hβ hρ hv)
  have := (Conv.comp (.of hm) C D sw mw tw).coherent E sw tw hβ hρ hv hw hw'
  obtain ⟨u, ⟨_, h⟩, ⟨hu, h'⟩⟩ := hw
  refine ⟨w, w', ?_, hw'.2, this⟩
  cases h' with
  | app f a b => cases hu.val.det a; exact .app f h b

end RowModules
