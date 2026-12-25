import OneML.Exact
import OneML.ElabWF

/-!
# OneML: signatures declare their hidden types before use

The checker looks for hidden types in the order in which they are declared (`Exact.lean`, `Declared`). Here: every
signature that a program can write is in that order (`elabT_sig`), and so is every signature inside the type of an
expression (`elabE_decl`).
-/

namespace OneML

open Fw (Tm)

mutual
  /-- In every function type in `s`, and every `[= Ξ]`, the hidden types are declared before use. -/
  def STy.Decl : STy → Prop
    | .var _ _ | .int | .bool | .mu _ _ _ => True
    | .typ x => x.Sig
    | .str r => r.Decl
    | .fn ks s x => Declared ks s ∧ s.Decl ∧ x.Decl
    | .sum r => r.Decl
    | .pfn ks s t => Declared ks s ∧ s.Decl ∧ t.Decl
  /-- A signature: its own hidden types are declared before use as well. -/
  def ATy.Sig : ATy → Prop
    | .ex ks s => Declared ks s ∧ s.Decl
  /-- The type of an expression. Its hidden types may have lost their names. -/
  def ATy.Decl : ATy → Prop
    | .ex _ s => s.Decl
  def Row.Decl : Row → Prop
    | .nil => True
    | .cons _ s r => s.Decl ∧ r.Decl
    | .tail t => t.Decl
  def Tail.Decl : Tail → Prop
    | .var _ => True
    | .nest r => r.Decl
end

theorem ATy.Sig.decl {x : ATy} (h : x.Sig) : x.Decl := by cases x; exact h.2

mutual
  theorem Row.decl_iff : ∀ r : Row, r.Decl ↔ ∀ f ∈ r.fields, f.2.Decl
    | .nil => by simp [Row.Decl, Row.fields]
    | .cons l s r => by simp [Row.Decl, Row.fields, Row.decl_iff r]
    | .tail t => by simpa [Row.Decl, Row.fields] using Tail.decl_iff t
  theorem Tail.decl_iff : ∀ t : Tail, t.Decl ↔ ∀ f ∈ t.fields, f.2.Decl
    | .var _ => by simp [Tail.Decl, Tail.fields]
    | .nest r => by simpa [Tail.Decl, Tail.fields] using Row.decl_iff r
end

theorem Row.ofFlat_decl {fs : List (Label × STy)} {t : Option Nat} (h : ∀ f ∈ fs, f.2.Decl) :
    (Row.ofFlat fs t).Decl := (Row.decl_iff _).mpr (by rwa [Row.ofFlat_fields])

theorem Declared.nil (s : STy) : Declared [] s := fun i n h => by simp at h

mutual
  theorem STy.decl_of_small : ∀ s : STy, s.small = true → s.Decl
    | .var _ _, _ => trivial
    | .int, _ => trivial
    | .bool, _ => trivial
    | .typ x, h => ATy.sig_of_small x h
    | .str r, h => Row.decl_of_small r h
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        exact ⟨.nil _, STy.decl_of_small s hs, (ATy.sig_of_small x hx).decl⟩
    | .mu _ _ _, _ => trivial
    | .sum r, h => Row.decl_of_small r h
    | .pfn _ _ _, h => by cases h
  theorem ATy.sig_of_small : ∀ x : ATy, x.small = true → x.Sig
    | .ex ks s, h => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨rfl, hs⟩ := h
        exact ⟨.nil _, STy.decl_of_small s hs⟩
  theorem Row.decl_of_small : ∀ r : Row, r.small = true → r.Decl
    | .nil, _ => trivial
    | .cons _ s r, h => by
        simp only [Row.small, Bool.and_eq_true] at h
        exact ⟨STy.decl_of_small s h.1, Row.decl_of_small r h.2⟩
    | .tail t, h => Tail.decl_of_small t h
  theorem Tail.decl_of_small : ∀ t : Tail, t.small = true → t.Decl
    | .var _, h => by cases h
    | .nest r, h => Row.decl_of_small r h
end

/-! ## Filling in -/

theorem lift_keeps (σ : Subst) {n u : Nat} (h : u ≤ n) : (σ.lift n).Keeps u 0 := by
  refine ⟨fun j hj => by simp [Subst.lift, show j < n by omega], σ.lift (n - u), fun j => ?_, fun j => ?_⟩ <;>
    simp only [Subst.pre, Subst.post, Subst.lift, liftR_zero] <;> by_cases hj : j < n - u
  · simp [hj, show j + u < n by omega, Img.rename, liftR]
  · simp only [hj, show ¬ j + u < n by omega, ite_false, Img.rename_rename, liftR_zero,
      show j + u - n = j - (n - u) by omega]
    congr 1; funext v; omega
  · simp [hj, show j + u < n by omega, Tail.rename, liftR]
  · simp only [hj, show ¬ j + u < n by omega, ite_false, Tail.rename_rename, liftR_zero,
      show j + u - n = j - (n - u) by omega]
    congr 1; funext v; omega

theorem Declared.subst {ks : List Kind} {s : STy} (h : Declared ks s) (σ : Subst) :
    Declared ks (s.subst (σ.lift ks.length)) := fun i n hi =>
  (h i n hi).subst (lift_keeps σ (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp hi).1)) (by omega)
    (fun _ h => by cases h)

/-- The rests that `σ` fills in declare before use. -/
def Subst.Decl (σ : Subst) : Prop := ∀ i, (σ.row i).Decl

theorem Subst.ren_decl (f : Nat → Nat) : (Subst.ren f).Decl := fun _ => trivial

theorem Declared.rename {ks : List Kind} {s : STy} (h : Declared ks s) (f : Nat → Nat) :
    Declared ks (s.rename (liftR ks.length f)) := by
  have := h.subst (.ren f)
  rwa [STy.subst_ext (Subst.lift_ren f _), STy.subst_ren] at this

mutual
  theorem STy.Decl.rename : ∀ {s : STy} (f : Nat → Nat), s.Decl → (s.rename f).Decl
    | .var _ _, _, _ => trivial
    | .int, _, _ => trivial
    | .bool, _, _ => trivial
    | .typ x, f, h => ATy.Sig.rename (x := x) f h
    | .str r, f, h => Row.Decl.rename (r := r) f h
    | .fn ks s x, f, h => ⟨h.1.rename f, STy.Decl.rename (s := s) _ h.2.1, ATy.Decl.rename (x := x) _ h.2.2⟩
    | .mu _ _ _, _, _ => trivial
    | .sum r, f, h => Row.Decl.rename (r := r) f h
    | .pfn ks s x, f, h => ⟨h.1.rename f, STy.Decl.rename (s := s) _ h.2.1, STy.Decl.rename (s := x) _ h.2.2⟩
  theorem ATy.Sig.rename : ∀ {x : ATy} (f : Nat → Nat), x.Sig → (x.rename f).Sig
    | .ex ks s, f, h => ⟨h.1.rename f, STy.Decl.rename (s := s) _ h.2⟩
  theorem ATy.Decl.rename : ∀ {x : ATy} (f : Nat → Nat), x.Decl → (x.rename f).Decl
    | .ex ks s, f, h => STy.Decl.rename (s := s) _ h
  theorem Row.Decl.rename : ∀ {r : Row} (f : Nat → Nat), r.Decl → (r.rename f).Decl
    | .nil, _, _ => trivial
    | .cons _ s r, f, h => ⟨STy.Decl.rename (s := s) f h.1, Row.Decl.rename (r := r) f h.2⟩
    | .tail t, f, h => Tail.Decl.rename (t := t) f h
  theorem Tail.Decl.rename : ∀ {t : Tail} (f : Nat → Nat), t.Decl → (t.rename f).Decl
    | .var _, _, _ => trivial
    | .nest r, f, h => Row.Decl.rename (r := r) f h
end

theorem Subst.Decl.lift {σ : Subst} (h : σ.Decl) (n : Nat) : (σ.lift n).Decl := by
  intro i
  simp only [Subst.lift]
  split
  · trivial
  · exact (h _).rename _

mutual
  theorem STy.Decl.subst : ∀ {s : STy} {σ : Subst} {Γ Δ : KCtx}, s.Decl → σ.Decl → σ.WK Γ Δ → s.WK Γ →
      (s.subst σ).Decl
    | .var i as, σ, _, _, _, _, w, k => STy.decl_of_small _ (STy.small_subst _ w k k.2.1)
    | .int, _, _, _, _, _, _, _ => trivial
    | .bool, _, _, _, _, _, _, _ => trivial
    | .typ x, _, _, _, h, d, w, k => ATy.Sig.subst (x := x) h d w k
    | .str r, _, _, _, h, d, w, k => Row.Decl.subst (r := r) h d w k
    | .fn ks s x, σ, _, _, h, d, w, k => ⟨h.1.subst σ, STy.Decl.subst (s := s) h.2.1 (d.lift _) (w.lift ks) k.1,
        ATy.Decl.subst (x := x) h.2.2 (d.lift _) (w.lift ks) k.2⟩
    | .mu _ _ _, _, _, _, _, _, _, _ => trivial
    | .sum r, _, _, _, h, d, w, k => Row.Decl.subst (r := r) h d w k.2
    | .pfn ks s x, σ, _, _, h, d, w, k => ⟨h.1.subst σ, STy.Decl.subst (s := s) h.2.1 (d.lift _) (w.lift ks) k.1,
        STy.Decl.subst (s := x) h.2.2 (d.lift _) (w.lift ks) k.2⟩
  theorem ATy.Sig.subst : ∀ {x : ATy} {σ : Subst} {Γ Δ : KCtx}, x.Sig → σ.Decl → σ.WK Γ Δ → x.WK Γ →
      (x.subst σ).Sig
    | .ex ks s, σ, _, _, h, d, w, k => ⟨h.1.subst σ, STy.Decl.subst (s := s) h.2 (d.lift _) (w.lift ks) k⟩
  theorem ATy.Decl.subst : ∀ {x : ATy} {σ : Subst} {Γ Δ : KCtx}, x.Decl → σ.Decl → σ.WK Γ Δ → x.WK Γ →
      (x.subst σ).Decl
    | .ex ks s, σ, _, _, h, d, w, k => STy.Decl.subst (s := s) h (d.lift _) (w.lift ks) k
  theorem Row.Decl.subst : ∀ {r : Row} {σ : Subst} {Γ Δ : KCtx}, r.Decl → σ.Decl → σ.WK Γ Δ → r.WK Γ →
      (r.subst σ).Decl
    | .nil, _, _, _, _, _, _, _ => trivial
    | .cons _ s r, _, _, _, h, d, w, k => ⟨STy.Decl.subst (s := s) h.1 d w k.1, Row.Decl.subst (r := r) h.2 d w k.2⟩
    | .tail t, _, _, _, h, d, w, k => Tail.Decl.subst (t := t) h d w k
  theorem Tail.Decl.subst : ∀ {t : Tail} {σ : Subst} {Γ Δ : KCtx}, t.Decl → σ.Decl → σ.WK Γ Δ → t.WK Γ →
      (t.subst σ).Decl
    | .var j, _, _, _, _, d, _, _ => d j
    | .nest r, _, _, _, h, d, w, k => Row.Decl.subst (r := r) h d w k
end

/-! ## Canonical forms -/

/-- The canonical form of a record, as a record. -/
abbrev Row.flat (r : Row) : Row := .ofFlat r.canon r.rest

theorem Row.flat_ok {Γ : KCtx} {r : Row} (h : r.Ok Γ) : r.flat.Ok Γ := by
  have hm : ∀ l, l ∈ r.flat.labels → l ∈ r.labels := by
    intro l hl
    rw [Row.ofFlat_labels] at hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨f, hf, rfl⟩ := (Row.canon_mem r).mp hx
    exact List.mem_map.mpr ⟨f, hf, rfl⟩
  refine ⟨?_, fun hl => h.2.1 (hm _ hl), fun j hj => ?_⟩
  · rw [Row.ofFlat_labels]
    exact List.pairwise_map.mpr ((Row.canon_strict r h.1).imp fun hlt e => absurd (e ▸ hlt) Std.lt_irrefl)
  · rw [Row.ofFlat_rest] at hj
    obtain ⟨L, hL, hl⟩ := h.2.2 j hj
    exact ⟨L, hL, fun l hl' => hl l (hm l hl')⟩

theorem Row.look_flat {Γ : KCtx} {r : Row} (h : r.Ok Γ) {l : Label} {c : STy} (hc : r.look l = some c) :
    r.flat.look l = some c.canon := by
  apply (Row.flat_ok h).look
  rw [Row.ofFlat_fields]
  exact (Row.canon_mem r).mpr ⟨_, Row.look_mem hc, rfl⟩

theorem Root.canon {i u d : Nat} {ps : List Nat} {s : STy} (h : Root i u d ps s) : ∀ {Γ : KCtx}, s.WF Γ →
    Root i u d ps s.canon := by
  induction h with
  | here =>
    intro Γ _
    simp only [STy.canon, ATy.canon, varArgs_canon]; exact .here
  | field hl _ ih => exact fun hs => .field (Row.look_flat hs.1 hl) (ih ((Row.wf_iff _ _).mp hs.2 _ (Row.look_mem hl)))
  | pfn _ ih =>
    intro Γ hs
    simp only [STy.canon, STy.canon_rename]
    exact .pfn (ih hs.2)

theorem Declared.canon {Γ : KCtx} {ks : List Kind} {s : STy} (h : Declared ks s) (hs : s.WF (ks ++ Γ)) :
    Declared ks s.canon := fun i n hi => (h i n hi).canon hs

mutual
  theorem STy.Decl.canon : ∀ {Γ : KCtx} {s : STy}, s.Decl → s.WF Γ → s.canon.Decl
    | _, .var _ _, _, _ => trivial
    | _, .int, _, _ => trivial
    | _, .bool, _, _ => trivial
    | _, .typ x, h, w => ATy.Sig.canon (x := x) h w
    | _, .str r, h, w => Row.ofFlat_decl (Row.Decl.canon (r := r) h w.2)
    | _, .fn ks s x, h, w => ⟨h.1.canon w.1, STy.Decl.canon (s := s) h.2.1 w.1, ATy.Decl.canon (x := x) h.2.2 w.2⟩
    | _, .mu _ _ _, _, _ => trivial
    | _, .sum r, h, w => Row.ofFlat_decl (Row.Decl.canon (r := r) h w.2)
    | _, .pfn ks s x, h, w => ⟨h.1.canon w.1, STy.Decl.canon (s := s) h.2.1 w.1, STy.Decl.canon (s := x) h.2.2 w.2⟩
  theorem ATy.Sig.canon : ∀ {Γ : KCtx} {x : ATy}, x.Sig → x.WF Γ → x.canon.Sig
    | _, .ex ks s, h, w => ⟨h.1.canon w, STy.Decl.canon (s := s) h.2 w⟩
  theorem ATy.Decl.canon : ∀ {Γ : KCtx} {x : ATy}, x.Decl → x.WF Γ → x.canon.Decl
    | _, .ex ks s, h, w => STy.Decl.canon (s := s) h w
  theorem Row.Decl.canon : ∀ {Γ : KCtx} {r : Row}, r.Decl → r.WF Γ → ∀ f ∈ r.canon, f.2.Decl
    | _, .nil, _, _, f, hf => by simp [Row.canon] at hf
    | _, .cons l s r, h, w, f, hf => by
        have h₁ := STy.Decl.canon (s := s) h.1 w.1
        have h₂ := Row.Decl.canon (r := r) h.2 w.2
        rcases insertField_mem.mp hf with rfl | hf
        · exact h₁
        · exact h₂ f hf
    | _, .tail t, h, w, f, hf => Tail.Decl.canon (t := t) h w f hf
  theorem Tail.Decl.canon : ∀ {Γ : KCtx} {t : Tail}, t.Decl → t.WF Γ → ∀ f ∈ t.canon, f.2.Decl
    | _, .var _, _, _, f, hf => by simp [Tail.canon] at hf
    | _, .nest r, h, w, f, hf => Row.Decl.canon (r := r) h w f hf
end

/-! ## The checker's choices -/

theorem Row.leftover_decl {Γ : KCtx} {r : Row} (r' : Row) (L : List Label) (h : r.Decl) (w : r.WF Γ) :
    (r.leftover r' L).Decl := by
  have hf : ∀ f ∈ (Row.ofFlat (r.fields.filter fun f => !(r'.labels.contains f.1) && !(L.contains f.1)) none).canon,
      f.2.Decl := by
    refine Row.Decl.canon (Γ := Γ) (Row.ofFlat_decl fun f hf => ?_) (Row.ofFlat_wf fun f hf => ?_)
    · exact (Row.decl_iff r).mp h f (List.mem_filter.mp hf).1
    · exact (Row.wf_iff Γ r).mp w f (List.mem_filter.mp hf).1
  unfold Row.leftover
  dsimp only
  split
  · trivial
  · exact Row.ofFlat_decl hf

mutual
  theorem Row.sizeOf_fields : ∀ (r : Row), ∀ f ∈ r.fields, sizeOf f.2 < sizeOf r
    | .nil, f, hf => by simp [Row.fields] at hf
    | .cons l s r, f, hf => by
        simp only [Row.fields, List.mem_cons] at hf
        rcases hf with rfl | hf
        · simp only [Row.cons.sizeOf_spec]; omega
        · have := Row.sizeOf_fields r f hf; simp only [Row.cons.sizeOf_spec]; omega
    | .tail t, f, hf => by have := Tail.sizeOf_fields t f hf; simp only [Row.tail.sizeOf_spec]; omega
  theorem Tail.sizeOf_fields : ∀ (t : Tail), ∀ f ∈ t.fields, sizeOf f.2 < sizeOf t
    | .var _, f, hf => by simp [Tail.fields] at hf
    | .nest r, f, hf => by have := Row.sizeOf_fields r f hf; simp only [Tail.nest.sizeOf_spec]; omega
end

theorem findRow_decl {Γ : KCtx} {i : Nat} {L : List Label} : ∀ (s s' : STy) {a : Tail}, s.Decl → s.WF Γ →
    STy.findRow i L s s' = some a → a.Decl
  | s, .str r', a, h, w, hf => by
      cases s with
      | str r =>
        simp only [STy.findRow] at hf
        split at hf
        · cases hf; exact Row.leftover_decl r' L h w.2
        · obtain ⟨l, c, c', hm, hl, hf⟩ := Row.findRow_found r' hf
          have : sizeOf c' < sizeOf r' + 1 := by
            have := Row.sizeOf_fields r' _ hm; simp only at this; omega
          exact findRow_decl c c' ((Row.decl_iff r).mp h _ (Row.look_mem hl))
            ((Row.wf_iff Γ r).mp w.2 _ (Row.look_mem hl)) hf
      | _ => simp [STy.findRow] at hf
  | s, .typ _, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .var _ _, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .int, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .bool, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .fn _ _ _, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .pfn _ _ _, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .mu _ _ _, _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .sum _, _, _, _, h => by cases s <;> simp [STy.findRow] at h
termination_by _ s' => sizeOf s'
decreasing_by simp only [STy.str.sizeOf_spec]; omega

theorem witsAt_decl {Γ : KCtx} {ks : List Kind} {s : STy} (h : s.Decl) (w : s.WF Γ) : ∀ (m : Nat) (b : W3) (s' : STy)
    (cs : List Choice), witsAt b Γ ks s m s' = some cs → ∀ c ∈ cs, c.row.Decl
  | 0, b, s', cs, hw => by rw [witsAt] at hw; cases hw; exact fun _ h => by cases h
  | m + 1, b, s', cs, hw => by
      rw [witsAt] at hw
      dsimp only at hw
      split at hw
      · split at hw
        · split at hw
          · split at hw
            · obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp hw
              intro c hc
              rcases List.mem_append.mp hc with hc | hc
              · exact witsAt_decl h w m _ _ _ h' c hc
              · cases List.mem_singleton.mp hc; trivial
            · cases hw
          · cases hw
        · cases hw
      · split at hw
        · rename_i hr
          split at hw
          · split at hw
            · obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp hw
              intro c hc
              rcases List.mem_append.mp hc with hc | hc
              · exact witsAt_decl h w m _ _ _ h' c hc
              · cases List.mem_singleton.mp hc; exact findRow_decl _ _ h w hr
            · cases hw
          · cases hw
        · cases hw
      · cases hw

theorem choose_decl {Γ : KCtx} {ks : List Kind} {s s' : STy} {w : Wits} (hs : s.Decl) (hw : s.WF Γ)
    (h : choose Γ ks s s' = some w) (n m : Nat) : (w.inst n m).Decl := by
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := witsAt_decl hs hw _ _ _ _ hcs
  intro i
  simp only [Wits.inst]
  split
  · simp only [Wits.ofList]
    cases e : cs[i]? with
    | none => trivial
    | some c => exact hc c (List.mem_of_getElem? e)
  · trivial

/-! ## Declarations, one after the other -/

/-- Under `k` more variables outside. -/
theorem Root.shift {i u d : Nat} {ps : List Nat} {s : STy} (h : Root i u d ps s) (k : Nat) : d ≤ i →
    (∀ p ∈ ps, p < d) → Root (i + k) (u + k) d ps (s.rename (liftR d (· + k))) := by
  induction h with
  | @here i u d ps =>
    intro hi hp
    simp only [STy.rename, ATy.rename, List.length_nil, liftR_zero, varArgs_rename]
    have e : liftR d (· + k) i = i + k := by simp only [liftR, show ¬ i < d by omega, ite_false]; omega
    have e' : ps.map (liftR 0 (liftR d (· + k))) = ps := by
      refine (List.map_congr_left fun p hq => ?_).trans (List.map_id _)
      simp [liftR_zero, liftR, hp p hq]
    rw [e, e']; exact .here
  | @field i u d ps l r c hl _ ih =>
    intro hi hp
    refine .field (l := l) ?_ (ih hi hp)
    rw [Row.look_rename, hl]; rfl
  | @pfn i u d ps ks s t _ ih =>
    intro hi hp
    simp only [STy.rename]
    have e₁ : (s.rename (liftR (ks.length + d) (· + u))).rename (liftR ks.length (liftR d (· + k))) =
        s.rename (liftR (ks.length + d) (· + (u + k))) := by
      rw [STy.rename_rename]
      refine STy.rename_ext (fun v => ?_) s
      rw [liftR_liftR, liftR_comp]; simp only [liftR]; split <;> omega
    have e₂ : t.rename (liftR ks.length (liftR d (· + k))) = t.rename (liftR (ks.length + d) (· + k)) :=
      STy.rename_ext (liftR_liftR _ _ _) t
    rw [e₁, e₂]
    refine .pfn ?_
    have := ih (by omega) (fun p hq => by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq; have := hp q hq'; omega
      · have := (List.getElem?_eq_some_iff.mp (mem_params hq)).1; omega)
    rwa [show i + ks.length + k = i + k + ks.length by omega] at this

/-- Later declarations do not disturb earlier ones. -/
theorem Declared.append {k ks : List Kind} {r r₁ : Row} (h : Declared ks (.str r))
    (hk : ∀ i n, k[i]? = some (.ty n) → Root i (i + 1) 0 [] (.str r₁))
    (hr : ∀ l c, r.look l = some c → r₁.look l = some (c.rename (· + k.length))) : Declared (k ++ ks) (.str r₁) := by
  intro i n hi
  by_cases hlt : i < k.length
  · rw [List.getElem?_append_left hlt] at hi; exact hk i n hi
  · rw [List.getElem?_append_right (by omega)] at hi
    have := h _ _ hi
    cases this with
    | field hl hr' =>
      have := hr'.shift k.length (Nat.zero_le _) (fun _ h => by cases h)
      rw [STy.rename_ext (liftR_zero _), show i - k.length + k.length = i by omega,
        show i - k.length + 1 + k.length = i + 1 by omega] at this
      exact .field (hr _ _ hl) this

/-- `seqRow` for signatures keeps the fields of both sides. -/
theorem seqRow_look {Γ : KCtx} {r₁ r₂ r : Row} (h : seqRow Γ false r₁ r₂ = some r) (hr : r.Ok Γ) {l : Label} {c : STy}
    (hl : (l, c) ∈ r₁.fields ∨ (l, c) ∈ r₂.fields) : r.look l = some c := by
  apply hr.look
  have key : ∀ t, (l, c) ∈ (Row.ofFlat (r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields) t).fields ↔
      (l, c) ∈ r₁.fields.filter (fun f => !r₂.labels.contains f.1) ∨ (l, c) ∈ r₂.fields := by
    intro t; rw [Row.ofFlat_fields, List.mem_append]
  simp only [seqRow, Bool.false_or] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hf : r₁.fields.filter (fun f => !r₂.labels.contains f.1) = r₁.fields :=
      List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp hc.1)
    split at h
    · cases h; rw [key, hf]; exact hl
    · split at h
      · cases h; rw [key, hf]; exact hl
      · cases h
    · split at h
      · cases h; rw [key, hf]; exact hl
      · cases h
    · cases h
  · cases h

theorem seqRow_decl {Γ : KCtx} {ovr : Bool} {r₁ r₂ r : Row} (h₁ : r₁.Decl) (h₂ : r₂.Decl)
    (h : seqRow Γ ovr r₁ r₂ = some r) : r.Decl := by
  have hf : ∀ f ∈ r₁.fields.filter (fun f => !r₂.labels.contains f.1) ++ r₂.fields, f.2.Decl := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (Row.decl_iff r₁).mp h₁ f (List.mem_filter.mp hf).1
    · exact (Row.decl_iff r₂).mp h₂ f hf
  simp only [seqRow] at h
  split at h
  · split at h
    · cases h; exact Row.ofFlat_decl hf
    · split at h
      · cases h; exact Row.ofFlat_decl hf
      · cases h
    · split at h
      · cases h; exact Row.ofFlat_decl hf
      · cases h
    · cases h
  · cases h

/-! ## Hidden types of pure functions -/

/-- What `τ` fills in, for what does not mention the `u` variables outside `d` binders, does not mention the `u`
variables outside `d'` binders. -/
def Subst.Moves (τ : Subst) (u d d' : Nat) : Prop :=
  ∃ τ' : Subst, (Subst.pre (liftR d (· + u)) τ).Eqv (τ'.post (liftR d' (· + u)))

theorem Subst.Moves.lift {τ : Subst} {u d d' : Nat} (h : τ.Moves u d d') (n : Nat) :
    (τ.lift n).Moves u (n + d) (n + d') := by
  obtain ⟨τ', h⟩ := h
  refine ⟨τ'.lift n, ?_⟩
  have e : ∀ d, liftR n (liftR d (· + u)) = liftR (n + d) (· + u) := fun d => funext (liftR_liftR n d _)
  have a := Subst.lift_pre (liftR d (· + u)) τ n
  have b := Subst.lift_post τ' (liftR d' (· + u)) n
  rw [e] at a b
  exact a.trans ((h.lift n).trans b.symm)

theorem liftSub_moves {ks ks₂ : List Kind} {u : Nat} (hu : u ≤ ks₂.length) :
    (liftSub ks ks₂).Moves u 0 ks.length := by
  have hp : ∀ (a : Nat) (v : Nat → Nat), (∀ p, p < ks.length → v (p + a) = p + a) → (∀ q, q < a → v q = q) →
      (varArgs ((params ks).map (· + a) ++ List.range a)).rename v =
        varArgs ((params ks).map (· + a) ++ List.range a) := by
    intro a v h₁ h₂
    rw [varArgs_rename]; congr 1
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact h₁ p (List.getElem?_eq_some_iff.mp (mem_params hp)).1
    · exact h₂ x (List.mem_range.mp hx)
  refine ⟨{
      ty := fun j =>
        if j + u < ks₂.length then
          let a := arityAt ks₂ (j + u)
          .con ⟨a, .var (j + ks.length + a) (varArgs ((params ks).map (· + a) ++ List.range a))⟩
        else if j + u < ks₂.length + ks.length then .ren (j + u - ks₂.length) else .ren j
      row := fun j => if j + u < ks₂.length then .nest .nil
        else if j + u < ks₂.length + ks.length then .var (j + u - ks₂.length) else .var j },
    fun j => ?_, fun j => ?_⟩
  · simp only [Subst.pre, Subst.post, liftSub, liftR_zero]
    by_cases h : j + u < ks₂.length
    · simp only [h, ite_true, Img.rename, Con.rename, STy.rename]
      rw [hp _ _ (fun p hp => ?_) (fun q hq => ?_)]
      · congr 3
        simp only [liftR, show ∀ a, ¬ j + ks.length + a < a from fun a => by omega, ite_false,
          Nat.add_sub_cancel, show ¬ j + ks.length < ks.length by omega]
      · simp only [liftR, show ∀ a, ¬ p + a < a from fun a => by omega, ite_false, Nat.add_sub_cancel, hp, ite_true]
      · simp only [liftR, hq, ite_true]
    · by_cases h' : j + u < ks₂.length + ks.length
      · simp only [h, h', ite_true, ite_false, Img.rename, liftR, show j + u - ks₂.length < ks.length by omega]
      · simp only [h, h', ite_false, Img.rename, liftR, show ¬ j < ks.length by omega]; congr 1; omega
  · simp only [Subst.pre, Subst.post, liftSub, liftR_zero]
    by_cases h : j + u < ks₂.length
    · simp only [h, ite_true, Tail.rename, Row.rename]
    · by_cases h' : j + u < ks₂.length + ks.length
      · simp only [h, h', ite_true, ite_false, Tail.rename, liftR, show j + u - ks₂.length < ks.length by omega]
      · simp only [h, h', ite_false, Tail.rename, liftR, show ¬ j < ks.length by omega]; congr 1; omega

/-- A hidden type of a function's result, seen from outside the function. -/
theorem Root.liftSub {ks ks₂ : List Kind} {Γ : KCtx} {i u d : Nat} {ps : List Nat} {t : STy} (h : Root i u d ps t) :
    ∀ {D : List Kind}, D.length = d → (∀ p ∈ ps, p < d) → d ≤ i → i - d < ks₂.length → u ≤ ks₂.length →
      ks₂.any Kind.isRow = false → t.WK (D ++ (ks₂ ++ Γ)) →
      Root (i + ks.length) u (d + ks.length) ((params ks).map (· + d) ++ ps) (t.subst ((OneML.liftSub ks ks₂).lift d)) := by
  induction h with
  | @here i u d ps =>
    intro D hD hp hi hm hu hrow hk
    subst hD
    have e : (STy.var i (varArgs ps)).subst ((OneML.liftSub ks ks₂).lift D.length) =
        .var (i + ks.length) (varArgs ((params ks).map (· + D.length) ++ ps)) := by
      have hkind : ks₂[i - D.length]? = some (.ty ps.length) := by
        have := hk.1
        simp only [List.nil_append] at this
        rw [List.getElem?_append_right hi, List.getElem?_append_left hm, varArgs_length] at this; exact this
      rw [STy.subst_var, varArgs_subst fun p hq => by simp [Subst.lift, hp p hq]]
      simp only [Subst.lift, show ¬ i < D.length by omega, ite_false, OneML.liftSub, arityAt, hm, ite_true, hkind, Img.rename,
        Img.app, Con.rename, STy.rename, varArgs_rename, List.map_append, List.map_map]
      have h₁ : liftR ps.length (· + D.length) (i - D.length + ks.length + ps.length) = i + ks.length + ps.length := by
        simp only [liftR, show ¬ i - D.length + ks.length + ps.length < ps.length by omega, ite_false]; omega
      have h₂ : (params ks).map (liftR ps.length (· + D.length) ∘ fun x => x + ps.length) =
          (params ks).map (· + (D.length + ps.length)) :=
        List.map_congr_left fun p _ => by
          simp only [Function.comp, liftR, show ¬ p + ps.length < ps.length by omega, ite_false]; omega
      have h₃ : (List.range ps.length).map (liftR ps.length (· + D.length)) = List.range ps.length :=
        (List.map_congr_left fun p hp => by simp [liftR, List.mem_range.mp hp]).trans (List.map_id _)
      rw [h₁, h₂, h₃]
      simp only [STy.gs, argG, show ¬ i + ks.length + ps.length < ps.length by omega, ite_false, Nat.add_sub_cancel]
      congr 1
      have app : ∀ (a b : List Nat) (g : GSub) (b' : List Nat), (∀ p ∈ a, g.ty (p + (D.length + ps.length)) = .ren (p + D.length)) →
          (varArgs b).gs g = varArgs b' →
          (varArgs (a.map (· + (D.length + ps.length)) ++ b)).gs g = varArgs (a.map (· + D.length) ++ b') := by
        intro a b g b' ha hb
        induction a with
        | nil => exact hb
        | cons x a ih =>
          show STys.cons ((STy.var _ .nil).gs g) ((varArgs (a.map (· + (D.length + ps.length)) ++ b)).gs g) =
            STys.cons _ (varArgs (a.map (· + D.length) ++ b'))
          rw [ih fun p hp => ha p (List.mem_cons_of_mem _ hp)]
          simp only [STy.gs, ha x (List.mem_cons_self ..), STys.gs]
      refine app _ _ _ _ (fun p _ => ?_) ?_
      · simp only [show ¬ p + (D.length + ps.length) < ps.length by omega, ite_false]; congr 1; omega
      · have := varArgs_gs (n := ps.length) (varArgs ps) (varArgs ps) 0 (by rw [varArgs_length]; omega)
          (fun i _ => by rw [Nat.zero_add])
        rwa [varArgs_length, ← List.range_eq_range'] at this
    have e' : (STy.typ (.ex [] (.var i (varArgs ps)))).subst ((OneML.liftSub ks ks₂).lift D.length) =
        .typ (.ex [] (.var (i + ks.length) (varArgs ((params ks).map (· + D.length) ++ ps)))) := by
      rw [← e]; exact congrArg (fun z => STy.typ (.ex [] z)) (STy.subst_ext (Subst.lift_zero _) _)
    rw [e']; exact .here
  | field hl _ ih =>
    intro D hD hp hi hm hu hrow hk
    exact .field (Row.look_subst_hit _ hl)
      (ih hD hp hi hm hu hrow ((Row.wk_iff _ _).mp hk |>.1 _ (Row.look_mem hl)))
  | @pfn i u d ps kp s t _ ih =>
    intro D hD hp hi hm hu hrow hk
    have hmv := ((liftSub_moves (ks := ks) hu).lift d).lift kp.length
    simp only [Nat.add_zero] at hmv
    obtain ⟨τ', e⟩ := hmv
    simp only [STy.subst]
    rw [STy.rename_subst, STy.subst_ext e, ← STy.subst_rename]
    refine .pfn ?_
    have := ih (D := kp ++ D) (by simp [hD]) (fun p hq => by
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq; have := hp q hq'; omega
        · have := (List.getElem?_eq_some_iff.mp (mem_params hq)).1; omega)
      (by omega) (by omega) hu hrow (by rw [List.append_assoc]; exact hk.2)
    rw [← STy.subst_ext (Subst.lift_lift _ d kp.length)] at this
    rw [show i + kp.length + ks.length = i + ks.length + kp.length by omega,
      show kp.length + d + ks.length = kp.length + (d + ks.length) by omega] at this
    have el : (params ks).map (· + (kp.length + d)) ++ (ps.map (· + kp.length) ++ params kp) =
        ((params ks).map (· + d) ++ ps).map (· + kp.length) ++ params kp := by
      simp only [List.map_append, List.map_map, List.append_assoc]
      congr 1
      exact List.map_congr_left fun p _ => by simp only [Function.comp]; omega
    rwa [el] at this

theorem liftPure_declared {Γ : KCtx} {ks ks₂ : List Kind} {s t : STy} (hr : ks₂.any Kind.isRow = false)
    (h : Declared ks₂ t) (hk : t.WK (ks₂ ++ (ks ++ Γ))) :
    Declared (liftPure ks ks₂ t).1 (.pfn ks (s.rename (liftR ks.length (· + ks₂.length))) (liftPure ks ks₂ t).2) := by
  intro i n hi
  have hlt : i < ks₂.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa [liftPure] using this
  have hkind : ∃ n', ks₂[i]? = some (.ty n') := by
    rw [List.getElem?_eq_getElem hlt]
    cases e : ks₂[i] with
    | ty n' => exact ⟨n', rfl⟩
    | row L => exact absurd (by rw [e]; rfl) (List.any_eq_false.mp hr _ (List.getElem_mem hlt))
  obtain ⟨n', hn'⟩ := hkind
  have hroot := (h i n' hn').liftSub (ks := ks) (D := []) rfl (fun _ h => by cases h) (Nat.zero_le _)
    (by simpa using hlt) hlt hr hk
  have e : s.rename (liftR ks.length (· + ks₂.length)) =
      (s.rename (liftR ks.length (· + (ks₂.length - (i + 1))))).rename (liftR (ks.length + 0) (· + (i + 1))) := by
    rw [STy.rename_rename]
    refine STy.rename_ext (fun v => ?_) s
    simp only [Nat.add_zero]
    rw [liftR_comp]; simp only [liftR]; split <;> omega
  rw [e]
  refine .pfn ?_
  rw [STy.subst_ext (Subst.lift_zero _)] at hroot
  simpa [liftPure] using hroot

/-! ## Elaboration -/

def Ctx.Decl (C : Ctx) : Prop := ∀ e ∈ C.env, e.sig.Decl

theorem Ctx.Decl.bind {C : Ctx} (h : C.Decl) (ks : List Kind) : (C.bind ks).Decl := by
  intro e he
  simp only [Ctx.bind, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  exact (h e' he').rename _

theorem Ctx.Decl.push {C : Ctx} (h : C.Decl) (x : Option String) {s : STy} (hs : s.Decl) : (C.push x s).Decl := by
  intro e he
  simp only [Ctx.push, List.mem_cons] at he
  rcases he with rfl | he
  · exact hs
  · exact h e he

theorem Row.access_decl {l : Label} {r : Row} {p : List Label} {s : STy} (hr : r.Decl)
    (h : r.access l = some (p, s)) : s.Decl := (Row.decl_iff r).mp hr _ (Row.access_mem h)

theorem find_decl (x : String) : ∀ (E : List Entry) (k : Nat) (s : STy) (t : Tm),
    (∀ e ∈ E, e.sig.Decl) → findVar x E k = some (s, t) → s.Decl
  | [], _, _, _, _, h => by simp [findVar] at h
  | e :: E, k, s, t, hE, h => by
      have he := hE e (List.mem_cons_self ..)
      have hrec := find_decl x E (k + 1) s t fun e' h => hE e' (List.mem_cons_of_mem _ h)
      simp only [findVar] at h
      split at h
      · split at h
        · cases h; exact he
        · exact hrec h
      · split at h
        · rename_i r hr
          split at h
          · rename_i p c hac
            cases h; rw [hr] at he; exact Row.access_decl he hac
          · exact hrec h
        · exact hrec h

theorem seqBs_decl {C : Ctx} {η : Bool} {ks : List Kind} {r : Row} {mk : Tm → Tm} {t : Tm} {later : Option Res}
    {x : Res} (hr : r.Decl) (hl : ∀ y, later = some y → y.ty.Decl) (h : seqBs C η ks r mk t later = some x) :
    x.ty.Decl := by
  unfold seqBs at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hsr
      split at h
      · cases h; exact seqRow_decl (hr.rename _) (hl _ rfl) hsr
      · cases h
    · cases h
  · cases h

theorem tyVal_declared : Declared [.ty 0] (tyVal 0) := fun i n hi => by
  cases i with
  | zero => exact .here (ps := [])
  | succ i => simp at hi

theorem curry_decl : ∀ (n : Nat) {s : STy}, s.Decl → (curry n s).Decl
  | 0, _, h => h
  | n + 1, s, h => curry_decl n (s := .pfn [.ty 0] (tyVal 0) s) ⟨tyVal_declared, ⟨.nil _, trivial⟩, h⟩

theorem recTy_decl (n : Nat) (b : STy) : (recTy n b).Decl :=
  curry_decl n (s := .typ (.ex [] (recBody n b))) ⟨.nil _, trivial⟩

theorem Ctx.Decl.recCtx {C : Ctx} (h : C.Decl) (t : String) (ps : List String) : (C.recCtx t ps).Decl :=
  Ctx.recCtx_all (P := STy.Decl) (h.bind (muK ps.length)) (curry_decl _ (s := .typ (.ex [] _)) ⟨.nil _, trivial⟩)
    fun _ _ => ⟨.nil _, trivial⟩

mutual
  /-- **Signatures declare their hidden types before use.** -/
  theorem elabT_sig : ∀ (C : Ctx) (T : Ty) (x : ATy), C.Fine → C.Decl → elabT C T = some x → x.Sig
    | C, .path e, x, hC, hD, h => by
        simp only [elabT] at h
        split at h
        · rename_i he; cases h; exact elabE_decl C e _ hC hD he
        · cases h
    | C, .int, x, _, _, h => by simp only [elabT] at h; cases h; exact ⟨.nil _, trivial⟩
    | C, .bool, x, _, _, h => by simp only [elabT] at h; cases h; exact ⟨.nil _, trivial⟩
    | C, .type, x, _, _, h => by
        simp only [elabT] at h; cases h
        refine ⟨fun i n hi => ?_, ⟨.nil _, trivial⟩⟩
        cases i with
        | zero => exact .here (ps := [])
        | succ i => simp at hi
    | C, .rcd Ds, x, hC, hD, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨⟨ks, r⟩, hE, h⟩ := h
        cases h
        exact elabDs_sig C [] .nil Ds ks r hC hD ⟨trivial, Row.nil_wf _⟩ (.nil _) trivial hE
    | C, .open_ Ds L, x, hC, hD, h => by
        have hx := elabT_fine hC h
        simp only [elabT] at h
        split at h
        · rename_i ks r hE
          split at h
          · cases h
          · cases h
            have hr := elabDs_sig C [] .nil Ds ks r hC hD ⟨trivial, Row.nil_wf _⟩ (.nil _) trivial hE
            refine ⟨?_, Row.ofFlat_decl ((Row.decl_iff _).mp (hr.2.rename _))⟩
            refine Declared.append (k := [.row (r.labels ++ L)]) hr.1 (fun i n hi => ?_) (fun l c hl => ?_)
            · cases i <;> simp at hi
            · apply hx.2.1.look
              rw [Row.ofFlat_fields, Row.rename_fields]
              exact List.mem_map.mpr ⟨_, Row.look_mem hl, rfl⟩
        · cases h
    | C, .openAs Ds e L, x, hC, hD, h => by
        have hx := elabT_fine hC h
        simp only [elabT] at h
        split at h
        · rename_i ks r hE
          have hr := elabDs_sig C [] .nil Ds ks r hC hD ⟨trivial, Row.nil_wf _⟩ (.nil _) trivial hE
          have fr : (STy.str r).Fine (ks ++ C.kinds) := ⟨elabDs_wk C [] .nil Ds ks r hC.wk trivial hE,
            elabDs_wf C [] .nil Ds ks r hC trivial (Row.nil_wf _) hE⟩
          split at h
          · cases h
          · split at h
            · rename_i r' t he
              split at h
              · cases h
                have hr' : r'.Decl := elabE_decl _ e _ ((hC.bind ks).push none fr) ((hD.bind ks).push none hr.2) he
                refine ⟨fun i n hi => ?_, Row.ofFlat_decl fun f hf => ?_⟩
                · cases hr.1 i n hi with
                  | @field _ _ _ _ l _ _ hl hroot =>
                    refine .field (l := l) ?_ hroot
                    apply hx.2.1.look
                    rw [Row.ofFlat_fields]
                    exact List.mem_append_left _ (Row.look_mem hl)
                · rcases List.mem_append.mp hf with hf | hf
                  · exact (Row.decl_iff _).mp hr.2 f hf
                  · exact (Row.decl_iff _).mp hr' f (List.mem_filter.mp hf).1
              · cases h
            · cases h
        · cases h
    | C, .fn y T₁ T₂, x, hC, hD, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          obtain ⟨z, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
          have hs := elabT_sig C T₁ _ hC hD h₁
          exact ⟨.nil _, hs.1, hs.2, (elabT_sig _ T₂ _ ((hC.bind ks).push (some y) (elabT_fine hC h₁))
            ((hD.bind ks).push (some y) hs.2) h₂).decl⟩
        · cases h
    | C, .pfn y T₁ T₂, x, hC, hD, h => by
        simp only [elabT] at h
        split at h
        · rename_i ks s h₁
          split at h
          · rename_i ks₂ t h₂
            split at h
            · cases h
            · rename_i hrow
              cases h
              have hrow : ks₂.any Kind.isRow = false := by simpa using hrow
              have hs := elabT_sig C T₁ _ hC hD h₁
              have hC' := (hC.bind ks).push (some y) (elabT_fine hC h₁)
              have ht := elabT_sig _ T₂ _ hC' ((hD.bind ks).push (some y) hs.2) h₂
              have kt : t.WK (ks₂ ++ (ks ++ C.kinds)) := (elabT_fine hC' h₂).1
              refine ⟨liftPure_declared hrow ht.1 kt, ?_, hs.2.rename _,
                ht.2.subst (fun i => ?_) (liftSub_wk t hrow) kt⟩
              · exact hs.1.rename _
              · simp only [liftSub]; split
                · trivial
                · split <;> trivial
          · cases h
        · cases h
    | C, .eqTy T, x, hC, hD, h => by
        simp only [elabT, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h
        exact ⟨.nil _, elabT_sig C T y hC hD hT⟩
    | C, .eqAnn e T, x, hC, hD, h => by
        simp only [elabT] at h
        split at h
        · rename_i s₁ t ks s he hT
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            have fe : s₁.Fine C.kinds := elabE_fine hC he
            exact ⟨.nil _, (elabT_sig C T _ hC hD hT).2.subst (choose_decl (elabE_decl C e _ hC hD he) fe.2 hw _ _)
              ((choose_wk hw).inst (Γ := C.kinds) []) (elabT_fine hC hT).1⟩
          · cases h
        · cases h
    | C, .sum Ds, x, hC, hD, h => by
        simp only [elabT] at h
        split at h
        · rename_i r hE
          split at h
          · cases h
            exact ⟨.nil _, (elabDs_sig C [] .nil Ds [] r hC hD ⟨trivial, Row.nil_wf _⟩ (.nil _) trivial hE).2⟩
          · cases h
        · cases h
  theorem elabDs_sig : ∀ (C : Ctx) (ks : List Kind) (r : Row) (Ds : Decs) (ks' : List Kind) (r' : Row),
      C.Fine → C.Decl → (STy.str r).Fine (ks ++ C.kinds) → Declared ks (.str r) → r.Decl →
        elabDs C ks r Ds = some (ks', r') → Declared ks' (.str r') ∧ r'.Decl
    | C, ks, r, .nil, ks', r', _, _, _, hr, hd, h => by simp only [elabDs] at h; cases h; exact ⟨hr, hd⟩
    | C, ks, r, .field l T Ds, ks', r', hC, hD, hf, hr, hd, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k s hT
          split at h
          · rename_i r₁ hs
            have hC' := (hC.bind ks).push none hf
            have hT' := elabT_sig _ T _ hC' ((hD.bind ks).push none hd) hT
            have fT : s.Fine (k ++ (ks ++ C.kinds)) := elabT_fine hC' hT
            have hs' := hs
            rw [List.append_assoc] at hs'
            have f₁ : (STy.str r₁).Fine (k ++ (ks ++ C.kinds)) :=
              ⟨seqRow_wk (r₂ := .cons l s .nil) (Row.wk_shift k hf.1) ⟨fT.1, trivial⟩ hs',
                seqRow_wf (hf.2.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hf.2.2) (Row.one_pre _ l s)
                  ⟨fT.2, trivial⟩ hs'⟩
            refine elabDs_sig C (k ++ ks) r₁ Ds ks' r' hC hD (by rw [List.append_assoc]; exact f₁)
              (hr.append (fun i n hi => .field (seqRow_look hs' f₁.2.1 (.inr (List.mem_cons_self ..))) (hT'.1 i n hi))
                (fun l' c hl => seqRow_look hs' f₁.2.1 (.inl ?_)))
              (seqRow_decl (hd.rename _) (show (Row.cons l s .nil).Decl from ⟨hT'.2, trivial⟩) hs) h
            rw [Row.rename_fields]; exact List.mem_map.mpr ⟨_, Row.look_mem hl, rfl⟩
          · cases h
        · cases h
    | C, ks, r, .incl T Ds, ks', r', hC, hD, hf, hr, hd, h => by
        simp only [elabDs] at h
        split at h
        · rename_i k r₂ hT
          split at h
          · rename_i r₁ hs
            have hC' := (hC.bind ks).push none hf
            have hT' := elabT_sig _ T _ hC' ((hD.bind ks).push none hd) hT
            have fT : (STy.str r₂).Fine (k ++ (ks ++ C.kinds)) := elabT_fine hC' hT
            have hs' := hs
            rw [List.append_assoc] at hs'
            have f₁ : (STy.str r₁).Fine (k ++ (ks ++ C.kinds)) :=
              ⟨seqRow_wk (Row.wk_shift k hf.1) fT.1 hs',
                seqRow_wf (hf.2.1.pre.shift k) (Row.wf_rename r (shift_kinds k _) hf.2.2) fT.2.1.pre fT.2.2 hs'⟩
            refine elabDs_sig C (k ++ ks) r₁ Ds ks' r' hC hD (by rw [List.append_assoc]; exact f₁)
              (hr.append (fun i n hi => ?_) (fun l' c hl => seqRow_look hs' f₁.2.1 (.inl ?_)))
              (seqRow_decl (hd.rename _) hT'.2 hs) h
            · cases hT'.1 i n hi with
              | field hl hroot => exact .field (seqRow_look hs' f₁.2.1 (.inr (Row.look_mem hl))) hroot
            · rw [Row.rename_fields]; exact List.mem_map.mpr ⟨_, Row.look_mem hl, rfl⟩
          · cases h
        · cases h
  theorem elabE_decl : ∀ (C : Ctx) (E : Exp) (x : Res), C.Fine → C.Decl → elabE C E = some x → x.ty.Decl
    | C, .var y, x, hC, hD, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨⟨s, t⟩, hf, rfl⟩ := h
        exact find_decl y C.env 0 s t hD hf
    | C, .lit k, x, _, _, h => by simp only [elabE] at h; cases h; trivial
    | C, .true, x, _, _, h => by simp only [elabE] at h; cases h; trivial
    | C, .false, x, _, _, h => by simp only [elabE] at h; cases h; trivial
    | C, .ite z e₁ e₂ T, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i hz hT h₁ h₂
          split at h
          · cases h; exact (elabT_sig C T _ hC hD hT).decl
          · cases h
        · cases h
    | C, .ty T, x, hC, hD, h => by
        simp only [elabE, Option.map_eq_some_iff] at h
        obtain ⟨y, hT, rfl⟩ := h; exact elabT_sig C T y hC hD hT
    | C, .rcd Bs, x, hC, hD, h => elabBs_decl C Bs x hC hD (by simpa [elabE] using h)
    | C, .dot E l, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i he
          split at h
          · rename_i p s hac; cases h; exact Row.access_decl (elabE_decl C E _ hC hD he) hac
          · cases h
        · cases h
    | C, .fn y T E, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          have hs := elabT_sig C T _ hC hD hT
          have hC' := (hC.bind ks).push (some y) (elabT_fine hC hT)
          have hD' := (hD.bind ks).push (some y) hs.2
          split at h
          · rename_i he; cases h; exact ⟨hs.1, hs.2, elabE_decl _ E _ hC' hD' he⟩
          · rename_i he; cases h; exact ⟨hs.1, hs.2, elabE_decl _ E _ hC' hD' he⟩
          · cases h
        · cases h
    | C, .app f y, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            have dF := find_decl f C.env 0 _ _ hD hf
            exact dF.2.2.subst (choose_decl (find_decl y C.env 0 _ _ hD hx) (find_fine hC hx).2 hw _ _)
              ((choose_wk hw).inst (Γ := C.kinds) []) (find_fine hC hf).1.2
          · cases h
        · rename_i ks s z tf s' tx hf hx
          split at h
          · rename_i w hw
            obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            have dF := find_decl f C.env 0 _ _ hD hf
            exact STy.Decl.subst dF.2.2 (choose_decl (find_decl y C.env 0 _ _ hD hx) (find_fine hC hx).2 hw _ _)
              ((choose_wk hw).inst (Γ := C.kinds) []) (find_fine hC hf).1.2
          · cases h
        · cases h
    | C, .seal y T, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact (elabT_sig C T _ hC hD hT).decl
        · cases h
    | C, .rec_ t ps T, x, _, _, h => by
        simp only [elabE] at h
        split at h
        · split at h
          · cases h; exact recTy_decl _ _
          · cases h
        · cases h
    | C, .roll y T, x, _, _, h => by
        simp only [elabE] at h
        split at h
        · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
        · cases h
    | C, .unroll y, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy; cases h
          exact STy.decl_of_small _ (unfold_small (find_fine hC hy).1)
        · cases h
    | C, .inj l y T, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hT
          split at h
          · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
            exact (elabT_sig C T _ hC hD hT).decl
          · cases h
        · cases h
    | C, .case_ y k T, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i hy hk hT
          obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
          exact (elabT_sig C T _ hC hD hT).decl
        · cases h
    | C, .fix f y T U E, x, hC, hD, h => by
        simp only [elabE] at h
        split at h
        · rename_i ks s hT
          have hs := elabT_sig C T _ hC hD hT
          split at h
          · rename_i z hU
            split at h
            · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
              exact ⟨hs.1, hs.2, (elabT_sig _ U _ ((hC.bind ks).push (some y) (elabT_fine hC hT))
                ((hD.bind ks).push (some y) hs.2) hU).decl⟩
            · cases h
          · cases h
        · cases h
  theorem elabBs_decl : ∀ (C : Ctx) (Bs : Binds) (x : Res), C.Fine → C.Decl → elabBs C Bs = some x → x.ty.Decl
    | C, .nil, x, _, _, h => by simp only [elabBs] at h; cases h; trivial
    | C, .field l E Bs, x, hC, hD, h => by
        simp only [elabBs] at h
        split at h
        · rename_i η ks s t he
          have hd := elabE_decl C E _ hC hD he
          exact seqBs_decl (show (Row.cons l s .nil).Decl from ⟨hd, trivial⟩) (fun y h₂ => elabBs_decl _ Bs y ((hC.bind ks).push (some l) (elabE_fine hC he))
            ((hD.bind ks).push (some l) hd) h₂) h
        · cases h
    | C, .incl E Bs, x, hC, hD, h => by
        simp only [elabBs] at h
        split at h
        · rename_i η ks r t he
          have hd : r.Decl := elabE_decl C E _ hC hD he
          exact seqBs_decl hd (fun y h₂ => elabBs_decl _ Bs y ((hC.bind ks).push none (elabE_fine hC he))
            ((hD.bind ks).push none hd) h₂) h
        · cases h
end

end OneML
