import OneML.Budget
import OneML.CheckerSound
import OneML.Look

/-!
# OneML: the checker accepts everything that works with exact rests (theorem 3, second half)

`SubX` are the rules with three conditions, none of which mentions how the checker looks for its choices:

* **Rests are exact** (`Exact.rows`): each rest occurs, and wherever it occurs, its choice is the fields left over
  there, in canonical form.
* **Hidden types are declared before use** (`Exact.types`, `Root`): each hidden type is a `type` component, possibly
  of a pure functor's result, and what that functor takes mentions no hidden type declared later.
* A hidden type that no component names must stand for itself (rule `same`).
* **Small types stand opposite small types** (rule `typ`). `{l : int; ...}` and `{l : int}` are subtypes of each other,
  if the rest is empty; but only the second is small, and can be hidden.

`sub_complete`: whatever they allow, the checker accepts.
-/

namespace OneML

open Fw (Tm)

/-- `s` and `s'` have `u` and `u'` at the same place, reached through record fields. -/
inductive Opp : STy → STy → STy → STy → Prop
  | here {s s'} : Opp s s' s s'
  | field {l r r' c c' u u'} : r.look l = some c → r'.look l = some c' → Opp c c' u u' →
      Opp (.str r) (.str r') u u'

/-- Variable `i` is a `type` component `[= i ps]` of a type. As in `find`: the type is under `d` binders of pure
functions, with type parameters `ps`, and outside these under `u` variables that are not yet known; the parameters of
the functions on the way do not mention those. -/
inductive Root : Nat → Nat → Nat → List Nat → STy → Prop
  | here {i u d : Nat} {ps : List Nat} : Root i u d ps (.typ (.ex [] (.var i (varArgs ps))))
  | field {i u d : Nat} {ps : List Nat} {l : Label} {r : Row} {c : STy} : r.look l = some c → Root i u d ps c → Root i u d ps (.str r)
  | pfn {i u d : Nat} {ps : List Nat} {ks : List Kind} {s t : STy} : Root (i + ks.length) u (ks.length + d) (ps.map (· + ks.length) ++ params ks) t →
      Root i u d ps (.pfn ks (s.rename (liftR (ks.length + d) (· + u))) t)

/-- Each type variable of `ks` is a `type` component of `s`, declared before use. -/
def Declared (ks : List Kind) (s : STy) : Prop := ∀ i n, ks[i]? = some (.ty n) → Root i (i + 1) 0 [] s

/-- `w` is what stands opposite the rest `i`, wherever it occurs. -/
def ExactAt (i : Nat) (L : List Label) (s s' : STy) (w : Wits) : Prop :=
  (∃ r r', Opp s s' (.str r) (.str r') ∧ r'.rest = some i) ∧
    ∀ r r', Opp s s' (.str r) (.str r') → r'.rest = some i → w.row i = r.leftover r' L

/-- `s : Γ` and `s' : ks ++ Γ`. -/
structure Exact (ks : List Kind) (s s' : STy) (w : Wits) : Prop where
  types : Declared ks s'
  rows : ∀ i L, ks[i]? = some (.row L) → ExactAt i L s s' w

mutual
  /-- `Γ ⊢ Σ ≤ Σ'` with exact rests. -/
  inductive SubX : KCtx → STy → STy → Prop
    | var {Γ i as} : SubX Γ (.var i as) (.var i as)
    | mu {Γ n b as} : SubX Γ (.mu n b as) (.mu n b as)
    | int {Γ} : SubX Γ .int .int
    | bool {Γ} : SubX Γ .bool .bool
    | typ {Γ x y} : x.small = y.small → SubXA Γ x y → SubXA Γ y x → SubX Γ (.typ x) (.typ y)
    | str {Γ r r'} : (∀ l c', r'.look l = some c' → (r.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → SubX Γ c c') →
        (∀ j, r'.rest = some j → r.rest = some j) → SubX Γ (.str r) (.str r')
    | sum {Γ r r'} : (∀ l c, r.look l = some c → (r'.look l).isSome) →
        (∀ l c c', r.look l = some c → r'.look l = some c' → SubX Γ c c') → SubX Γ (.sum r) (.sum r')
    | fn {Γ ks s x ks' s' x'} (w : Wits) : w.Valid (ks' ++ Γ) ks → Exact ks s' (s.under ks ks') w →
        SubX (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubXA (ks' ++ Γ) (x.subst (w.inst ks.length ks'.length)) x' →
        SubX Γ (.fn ks s x) (.fn ks' s' x')
    | pfn {Γ ks s t ks' s' t'} (w : Wits) : w.Valid (ks' ++ Γ) ks → Exact ks s' (s.under ks ks') w →
        SubX (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubX (ks' ++ Γ) (t.subst (w.inst ks.length ks'.length)) t' →
        SubX Γ (.pfn ks s t) (.pfn ks' s' t')
    | pfnFn {Γ ks s t ks' s' x'} (w : Wits) : w.Valid (ks' ++ Γ) ks → Exact ks s' (s.under ks ks') w →
        SubX (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)) →
        SubXA (ks' ++ Γ) (.ex [] (t.subst (w.inst ks.length ks'.length))) x' →
        SubX Γ (.pfn ks s t) (.fn ks' s' x')
  inductive SubXA : KCtx → ATy → ATy → Prop
    | ex {Γ ks s ks' s'} (w : Wits) : w.Valid (ks ++ Γ) ks' → Exact ks' s (s'.under ks' ks) w →
        SubX (ks ++ Γ) s (s'.subst (w.inst ks'.length ks.length)) → SubXA Γ (.ex ks s) (.ex ks' s')
    /-- The same type, up to the order of fields: each hidden type stands for itself, declared or not. -/
    | same {Γ ks s s'} : s.canon = s'.canon →
        SubX (ks ++ Γ) s (s'.subst ((Wits.self ks).inst ks.length ks.length)) → SubXA Γ (.ex ks s) (.ex ks s')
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

/-- `⟨r⟩ ≤ ⟨r'⟩` by looking up each alternative. -/
theorem SubV.of_look {Γ : KCtx} {r' : Row} : ∀ (r : Row), r.closed = true →
    (∀ f ∈ r.fields, ∃ c, r'.look f.1 = some c ∧ Sub Γ f.2 c) → SubV Γ r r'
  | .nil, _, _ => .nil
  | .cons l s r₂, hc, h => by
      obtain ⟨c, hl, hs⟩ := h (l, s) (List.mem_cons_self ..)
      obtain ⟨p, hp⟩ := Row.look_some hl
      exact .cons hp hs (SubV.of_look r₂ hc fun f hf => h f (List.mem_cons_of_mem _ hf))
  | .tail _, hc, _ => by cases hc

theorem Row.look_fineV {Γ : KCtx} {l : Label} {r : Row} {s : STy} (hr : (STy.sum r).Fine Γ)
    (h : r.look l = some s) : s.Fine Γ := Row.look_fine ⟨hr.1.2, hr.2⟩ h

mutual
  theorem SubX.sub : ∀ {Γ : KCtx} {s t : STy}, SubX Γ s t → t.Fine Γ → s.Fine Γ → Sub Γ s t
    | _, _, _, .var, _, _ => .var
    | _, _, _, .mu, _, _ => .mu
    | _, _, _, .int, _, _ => .int
    | _, _, _, .bool, _, _ => .bool
    | _, _, _, .typ _ h h', ht, hs => .typ (SubXA.sub h ht hs) (SubXA.sub h' hs ht)
    | _, _, _, .str h₁ h₂ h₃, ht, hs => .str (.of_look _ (fun f hf => by
        have hl := ht.2.1.look hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
        exact ⟨c, hc, SubX.sub (h₂ _ _ _ hc hl) (Row.look_fine ht hl) (Row.look_fine hs hc)⟩) h₃)
    | _, _, _, .sum h₁ h₂, ht, hs => .sum (.of_look _ hs.1.1 (fun f hf => by
        have hl := hs.2.1.look hf
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
        exact ⟨c, hc, SubX.sub (h₂ _ _ _ hl hc) (Row.look_fineV ht hc) (Row.look_fineV hs hl)⟩))
    | _, _, _, .fn w hw _ h h', ht, hs => .fn w (Wits.ok_iff.mpr hw)
        (SubX.sub h (STy.Fine.subst (hw.inst _) ⟨hs.1.1, hs.2.1⟩) ⟨ht.1.1, ht.2.1⟩)
        (SubXA.sub h' ⟨ht.1.2, ht.2.2⟩ (ATy.Fine.subst (hw.inst _) ⟨hs.1.2, hs.2.2⟩))
    | _, _, _, .pfn w hw _ h h', ht, hs => .pfn w (Wits.ok_iff.mpr hw)
        (SubX.sub h (STy.Fine.subst (hw.inst _) ⟨hs.1.1, hs.2.1⟩) ⟨ht.1.1, ht.2.1⟩)
        (SubX.sub h' ⟨ht.1.2, ht.2.2⟩ (STy.Fine.subst (hw.inst _) ⟨hs.1.2, hs.2.2⟩))
    | Γ, _, _, .pfnFn (ks := ks) (t := t) (ks' := ks') w hw _ h h', ht, hs => .pfnFn w (Wits.ok_iff.mpr hw)
        (SubX.sub h (STy.Fine.subst (hw.inst _) ⟨hs.1.1, hs.2.1⟩) ⟨ht.1.1, ht.2.1⟩)
        (SubXA.sub h' ⟨ht.1.2, ht.2.2⟩ (by
          have : (t.subst (w.inst ks.length ks'.length)).Fine (ks' ++ Γ) :=
            STy.Fine.subst (hw.inst _) ⟨hs.1.2, hs.2.2⟩
          exact this))
  theorem SubXA.sub : ∀ {Γ : KCtx} {x y : ATy}, SubXA Γ x y → y.Fine Γ → x.Fine Γ → SubA Γ x y
    | _, _, _, .ex w hw _ h, hy, hx => .ex w (Wits.ok_iff.mpr hw)
        (SubX.sub h (STy.Fine.subst (hw.inst _) hy) hx)
    | Γ, _, _, .same (ks := ks) _ h, hy, hx => .ex _ (Wits.ok_iff.mpr (Wits.self_valid Γ ks))
        (SubX.sub h (STy.Fine.subst ((Wits.self_valid Γ ks).inst ks) hy) hx)
end

mutual
  theorem Row.fields_small : ∀ r : Row, r.small = true → ∀ f ∈ r.fields, f.2.small = true
    | .nil, _, f, hf => by simp [Row.fields] at hf
    | .cons l s r, h, f, hf => by
        simp only [Row.small, Bool.and_eq_true] at h
        simp only [Row.fields, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact h.1
        · exact Row.fields_small r h.2 f hf
    | .tail t, h, f, hf => Tail.fields_small t h f hf
  theorem Tail.fields_small : ∀ t : Tail, t.small = true → ∀ f ∈ t.fields, f.2.small = true
    | .var _, h, _, _ => by cases h
    | .nest r, h, f, hf => Row.fields_small r h f hf
end

theorem Row.look_small {r : Row} {l : Label} {c : STy} (h : r.small = true) (hl : r.look l = some c) :
    c.small = true := Row.fields_small r h _ (Row.look_mem hl)

/-! ## Small types that are subtypes of each other have the same canonical form -/

theorem STy.inst_nil (w : Wits) (s : STy) : s.subst (w.inst 0 0) = s := by
  rw [STy.subst_ext (OneML.inst_nil w 0), STy.subst_ren]; exact STy.rename_id s
theorem ATy.inst_nil (w : Wits) (s : ATy) : s.subst (w.inst 0 0) = s := by
  rw [ATy.subst_ext (OneML.inst_nil w 0), ATy.subst_ren]; exact ATy.rename_id s

mutual
  theorem SubX.canon_eq : ∀ {Γ : KCtx} {a b : STy}, SubX Γ a b → SubX Γ b a → a.small = true → b.small = true →
      a.Fine Γ → b.Fine Γ → a.canon = b.canon
    | _, _, _, .var, _, _, _, _, _ => rfl
    | _, _, _, .mu, _, _, _, _, _ => rfl
    | _, _, _, .int, _, _, _, _, _ => rfl
    | _, _, _, .bool, _, _, _, _, _ => rfl
    | _, _, _, .typ _ h₁ _, .typ _ k₁ _, ma, mb, fa, fb => by
        simp only [STy.canon, SubXA.canon_eq h₁ k₁ ma mb fa fb]
    | _, _, _, .str (r := r) (r' := r') h₁ h₂ _, .str k₁ k₂ _, ma, mb, fa, fb => by
        have ma : r.small = true := ma
        have mb : r'.small = true := mb
        have small : ∀ {q : Row} {l c}, q.small = true → q.look l = some c → c.small = true :=
          fun {q l c} hq hl => Row.look_small hq hl
        have e : r.canon = r'.canon := by
          refine Row.canon_ext fa.2.1 fb.2.1 (fun l c hc => ?_) (fun l c' hc' => ?_)
          · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (k₁ l c hc)
            exact ⟨c', hc', SubX.canon_eq (h₂ l c c' hc hc') (k₂ l c' c hc' hc) (small ma hc) (small mb hc')
              (Row.look_fine fa hc) (Row.look_fine fb hc')⟩
          · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ l c' hc')
            exact ⟨c, hc, (SubX.canon_eq (h₂ l c c' hc hc') (k₂ l c' c hc' hc) (small ma hc) (small mb hc')
              (Row.look_fine fa hc) (Row.look_fine fb hc')).symm⟩
        simp only [STy.canon, e, Row.rest_of_small r ma, Row.rest_of_small r' mb]
    | _, _, _, .sum (r := r) (r' := r') h₁ h₂, .sum k₁ k₂, ma, mb, fa, fb => by
        have ma : r.small = true := ma
        have mb : r'.small = true := mb
        have e : r.canon = r'.canon := by
          refine Row.canon_ext fa.2.1 fb.2.1 (fun l c hc => ?_) (fun l c' hc' => ?_)
          · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (h₁ l c hc)
            exact ⟨c', hc', SubX.canon_eq (h₂ l c c' hc hc') (k₂ l c' c hc' hc) (Row.look_small ma hc)
              (Row.look_small mb hc') (Row.look_fineV fa hc) (Row.look_fineV fb hc')⟩
          · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (k₁ l c' hc')
            exact ⟨c, hc, (SubX.canon_eq (h₂ l c c' hc hc') (k₂ l c' c hc' hc) (Row.look_small ma hc)
              (Row.look_small mb hc') (Row.look_fineV fa hc) (Row.look_fineV fb hc')).symm⟩
        simp only [STy.canon, e, Row.rest_of_small r ma, Row.rest_of_small r' mb]
    | Γ, _, _, .fn (ks := ks) (s := s) (x := x) (ks' := ks') (s' := s') (x' := x') w _ _ h₁ h₂,
        .fn w' _ _ k₁ k₂, ma, mb, fa, fb => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at ma mb
        obtain ⟨⟨hk, ms⟩, mx⟩ := ma
        obtain ⟨⟨hk', ms'⟩, mx'⟩ := mb
        have e₁ : s.subst (w.inst ks.length ks'.length) = s := by rw [hk, hk']; exact STy.inst_nil w s
        have e₂ : x.subst (w.inst ks.length ks'.length) = x := by rw [hk, hk']; exact ATy.inst_nil w x
        have k₁' : SubX (ks' ++ Γ) s s' := by
          subst hk hk'; have := STy.inst_nil w' s'; rw [← this]; exact k₁
        have k₂' : SubXA (ks' ++ Γ) x' x := by
          subst hk hk'; have := ATy.inst_nil w' x'; rw [← this]; exact k₂
        have fs : s.Fine (ks' ++ Γ) := by subst hk hk'; exact ⟨fa.1.1, fa.2.1⟩
        have fx : x.Fine (ks' ++ Γ) := by subst hk hk'; exact ⟨fa.1.2, fa.2.2⟩
        have i₁ := SubX.canon_eq h₁ (e₁.symm ▸ k₁') ms' (e₁.symm ▸ ms) ⟨fb.1.1, fb.2.1⟩ (e₁.symm ▸ fs)
        have i₂ := SubXA.canon_eq h₂ (e₂.symm ▸ k₂') (e₂.symm ▸ mx) mx' (e₂.symm ▸ fx) ⟨fb.1.2, fb.2.2⟩
        rw [e₁] at i₁; rw [e₂] at i₂
        simp only [STy.canon, i₁, i₂, hk, hk']
    | _, _, _, .pfn .., _, ma, _, _, _ => by cases ma
    | _, _, _, .pfnFn .., _, ma, _, _, _ => by cases ma
  theorem SubXA.canon_eq : ∀ {Γ : KCtx} {a b : ATy}, SubXA Γ a b → SubXA Γ b a → a.small = true → b.small = true →
      a.Fine Γ → b.Fine Γ → a.canon = b.canon
    | _, _, _, .same e _, _, _, _, _, _ => by simp only [ATy.canon, e]
    | _, _, _, .ex .., .same e _, _, _, _, _ => by simp only [ATy.canon, e]
    | Γ, _, _, .ex (ks := ks) (s := s) (ks' := ks') (s' := s') w _ _ h, .ex w' _ _ k, ma, mb, fa, fb => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at ma mb
        obtain ⟨hk, ms⟩ := ma
        obtain ⟨hk', ms'⟩ := mb
        have e₁ : s'.subst (w.inst ks'.length ks.length) = s' := by rw [hk, hk']; exact STy.inst_nil w s'
        have k' : SubX (ks ++ Γ) s' s := by
          subst hk hk'; have := STy.inst_nil w' s; rw [← this]; exact k
        have fs' : s'.Fine (ks ++ Γ) := by subst hk hk'; exact fb
        have i := SubX.canon_eq h (e₁.symm ▸ k') ms (e₁.symm ▸ ms') fa (e₁.symm ▸ fs')
        rw [e₁] at i
        simp only [ATy.canon, i, hk, hk']
end

/-! ## Reading off a hidden type -/

theorem idxOf_getD : ∀ {ps : List Nat} {v : Nat}, ps.Nodup → v < ps.length → ps.idxOf? (ps.getD v 0) = some v
  | [], _, _, h => by simp at h
  | p :: ps, 0, _, _ => by simp [List.idxOf?_cons]
  | p :: ps, v + 1, hn, h => by
      have hn := List.nodup_cons.mp hn
      have hv : v < ps.length := by simpa using h
      have e : (p :: ps).getD (v + 1) 0 = ps.getD v 0 := by simp
      have hm : ps.getD v 0 ∈ ps := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]; exact List.getElem_mem hv
      have hne : p ≠ ps.getD v 0 := fun e => hn.1 (e ▸ hm)
      rw [e, List.idxOf?_cons, idxOf_getD hn.2 hv, ite_eq_right (by simpa using hne)]; rfl

theorem abstractOver_eq {ps : List Nat} {d : Nat} {a body : STy} (hn : ps.Nodup) (hp : ∀ p ∈ ps, p < d)
    (h : a.canon = body.rename (argR ps d)) : abstractOver ps d a = some ⟨ps.length, body⟩ := by
  have hb : a.canon.rename (unArg ps d) = body := by
    rw [h, STy.rename_rename]
    refine (STy.rename_ext (g := id) (fun v => ?_) body).trans (STy.rename_id body)
    by_cases hv : v < ps.length
    · simp only [argR, unArg, hv, ite_true, idxOf_getD hn hv, id]
    · have : ps.idxOf? (v - ps.length + d) = none :=
        List.idxOf?_eq_none_iff.mpr fun hm => by have := hp _ hm; omega
      simp only [argR, unArg, hv, ite_false, this, id]; omega
  simp only [abstractOver, hb]
  exact ite_eq_left h.symm

/-- A ground substitution that puts variables for variables is a renaming, on well-kinded types. -/
def GSub.IsRen (g : GSub) (Γ : KCtx) (f : Nat → Nat) : Prop :=
  (∀ i n, Γ[i]? = some (.ty n) → g.ty i = .ren (f i) ∨ n = 0 ∧ g.ty i = .gnd (.var (f i) .nil)) ∧
    ∀ i L, Γ[i]? = some (.row L) → g.row i = some (f i)

theorem GSub.IsRen.lift {g : GSub} {Γ : KCtx} {f : Nat → Nat} (h : g.IsRen Γ f) (ks : List Kind) :
    (g.lift ks.length).IsRen (ks ++ Γ) (liftR ks.length f) := by
  constructor
  · intro i n hi
    simp only [GSub.lift, liftR]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true, true_or]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false]
      rcases h.1 _ _ hi with e | ⟨hn, e⟩
      · exact .inl (by rw [e]; rfl)
      · exact .inr ⟨hn, by rw [e]; rfl⟩
  · intro i L hi
    simp only [GSub.lift, liftR]
    by_cases hlt : i < ks.length
    · simp only [hlt, ite_true]
    · rw [List.getElem?_append_right (by omega)] at hi
      simp only [hlt, ite_false, h.2 _ _ hi, Option.map_some]

mutual
  theorem STy.gs_isRen : ∀ {g : GSub} {Γ : KCtx} {f : Nat → Nat} (s : STy), g.IsRen Γ f → s.WK Γ →
      s.gs g = s.rename f
    | g, Γ, f, .var i as, h, hk => by
        simp only [STy.gs, STy.rename]
        rcases h.1 _ _ hk.1 with e | ⟨hn, e⟩
        · simp only [e, STys.gs_isRen as h hk.2.2]
        · cases as with
          | nil => simp only [e]; rfl
          | cons => simp [STys.length] at hn
    | _, _, _, .int, _, _ => rfl
    | _, _, _, .bool, _, _ => rfl
    | _, _, _, .typ x, h, hk => by simp only [STy.gs, STy.rename, ATy.gs_isRen x h hk]
    | _, _, _, .str r, h, hk => by simp only [STy.gs, STy.rename, Row.gs_isRen r h hk]
    | _, _, _, .fn ks s x, h, hk => by
        simp only [STy.gs, STy.rename, STy.gs_isRen s (h.lift ks) hk.1, ATy.gs_isRen x (h.lift ks) hk.2]
    | _, _, _, .mu n b as, h, hk => by
        simp only [STy.gs, STy.rename, STy.gs_isRen b (h.lift (muK n)) hk.1.2, STys.gs_isRen as h hk.2.2.2]
    | _, _, _, .sum r, h, hk => by simp only [STy.gs, STy.rename, Row.gs_isRen r h hk.2]
    | _, _, _, .pfn ks s x, h, hk => by
        simp only [STy.gs, STy.rename, STy.gs_isRen s (h.lift ks) hk.1, STy.gs_isRen x (h.lift ks) hk.2]
  theorem STys.gs_isRen : ∀ {g : GSub} {Γ : KCtx} {f : Nat → Nat} (s : STys), g.IsRen Γ f → s.WK Γ →
      s.gs g = s.rename f
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons a as, h, hk => by simp only [STys.gs, STys.rename, STy.gs_isRen a h hk.1, STys.gs_isRen as h hk.2]
  theorem ATy.gs_isRen : ∀ {g : GSub} {Γ : KCtx} {f : Nat → Nat} (s : ATy), g.IsRen Γ f → s.WK Γ →
      s.gs g = s.rename f
    | _, _, _, .ex ks s, h, hk => by simp only [ATy.gs, ATy.rename, STy.gs_isRen s (h.lift ks) hk]
  theorem Row.gs_isRen : ∀ {g : GSub} {Γ : KCtx} {f : Nat → Nat} (s : Row), g.IsRen Γ f → s.WK Γ →
      s.gs g = s.rename f
    | _, _, _, .nil, _, _ => rfl
    | _, _, _, .cons _ s r, h, hk => by simp only [Row.gs, Row.rename, STy.gs_isRen s h hk.1, Row.gs_isRen r h hk.2]
    | _, _, _, .tail t, h, hk => by simp only [Row.gs, Row.rename, Tail.gs_isRen t h hk]
  theorem Tail.gs_isRen : ∀ {g : GSub} {Γ : KCtx} {f : Nat → Nat} (s : Tail), g.IsRen Γ f → s.WK Γ →
      s.gs g = s.rename f
    | _, _, _, .var j, h, ⟨L, hj⟩ => by simp only [Tail.gs, Tail.rename, h.2 _ _ hj]
    | _, _, _, .nest r, h, hk => by simp only [Tail.gs, Tail.rename, Row.gs_isRen r h hk]
end

theorem varArgs_get : ∀ (ps : List Nat) (v : Nat), v < ps.length → (varArgs ps).get v = .var (ps.getD v 0) .nil
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: ps, v + 1, h => by
      show (varArgs ps).get v = _
      rw [varArgs_get ps v (by simpa using h)]; simp

theorem varArgs_subst {σ : Subst} : ∀ {ps : List Nat}, (∀ p ∈ ps, σ.ty p = .ren p) →
    (varArgs ps).subst σ = varArgs ps
  | [], _ => rfl
  | p :: ps, h => by
      show STys.cons ((STy.var p .nil).subst σ) ((varArgs ps).subst σ) = _
      rw [varArgs_subst fun q hq => h q (List.mem_cons_of_mem _ hq)]
      simp only [STy.subst, h p (List.mem_cons_self ..), STys.subst]; rfl

/-! ## Filling in under binders -/

theorem liftR_liftR (n d : Nat) (f : Nat → Nat) (i : Nat) : liftR n (liftR d f) i = liftR (n + d) f i := by
  simp only [liftR]
  by_cases h : i < n
  · simp [h, show i < n + d by omega]
  · by_cases h' : i - n < d
    · simp [h, h', show i < n + d by omega]; omega
    · simp only [h, h', show ¬ i < n + d by omega, ite_false, show i - n - d = i - (n + d) by omega]; omega

theorem Subst.lift_lift (σ : Subst) (d n : Nat) : ((σ.lift d).lift n).Eqv (σ.lift (n + d)) := by
  constructor <;> intro i <;> simp only [Subst.lift] <;> by_cases h : i < n
  · simp [h, show i < n + d by omega]
  · by_cases h' : i - n < d
    · simp [h, h', show i < n + d by omega, Img.rename]; omega
    · simp only [h, h', show ¬ i < n + d by omega, ite_false, Img.rename_rename,
        show i - n - d = i - (n + d) by omega]
      congr 1; funext v; omega
  · simp [h, show i < n + d by omega]
  · by_cases h' : i - n < d
    · simp [h, h', show i < n + d by omega, Tail.rename]; omega
    · simp only [h, h', show ¬ i < n + d by omega, ite_false, Tail.rename_rename,
        show i - n - d = i - (n + d) by omega]
      congr 1; funext v; omega

theorem Subst.Eqv.trans {σ τ υ : Subst} (h : σ.Eqv τ) (k : τ.Eqv υ) : σ.Eqv υ :=
  ⟨fun i => (h.1 i).trans (k.1 i), fun i => (h.2 i).trans (k.2 i)⟩
theorem Subst.Eqv.symm {σ τ : Subst} (h : σ.Eqv τ) : τ.Eqv σ := ⟨fun i => (h.1 i).symm, fun i => (h.2 i).symm⟩

/-- Fill in `u` variables that are outside `d` binders. -/
def fillS (w : Wits) (u d : Nat) : Subst := (w.inst u 0).lift d

theorem fillS_lift (w : Wits) (u d n : Nat) : ((fillS w u d).lift n).Eqv (fillS w u (n + d)) :=
  Subst.lift_lift _ d n

/-- What does not mention the variables is not changed by filling them in. -/
theorem fillS_rename (w : Wits) (u d : Nat) (s : STy) : (s.rename (liftR d (· + u))).subst (fillS w u d) = s := by
  rw [STy.rename_subst]
  have e : (Subst.pre (liftR d (· + u)) (fillS w u d)).Eqv (.ren id) := by
    refine (Subst.lift_pre (· + u) (w.inst u 0) d).trans (((inst_shift w u 0).lift d).trans ?_)
    refine (Subst.lift_ren (· + 0) d).trans ⟨fun i => ?_, fun i => ?_⟩ <;>
      simp only [Subst.ren, liftR, id] <;> congr 1 <;> split <;> omega
  rw [STy.subst_ext e, STy.subst_id]

theorem fillS_valid {w : Wits} {Γ₀ : KCtx} {Θ : List Kind} (h : w.Valid Γ₀ Θ) (D : List Kind) :
    (fillS w Θ.length D.length).Valid (D ++ (Θ ++ Γ₀)) (D ++ Γ₀) :=
  Subst.Valid.lift (Wits.Valid.inst (Γ := Γ₀) [] h) D

theorem under_inst (w : Wits) (ks ks' : List Kind) (s : STy) :
    (s.under ks ks').subst (w.inst ks.length 0) = s.subst (w.inst ks.length ks'.length) := by
  rw [STy.under, STy.rename_subst]
  refine STy.subst_ext ⟨fun i => ?_, fun i => ?_⟩ s <;> simp only [Subst.pre, Wits.inst, liftR] <;>
    by_cases h : i < ks.length
  · simp [h]
  · simp [h, show ¬ (i - ks.length + ks'.length + ks.length < ks.length) by omega]
  · simp [h]
  · simp [h, show ¬ (i - ks.length + ks'.length + ks.length < ks.length) by omega]

theorem under_fine {Γ : KCtx} {ks : List Kind} (ks' : List Kind) {s : STy} (h : s.Fine (ks ++ Γ)) :
    (s.under ks ks').Fine (ks ++ (ks' ++ Γ)) :=
  ⟨STy.wk_rename s (liftR_kinds ks (shift_kinds ks' Γ)) h.1, STy.wf_rename s (liftR_kinds ks (shift_kinds ks' Γ)) h.2⟩

/-- The parameters of the functions entered so far. -/
def Params (D : List Kind) (ps : List Nat) : Prop := ps.Nodup ∧ ∀ p ∈ ps, D[p]? = some (.ty 0)

theorem Params.lt {D : List Kind} {ps : List Nat} (h : Params D ps) : ∀ p ∈ ps, p < D.length :=
  fun p hp => (List.getElem?_eq_some_iff.mp (h.2 p hp)).1

theorem Params.enter {D : List Kind} {ps : List Nat} (h : Params D ps) (ks : List Kind) :
    Params (ks ++ D) (ps.map (· + ks.length) ++ params ks) := by
  constructor
  · rw [List.nodup_append]
    refine ⟨?_, (List.nodup_range).filter _, fun a ha b hb e => ?_⟩
    · exact (List.pairwise_map.mpr (h.1.imp fun hne e => hne (by omega)))
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      have := (List.getElem?_eq_some_iff.mp (mem_params hb)).1
      omega
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      rw [getElem?_append_add]; exact h.2 q hq
    · have := mem_params hp
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this

/-- `[= β ps]`, with `β` filled in. -/
theorem fillS_var {w : Wits} {Γ₀ : KCtx} {Θ D : List Kind} {i n : Nat} {ps : List Nat} (hw : w.Valid Γ₀ Θ)
    (hi : Θ[i]? = some (.ty n)) (hp : Params D ps) (hn : n = ps.length) :
    (STy.var (i + D.length) (varArgs ps)).subst (fillS w Θ.length D.length) =
      (w.ty i).body.rename (argR ps D.length) := by
  obtain ⟨ha, hk, -⟩ := hw i _ hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [STy.subst_var, varArgs_subst fun p h => by simp [fillS, Subst.lift, hp.lt p h]]
  have e : (fillS w Θ.length D.length).ty (i + D.length) = .con ((w.ty i).rename (· + D.length)) := by
    simp only [fillS, Subst.lift_add, Wits.inst, hlt, ite_true, Img.rename]
  rw [e]
  simp only [Img.app, Con.rename]
  rw [STy.rename_gs]
  refine STy.gs_isRen _ ⟨fun v m hv => ?_, fun v L hv => ?_⟩ hk.2
  · by_cases h : v < (w.ty i).arity
    · rw [tyKinds_lt _ h] at hv; cases hv
      right
      refine ⟨rfl, ?_⟩
      simp only [GSub.pre, liftR, h, ite_true, argG, argR, show v < ps.length by omega]
      rw [varArgs_get ps v (by omega)]
    · left
      simp only [GSub.pre, liftR, h, ite_false, argG, argR, show ¬ v < ps.length by omega,
        show ¬ (v - (w.ty i).arity + D.length + (w.ty i).arity < (w.ty i).arity) by omega]
      congr 1; omega
  · have h : ¬ v < (w.ty i).arity := fun h => by rw [tyKinds_lt _ h] at hv; cases hv
    simp only [GSub.pre, liftR, h, ite_false, argG, argR, show ¬ v < ps.length by omega,
      show ¬ (v - (w.ty i).arity + D.length + (w.ty i).arity < (w.ty i).arity) by omega]
    congr 1; omega

/-! ## The search for a hidden type

`FindOK Γ s t`: whenever `t` is a signature `p` with its hidden types filled in, the search for one of them in `p`,
opposite `s`, finds nothing else, and finds it if it is declared. -/

def FindOK (Γ : KCtx) (s t : STy) : Prop :=
  ∀ (D : List Kind) (Γ₀ : KCtx) (Θ : List Kind) (w : Wits) (i n : Nat) (ps : List Nat) (p : STy) (b : W3),
    Γ = D ++ Γ₀ → w.Valid Γ₀ Θ → Θ[i]? = some (.ty n) → p.Fine (D ++ (Θ ++ Γ₀)) →
    t = p.subst (fillS w Θ.length D.length) → Params D ps → Le3 (add3 s.w3 p.w3) b →
    (∀ c, find b Γ (i + D.length) Θ.length D.length ps s p = some c → c = w.ty i) ∧
      (Root (i + D.length) Θ.length D.length ps p →
        (find b Γ (i + D.length) Θ.length D.length ps s p).isSome)

/-- Opposite these, there is nothing to find. -/
theorem find_none {b : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} {s p : STy}
    (hp : (∃ j as, p = .var j as) ∨ p = .int ∨ p = .bool ∨ (∃ ks a x, p = .fn ks a x) ∨ (∃ n b as, p = .mu n b as) ∨ ∃ r, p = .sum r) :
    find b Γ i u d ps s p = none ∧ ¬ Root i u d ps p := by
  rcases hp with ⟨j, as, rfl⟩ | rfl | rfl | ⟨ks, a, x, rfl⟩ | ⟨n, b, as, rfl⟩ | ⟨r, rfl⟩ <;>
    exact ⟨by simp only [find], fun h => by cases h⟩

theorem FindOK.of_none {b : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} {s p : STy} {c₀ : Con}
    (h : find b Γ i u d ps s p = none ∧ ¬ Root i u d ps p) :
    (∀ c, find b Γ i u d ps s p = some c → c = c₀) ∧ (Root i u d ps p → (find b Γ i u d ps s p).isSome) :=
  ⟨fun c hc => (nomatch h.1.symm.trans hc), fun hr => absurd hr h.2⟩

theorem find_typ {Γ : KCtx} {x y : ATy} (hm : x.small = y.small) (h : SubXA Γ x y) (h' : SubXA Γ y x)
    (hs : x.Fine Γ) : FindOK Γ (.typ x) (.typ y) := by
  intro D Γ₀ Θ w i n ps p b hΓ hw hi hp ht hps _
  cases p with
  | var => exact FindOK.of_none (find_none (.inl ⟨_, _, rfl⟩))
  | int => exact FindOK.of_none (find_none (.inr (.inl rfl)))
  | bool => exact FindOK.of_none (find_none (.inr (.inr (.inl rfl))))
  | fn => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
  | mu => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))
  | sum => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))
  | str => simp [STy.subst] at ht
  | pfn => simp [STy.subst] at ht
  | typ q =>
    obtain ⟨kq, q⟩ := q
    by_cases hq : kq = [] ∧ q = .var (i + D.length) (varArgs ps)
    · obtain ⟨rfl, rfl⟩ := hq
      have hn : n = ps.length := by
        have := hp.1.1
        simp only [List.nil_append] at this
        rw [getElem?_append_add, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi] at this
        simpa [varArgs_length] using this
      have ht := ht.trans (congrArg (fun z => STy.typ (.ex [] z))
        ((STy.subst_ext (Subst.lift_zero _) _).trans (fillS_var hw hi hps hn)))
      simp only [STy.typ.injEq] at ht
      subst ht
      obtain ⟨ha, hk, hc⟩ := hw i _ hi
      have mb : ((w.ty i).body.rename (argR ps D.length)).small = true := by rw [STy.small_rename]; exact hk.1
      obtain ⟨kx, a⟩ := x
      have mx : (ATy.ex kx a).small = true := by rw [hm]; simp only [ATy.small, mb]; rfl
      have hx := mx
      simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at hx
      obtain ⟨rfl, ma⟩ := hx
      have fb : ((w.ty i).body.rename (argR ps D.length)).Fine Γ := by
        rw [← fillS_var hw hi hps hn, hΓ]
        exact STy.Fine.subst (fillS_valid hw D) hp
      have e := SubXA.canon_eq h h' mx (by simp only [ATy.small, mb]; rfl) hs fb
      simp only [ATy.canon, ATy.ex.injEq, true_and, STy.canon_rename, hc.1] at e
      have r : find b Γ (i + D.length) Θ.length D.length ps (.typ (.ex [] a))
          (.typ (.ex [] (.var (i + D.length) (varArgs ps)))) = some (w.ty i) := by
        simp only [find, and_self, ite_true]
        rw [abstractOver_eq hps.1 hps.lt e, ← hn, ← ha]
      exact ⟨fun c hc => by rw [r] at hc; cases hc; rfl, fun _ => by rw [r]; rfl⟩
    · refine FindOK.of_none ⟨?_, fun hr => ?_⟩
      · cases kq with
        | cons => simp only [find]
        | nil =>
          cases q with
          | var j as =>
            have : ¬ (j = i + D.length ∧ as = varArgs ps) := fun h => hq ⟨rfl, by rw [h.1, h.2]⟩
            obtain ⟨kx, a⟩ := x
            cases kx <;> simp only [find, this, ite_false]
          | _ => simp only [find]
      · cases hr; exact hq ⟨rfl, rfl⟩

theorem findR_found {b : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} {r : Row} {c : Con} : ∀ (r' : Row),
      findR b Γ i u d ps r r' = some c →
      ∃ l s s', (l, s') ∈ r'.fields ∧ r.look l = some s ∧ find b Γ i u d ps s s' = some c
    | .nil, h => by simp [findR] at h
    | .cons l s' r₂, h => by
        simp only [findR] at h
        rcases orElse_some h with h | h
        · split at h
          · rename_i p s hac
            exact ⟨l, s, s', List.mem_cons_self .., by simp [Row.look, hac], h⟩
          · cases h
        · obtain ⟨k, c, c', hm, hl, hf⟩ := findR_found r₂ h
          exact ⟨k, c, c', List.mem_cons_of_mem _ hm, hl, hf⟩
    | .tail (.var _), h => by simp [findR] at h
    | .tail (.nest r₂), h => findR_found r₂ (by simpa [findR] using h)

theorem orElse_isSome {α} {a b : Option α} (h : a.isSome ∨ b.isSome) : (a <|> b).isSome := by
  cases a <;> simp_all

theorem findR_some {b : W3} {Γ : KCtx} {i u d : Nat} {ps : List Nat} {r : Row} {l : Label} {s s' : STy} :
    ∀ (r' : Row), (l, s') ∈ r'.fields → r.look l = some s → (find b Γ i u d ps s s').isSome →
      (findR b Γ i u d ps r r').isSome
  | .nil, h, _, _ => by simp [Row.fields] at h
  | .cons k s₂ r₂, h, hl, hf => by
      simp only [findR]
      apply orElse_isSome
      simp only [Row.fields, List.mem_cons] at h
      rcases h with h | h
      · cases h
        obtain ⟨p, hp⟩ := Row.look_some hl
        left; simp only [hp]; exact hf
      · exact .inr (findR_some r₂ h hl hf)
  | .tail (.var _), h, _, _ => by simp [Row.fields, Tail.fields] at h
  | .tail (.nest r₂), h, hl, hf => by simpa [findR] using findR_some r₂ h hl hf

/-! ## The search for a rest -/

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
          have := Row.look_size (fun _ => 0) 1 hl'
          obtain ⟨q, q', ho, hq⟩ := findRow_opp c c' ((Row.wf_iff Γ r').mp hs'.2 _ hm) hf
          exact ⟨q, q', .field hl hl' ho, hq⟩
      | _ => simp [STy.findRow] at h
  | s, .typ _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .var _ _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .int, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .bool, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .fn _ _ _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .pfn _ _ _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .mu _ _ _, _, _, h => by cases s <;> simp [STy.findRow] at h
  | s, .sum _, _, _, h => by cases s <;> simp [STy.findRow] at h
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

theorem findRow_exact {i : Nat} {L : List Label} {Γ : KCtx} {s s' : STy} {w : Wits} (hs' : s'.WF Γ)
    (h : ExactAt i L s s' w) : STy.findRow i L s s' = some (w.row i) := by
  obtain ⟨⟨r, r', ho, hr⟩, hall⟩ := h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (opp_findRow (L := L) ho rfl rfl hr)
  obtain ⟨q, q', hq, hq', rfl⟩ := findRow_opp s s' hs' ha
  rw [ha, hall q q' hq hq']

/-! ## Filling in one variable

What is known about the other variables stays true. -/

/-- `τ` does not touch the first `d + u` variables, and what it fills in does not mention those from `d` on. -/
def Subst.Keeps (τ : Subst) (u d : Nat) : Prop :=
  (∀ j, j < d + u → τ.ty j = .ren j) ∧ ∃ τ' : Subst, (Subst.pre (liftR d (· + u)) τ).Eqv (τ'.post (liftR d (· + u)))

theorem Subst.Keeps.lift {τ : Subst} {u d : Nat} (h : τ.Keeps u d) (n : Nat) : (τ.lift n).Keeps u (n + d) := by
  obtain ⟨h₁, τ', h₂⟩ := h
  refine ⟨fun j hj => ?_, τ'.lift n, ?_⟩
  · simp only [Subst.lift]
    by_cases hlt : j < n
    · simp [hlt]
    · simp only [hlt, ite_false, h₁ (j - n) (by omega), Img.rename]; congr 1; omega
  · have e : (fun i => liftR n (liftR d (· + u)) i) = liftR (n + d) (· + u) := funext (liftR_liftR n d _)
    have a := Subst.lift_pre (liftR d (· + u)) τ n
    have b := Subst.lift_post τ' (liftR d (· + u)) n
    rw [show liftR n (liftR d (· + u)) = liftR (n + d) (· + u) from e] at a b
    exact a.trans ((h₂.lift n).trans b.symm)

theorem Root.subst {i u d : Nat} {ps : List Nat} {s : STy} (h : Root i u d ps s) : ∀ {τ : Subst},
    τ.Keeps u d → i < d + u → (∀ p ∈ ps, p < d) → Root i u d ps (s.subst τ) := by
  induction h with
  | here =>
    intro τ hτ hi hp
    simp only [STy.subst, ATy.subst, List.length_nil]
    have h0 : ∀ j, j < _ + _ → (τ.lift 0).ty j = .ren j := fun j hj => by
      rw [(Subst.lift_zero τ).1]; exact hτ.1 j hj
    rw [h0 _ hi, varArgs_subst fun p hq => h0 p (Nat.lt_of_lt_of_le (hp p hq) (Nat.le_add_right ..))]
    exact .here
  | field hl _ ih => exact fun hτ hi hp => .field (Row.look_subst_hit _ hl) (ih hτ hi hp)
  | @pfn i u d ps ks s t _ ih =>
    intro τ hτ hi hp
    have hτ' := hτ.lift ks.length
    obtain ⟨-, τ', e⟩ := id hτ'
    simp only [STy.subst]
    rw [STy.rename_subst, STy.subst_ext e, ← STy.subst_rename]
    refine .pfn (ih hτ' (by omega) fun p hq => ?_)
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq; have := hp q' hq'; omega
    · have := (List.getElem?_eq_some_iff.mp (mem_params hq)).1; omega

theorem fillOne_keeps {m u : Nat} (hu : u ≤ m) (c : Con) (t : Tail) :
    (fillOne m (c.rename (· + m)) (t.rename (· + m))).Keeps u 0 := by
  refine ⟨fun j hj => by simp [fillOne, show j < m by omega],
    fillOne (m - u) (c.rename (· + (m - u))) (t.rename (· + (m - u))), fun j => ?_, fun j => ?_⟩ <;>
    simp only [Subst.pre, Subst.post, fillOne, liftR_zero] <;> by_cases h : j < m - u
  · simp [h, show j + u < m by omega, Img.rename, liftR]
  · by_cases h' : j = m - u
    · subst h'
      simp only [show m - u + u = m by omega, Nat.lt_irrefl, ite_true, ite_false, Img.rename, Con.rename_rename]
      congr 2; funext v; simp [liftR]; omega
    · simp only [h, h', show ¬ j + u < m by omega, show ¬ j + u = m by omega, ite_false, Img.rename, liftR_zero]
      congr 1; omega
  · simp [h, show j + u < m by omega, Tail.rename, liftR]
  · by_cases h' : j = m - u
    · subst h'
      simp only [show m - u + u = m by omega, Nat.lt_irrefl, ite_true, ite_false, Tail.rename_rename]
      congr 1; funext v; simp [liftR]; omega
    · simp only [h, h', show ¬ j + u < m by omega, show ¬ j + u = m by omega, ite_false, Tail.rename, liftR_zero]
      congr 1; omega

/-- `c` or `t` is valid, whichever a variable of kind `k` needs. -/
def Fit (Γ : KCtx) (c : Con) (t : Tail) : Kind → Prop
  | .ty n => c.arity = n ∧ c.WK Γ ∧ c.WF Γ
  | .row L => t.Fits Γ L

/-- `c` or `t` is the choice of `w`, whichever a variable of kind `k` needs. -/
def Wits.Is (w : Wits) (m : Nat) (c : Con) (t : Tail) : Kind → Prop
  | .ty _ => c = w.ty m
  | .row _ => t = w.row m

theorem fillOne_valid {Γ : KCtx} {ks : List Kind} {m : Nat} {k : Kind} (hk : ks[m]? = some k) {c : Con} {t : Tail}
    (h : Fit Γ c t k) :
    (fillOne m (c.rename (· + m)) (t.rename (· + m))).Valid (ks.take (m + 1) ++ Γ) (ks.take m ++ Γ) := by
  have hwk := fillOne_wk (Γ := Γ) (c := c) (t := t) hk (by
    cases k with
    | ty n => exact ⟨h.1, h.2.1⟩
    | row L => exact Tail.Fits.fine h |>.1)
  obtain ⟨e, hl⟩ := take_succ_kinds hk Γ
  refine ⟨hwk, fun i n c' hi hc => ?_, fun i L hi => ?_⟩
  · simp only [fillOne] at hc
    split at hc
    · cases hc
    · split at hc
      · rename_i _ e'; subst e'; cases hc
        rw [e, List.getElem?_append_right (by omega), hl] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        have := Con.WF.shift (ks.take i) h.2.2
        rwa [hl] at this
      · cases hc
  · rw [e] at hi
    simp only [fillOne]
    by_cases h1 : i < m
    · rw [ite_eq_left h1]
      refine Tail.var_fits ?_
      rwa [List.getElem?_append_left (by omega)] at hi ⊢
    · rw [ite_eq_right h1]
      by_cases h2 : i = m
      · subst h2
        rw [List.getElem?_append_right (by omega), hl] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [ite_eq_left rfl]
        have := Tail.Fits.shift (ks.take i) h
        rwa [hl] at this
      · rw [ite_eq_right h2]
        refine Tail.var_fits ?_
        rw [List.getElem?_append_right (by omega), hl, show i - m = (i - 1 - m) + 1 by omega,
          List.getElem?_cons_succ] at hi
        rwa [List.getElem?_append_right (by omega), hl]

/-- Fill in variable `m`, then the others. -/
theorem fillOne_inst {Γ : KCtx} {ks : List Kind} {m : Nat} {k : Kind} (hk : ks[m]? = some k) {w : Wits} {c : Con}
    {t : Tail} (h : w.Is m c t k) {s : STy}
    (hs : s.WK (ks.take (m + 1) ++ Γ)) :
    (s.subst (fillOne m (c.rename (· + m)) (t.rename (· + m)))).subst (w.inst m 0) = s.subst (w.inst (m + 1) 0) := by
  obtain ⟨e, hl⟩ := take_succ_kinds hk Γ
  have mid : (ks.take (m + 1) ++ Γ)[m]? = some k := by
    rw [e, List.getElem?_append_right (by omega), hl]; simp
  rw [STy.subst_subst]
  refine STy.subst_same s ⟨fun i n hi f as _ => ?_, fun i L hi => ?_⟩ hs
  · refine congrArg (fun t => (Img.rename f t).app as) ?_
    simp only [Subst.comp, fillOne]
    by_cases h1 : i < m
    · simp [h1, show i < m + 1 by omega, Img.subst, Wits.inst]
    · by_cases h2 : i = m
      · subst h2
        rw [mid] at hi; cases hi
        simp only [Nat.lt_irrefl, ite_true, ite_false, Img.subst]
        rw [Con.shift_inst, show (w.inst (i + 1) 0).ty i = .con (w.ty i) by simp [Wits.inst], ← h]
        exact congrArg Img.con (Con.rename_id c)
      · simp only [h1, h2, ite_false, Img.subst, Wits.inst, show ¬ i - 1 < m by omega, show ¬ i < m + 1 by omega]
        congr 1; omega
  · simp only [Subst.comp, fillOne]
    by_cases h1 : i < m
    · simp [h1, show i < m + 1 by omega, Tail.subst, Wits.inst]
    · by_cases h2 : i = m
      · subst h2
        rw [mid] at hi; cases hi
        simp only [Nat.lt_irrefl, ite_true, ite_false]
        rw [Tail.shift_inst, show (w.inst (i + 1) 0).row i = w.row i by simp [Wits.inst], ← h]
        exact Tail.rename_id t
      · simp only [h1, h2, ite_false, Tail.subst, Wits.inst, show ¬ i - 1 < m by omega, show ¬ i < m + 1 by omega]
        congr 1; omega

/-! ### Occurrences of rests -/

theorem Opp.subst_right (τ : Subst) {s s' u u' : STy} (h : Opp s s' u u') : Opp s (s'.subst τ) u (u'.subst τ) := by
  induction h with
  | here => exact .here
  | field hl hl' _ ih => exact .field hl (Row.look_subst_hit τ hl') ih

theorem Opp.small {s s' u u' : STy} (h : Opp s s' u u') : s'.small = true → u'.small = true := by
  induction h with
  | here => exact id
  | field _ hl' _ ih => exact fun hs => ih (Row.look_small hs hl')

theorem Opp.of_rename {f : Nat → Nat} {s s' u u' : STy} (h : Opp s s' u u') : ∀ {t : STy} {r : Row} {i : Nat},
    s' = t.rename f → u' = .str r → r.rest = some i → ∃ k, i = f k := by
  induction h with
  | here =>
    intro t r i e e' hr
    subst e
    cases t <;> simp only [STy.rename, reduceCtorEq, STy.str.injEq] at e'
    subst e'
    rw [Row.rename_rest, Option.map_eq_some_iff] at hr
    obtain ⟨k, _, rfl⟩ := hr; exact ⟨k, rfl⟩
  | field _ hl' _ ih =>
    intro t r i e e' hr
    cases t <;> simp only [STy.rename, reduceCtorEq, STy.str.injEq] at e
    subst e
    rw [Row.look_rename, Option.map_eq_some_iff] at hl'
    obtain ⟨c, _, rfl⟩ := hl'
    exact ih rfl e' hr

/-- Filling in variable `m` makes no new occurrence of the rests below `m`, and leaves the labels there. -/
theorem Opp.of_fill {Θ Δ : KCtx} {τ : Subst} {m : Nat} (hτ : τ.Valid Θ Δ) (low : ∀ j, j < m → τ.row j = .var j)
    (high : ∀ j, ¬ j < m → ∃ t : Tail, τ.row j = t.rename (· + m)) {s s' u u' : STy} (h : Opp s s' u u') :
    ∀ {p : STy} {r : Row} {i : Nat}, p.Fine Θ → s' = p.subst τ → u' = .str r → r.rest = some i → i < m →
      ∃ r', Opp s p u (.str r') ∧ r'.rest = some i ∧ r.labels = r'.labels := by
  induction h with
  | here =>
    intro p r i hp e e' hr him
    subst e
    cases p with
    | str r₀ =>
      simp only [STy.subst, STy.str.injEq] at e'
      subst e'
      rw [Row.subst_rest, Option.bind_eq_some_iff] at hr
      obtain ⟨j, hj, hr⟩ := hr
      by_cases h : j < m
      · rw [low j h] at hr
        simp only [Tail.rest, Option.some.injEq] at hr; subst hr
        exact ⟨r₀, .here, hj, by rw [Row.subst_labels, hj]; simp [restFields, low j h, Tail.fields]⟩
      · obtain ⟨t, ht⟩ := high j h
        rw [ht, Tail.rename_rest, Option.map_eq_some_iff] at hr
        obtain ⟨k, _, hk⟩ := hr; omega
    | var j as =>
      have hs : ((STy.var j as).subst τ).small = true := STy.small_subst _ hτ.wk hp.1 hp.1.2.1
      rw [e'] at hs
      rw [Row.rest_of_small r hs] at hr; cases hr
    | _ => simp [STy.subst] at e'
  | @field l q q' c c' u u' hl hl' ho ih =>
    intro p r i hp e e' hr him
    cases p with
    | str r₀ =>
      simp only [STy.subst, STy.str.injEq] at e
      subst e
      rw [Row.look_subst hτ hp] at hl'
      cases h₀ : r₀.look l with
      | some c₀ =>
        rw [h₀] at hl'; cases hl'
        obtain ⟨r', ho', h₁, h₂⟩ := ih (Row.look_fine hp h₀) rfl e' hr him
        exact ⟨r', .field hl h₀ ho', h₁, h₂⟩
      | none =>
        rw [h₀] at hl'
        cases hj : r₀.rest with
        | none => rw [hj] at hl'; cases hl'
        | some j =>
          rw [hj] at hl'
          dsimp only at hl'
          by_cases h : j < m
          · rw [low j h] at hl'
            simp [Row.look, Row.access, Tail.access] at hl'
          · obtain ⟨t, ht⟩ := high j h
            rw [ht] at hl'
            obtain ⟨k, hk⟩ := Opp.of_rename (f := (· + m)) (.field hl hl' ho) (t := .str (.tail t)) rfl e' hr
            omega
    | var j as =>
      have hs : ((STy.var j as).subst τ).small = true := STy.small_subst _ hτ.wk hp.1 hp.1.2.1
      rw [← e] at hs
      have := (Opp.field hl hl' ho).small hs
      rw [e'] at this
      rw [Row.rest_of_small r this] at hr; cases hr
    | _ => simp [STy.subst] at e

theorem Row.leftover_labels {r r' r'' : Row} (L : List Label) (h : r'.labels = r''.labels) :
    r.leftover r' L = r.leftover r'' L := by simp only [Row.leftover, h]

theorem ExactAt.fill {Θ Δ : KCtx} {τ : Subst} {m i : Nat} {L : List Label} {s p : STy} {w : Wits}
    (hτ : τ.Valid Θ Δ) (low : ∀ j, j < m → τ.row j = .var j)
    (high : ∀ j, ¬ j < m → ∃ t : Tail, τ.row j = t.rename (· + m)) (hp : p.Fine Θ) (hi : i < m)
    (h : ExactAt i L s p w) : ExactAt i L s (p.subst τ) w := by
  obtain ⟨⟨r, r', ho, hr⟩, hall⟩ := h
  refine ⟨⟨r, r'.subst τ, ho.subst_right τ, by rw [Row.subst_rest, hr]; simp [low i hi, Tail.rest]⟩,
    fun q q' hq hr' => ?_⟩
  obtain ⟨q'', hq', h₁, h₂⟩ := Opp.of_fill hτ low high hq hp rfl rfl hr' hi
  rw [hall q q'' hq' h₁]; exact (Row.leftover_labels L h₂).symm

/-! ## All choices are found -/

/-- `w'` and `w` agree on the first `m` variables of `ks`. -/
def Wits.Agree (ks : List Kind) (m : Nat) (w' w : Wits) : Prop :=
  ∀ (i : Nat) (k : Kind), i < m → ks[i]? = some k → match k with
    | .ty _ => w'.ty i = w.ty i
    | .row _ => w'.row i = w.row i

theorem Wits.Valid.take {w : Wits} {Γ : KCtx} {ks : List Kind} (h : w.Valid Γ ks) (m : Nat) :
    w.Valid Γ (ks.take m) := by
  intro i k hi
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [List.length_take] at hlt
  rw [List.getElem?_take_of_lt (by omega)] at hi
  exact h i k hi

theorem Agree.snoc {ks : List Kind} {m : Nat} {cs : List Choice} {c : Choice} {w : Wits} {k : Kind}
    (hl : cs.length = m) (hk : ks[m]? = some k) (h : (Wits.ofList cs).Agree ks m w)
    (hc : match k with | .ty _ => c.con = w.ty m | .row _ => c.row = w.row m) :
    (Wits.ofList (cs ++ [c])).Agree ks (m + 1) w := by
  intro i k' hi hk'
  by_cases hlt : i < m
  · have e := Wits.ofList_append_lt (ds := [c]) (hl ▸ hlt : i < cs.length)
    have := h i k' hlt hk'
    cases k' <;> simp only [e] <;> exact this
  · obtain rfl : i = m := by omega
    rw [hk] at hk'; cases hk'
    subst hl
    have e := Wits.ofList_append_eq cs c
    cases k <;> simp only [e] <;> exact hc

theorem choices_complete {Δ : KCtx} {ks : List Kind} {s : STy} {w : Wits} (hs : s.Fine Δ) (hw : w.Valid Δ ks) :
    ∀ (m : Nat) (p : STy), m ≤ ks.length → p.Fine (ks.take m ++ Δ) → FindOK Δ s (p.subst (w.inst m 0)) →
      (∀ i n, i < m → ks[i]? = some (.ty n) → Root i (i + 1) 0 [] p) →
      (∀ i L, i < m → ks[i]? = some (.row L) → ExactAt i L s p w) →
      ∃ cs, choices Δ ks s m p = some cs ∧ cs.length = m ∧ (Wits.ofList cs).Agree ks m w
  | 0, p, _, _, _, _, _ => ⟨[], by rw [choices, witsAt], rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, p, hm, hp, hf, hroot, hrow => by
      obtain ⟨k, hk⟩ : ∃ k, ks[m]? = some k := ⟨_, List.getElem?_eq_getElem (show m < ks.length by omega)⟩
      have hlen : (ks.take (m + 1)).length = m + 1 := by simp; omega
      -- one step, given what is found for variable `m`
      have step : ∀ (c : Con) (t : Tail),
          Fit Δ c t k → w.Is m c t k →
          ∃ cs, choices Δ ks s m (p.subst (fillOne m (c.rename (· + m)) (t.rename (· + m)))) = some cs ∧
            cs.length = m ∧ (Wits.ofList cs).Agree ks m w := by
        intro c t hv he
        have hτ := fillOne_valid (Γ := Δ) (c := c) (t := t) hk hv
        have low : ∀ j, j < m → (fillOne m (c.rename (· + m)) (t.rename (· + m))).row j = .var j :=
          fun j hj => by simp [fillOne, hj]
        have high : ∀ j, ¬ j < m →
            ∃ t' : Tail, (fillOne m (c.rename (· + m)) (t.rename (· + m))).row j = t'.rename (· + m) := by
          intro j hj
          simp only [fillOne, hj, ite_false]
          split
          · exact ⟨t, rfl⟩
          · exact ⟨.var (j - 1 - m), by simp only [Tail.rename]; congr 1; omega⟩
        refine choices_complete hs hw m _ (by omega) (STy.Fine.subst hτ hp) ?_ (fun i n hi hki => ?_)
          (fun i L hi hki => ?_)
        · rw [fillOne_inst (Γ := Δ) hk he hp.1]; exact hf
        · exact (hroot i n (by omega) hki).subst (fillOne_keeps (by omega) c t) (by omega) (fun _ h => by cases h)
        · exact (hrow i L (by omega) hki).fill hτ low high hp hi
      cases k with
      | ty n =>
        have hvm := hw m _ hk
        have hlt : (ks.take (m + 1))[m]? = some (.ty n) := by rw [List.getElem?_take_of_lt (by omega)]; exact hk
        have e₀ : p.subst (fillS w (ks.take (m + 1)).length 0) = p.subst (w.inst (m + 1) 0) := by
          rw [hlen]; exact STy.subst_ext (Subst.lift_zero _) p
        have hfm := hf [] Δ (ks.take (m + 1)) w m n [] p (add3 s.w3 p.w3) rfl (hw.take _) hlt hp e₀.symm
          ⟨.nil, fun _ h => by cases h⟩ (Le3.refl _)
        rw [hlen] at hfm
        simp only [List.length_nil, Nat.add_zero] at hfm
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hfm.2 (hroot m n (by omega) hk))
        have ec := hfm.1 c hc
        subst ec
        obtain ⟨cs, hcs, hl, ha⟩ := step (w.ty m) (.nest .nil) hvm rfl
        refine ⟨cs ++ [⟨w.ty m, .nest .nil⟩], ?_, by simp [hl], Agree.snoc hl hk ha rfl⟩
        rw [choices_ty hk hs.1 hp.1]
        have hc : search Δ m s p = some (w.ty m) := hc
        rw [hc]
        dsimp only
        rw [ite_eq_left (Con.okAt_iff.mpr hvm)]
        have hcs : choices Δ ks s m (p.subst (fillOne m ((w.ty m).rename (· + m)) (.nest .nil))) = some cs := hcs
        rw [hcs]; rfl
      | row L =>
        have hvm := hw m _ hk
        obtain ⟨cs, hcs, hl, ha⟩ := step ⟨0, .int⟩ (w.row m) hvm rfl
        refine ⟨cs ++ [⟨⟨0, .int⟩, w.row m⟩], ?_, by simp [hl], Agree.snoc hl hk ha rfl⟩
        rw [choices_row hk hp.1, findRow_exact hp.2 (hrow m L (by omega) hk)]
        dsimp only
        rw [ite_eq_left (Tail.okAt_iff.mpr hvm)]
        have hcs : choices Δ ks s m (p.subst (fillOne m ⟨0, .int⟩ ((w.row m).rename (· + m)))) = some cs := hcs
        rw [hcs]; rfl

theorem choose_complete {Δ : KCtx} {ks : List Kind} {s p : STy} {w : Wits} (hs : s.Fine Δ)
    (hp : p.Fine (ks ++ Δ)) (hw : w.Valid Δ ks) (hx : Exact ks s p w)
    (hf : FindOK Δ s (p.subst (w.inst ks.length 0))) :
    ∃ w', choose Δ ks s p = some w' ∧ w'.Agree ks ks.length w := by
  obtain ⟨cs, h, -, ha⟩ := choices_complete hs hw ks.length p (Nat.le_refl _) (by rw [List.take_length]; exact hp) hf
    (fun i n _ hi => hx.types i n hi) (fun i L _ hi => hx.rows i L hi)
  exact ⟨_, by rw [choose_eq, h]; rfl, ha⟩

theorem Wits.Agree.same {ks : List Kind} {w' w : Wits} (h : w'.Agree ks ks.length w) (Γ : KCtx) (m : Nat) :
    (w'.inst ks.length m).Same (ks ++ Γ) (w.inst ks.length m) := by
  constructor
  · intro i n hi f as _
    refine congrArg (fun t => (Img.rename f t).app as) ?_
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      simp only [hlt, ite_true, show w'.ty i = w.ty i from h i _ hlt hi]
    · simp only [hlt, ite_false]
  · intro i L hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [List.getElem?_append_left hlt] at hi
      simp only [hlt, ite_true, show w'.row i = w.row i from h i _ hlt hi]
    · simp only [hlt, ite_false]

/-! ## The search, by induction on the derivation -/

theorem STy.drop_rename (d u : Nat) (s : STy) : (s.rename (liftR d (· + u))).drop d u = some s := by
  have e : (s.rename (liftR d (· + u))).rename (liftR d (· - u)) = s := by
    rw [STy.rename_rename]
    refine (STy.rename_ext (g := id) (fun i => ?_) s).trans (STy.rename_id s)
    rw [liftR_comp]; simp only [liftR, id]; split <;> omega
  simp only [STy.drop, e, ite_true]

/-- For a pure function `p` on the right, given the search in its parts. -/
theorem find_pfn_ok {Γ : KCtx} {ks ks' : List Kind} {s₁ t₁ s' t' : STy} {w₂ : Wits}
    (hw₂ : w₂.Valid (ks' ++ Γ) ks) (hx : Exact ks s' (s₁.under ks ks') w₂)
    (h₁ : FindOK (ks' ++ Γ) s' (s₁.subst (w₂.inst ks.length ks'.length)))
    (h₂ : FindOK (ks' ++ Γ) (t₁.subst (w₂.inst ks.length ks'.length)) t')
    (hs : (STy.pfn ks s₁ t₁).Fine Γ) : FindOK Γ (.pfn ks s₁ t₁) (.pfn ks' s' t') := by
  intro D Γ₀ Θ w i n ps p b hΓ hw hi hp ht hps hb
  cases p with
  | var => exact FindOK.of_none (find_none (.inl ⟨_, _, rfl⟩))
  | int => exact FindOK.of_none (find_none (.inr (.inl rfl)))
  | bool => exact FindOK.of_none (find_none (.inr (.inr (.inl rfl))))
  | fn => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
  | mu => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))
  | sum => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))
  | str => simp [STy.subst] at ht
  | typ => simp [STy.subst] at ht
  | pfn kp s₂' t₂ =>
    simp only [STy.subst, STy.pfn.injEq] at ht
    obtain ⟨rfl, e₁, e₂⟩ := ht
    rw [find_pfn hs.1 hb]
    cases hd : s₂'.drop (ks'.length + D.length) Θ.length with
    | none =>
      refine ⟨fun c hc => (nomatch hc), fun hr => ?_⟩
      cases hr
      rw [STy.drop_rename] at hd; cases hd
    | some s₂ =>
      have fill := (fillS_lift w Θ.length D.length ks'.length)
      have e₀ := STy.eq_of_drop hd
      have es : s' = s₂ := by rw [e₁, e₀, STy.subst_ext fill, fillS_rename]
      subst es
      have hσ := (fillS_valid hw D).lift ks'
      have fs' : s'.Fine (ks' ++ Γ) := by
        rw [e₁, hΓ]; exact STy.Fine.subst hσ ⟨hp.1.1, hp.2.1⟩
      obtain ⟨w', hw', ha⟩ := choose_complete fs' (under_fine ks' ⟨hs.1.1, hs.2.1⟩) hw₂ hx
        (by rw [under_inst]; exact h₁)
      dsimp only
      rw [hw']
      dsimp only
      rw [STy.subst_same t₁ (ha.same Γ ks'.length) hs.1.2]
      have := h₂ (ks' ++ D) Γ₀ Θ w i n (ps.map (· + ks'.length) ++ params ks') t₂ _
        (by rw [hΓ, List.append_assoc]) hw hi (by rw [List.append_assoc]; exact ⟨hp.1.2, hp.2.2⟩)
        (by rw [e₂, STy.subst_ext fill, List.length_append]) (hps.enter ks') (Le3.refl _)
      rw [List.length_append, show i + (ks'.length + D.length) = i + D.length + ks'.length by omega] at this
      refine ⟨this.1, fun hr => this.2 ?_⟩
      cases hr with
      | pfn hr => exact hr

theorem find_str_ok {Γ : KCtx} {r r' : Row} (h₁ : ∀ l c', r'.look l = some c' → (r.look l).isSome)
    (h₂ : ∀ l c c', r.look l = some c → r'.look l = some c' → FindOK Γ c c') (hs : (STy.str r).Fine Γ) :
    FindOK Γ (.str r) (.str r') := by
  intro D Γ₀ Θ w i n ps p b hΓ hw hi hp ht hps hb
  cases p with
  | var => exact FindOK.of_none (find_none (.inl ⟨_, _, rfl⟩))
  | int => exact FindOK.of_none (find_none (.inr (.inl rfl)))
  | bool => exact FindOK.of_none (find_none (.inr (.inr (.inl rfl))))
  | fn => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))
  | mu => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))))
  | sum => exact FindOK.of_none (find_none (.inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))))
  | pfn => simp [STy.subst] at ht
  | typ => simp [STy.subst] at ht
  | str rp =>
    simp only [STy.subst, STy.str.injEq] at ht
    have e : find b Γ (i + D.length) Θ.length D.length ps (.str r) (.str rp) =
        findR b Γ (i + D.length) Θ.length D.length ps r rp := by simp only [find]
    have part : ∀ l c cp, r.look l = some c → rp.look l = some cp →
        (∀ a, find b Γ (i + D.length) Θ.length D.length ps c cp = some a → a = w.ty i) ∧
          (Root (i + D.length) Θ.length D.length ps cp →
            (find b Γ (i + D.length) Θ.length D.length ps c cp).isSome) := by
      intro l c cp hc hcp
      have k₁ := Row.look_size rowOne 0 hc
      have k₂ := Row.look_size (fun _ => 1) 0 hc
      have k₃ := Row.look_size (fun _ => 0) 1 hc
      have k₄ := Row.look_size rowOne 0 hcp
      have k₅ := Row.look_size (fun _ => 1) 0 hcp
      have k₆ := Row.look_size (fun _ => 0) 1 hcp
      exact h₂ l c _ hc (by rw [ht]; exact Row.look_subst_hit _ hcp) D Γ₀ Θ w i n ps cp b hΓ hw hi
        (Row.look_fine hp hcp) rfl hps (by simp only [Le3, add3, STy.w3, STy.wt] at hb ⊢; omega)
    rw [e]
    constructor
    · intro a ha
      obtain ⟨l, c, cp, hm, hl, hf⟩ := findR_found rp ha
      exact (part l c cp hl (hp.2.1.look hm)).1 a hf
    · intro hr
      cases hr with
      | @field _ _ _ _ l _ cp hl hr =>
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
          (h₁ l _ (by rw [ht]; exact Row.look_subst_hit _ hl))
        exact findR_some rp (Row.look_mem hl) hc ((part l c cp hc hl).2 hr)

theorem find_other {Γ : KCtx} {s t : STy} (h : ∀ (w : Wits) (u d : Nat) (p : STy), t = p.subst (fillS w u d) →
    (∃ j as, p = .var j as) ∨ p = .int ∨ p = .bool ∨ (∃ ks a x, p = .fn ks a x) ∨ (∃ n b as, p = .mu n b as) ∨ ∃ r, p = .sum r) : FindOK Γ s t :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ht _ _ => FindOK.of_none (find_none (h _ _ _ _ ht))

theorem SubX.find : ∀ {Γ : KCtx} {s t : STy}, SubX Γ s t → s.Fine Γ → t.Fine Γ → FindOK Γ s t
  | _, _, _, .var, _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .sum .., _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .mu, _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .int, _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .bool, _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .typ hm h h', hs, _ => find_typ hm h h' hs
  | _, _, _, .str h₁ h₂ _, hs, ht => find_str_ok h₁ (fun l c c' hc hc' =>
      SubX.find (h₂ l c c' hc hc') (Row.look_fine hs hc) (Row.look_fine ht hc')) hs
  | _, _, _, .fn .., _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .pfnFn .., _, _ => find_other fun w u d p h => by
      cases p <;> first | (simp; done) | exact absurd h (by simp [STy.subst])
  | _, _, _, .pfn (ks' := ks') w hw hx h₁ h₂, hs, ht =>
      find_pfn_ok hw hx
        (SubX.find h₁ ⟨ht.1.1, ht.2.1⟩ (STy.Fine.subst (hw.inst ks') ⟨hs.1.1, hs.2.1⟩))
        (SubX.find h₂ (STy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩) hs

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

theorem subV_some {Γ : KCtx} {r' : Row} : ∀ (r : Row), r.closed = true →
    (∀ f ∈ r.fields, ∃ c, r'.look f.1 = some c ∧ ∃ e, sub Γ f.2 c = some e) → ∃ e, subV Γ r r' = some e
  | .nil, _, _ => ⟨_, by rw [subV]⟩
  | .cons l t r₂, hc, h => by
      obtain ⟨c, hl, e, he⟩ := h (l, t) (List.mem_cons_self ..)
      obtain ⟨p, hp⟩ := Row.look_some hl
      obtain ⟨e', he'⟩ := subV_some r₂ hc (fun f hf => h f (List.mem_cons_of_mem _ hf))
      dsimp only at he hp
      apply Option.isSome_iff_exists.mp
      rw [subV]
      split
      · rename_i hac; rw [hp] at hac; cases hac
      · rename_i q s hac
        rw [hp] at hac; cases hac
        rw [he, he']; rfl
  | .tail _, hc, _ => by cases hc

/-- The choices of the checker, for a rule that fills in `ks`. -/
theorem SubX.choose {Γ : KCtx} {ks ks' : List Kind} {s' s : STy} {w : Wits} (hw : w.Valid (ks' ++ Γ) ks)
    (hx : Exact ks s' (s.under ks ks') w) (h : SubX (ks' ++ Γ) s' (s.subst (w.inst ks.length ks'.length)))
    (hs' : s'.Fine (ks' ++ Γ)) (hs : s.Fine (ks ++ Γ)) :
    ∃ w', OneML.choose (ks' ++ Γ) ks s' (s.under ks ks') = some w' ∧
      (w'.inst ks.length ks'.length).Same (ks ++ Γ) (w.inst ks.length ks'.length) := by
  obtain ⟨w', h', ha⟩ := choose_complete hs' (under_fine ks' hs) hw hx
    (by rw [under_inst]; exact SubX.find h hs' (STy.Fine.subst (hw.inst ks') hs))
  exact ⟨w', h', ha.same Γ _⟩

mutual
  theorem SubX.complete : ∀ {Γ : KCtx} {s t : STy}, SubX Γ s t → s.Fine Γ → t.Fine Γ → ∃ e, sub Γ s t = some e
    | _, _, _, .var, _, _ => ⟨_, by rw [OneML.sub]; exact ite_eq_left ⟨rfl, rfl⟩⟩
    | _, _, _, .mu, _, _ => ⟨_, by rw [OneML.sub]; exact ite_eq_left ⟨rfl, rfl, rfl⟩⟩
    | _, _, _, .int, _, _ => ⟨_, by rw [OneML.sub]⟩
    | _, _, _, .bool, _, _ => ⟨_, by rw [OneML.sub]⟩
    | _, _, _, .typ _ h h', hs, ht => by
        obtain ⟨a, ha⟩ := SubXA.complete h hs ht
        obtain ⟨b, hb⟩ := SubXA.complete h' ht hs
        exact ⟨_, by rw [OneML.sub, ha, hb]⟩
    | Γ, _, _, .str (r := r) (r' := r') h₁ h₂ h₃, hs, ht => by
        have : ∃ e, subR Γ r r' = some e := by
          refine subR_some hs.2.1.2.1 r' (fun f hf => ?_) h₃
          have hl := ht.2.1.look hf
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
          exact ⟨c, hc, SubX.complete (h₂ _ _ _ hc hl) (Row.look_fine hs hc) (Row.look_fine ht hl)⟩
        obtain ⟨e, he⟩ := this
        exact ⟨_, by rw [OneML.sub, he]; rfl⟩
    | Γ, _, _, .sum (r := r) (r' := r') h₁ h₂, hs, ht => by
        obtain ⟨e, he⟩ : ∃ e, subV Γ r r' = some e := by
          refine subV_some r hs.1.1 (fun f hf => ?_)
          have hl := hs.2.1.look hf
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (h₁ _ _ hl)
          exact ⟨c, hc, SubX.complete (h₂ _ _ _ hl hc) (Row.look_fineV hs hl) (Row.look_fineV ht hc)⟩
        exact ⟨_, by rw [OneML.sub, he]; rfl⟩
    | Γ, _, _, .fn (ks := ks) (s := s) (x := x) (ks' := ks') w hw hx h h', hs, ht => by
        have fs : s.Fine (ks ++ Γ) := ⟨hs.1.1, hs.2.1⟩
        have ft : STy.Fine (ks' ++ Γ) _ := ⟨ht.1.1, ht.2.1⟩
        obtain ⟨w', hw', same⟩ := SubX.choose hw hx h ft fs
        obtain ⟨a, ha⟩ := SubX.complete h ft (STy.Fine.subst (hw.inst ks') fs)
        obtain ⟨b, hb⟩ := SubXA.complete h' (ATy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩
        rw [sub_fn hs.1, hw']
        dsimp only
        rw [STy.subst_same s same hs.1.1, ATy.subst_same x same hs.1.2, ha, hb]
        exact ⟨_, rfl⟩
    | Γ, _, _, .pfn (ks := ks) (s := s) (t := x) (ks' := ks') w hw hx h h', hs, ht => by
        have fs : s.Fine (ks ++ Γ) := ⟨hs.1.1, hs.2.1⟩
        have ft : STy.Fine (ks' ++ Γ) _ := ⟨ht.1.1, ht.2.1⟩
        obtain ⟨w', hw', same⟩ := SubX.choose hw hx h ft fs
        obtain ⟨a, ha⟩ := SubX.complete h ft (STy.Fine.subst (hw.inst ks') fs)
        obtain ⟨b, hb⟩ := SubX.complete h' (STy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩) ⟨ht.1.2, ht.2.2⟩
        rw [sub_pfn hs.1, hw']
        dsimp only
        rw [STy.subst_same s same hs.1.1, STy.subst_same x same hs.1.2, ha, hb]
        exact ⟨_, rfl⟩
    | Γ, _, _, .pfnFn (ks := ks) (s := s) (t := x) (ks' := ks') w hw hx h h', hs, ht => by
        have fs : s.Fine (ks ++ Γ) := ⟨hs.1.1, hs.2.1⟩
        have ft : STy.Fine (ks' ++ Γ) _ := ⟨ht.1.1, ht.2.1⟩
        have fy : (x.subst (w.inst ks.length ks'.length)).Fine (ks' ++ Γ) :=
          STy.Fine.subst (hw.inst ks') ⟨hs.1.2, hs.2.2⟩
        obtain ⟨w', hw', same⟩ := SubX.choose hw hx h ft fs
        obtain ⟨a, ha⟩ := SubX.complete h ft (STy.Fine.subst (hw.inst ks') fs)
        obtain ⟨b, hb⟩ := SubXA.complete h' fy ⟨ht.1.2, ht.2.2⟩
        rw [sub_pfn_fn hs.1, hw']
        dsimp only
        rw [STy.subst_same s same hs.1.1, STy.subst_same x same hs.1.2, ha, hb]
        exact ⟨_, rfl⟩
  theorem SubXA.complete : ∀ {Γ : KCtx} {x y : ATy}, SubXA Γ x y → x.Fine Γ → y.Fine Γ → ∃ e, subA Γ x y = some e
    | Γ, _, _, .ex (ks := ks) (s := s) (ks' := ks') (s' := s') w hw hx h, hs, ht => by
        have fs : s.Fine (ks ++ Γ) := hs
        have ft : s'.Fine (ks' ++ Γ) := ht
        obtain ⟨w', hw', same⟩ := SubX.choose hw hx h fs ft
        obtain ⟨a, ha⟩ := SubX.complete h fs (STy.Fine.subst (hw.inst ks) ft)
        rw [subA_ex ht.1, hw']
        dsimp only
        rw [STy.subst_same s' same ft.1, ha]
        exact ⟨_, rfl⟩
    | Γ, _, _, .same (ks := ks) (s := s) (s' := s') e h, hs, ht => by
        have fs : s.Fine (ks ++ Γ) := hs
        have ft : s'.Fine (ks ++ Γ) := ht
        have hv := Wits.self_valid Γ ks
        obtain ⟨a, ha⟩ := SubX.complete h fs (STy.Fine.subst (hv.inst ks) ft)
        rw [subA_ex ht.1, ite_eq_left ⟨rfl, e, Wits.ok_iff.mpr hv⟩, ha]
        exact Option.isSome_iff_exists.mp (orElse_isSome (.inr rfl))
end

/-- **Whatever the rules allow with exact rests, the checker accepts.** -/
theorem sub_complete {Γ : KCtx} {s t : STy} (hs : s.Fine Γ) (ht : t.Fine Γ) (h : SubX Γ s t) :
    ∃ e, sub Γ s t = some e := h.complete hs ht

end OneML
