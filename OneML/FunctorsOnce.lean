import OneML.FunctorsFree
import OneML.InferCall

/-!
# A signature is found once (`docs/inference.md`)

`stable_signature` says that a functor has *some* signature that is right in every later scope and under every replacement of the hidden types in scope. Here: *every* signature that
is right where the functor is defined is so (`right_once`). So the body of a functor can be typed once.

The reason has nothing to do with typing (`scheme_le`): if in one scope every instance of a scheme is an instance of another scheme, then this is so in every scope and under every
replacement. A general enough instance of the first shows how to choose the unknowns of the second; the choice is a type, which can be moved.
-/

namespace OneML.Principal

open Ty

/-! ## Unknowns are determined by what they give -/

theorem Ty.fill_inj {f f' : Nat → Ty} {M : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, (t.fillIn f).WF M κ o → t.fillIn f = t.fillIn f' → ∀ j ∈ t.unks, f j = f' j
  | .unk i, _, _, _, h, j, hj => by rw [List.mem_singleton.mp hj]; exact h
  | .arr a b, .ty, _, hw, h, j, hj => by
    simp only [fillIn, Ty.arr.injEq] at h
    exact (List.mem_append.mp hj).elim (fill_inj hw.1 h.1 j) (fill_inj hw.2 h.2 j)
  | .typ a, .ty, _, hw, h, j, hj => fill_inj (t := a) (κ := .ty) hw (Ty.typ.inj h) j hj
  | .rcd a, .ty, _, hw, h, j, hj => fill_inj (t := a) (κ := .row []) hw (Ty.rcd.inj h) j hj
  | .app _ a, .ty, _, hw, h, j, hj => fill_inj (t := a) (κ := .ty) hw.2 (Ty.app.inj h).2 j hj
  | .lam _ a, .con _, _, hw, h, j, hj => fill_inj (t := a) (κ := .ty) hw.2 (Ty.lam.inj h).2 j hj
  | .cons l a r, κ, o, hw, h, j, hj => by
    cases κ with
    | ty | con _ =>
      exfalso
      have := look_insert_isSome l (a.fillIn f) (r.fillIn f)
      simp only [fillIn] at hw
      generalize (r.fillIn f).insert l (a.fillIn f) = z at hw this
      cases z <;> first | (simp [look] at this; done) | exact hw
    | row ls =>
      have hw' : ((r.fillIn f').insert l (a.fillIn f')).WF M (.row ls) o := by
        have h : (r.fillIn f).insert l (a.fillIn f) = (r.fillIn f').insert l (a.fillIn f') := h
        rw [← h]; exact hw
      have h₁ := WF_of_insert (show ((r.fillIn f).insert l (a.fillIn f)).WF M (.row ls) o from hw)
      have h₂ := WF_of_insert hw'
      have := insert_inj (look_of_WF h₁.2.2 List.mem_cons_self) (look_of_WF h₂.2.2 List.mem_cons_self) h
      exact (List.mem_append.mp hj).elim (fill_inj h₁.2.1 this.1 j) (fill_inj h₁.2.2 this.2 j)
  | .int, _, _, _, _, _, h | .bool, _, _, _, _, _, h | .nil, _, _, _, _, _, h | .con _, _, _, _, _, _, h | .bv _ _, _, _, _, _, _, h => by cases h

theorem Den.fill_inj {f f' : Nat → Ty} {M : List Kind} : ∀ {d : Den}, (d.fillIn f).WF M → d.fillIn f = d.fillIn f' → ∀ j ∈ d.unks, f j = f' j
  | .sm t, hw, h, j, hj => Ty.fill_inj (t := t) (κ := .ty) hw (Den.sm.inj h) j hj
  | .tc _ t, hw, h, j, hj => Ty.fill_inj (t := t) (κ := .ty) hw (Den.tc.inj h).2 j hj
  | .mod r b, hw, h, j, hj => by
    simp only [fillIn, Den.mod.injEq] at h
    exact (List.mem_append.mp hj).elim (Ty.fill_inj hw.1 h.1 j) (fill_inj hw.2 h.2 j)
  | .fct _ _ Γ, hw, h, j, hj => fill_inj (d := Γ) hw.2 (Den.fct.inj h).2.2 j hj
  | .poly _ Γ a, hw, h, j, hj => by
    simp only [fillIn, Den.poly.injEq, true_and] at h
    exact (List.mem_append.mp hj).elim (fill_inj hw.1 h.1 j) (fill_inj hw.2 h.2 j)
  | .nil, _, _, _, h => by cases h
  | .bind d Γ, hw, h, j, hj => by
    simp only [fillIn, Den.bind.injEq] at h
    exact (List.mem_append.mp hj).elim (fill_inj hw.1 h.1 j) (fill_inj hw.2 h.2 j)
  | .field _ d b, hw, h, j, hj => by
    simp only [fillIn, Den.field.injEq, true_and] at h
    exact (List.mem_append.mp hj).elim (fill_inj hw.2.1 h.1 j) (fill_inj hw.2.2 h.2 j)

/-- What a type mentions before a replacement, seen from what it mentions after it. Type constructors are only renamed. -/
theorem Ty.cs_of_subst {C : Nat → Prop} {s : Nat → Ty} {M : List Kind} (hs : ∀ i m, M[i]? = some (.con m) → ∃ i', s i = .con i') : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.WF M κ o →
    (t.subst s).Cs C → t.Cs fun i => (s i).Cs C
  | .con _, _, _, _, h => h
  | .arr _ _, .ty, _, hw, h => ⟨cs_of_subst hs hw.1 h.1, cs_of_subst hs hw.2 h.2⟩
  | .typ a, .ty, _, hw, h => cs_of_subst (t := a) hs hw h
  | .rcd a, .ty, _, hw, h => cs_of_subst (t := a) hs hw h
  | .lam _ a, .con _, _, hw, h => cs_of_subst (t := a) hs hw.2 h
  | .app c a, .ty, _, hw, h => by
    obtain ⟨c', e⟩ := hs c _ hw.1.choose_spec.1
    simp only [Ty.subst, e, appTy] at h
    exact ⟨by show (s c).Cs C; rw [e]; exact h.1, cs_of_subst hs hw.2 h.2⟩
  | .cons _ _ _, .row _, _, hw, h => by have := cs_insert.mp h; exact ⟨cs_of_subst hs hw.2.1 this.1, cs_of_subst hs hw.2.2.1 this.2⟩
  | .int, _, _, _, _ | .bool, _, _, _, _ | .nil, _, _, _, _ | .bv _ _, _, _, _, _ => trivial

theorem Ty.cs_subst {C C' : Nat → Prop} {s : Nat → Ty} (h : ∀ i, C i → (s i).Cs C') : ∀ {t : Ty}, t.Cs C → (t.subst s).Cs C'
  | .con i, h' => h i h'
  | .arr _ _, h' => ⟨cs_subst h h'.1, cs_subst h h'.2⟩
  | .typ a, h' => cs_subst (t := a) h h'
  | .rcd a, h' => cs_subst (t := a) h h'
  | .cons _ _ _, h' => cs_insert.mpr ⟨cs_subst h h'.1, cs_subst h h'.2⟩
  | .app c _, h' => cs_appTy (h c h'.1) (cs_subst h h'.2)
  | .lam _ a, h' => cs_subst (t := a) h h'
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

def ints : Nat → Ty
  | 0 => .int
  | m + 1 => .arr .int (ints m)

theorem ints_ok (M : List Kind) (n : Nat) : ∀ m, (ints m).Shape m ∧ (ints m).WF M .ty ∧ (ints m).Below n
  | 0 => ⟨trivial, trivial, trivial⟩
  | m + 1 => ⟨(ints_ok M n m).1, ⟨trivial, (ints_ok M n m).2.1⟩, trivial, (ints_ok M n m).2.2⟩

/-- For every kind, a type that mentions the constant `c` -/
theorem mention {M : List Kind} {c : Nat} (hc : c < M.length) (κ : Kind) : ∃ t : Ty, t.WF M κ ∧ t.Below (c + 1) ∧ ∀ C : Nat → Prop, t.Cs C → C c := by
  have ty : ∃ t : Ty, t.WF M .ty ∧ t.Below (c + 1) ∧ ∀ C : Nat → Prop, t.Cs C → C c := by
    cases hk : M[c] with
    | ty => exact ⟨.con c, by show M[c]? = _; rw [List.getElem?_eq_getElem hc, hk], Nat.lt_succ_self c, fun _ h => h⟩
    | row ls => exact ⟨.rcd (.con c), ⟨ls, by rw [List.getElem?_eq_getElem hc, hk], by simp⟩, Nat.lt_succ_self c, fun _ h => h⟩
    | con m => exact ⟨.app c (ints m), ⟨⟨m, by rw [List.getElem?_eq_getElem hc, hk], (ints_ok M (c + 1) m).1⟩, (ints_ok M (c + 1) m).2.1⟩, ⟨Nat.lt_succ_self c, (ints_ok M (c + 1) m).2.2⟩, fun _ h => h.1⟩
  cases κ with
  | ty => exact ty
  | con m => obtain ⟨t, h₁, h₃, h₂⟩ := ty; exact ⟨.lam m t, ⟨rfl, h₁.relax⟩, h₃, h₂⟩
  | row ls =>
    obtain ⟨t, h₁, h₃, h₂⟩ := ty
    obtain ⟨l, hl⟩ := fresh_label ls
    exact ⟨.cons l t .nil, ⟨hl, h₁, trivial, trivial⟩, ⟨h₃, trivial⟩, fun C h => h₂ C h.1⟩

/-! ## Schemes -/

/-- Moving an instance to another scope -/
theorem at_subst {ps news N N' : List Kind} {us : List Known} {D : Den} (hc : D.Cs (· < (ps ++ news).length)) (hw : (D.fillIn (gen (ps ++ news).length us.length)).WF (genK ps news us))
    {k k₂ : Nat} {g g₂ : Nat → Ty} (hg : Repl (genK ps news us) N (fit (ps ++ news).length k g)) (hn : ∀ j, us.length ≤ j → g j = .nil) (hn₂ : ∀ j, us.length ≤ j → g₂ j = .nil)
    {θ : Nat → Ty} (hθN : Repl N N' θ) (hθ : ∀ i, i < (ps ++ news).length → θ (i + k) = .con (i + k₂)) (h : ∀ j, j < us.length → (g j).subst θ = g₂ j) : (at_ k D g).subst θ = at_ k₂ D g₂ := by
  rw [← Den.fill_fit hn hw hc, ← Den.fill_fit hn₂ hw hc, Den.subst_subst hg hθN hw]
  refine Den.subst_congr (fun i hi => ?_) hw
  simp only [genK, List.length_append, List.length_map] at hi
  simp only [fit]; split
  · next hlt => exact hθ i hlt
  · next hlt => exact h _ (by simp only [List.length_append] at hlt; simp only [List.length_append]; omega)

theorem kinds_get {us : List Known} {j : Nat} {u : Known} (h : us[j]? = some u) : (us.map Known.kind)[j]? = some u.kind := by simp [h]

open Classical in
/-- **Instances of schemes are stable.** If in the scope `K` every instance of the first scheme is an instance of the second, then so in every scope `K₂`, where `r` replaces the constants of `K`. -/
theorem scheme_le {K ps news : List Kind} {us₁ us₂ : List Known} {D₁ D₂ : Den} (hk₁ : ∀ u ∈ us₁, u.kind.NC) (hk₂ : ∀ u ∈ us₂, u.kind.NC)
    (hu₁ : ∀ κ t, Known.is κ t ∈ us₁ → t.WF K κ) (hc₁ : D₁.Cs (· < (ps ++ news).length)) (hw₁ : (D₁.fillIn (gen (ps ++ news).length us₁.length)).WF (genK ps news us₁))
    (hu₂ : ∀ κ t, Known.is κ t ∈ us₂ → t.WF K κ) (hc₂ : D₂.Cs (· < (ps ++ news).length)) (hw₂ : (D₂.fillIn (gen (ps ++ news).length us₂.length)).WF (genK ps news us₂))
    (h : ∀ g, FillsS us₁ K ps news g → ∃ f, FillsS us₂ K ps news f ∧ at_ K.length D₁ g = at_ K.length D₂ f)
    {K₂ : List Kind} {r : Nat → Ty} (hr : Repl K K₂ r) {g : Nat → Ty} (hg : FillsS (us₁.map (Known.map (Ty.subst r))) K₂ ps news g) :
    ∃ f, FillsS (us₂.map (Known.map (Ty.subst r))) K₂ ps news f ∧ at_ K₂.length D₁ g = at_ K₂.length D₂ f := by
  let M := K ++ ps ++ news
  let q := (ps ++ news).length
  let cs := us₁.map Known.kind
  have hM : M.length = K.length + q := by simp [M, q]
  have hcs : cs.length = us₁.length := by simp [cs]
  have hKM : ∀ {t : Ty} {κ : Kind}, t.WF K κ → t.WF M κ := fun h => (h.weaken _).weaken _
  have hu₁' : ∀ {j : Nat} {κ t}, us₁[j]? = some (.is κ t) → t.WF K κ := fun h => hu₁ _ _ (List.mem_of_getElem? h)
  have hu₂' : ∀ {j : Nat} {κ t}, us₂[j]? = some (.is κ t) → t.WF K κ := fun h => hu₂ _ _ (List.mem_of_getElem? h)
  -- parameters and new types, in a longer scope
  have hpos : ∀ {i : Nat} {κ : Kind} {R : List Kind} {K' : List Kind}, (ps ++ news)[i]? = some κ → (K' ++ ps ++ news ++ R)[i + K'.length]? = some κ := fun {i κ R K'} hi => by
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.append_assoc K', List.getElem?_append_left (by simp only [List.length_append] at hlt ⊢; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi
  -- the general instance of the first scheme: its open unknowns are constants after all others
  let g₀ : Nat → Ty := fun j => match us₁[j]? with | some (.is _ t) => t | some (.opn _ _) => .con (M.length + j) | none => .nil
  have hg₀ : Repl (genK ps news us₁) (M ++ cs) (fit q K.length g₀) := fun i κ hi => by
    unfold fit; split
    · next hlt => rw [genK, List.getElem?_append_left hlt] at hi; exact con_WF (hpos hi)
    · next hlt =>
      rw [genK, List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
      have hi' := hi
      rw [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      cases u with
      | is κ t => simp only [g₀, q, hu]; exact (hKM (hu₁' hu)).weaken _
      | opn n κ => simp only [g₀, q, hu]; exact con_WF (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hi')
  have hn₀ : ∀ j, us₁.length ≤ j → g₀ j = .nil := fun j hj => by simp only [g₀, List.getElem?_eq_none hj]
  let X := at_ K.length D₁ g₀
  have hX : X.WF (M ++ cs) := by
    show (at_ K.length D₁ g₀).WF _
    rw [← Den.fill_fit hn₀ hw₁ hc₁]; exact Den.subst_WF hg₀ hw₁
  -- instances in the scope `K`
  let inst : (Nat → Ty) → Nat → Ty := fun t j => match us₁[j]? with | some (.is _ t) => t | some (.opn _ _) => t j | none => .nil
  let ap : (Nat → Ty) → Nat → Ty := fun t i => if i < M.length then .con i else t (i - M.length)
  have hins : ∀ t : Nat → Ty, (∀ (j n : Nat) κ, us₁[j]? = some (.opn n κ) → (t j).WF M κ ∧ (t j).Below (K.length + n)) → FillsS us₁ K ps news (inst t) := fun t ht => by
    refine ⟨fun j κ t' hj => by simp only [inst, hj], fun j n κ hj => by simp only [inst, hj]; exact ht j n κ hj, fun j hj => by simp only [inst, List.getElem?_eq_none hj]⟩
  have hap₀ : ∀ t : Nat → Ty, Repl cs M t → Repl (M ++ cs) M (ap t) := fun t ht i κ hi => by
    simp only [ap]; split
    · next hlt => rw [List.getElem?_append_left hlt] at hi; exact con_WF hi
    · next hlt => rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; exact ht _ κ hi
  have hXt : ∀ t : Nat → Ty, Repl cs M t → X.subst (ap t) = at_ K.length D₁ (inst t) := fun t ht => by
    refine at_subst hc₁ hw₁ hg₀ hn₀ (fun j hj => by simp only [inst, List.getElem?_eq_none hj]) (hap₀ t ht) (fun i hi => ?_) fun j hj => ?_
    · simp only [ap, show i + K.length < M.length by rw [hM]; simp only [q]; omega, ite_true]
    · simp only [g₀, inst, List.getElem?_eq_getElem hj]
      cases hu : us₁[j] with
      | is κ t' => exact Ty.subst_id (fun i hi => by simp only [ap, show i < M.length by omega, ite_true]) (hu₁' (by rw [List.getElem?_eq_getElem hj, hu]))
      | opn n κ => simp only [Ty.subst, ap, show ¬ M.length + j < M.length by omega, ite_false, Nat.add_sub_cancel_left]
  -- all closed choices; each instance is one of the second scheme
  have hcl : ∀ t : Choice [] cs, ∃ f, FillsS us₂ K ps news f ∧ at_ K.length D₁ (inst t.1) = at_ K.length D₂ f := fun t =>
    h _ (hins t.1 fun j n κ hj => by
      have h₁ := t.repl j κ (kinds_get hj)
      exact ⟨by have := h₁.weaken M; rwa [List.nil_append] at this, (below_of_WF h₁).mono (Nat.zero_le _)⟩)
  obtain ⟨ft, hft⟩ := ch hcl
  let E := D₂.subst (lift 0 K.length)
  let L := X.labs ++ (E.labs ++ us₂.flatMap fun u => match u with | .is _ t => t.labs | .opn _ _ => [])
  have hN : ∃ rest, M = [] ++ rest := ⟨M, rfl⟩
  let f₁ : Nat → Ty := fun j => merge L (decode L M) fun t => ft t j
  have hwX : ∀ t : Choice [] cs, (X.subst (apply M.length t)).WF M := fun t => Den.subst_WF (K := M ++ cs) (fun i κ hi => by
    unfold apply; split
    · next hlt => rw [List.getElem?_append_left hlt] at hi; exact con_WF hi
    · next hlt => rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; have := (t.repl _ κ hi).weaken M; rwa [List.nil_append] at this) hX
  have htM : ∀ t : Choice [] cs, Repl cs M t.1 := fun t i κ hi => by have := (t.repl i κ hi).weaken M; rwa [List.nil_append] at this
  have hEt : ∀ t : Choice [] cs, X.subst (apply M.length t) = E.fillIn (ft t) := fun t => (hXt t.1 (htM t)).trans (hft t).2
  have eq₁ : X = E.fillIn f₁ := by
    exact den_read (S := []) (L := L) hN hEt hX (Den.labIn_of fun l hl => List.mem_append_left _ hl) (Den.labIn_of fun l hl => List.mem_append_right _ (List.mem_append_left _ hl))
  have f₁_is : ∀ {j κ t}, us₂[j]? = some (.is κ t) → f₁ j = t := fun {j κ t} hj => by
    have hwt := hu₂' hj
    have e : (fun c => ft c j) = fun c : Choice [] cs => t.subst (apply M.length c) := funext fun c => by
      rw [(hft c).1.1 j κ t hj]
      exact (Ty.subst_id (fun i hi => by simp only [apply, show i < M.length by omega, ite_true]) hwt).symm
    show merge L _ (fun c => ft c j) = t
    rw [e]
    exact merge_decode hN (hk₂ _ (List.mem_of_getElem? hj)) ((hKM hwt).weaken _) (Ty.labIn_of fun l hl => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hj, hl⟩)))
  have f₁_wf : ∀ {j n κ}, us₂[j]? = some (.opn n κ) → (f₁ j).WF (M ++ cs) κ := fun {j n κ} hj =>
    merge_WF₃ (fun g κ hκ h => decode_WF g κ hκ h) _ _ (hk₂ _ (List.mem_of_getElem? hj)) fun t => ((hft t).1.2.1 j n κ hj).1
  have hf₁n : ∀ j, us₂.length ≤ j → f₁ j = .nil := fun j hj => by
    show merge L _ (fun c => ft c j) = _
    rw [show (fun c => ft c j) = fun _ => .nil from funext fun c => (hft c).1.2.2 j hj, merge_atom _ (c := .nil) trivial]
  have repl₂ : ∀ {f : Nat → Ty}, (∀ {j κ t}, us₂[j]? = some (.is κ t) → f j = t) → (∀ {j n κ}, us₂[j]? = some (.opn n κ) → (f j).WF (M ++ cs) κ) →
      Repl (genK ps news us₂) (M ++ cs) (fit q K.length f) := fun {f} h₁ h₂ i κ hi => by
    unfold fit; split
    · next hlt => rw [genK, List.getElem?_append_left hlt] at hi; exact con_WF (hpos hi)
    · next hlt =>
      rw [genK, List.getElem?_append_right (Nat.le_of_not_lt hlt), List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      cases u with
      | is κ t => rw [h₁ hu]; exact (hKM (hu₂' hu)).weaken _
      | opn n κ => exact h₂ hu
  -- the second scheme's unknowns respect their scopes: try an instance that mentions a constant outside
  have scope : ∀ {j n κ}, us₂[j]? = some (.opn n κ) → j ∈ E.unks → n < q → (f₁ j).Cs fun i => ∀ m κ', M.length ≤ i → us₁[i - M.length]? = some (.opn m κ') → m ≤ n := by
    intro j n κ hj hjE hnq
    have hcM : K.length + n < M.length := by omega
    let t : Nat → Ty := fun i => match us₁[i]? with | some (.opn m κ') => if m ≤ n then κ'.some else (mention hcM κ').choose | some (.is κ' _) => κ'.some | none => .nil
    have ht : ∀ (i m : Nat) κ', us₁[i]? = some (.opn m κ') → (t i).WF M κ' ∧ (t i).Below (K.length + m) := fun i m κ' hi => by
      simp only [t, hi]; split
      · exact ⟨some_WF _ _, by cases κ' <;> trivial⟩
      · next hlt => have := (mention hcM κ').choose_spec; exact ⟨this.1, this.2.1.mono (by omega)⟩
    obtain ⟨f, hf, e⟩ := h _ (hins t ht)
    have htr : Repl cs M t := fun i κ hi => by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      cases u with
      | opn m κ' => exact (ht _ m κ' hu).1
      | is κ' t' => simp only [t, hu]; exact some_WF _ _
    have hap := hap₀ t htr
    have h₁ : X.subst (ap t) = E.fillIn f := (hXt t htr).trans e
    have h₂ : X.subst (ap t) = E.fillIn fun j => (f₁ j).subst (ap t) := by
      rw [eq₁]
      exact at_subst hc₂ hw₂ (repl₂ f₁_is f₁_wf) hf₁n (fun j hj => by rw [hf₁n j hj]; rfl) hap (fun i hi => by simp only [ap, show i + K.length < M.length by rw [hM]; simp only [q]; omega, ite_true]) fun _ _ => rfl
    have h₃ := Den.fill_inj (M := M) (by rw [← h₁]; exact Den.subst_WF hap hX) (h₁.symm.trans h₂) j hjE
    have h₄ := cs_of_below (hf.2.1 j n κ hj).2
    rw [h₃] at h₄
    have hrn : ∀ i m, (M ++ cs)[i]? = some (.con m) → ∃ i', ap t i = .con i' := fun i m hi => by
      by_cases hlt : i < M.length
      · exact ⟨i, by simp only [ap, hlt, ite_true]⟩
      · exfalso
        rw [List.getElem?_append_right (Nat.le_of_not_lt hlt), List.getElem?_map, Option.map_eq_some_iff] at hi
        obtain ⟨u, hu, e⟩ := hi; have := hk₁ u (List.mem_of_getElem? hu); rw [e] at this; exact this
    refine (Ty.cs_of_subst hrn (f₁_wf hj) h₄).imp fun i hi m κ' hle hu => ?_
    by_cases hmn : m ≤ n
    · exact hmn
    · simp only [ap, show ¬ i < M.length by omega, ite_false, t, hu, hmn] at hi
      have := (mention hcM κ').choose_spec.2.2 _ hi
      omega
  have low : ∀ {j n κ}, us₂[j]? = some (.opn n κ) → (f₁ j).Cs fun c => c < K.length + n ∨ (M.length ≤ c ∧ c < M.length + cs.length) := fun {j n κ} hj =>
    merge_cs₂ (fun _ => .inl) (fun g h => decode_cs g h) _ fun t => cs_of_below ((hft t).1.2.1 j n κ hj).2
  -- the choice for the second scheme, in the scope `K`
  let f₂ : Nat → Ty := fun j => if j ∈ E.unks then f₁ j else match us₂[j]? with | some (.is _ t) => t | some (.opn _ κ) => κ.some | none => .nil
  have f₂_is : ∀ {j κ t}, us₂[j]? = some (.is κ t) → f₂ j = t := fun {j κ t} hj => by
    simp only [f₂]; split
    · exact f₁_is hj
    · simp only [hj]
  have f₂_wf : ∀ {j n κ}, us₂[j]? = some (.opn n κ) → (f₂ j).WF (M ++ cs) κ := fun {j n κ} hj => by
    simp only [f₂]; split
    · exact f₁_wf hj
    · simp only [hj]; exact some_WF _ _
  have hf₂n : ∀ j, us₂.length ≤ j → f₂ j = .nil := fun j hj => by
    simp only [f₂]; split
    · exact hf₁n j hj
    · simp only [List.getElem?_eq_none hj]
  have eq₂ : X = at_ K.length D₂ f₂ := eq₁.trans (Den.fill_congr fun j hj => by simp only [f₂, hj, ite_true])
  -- and moved to `K₂`
  let θ : Nat → Ty := fun i => if i < K.length then r i else if i < M.length then .con (i - K.length + K₂.length) else g (i - M.length)
  have hθK : ∀ {t : Ty} {κ : Kind}, t.WF K κ → t.subst θ = t.subst r := fun h => Ty.subst_congr (fun i hi => by simp only [θ, hi, ite_true]) h
  have hθp : ∀ i, i < (ps ++ news).length → θ (i + K.length) = .con (i + K₂.length) := fun i hi => by
    simp only [θ, show ¬ i + K.length < K.length by omega, show i + K.length < M.length by rw [hM]; simp only [q]; omega, ite_true, ite_false, Nat.add_sub_cancel]
  have g_is : ∀ {j κ t}, us₁[j]? = some (.is κ t) → g j = t.subst r := fun {j κ t} hj => hg.1 j κ _ (by rw [List.getElem?_map, hj]; rfl)
  have g_opn : ∀ {j n κ}, us₁[j]? = some (.opn n κ) → (g j).WF (K₂ ++ ps ++ news) κ ∧ (g j).Below (K₂.length + n) := fun {j n κ} hj => hg.2.1 j n κ (by rw [List.getElem?_map, hj]; rfl)
  have hθ : Repl (M ++ cs) (K₂ ++ ps ++ news) θ := fun i κ hi => by
    simp only [θ]; split
    · next hlt =>
      rw [List.getElem?_append_left (by omega)] at hi
      simp only [M] at hi
      rw [List.append_assoc, List.getElem?_append_left hlt] at hi
      exact ((hr i κ hi).weaken _).weaken _
    · next hge =>
      split
      · next hlt =>
        rw [List.getElem?_append_left hlt] at hi
        simp only [M] at hi
        rw [List.append_assoc, List.getElem?_append_right (by omega)] at hi
        have := hpos (R := []) (K' := K₂) hi
        rw [List.append_nil] at this; exact con_WF this
      · next hge' =>
        rw [List.getElem?_append_right (by omega), List.getElem?_map, Option.map_eq_some_iff] at hi
        obtain ⟨u, hu, rfl⟩ := hi
        cases u with
        | is κ t => rw [g_is hu]; exact ((Ty.subst_WF hr (hu₁' hu)).weaken _).weaken _
        | opn n κ => exact (g_opn hu).1
  have h₁ : X.subst θ = at_ K₂.length D₁ g := by
    refine at_subst hc₁ hw₁ hg₀ hn₀ (fun j hj => hg.2.2 j (by simpa using hj)) hθ hθp fun j hj => ?_
    simp only [g₀, List.getElem?_eq_getElem hj]
    cases hu : us₁[j] with
    | is κ t =>
      have hu : us₁[j]? = some (.is κ t) := by rw [List.getElem?_eq_getElem hj, hu]
      exact (hθK (hu₁' hu)).trans (g_is hu).symm
    | opn n κ => simp only [Ty.subst, θ, show ¬ M.length + j < K.length by omega, show ¬ M.length + j < M.length by omega, ite_false, Nat.add_sub_cancel_left]
  refine ⟨fun j => (f₂ j).subst θ, ⟨fun j κ t hj => ?_, fun j n κ hj => ?_, fun j hj => ?_⟩, ?_⟩
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨u, hu, e⟩ := hj
    cases u with
    | opn _ _ => cases e
    | is κ' t' => cases e; show (f₂ j).subst θ = _; rw [f₂_is hu]; exact hθK (hu₂' hu)
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨u, hu, e⟩ := hj
    cases u with
    | is _ _ => cases e
    | opn n' κ' =>
      cases e
      have hw := Ty.subst_WF hθ (f₂_wf hu)
      refine ⟨hw, ?_⟩
      by_cases hnq : n < q
      · show ((f₂ j).subst θ).Below _
        simp only [f₂]; split
        · next hjE =>
          refine below_of_cs (Ty.cs_subst (C := fun i => (i < K.length + n ∨ (M.length ≤ i ∧ i < M.length + cs.length)) ∧ ∀ m κ', M.length ≤ i → us₁[i - M.length]? = some (.opn m κ') → m ≤ n)
            (fun i ⟨hi, hs⟩ => ?_) (Ty.Cs.and (fun _ h h' => ⟨h, h'⟩) (low hu) (scope hu hjE hnq)))
          simp only [θ]; split
          · next hlt => exact cs_of_below ((below_of_WF (hr i _ (List.getElem?_eq_getElem hlt))).mono (by omega))
          · next hge =>
            split
            · show _ < _; omega
            · next hge' =>
              have hlt : i - M.length < us₁.length := by omega
              cases hu' : us₁[i - M.length] with
              | is κ t =>
                have hu' : us₁[i - M.length]? = some (.is κ t) := by rw [List.getElem?_eq_getElem hlt, hu']
                rw [g_is hu']; exact cs_of_below ((below_of_WF (Ty.subst_WF hr (hu₁' hu'))).mono (by omega))
              | opn m κ' =>
                have hu' : us₁[i - M.length]? = some (.opn m κ') := by rw [List.getElem?_eq_getElem hlt, hu']
                have := hs m κ' (by omega) hu'
                exact cs_of_below ((g_opn hu').2.mono (by omega))
        · simp only [hu]; cases κ <;> trivial
      · exact (below_of_WF hw).mono (by simp only [List.length_append, q] at hnq ⊢; omega)
  · show (f₂ j).subst θ = _
    rw [hf₂n j (by simpa using hj)]; rfl
  · rw [← h₁, eq₂]
    exact at_subst hc₂ hw₂ (repl₂ f₂_is f₂_wf) hf₂n (fun j hj => by rw [hf₂n j hj]; rfl) hθ hθp fun _ _ => rfl

/-! ## Signatures -/

theorem fills_some {K ps news : List Kind} {us : List Known} (hu : ∀ κ t, Known.is κ t ∈ us → t.WF K κ) : ∃ f, FillsS us K ps news f :=
  ⟨fun j => match us[j]? with | some (.is _ t) => t | some (.opn _ κ) => κ.some | none => .nil, fun j κ t hj => by simp only [hj], fun j n κ hj => by
    simp only [hj]; exact ⟨some_WF _ _, by cases κ <;> trivial⟩, fun j hj => by simp only [List.getElem?_eq_none hj]⟩

theorem map_id_known (us : List Known) {K : List Kind} (hu : ∀ κ t, Known.is κ t ∈ us → t.WF K κ) : us.map (Known.map (Ty.subst fun i => .con i)) = us := by
  conv => rhs; rw [← List.map_id us]
  exact List.map_congr_left fun u hm => by
    cases u with
    | opn _ _ => rfl
    | is κ t => simp only [Known.map, id]; rw [Ty.subst_id (fun _ _ => rfl) (hu κ t hm)]

/-- **A signature that is right where the functor is defined is right everywhere**: in every later scope, and whatever replaces the constants in scope. None of these is a
type constructor (see `stable_signature`). -/
theorem right_once {K : List Kind} {s : SigF} {e : ExpF} {Γ : Den} {us : List Known} {news : List Kind} {D : Den} (hK : NoCon K) (hk : ∀ u ∈ us, u.kind.NC) (hs : s.WF) (hΓ : Γ.WF K)
    (hu : ∀ κ t, Known.is κ t ∈ us → t.WF K κ) (hc : D.Cs (· < (s.kinds ++ news).length)) (hw : (D.fillIn (gen (s.kinds ++ news).length us.length)).WF (genK s.kinds news us))
    (h : ∀ ns b, Body s e Γ K ns b ↔ ns = news ∧ ∃ f, FillsS us K s.kinds news f ∧ b = at_ K.length D f) : Right K s e Γ us news D := by
  obtain ⟨f₀, hf₀⟩ := fills_some (ps := s.kinds) (news := news) hu
  have h₀ := (h _ _).mpr ⟨rfl, f₀, hf₀, rfl⟩
  obtain ⟨us', news', D', hk', hu', hR, hc', hgen⟩ := right_signature hK hs hΓ ⟨_, _, h₀⟩
  have hw' := gen_WF hΓ hc' hgen
  have hK := hR K (fun i => .con i) fun i k hi => con_WF hi
  rw [Den.subst_id (fun _ _ => rfl) hΓ, map_id_known us' hu'] at hK
  obtain rfl : news = news' := ((hK _ _).mp h₀).1
  intro K₂ r hr ns b
  rw [hR K₂ r hr ns b]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    exact scheme_le hk' hk hu' hc' hw' hu hc hw (fun g hg => ((h _ _).mp ((hK _ _).mpr ⟨rfl, g, hg, rfl⟩)).2) hr hg
  · rintro ⟨g, hg, rfl⟩
    exact scheme_le hk hk' hu hc hw hu' hc' hw' (fun g hg => ((hK _ _).mp ((h _ _).mpr ⟨rfl, g, hg, rfl⟩)).2) hr hg

end OneML.Principal
