import RowModules.SubXWT
import RowModules.CoeTWEq

/-!
# The height of an exact derivation is computable (2026-12-23)

`hgtS lvl K s t` follows the exact checker with row witnesses found by lookup (`rowsOf`) and
`int` for every type witness, by well-founded recursion on the measure of
`StratRowsMeasure.lean`. Heights do not depend on types, so if `s ≤ t` has a level-respecting
exact derivation at all, it has one of height `hgtS lvl K s t` (`SubXWT.hgt`), also when `hgtS`
is computed from any erase-equal signatures. This is the fuel the generator needs.
-/

namespace RowModules

/-- The exact row witnesses, by lookup; `∅` elsewhere. -/
def rowsOf (ks : List Kind2) (src tgt : Sig2) : Nat → Tail2 := fun i =>
  match ks[i]? with
  | some (.row _) => (rowWit src tgt i).getD (.nest .nil)
  | _ => .nest .nil

theorem dec_field_mem {lvl : List Kind2 → Nat} {K : Nat} {r r' : Row2} {l : Label} {s₁ s₂ : Sig2}
    (m₁ : (l, s₁) ∈ r.fields) (hm : (l, s₂) ∈ r'.fields) :
    LexF (K + 2) (muS lvl K s₁ s₂ 1) (muR lvl K r r') := by
  have b₁ := Row2.fields_bound r _ m₁
  have b₂ := Row2.fields_bound r' _ hm
  simp only at b₁ b₂
  refine mvec_size (fun j _ => ?_) (by omega) (by omega)
  have := Row2.fields_cn (lvl := lvl) j r _ m₁
  have := Row2.fields_cn (lvl := lvl) j r' _ hm
  simp only at *; omega

mutual
  def hgtS (lvl : List Kind2 → Nat) (K : Nat) (s t : Sig2) : Nat :=
    if hK : t.tl lvl ≤ K ∧ s.tl lvl ≤ K then
      match s, t, hK with
      | .str r, .str r', _ => hgtR lvl K r r' + 1
      | .rcomp r, .rcomp r', _ => max (hgtR lvl K r r') (hgtR lvl K r' r) + 2
      | .sig x, .sig y, _ => max (hgtA lvl K x y) (hgtA lvl K y x) + 1
      | .fct ks s₀ x, .fct ks' s' x', hK =>
        if hm : lvlWitsB lvl ks (rowsOf ks s' s₀) = true then
          max (hgtS lvl K s' (s₀.subst (Subst2.inst ks.length ks'.length (fun _ => .int)
              (rowsOf ks s' s₀))))
            (hgtA lvl K (x.subst (Subst2.inst ks.length ks'.length (fun _ => .int)
              (rowsOf ks s' s₀))) x') + 1
        else 1
      | _, _, _ => 1
    else 1
  termination_by (⟨muS lvl K s t 1⟩ : LV K)
  decreasing_by
    all_goals try simp only [InvImage, WellFoundedRelation.rel]
    · exact dec_str _ _
    · exact dec_rcomp₁ _ _
    · exact dec_rcomp₂ _ _
    · exact dec_sig₁ _ _
    · exact dec_sig₂ _ _
    · exact dec_fct_dom hm hK.2
    · exact dec_fct_cod hm hK.2
  def hgtR (lvl : List Kind2 → Nat) (K : Nat) (r r' : Row2) : Nat :=
    (r'.fields.attach.map fun ⟨(l, s₂), hm⟩ =>
      match r.lookup l with
      | some s₁ => if hc : (l, s₁) ∈ r.fields then hgtS lvl K s₁ s₂ else 0
      | none => 0).foldr max 0
  termination_by (⟨muR lvl K r r'⟩ : LV K)
  decreasing_by
    try simp only [InvImage, WellFoundedRelation.rel]
    exact dec_field_mem hc hm
  def hgtA (lvl : List Kind2 → Nat) (K : Nat) (x y : ASig2) : Nat :=
    match x, y with
    | .ex ks s, .ex ks' s' =>
      if hK : (ASig2.ex ks' s').tl lvl ≤ K then
        if hm : lvlWitsB lvl ks' (rowsOf ks' s s') = true then
          hgtS lvl K s (s'.subst (Subst2.inst ks'.length ks.length (fun _ => .int)
            (rowsOf ks' s s'))) + 1
        else 1
      else 1
  termination_by (⟨muA lvl K x y⟩ : LV K)
  decreasing_by
    try simp only [InvImage, WellFoundedRelation.rel]
    exact dec_ex hm hK
end

theorem List.le_foldr_max : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.foldr max 0
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := List.le_foldr_max h; omega

/-- Every field's height is counted. -/
theorem hgtS_le_hgtR {lvl : List Kind2 → Nat} {K : Nat} {r r' : Row2} {l : Label} {s₁ s₂ : Sig2}
    (hl : r.lookup l = some s₁) (hm : (l, s₂) ∈ r'.fields) :
    hgtS lvl K s₁ s₂ ≤ hgtR lvl K r r' := by
  rw [hgtR]
  refine List.le_foldr_max (List.mem_map.mpr ⟨⟨(l, s₂), hm⟩, List.mem_attach _ _, ?_⟩)
  simp [hl, List.mem_of_lookup hl]

section
variable {lvl : List Kind2 → Nat}

/-- Lookup finds the derivation's row witnesses, up to types. -/
theorem rowsOf_er {Δ : Ctx2} {ks : List Kind2} {src tgt src₀ tgt₀ : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (h : ExactWitsW ks src tgt ts rs Δ) (es : src₀.er = src.er)
    (et : tgt₀.er = tgt.er) : ∀ i < ks.length, (rowsOf ks src₀ tgt₀ i).er = (rs i).er := by
  intro i hi
  have a := h i hi
  simp only [rowsOf, List.getElem?_eq_getElem hi]
  cases hk : ks[i] with
  | ty => rw [hk] at a; simp only; rw [a]
  | row L =>
    rw [hk] at a
    have e₁ := rowWit_er src tgt i
    have e₂ := rowWit_er src₀ tgt₀ i
    rw [a.1, Option.map_some] at e₁
    rw [es, et, e₁] at e₂
    simp only
    cases hw : rowWit src₀ tgt₀ i with
    | none => rw [hw] at e₂; simp at e₂
    | some w => rw [hw] at e₂; simpa using (Option.some.inj e₂).symm

theorem lvlWitsB_rowsOf {ks : List Kind2} {src tgt : Sig2}
    (h : LvW lvl ks (rowsOf ks src tgt)) : lvlWitsB lvl ks (rowsOf ks src tgt) = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => simp [rowsOf, List.getElem?_eq_getElem hi', hk, Tail2.bn, Row2.bn]
  | row L => simpa using h i hi' L hk

theorem tl_of_er {s s₀ : Sig2} (e : s₀.er = s.er) : s₀.tl lvl = s.tl lvl := by
  rw [← Sig2.tl_er, e, Sig2.tl_er]

mutual
  /-- **A derivable problem has a derivation of the computed height.** -/
  theorem SubXWT.hgt (K : Nat) : ∀ {Δ : Ctx2} {n : Nat} {s t : Sig2}, SubXWT lvl Δ n s t →
      ∀ {s₀ t₀ : Sig2}, s₀.er = s.er → t₀.er = t.er → s₀.tl lvl ≤ K → t₀.tl lvl ≤ K →
        SubXWT lvl Δ (hgtS lvl K s₀ t₀) s t
    | _, _, _, _, .val, s₀, t₀, ea, eb, hs, ht => by
        cases s₀ <;> simp [Sig2.er] at ea
        cases t₀ <;> simp [Sig2.er] at eb
        rw [hgtS]; simp only [hs, ht, and_self, dite_true]; exact .val
    | _, _, _, _, .typ, s₀, t₀, ea, eb, hs, ht => by
        cases s₀ <;> simp [Sig2.er] at ea
        cases t₀ <;> simp [Sig2.er] at eb
        rw [hgtS]; simp only [hs, ht, and_self, dite_true]; exact .typ
    | _, _, .str r, .str r', .str hl g, s₀, t₀, ea, eb, hs, ht => by
        cases s₀ <;> simp [Sig2.er] at ea
        cases t₀ <;> simp [Sig2.er] at eb
        rename_i r₀ r₀'
        rw [hgtS]; simp only [hs, ht, and_self, dite_true]
        exact .str hl (FSubXWT.hgt K g ea hs (fields_er_eq eb)
          (fun p hp => by have := Row2.fields_tl (lvl := lvl) r₀' p hp; simp only [Sig2.tl] at ht; omega)
          (fun l s₁ s₂ h₁ h₂ => hgtS_le_hgtR h₁ h₂))
    | _, _, .rcomp r, .rcomp r', .rcomp h₁ h₂, s₀, t₀, ea, eb, hs, ht => by
        cases s₀ <;> simp [Sig2.er] at ea
        cases t₀ <;> simp [Sig2.er] at eb
        rename_i r₀ r₀'
        have a := SubXWT.hgt K h₁ (s₀ := .str r₀) (t₀ := .str r₀') (by simp [Sig2.er, ea])
          (by simp [Sig2.er, eb]) hs ht
        have b := SubXWT.hgt K h₂ (s₀ := .str r₀') (t₀ := .str r₀) (by simp [Sig2.er, eb])
          (by simp [Sig2.er, ea]) ht hs
        have hs' : (Sig2.str r₀).tl lvl ≤ K := hs
        have ht' : (Sig2.str r₀').tl lvl ≤ K := ht
        rw [hgtS] at a b
        simp only [hs', ht', and_self, dite_true] at a b
        rw [hgtS]; simp only [hs, ht, and_self, dite_true]
        exact .rcomp (a.mono (by omega)) (b.mono (by omega))
    | _, _, .sig x, .sig y, .sig h₁ h₂, s₀, t₀, ea, eb, hs, ht => by
        cases s₀ <;> simp [Sig2.er] at ea
        cases t₀ <;> simp [Sig2.er] at eb
        rw [hgtS]; simp only [hs, ht, and_self, dite_true]
        exact .sig ((ASubXWT.hgt K h₁ ea eb hs ht).mono (by omega))
          ((ASubXWT.hgt K h₂ eb ea ht hs).mono (by omega))
    | _, _, .fct ks s x, .fct ks' s' x', .fct ts rs he hv d c, s₀, t₀, ea, eb, hs, ht => by
        cases s₀ <;> simp [Sig2.er] at ea
        cases t₀ <;> simp [Sig2.er] at eb
        rename_i ks₀ sa xa ks₀' sb xb
        obtain ⟨rfl, es, ex⟩ := ea
        obtain ⟨rfl, es', ex'⟩ := eb
        have ag := rowsOf_er he.w es' es
        have hm := lvlWitsB_rowsOf (hv.er ag)
        obtain ⟨b₁, b₂⟩ := fct_child_tl (ks' := ks₀') (ts := fun _ => .int) hm hs
        have ht' := ht
        simp only [Sig2.tl] at ht'
        rw [hgtS]; simp only [hs, ht, and_self, dite_true, hm]
        exact .fct ts rs he hv
          ((SubXWT.hgt K d es' (inst_er_eq ag es) (by omega) b₁).mono (by omega))
          ((ASubXWT.hgt K c (inst_er_eqA ag ex) ex' b₂ (by omega)).mono (by omega))
  theorem ASubXWT.hgt (K : Nat) : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXWT lvl Δ n x y →
      ∀ {x₀ y₀ : ASig2}, x₀.er = x.er → y₀.er = y.er → x₀.tl lvl ≤ K → y₀.tl lvl ≤ K →
        ASubXWT lvl Δ (hgtA lvl K x₀ y₀) x y
    | _, _, .ex ks s, .ex ks' s', .ex ts rs he hv d, .ex ksa sa, .ex ksb sb, ea, eb, hx, hy => by
        simp only [ASig2.er, ASig2.ex.injEq] at ea eb
        obtain ⟨rfl, es⟩ := ea
        obtain ⟨rfl, es'⟩ := eb
        have ag := rowsOf_er he.w es es'
        have hm := lvlWitsB_rowsOf (hv.er ag)
        have b₁ := ex_child_tl (ks := ksa) (ts := fun _ => .int) hm hy
        rw [hgtA]; simp only [hy, dite_true, hm]
        simp only [ASig2.tl] at hx
        exact .ex ts rs he hv (SubXWT.hgt K d es (inst_er_eq ag es') (by omega) b₁)
  theorem FSubXWT.hgt (K : Nat) : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXWT lvl Δ n r fs → ∀ {r₀ : Row2} {fs₀ : List (Label × Sig2)} {H : Nat},
        r₀.er = r.er → r₀.tl lvl ≤ K →
        fs₀.map (fun p => (p.1, p.2.er)) = fs.map (fun p => (p.1, p.2.er)) →
        (∀ p ∈ fs₀, p.2.tl lvl ≤ K) →
        (∀ l s₁ s₂, r₀.lookup l = some s₁ → (l, s₂) ∈ fs₀ → hgtS lvl K s₁ s₂ ≤ H) →
        FSubXWT lvl Δ H r fs
    | _, _, _, _, .nil, _, _, _, _, _, _, _, _ => .nil
    | _, _, r, _, .cons (l := l) (s₁ := s₁) (s₂ := s₂) hl h g, r₀, fs₀, H, er, hr, ef, hf, hH => by
        cases fs₀ with
        | nil => simp at ef
        | cons p fs₀ =>
          obtain ⟨l₀, c₀⟩ := p
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at ef
          obtain ⟨⟨rfl, e₂⟩, ef⟩ := ef
          have e := Row2.er_lookup r₀ l₀
          rw [er, Row2.er_lookup, hl, Option.map_some] at e
          cases hl₀ : r₀.lookup l₀ with
          | none => rw [hl₀] at e; simp at e
          | some d₀ =>
            rw [hl₀] at e
            have e₁ : d₀.er = s₁.er := (Option.some.inj e).symm
            have bd := Row2.fields_tl (lvl := lvl) r₀ _ (List.mem_of_lookup hl₀)
            simp only at bd
            exact .cons hl
              ((SubXWT.hgt K h e₁ e₂ (by omega) (hf _ List.mem_cons_self)).mono
                (hH _ _ _ hl₀ List.mem_cons_self))
              (FSubXWT.hgt K g er hr ef (fun q hq => hf q (List.mem_cons_of_mem _ hq))
                (fun l a b h₁ h₂ => hH l a b h₁ (List.mem_cons_of_mem _ h₂)))
end

end

end RowModules
