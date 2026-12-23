import RowModules.StratRowsComplete
import RowModules.SubXWKind

/-!
# Exact subtyping with levels, without kinding type witnesses (2026-12-23)

`SubXWT lvl` is `SubXW` whose row witnesses respect the kinds' levels (`WitLv`) and the
stratification `lvl` that termination uses (`LvW`; for `lvl = maxLv` it follows, `WitLv.lvW`). As for `SubXW`, a derivation's
shape depends only on the type-erased skeleton, and so do the levels (`Sig2.tl_er`). So any weak
derivation between erase-equal signatures can be given the height and the levels of a
level-respecting one (`SubXWT.reheight`).
-/

namespace RowModules

section
variable {lvl : List Kind2 → Nat}

mutual
  theorem Sig2.tl_er : ∀ s : Sig2, s.er.tl lvl = s.tl lvl
    | .val _ => rfl
    | .typ _ => rfl
    | .sig x => by simp [Sig2.er, Sig2.tl, ASig2.tl_er x]
    | .str r => by simp [Sig2.er, Sig2.tl, Row2.tl_er r]
    | .rcomp r => by simp [Sig2.er, Sig2.tl, Row2.tl_er r]
    | .fct ks s x => by simp [Sig2.er, Sig2.tl, Sig2.tl_er s, ASig2.tl_er x]
  theorem ASig2.tl_er : ∀ x : ASig2, x.er.tl lvl = x.tl lvl
    | .ex ks s => by simp [ASig2.er, ASig2.tl, Sig2.tl_er s]
  theorem Row2.tl_er : ∀ r : Row2, r.er.tl lvl = r.tl lvl
    | .nil => rfl
    | .cons _ s r => by simp [Row2.er, Row2.tl, Sig2.tl_er s, Row2.tl_er r]
    | .tail t => by simp [Row2.er, Row2.tl, Tail2.tl_er t]
  theorem Tail2.tl_er : ∀ t : Tail2, t.er.tl lvl = t.tl lvl
    | .var _ => rfl
    | .nest r => by simp [Tail2.er, Tail2.tl, Row2.tl_er r]
end

theorem LvW.er {ks : List Kind2} {rs rs' : Nat → Tail2} (h : LvW lvl ks rs)
    (e : ∀ i < ks.length, (rs' i).er = (rs i).er) : LvW lvl ks rs' := fun i hi L hk => by
  rw [← Tail2.tl_er, e i hi, Tail2.tl_er]; exact h i hi L hk

mutual
  inductive SubXWT (lvl : List Kind2 → Nat) : Ctx2 → Nat → Sig2 → Sig2 → Prop
    | val {Δ n a} : SubXWT lvl Δ (n + 1) (.val a) (.val a)
    | typ {Δ n a} : SubXWT lvl Δ (n + 1) (.typ a) (.typ a)
    | str {Δ n r r'} : r.tailLeB r' = true → FSubXWT lvl Δ n r r'.fields →
        SubXWT lvl Δ (n + 1) (.str r) (.str r')
    | rcomp {Δ n r r'} : SubXWT lvl Δ n (.str r) (.str r') → SubXWT lvl Δ n (.str r') (.str r) →
        SubXWT lvl Δ (n + 1) (.rcomp r) (.rcomp r')
    | sig {Δ n x y} : ASubXWT lvl Δ n x y → ASubXWT lvl Δ n y x → SubXWT lvl Δ (n + 1) (.sig x) (.sig y)
    | fct {Δ n ks s x ks' s' x'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsWK ks s' s ts rs (ks' ++ Δ) → LvW lvl ks rs →
        SubXWT lvl (ks' ++ Δ) n s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) →
        ASubXWT lvl (ks' ++ Δ) n (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' →
        SubXWT lvl Δ (n + 1) (.fct ks s x) (.fct ks' s' x')
  inductive ASubXWT (lvl : List Kind2 → Nat) : Ctx2 → Nat → ASig2 → ASig2 → Prop
    | ex {Δ n ks s ks' s'} (ts : Nat → Ty) (rs : Nat → Tail2) :
        ExactWitsWK ks' s s' ts rs (ks ++ Δ) → LvW lvl ks' rs →
        SubXWT lvl (ks ++ Δ) n s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) →
        ASubXWT lvl Δ (n + 1) (.ex ks s) (.ex ks' s')
  inductive FSubXWT (lvl : List Kind2 → Nat) : Ctx2 → Nat → Row2 → List (Label × Sig2) → Prop
    | nil {Δ n r} : FSubXWT lvl Δ n r []
    | cons {Δ n r l s₁ s₂ fs} : r.lookup l = some s₁ → SubXWT lvl Δ n s₁ s₂ → FSubXWT lvl Δ n r fs →
        FSubXWT lvl Δ n r ((l, s₂) :: fs)
end

mutual
  theorem SubXWT.toW : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXWT lvl Δ n a b → SubXW Δ n a b
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | _, _, _, _, .str ht g => .str ht (FSubXWT.toW g)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXWT.toW h₁) (SubXWT.toW h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXWT.toW h₁) (ASubXWT.toW h₂)
    | _, _, _, _, .fct ts rs hw _ d c => .fct ts rs hw.w (SubXWT.toW d) (ASubXWT.toW c)
  theorem ASubXWT.toW : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXWT lvl Δ n x y → ASubXW Δ n x y
    | _, _, _, _, .ex ts rs hw _ d => .ex ts rs hw.w (SubXWT.toW d)
  theorem FSubXWT.toW : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXWT lvl Δ n r fs → FSubXW Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons hl (SubXWT.toW h) (FSubXWT.toW g)
end

mutual
  theorem SubXHT.weak : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXHT lvl Δ n a b → SubXWT lvl Δ n a b
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | _, _, _, _, .str ht g => .str ht (FSubXHT.weak g)
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXHT.weak h₁) (SubXHT.weak h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXHT.weak h₁) (ASubXHT.weak h₂)
    | _, _, _, _, .fct ts rs hw hv d c => .fct ts rs ⟨hw.wits.weak, hw.lv⟩ hv (SubXHT.weak d) (ASubXHT.weak c)
  theorem ASubXHT.weak : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXHT lvl Δ n x y → ASubXWT lvl Δ n x y
    | _, _, _, _, .ex ts rs hw hv d => .ex ts rs ⟨hw.wits.weak, hw.lv⟩ hv (SubXHT.weak d)
  theorem FSubXHT.weak : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXHT lvl Δ n r fs → FSubXWT lvl Δ n r fs
    | _, _, _, _, .nil => .nil
    | _, _, _, _, .cons hl h g => .cons hl (SubXHT.weak h) (FSubXHT.weak g)
end

mutual
  theorem SubXWT.mono : ∀ {Δ : Ctx2} {n m : Nat} {a b : Sig2}, SubXWT lvl Δ n a b → n ≤ m →
      SubXWT lvl Δ m a b
    | _, _, m + 1, _, _, .val, _ => .val
    | _, _, m + 1, _, _, .typ, _ => .typ
    | _, _, m + 1, _, _, .str ht g, h => .str ht (FSubXWT.mono g (by omega))
    | _, _, m + 1, _, _, .rcomp h₁ h₂, h => .rcomp (SubXWT.mono h₁ (by omega)) (SubXWT.mono h₂ (by omega))
    | _, _, m + 1, _, _, .sig h₁ h₂, h =>
        .sig (ASubXWT.mono h₁ (by omega)) (ASubXWT.mono h₂ (by omega))
    | _, _, m + 1, _, _, .fct ts rs hw hv d c, h =>
        .fct ts rs hw hv (SubXWT.mono d (by omega)) (ASubXWT.mono c (by omega))
    | _, _, 0, _, _, .val, h | _, _, 0, _, _, .typ, h | _, _, 0, _, _, .str _ _, h
    | _, _, 0, _, _, .rcomp _ _, h | _, _, 0, _, _, .sig _ _, h
    | _, _, 0, _, _, .fct _ _ _ _ _ _, h => by omega
  theorem ASubXWT.mono : ∀ {Δ : Ctx2} {n m : Nat} {x y : ASig2}, ASubXWT lvl Δ n x y → n ≤ m →
      ASubXWT lvl Δ m x y
    | _, _, m + 1, _, _, .ex ts rs hw hv d, h => .ex ts rs hw hv (SubXWT.mono d (by omega))
    | _, _, 0, _, _, .ex _ _ _ _ _, h => by omega
  theorem FSubXWT.mono : ∀ {Δ : Ctx2} {n m : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXWT lvl Δ n r fs → n ≤ m → FSubXWT lvl Δ m r fs
    | _, _, _, _, _, .nil, _ => .nil
    | _, _, _, _, _, .cons hl h g, hle => .cons hl (SubXWT.mono h hle) (FSubXWT.mono g hle)
end

mutual
  /-- **Heights depend only on the skeleton**: a derivation between erase-equal signatures can be
  given the height of another, and its levels. -/
  theorem SubXWT.reheight : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXWT lvl Δ n a b →
      ∀ {m : Nat} {a' b' : Sig2}, SubXW Δ m a' b' → a'.er = a.er → b'.er = b.er → SubXWT lvl Δ n a' b'
    | _, _, _, _, .val, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea
        exact .val
    | _, _, _, _, .typ, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea
        exact .typ
    | _, _, .str r, .str r', .str _ g, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea eb
        rename_i r₂ r₂' _ ht' g'
        exact .str ht' (FSubXWT.reheight g g' ea (fields_er_eq eb))
    | _, _, .rcomp r, .rcomp r', .rcomp h₁ h₂, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea eb
        rename_i r₂ r₂' _ h₁' h₂'
        exact .rcomp (SubXWT.reheight h₁ h₁' (by simp [Sig2.er, ea]) (by simp [Sig2.er, eb]))
          (SubXWT.reheight h₂ h₂' (by simp [Sig2.er, eb]) (by simp [Sig2.er, ea]))
    | _, _, .sig x, .sig y, .sig h₁ h₂, _, _, _, d', ea, eb => by
        cases d' with
        | sig h₁' h₂' =>
          simp only [Sig2.er, Sig2.sig.injEq] at ea eb
          exact .sig (ASubXWT.reheight h₁ h₁' ea eb) (ASubXWT.reheight h₂ h₂' eb ea)
        | val => simp [Sig2.er] at ea
        | typ => simp [Sig2.er] at ea
        | str _ _ => simp [Sig2.er] at ea
        | rcomp _ _ => simp [Sig2.er] at ea
        | fct _ _ _ _ _ => simp [Sig2.er] at ea
    | _, _, .fct ks s x, .fct ks' s' x', .fct ts rs he hv d c, _, _, _, d', ea, eb => by
        cases d' <;> simp [Sig2.er] at ea eb
        rename_i ks₂ s₂ x₂ ks₂' s₂' x₂' _ ts₂ rs₂ he₂ d₂ c₂
        obtain ⟨rfl, es, ex⟩ := ea
        obtain ⟨rfl, es', ex'⟩ := eb
        have ag := ExactWitsW.er_agree he.w he₂ es' es
        exact .fct ts₂ rs₂ ⟨he₂, he.lv.er ag⟩ (hv.er ag) (SubXWT.reheight d d₂ es' (inst_er_eq ag es))
          (ASubXWT.reheight c c₂ (inst_er_eqA ag ex) ex')
  theorem ASubXWT.reheight : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXWT lvl Δ n x y →
      ∀ {m : Nat} {x' y' : ASig2}, ASubXW Δ m x' y' → x'.er = x.er → y'.er = y.er →
        ASubXWT lvl Δ n x' y'
    | _, _, .ex ks s, .ex ks' s', .ex ts rs he hv d, _, _, _, d', ea, eb => by
        cases d'
        rename_i ks₂ s₂ ks₂' s₂' _ ts₂ rs₂ he₂ d₂
        simp [ASig2.er] at ea eb
        obtain ⟨rfl, es⟩ := ea
        obtain ⟨rfl, es'⟩ := eb
        have ag := ExactWitsW.er_agree he.w he₂ es es'
        exact .ex ts₂ rs₂ ⟨he₂, he.lv.er ag⟩ (hv.er ag) (SubXWT.reheight d d₂ es (inst_er_eq ag es'))
  theorem FSubXWT.reheight : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXWT lvl Δ n r fs → ∀ {m : Nat} {r' : Row2} {fs' : List (Label × Sig2)}, FSubXW Δ m r' fs' →
        r'.er = r.er → fs'.map (fun p => (p.1, p.2.er)) = fs.map (fun p => (p.1, p.2.er)) →
        FSubXWT lvl Δ n r' fs'
    | _, _, _, _, .nil, _, _, _, d', _, ef => by
        cases d' with
        | nil => exact .nil
        | cons => simp at ef
    | _, _, r, _, .cons (l := l) (s₁ := s₁) hl h g, _, r', _, d', er, ef =>
        match d', ef with
        | .nil, ef => by simp at ef
        | .cons (l := l₂) (s₁ := s₁') hl' h' g', ef₀ => by
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at ef₀
          obtain ⟨⟨el, e₂⟩, ef₂⟩ := ef₀
          subst el
          have e₁ : s₁'.er = s₁.er := by
            have := Row2.er_lookup r' l₂
            rw [er, Row2.er_lookup, hl, hl'] at this
            exact (Option.some.inj this).symm
          exact .cons hl' (SubXWT.reheight h h' e₁ e₂) (FSubXWT.reheight g g' er ef₂)
end

theorem FSubXWT.find {Δ : Ctx2} {n : Nat} {r : Row2} : ∀ {fs : List (Label × Sig2)},
    FSubXWT lvl Δ n r fs → ∀ {l : Label} {t : Sig2}, (l, t) ∈ fs →
      ∃ s, r.lookup l = some s ∧ SubXWT lvl Δ n s t
  | _, .nil, _, _, h => by simp at h
  | _, .cons hl h g, l, t, hm => by
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact ⟨_, hl, h⟩
      · exact FSubXWT.find g hm

/-! ## Kind-cleaning -/

mutual
  /-- **Cleaning a `SubXWT` derivation gives a `SubXH` derivation** of the cleaned signatures. -/
  theorem SubXWT.kcH : ∀ {Δ : Ctx2} {n : Nat} {a b : Sig2}, SubXWT lvl Δ n a b →
      SubXH Δ n (a.kc Δ) (b.kc Δ)
    | _, _, _, _, .val => .val
    | _, _, _, _, .typ => .typ
    | Δ, _, .str r, .str r', .str ht g => by
        have g' := FSubXWT.kcH g
        rw [← Row2.kc_fields] at g'
        exact .str (by rw [Row2.kc_tailLeB]; exact ht) g'
    | _, _, _, _, .rcomp h₁ h₂ => .rcomp (SubXWT.kcH h₁) (SubXWT.kcH h₂)
    | _, _, _, _, .sig h₁ h₂ => .sig (ASubXWT.kcH h₁) (ASubXWT.kcH h₂)
    | Δ, _, .fct ks s x, .fct ks' s' x', .fct ts rs he _ d c => by
        have hK := kcSub_inst (Δ := Δ) (ks' := ks') (rs := rs) he.w.int
        have d' := SubXWT.kcH d
        have c' := ASubXWT.kcH c
        rw [Sig2.kc_subst hK] at d'
        rw [ASig2.kc_subst hK] at c'
        exact .fct _ _ ⟨he.w.kc (ks ++ Δ), he.lv.kc⟩ d' c'
  theorem ASubXWT.kcH : ∀ {Δ : Ctx2} {n : Nat} {x y : ASig2}, ASubXWT lvl Δ n x y →
      ASubXH Δ n (x.kc Δ) (y.kc Δ)
    | Δ, _, .ex ks s, .ex ks' s', .ex ts rs he _ d => by
        have hK := kcSub_inst (Δ := Δ) (ks' := ks) (rs := rs) he.w.int
        have d' := SubXWT.kcH d
        rw [Sig2.kc_subst hK] at d'
        exact .ex _ _ ⟨he.w.kc (ks' ++ Δ), he.lv.kc⟩ d'
  theorem FSubXWT.kcH : ∀ {Δ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXWT lvl Δ n r fs → FSubXH Δ n (r.kc Δ) (fs.map fun p => (p.1, p.2.kc Δ))
    | _, _, _, _, .nil => .nil
    | Δ, _, r, _, .cons hl h g =>
        .cons (by rw [Row2.kc_lookup, hl]; rfl) (SubXWT.kcH h) (FSubXWT.kcH g)
end

/-- **W**: a `SubXWT` derivation between well-kinded signatures gives a `SubXH` one. -/
theorem SubXWT.toH {Δ : Ctx2} {n : Nat} {a b : Sig2} (h : SubXWT lvl Δ n a b) (ha : a.WK Δ)
    (hb : b.WK Δ) : SubXH Δ n a b := by
  have := SubXWT.kcH h
  rwa [Sig2.kc_of_WK ha, Sig2.kc_of_WK hb] at this

theorem ASubXWT.toH {Δ : Ctx2} {n : Nat} {x y : ASig2} (h : ASubXWT lvl Δ n x y) (hx : x.WK Δ)
    (hy : y.WK Δ) : ASubXH Δ n x y := by
  have := ASubXWT.kcH h
  rwa [ASig2.kc_of_WK hx, ASig2.kc_of_WK hy] at this

end

end RowModules
