import RowModules.Decl2Complete

/-!
# The checker is complete on the rooted fragment (M1.3, step 3b, rooted part)

User decision (2026-12-17): prove step 3b's two statements where every type parameter is rooted
(F-ing's condition), so the checker's exact witnesses (`wits`, found by lookup) always work and
the matcher is never needed. The unrooted extension's matcher path stays a hypothesis.

A signature is *rooted* (`Sig2.Rt`) when at every level the type binders of each functor are
found at a `type` component of its domain, and those of each `∃` at a `type` component of its
body (`TyRooted`, by lookup).
-/

namespace RowModules

/-- Each type binder among `ks` is named by a `type` component of `s`, found by lookup. -/
def TyRooted (ks : List Kind2) (s : Sig2) : Prop :=
  ∀ i (hi : i < ks.length), ks[i] = .ty → ∃ p, s.lookupPath p = some (.typ (.var i))

mutual
  /-- Rooted at every level. -/
  def Sig2.Rt : Sig2 → Prop
    | .val _ => True
    | .typ _ => True
    | .sig x => x.Rt
    | .str r => r.Rt
    | .rcomp r => r.Rt
    | .fct ks s x => TyRooted ks s ∧ s.Rt ∧ x.Rt
  def ASig2.Rt : ASig2 → Prop
    | .ex ks s => TyRooted ks s ∧ s.Rt
  def Row2.Rt : Row2 → Prop
    | .nil => True
    | .cons _ s r => s.Rt ∧ r.Rt
    | .tail t => t.Rt
  def Tail2.Rt : Tail2 → Prop
    | .var _ => True
    | .nest r => r.Rt
end

/-! ## Lookup under substitution -/

theorem Row2.lookup_subst (σ : Subst2) {l : Label} {c : Sig2} :
    ∀ {r : Row2}, r.lookup l = some c → (r.subst σ).lookup l = some (c.subst σ)
  | .nil, h => by simp [Row2.lookup, Row2.fields] at h
  | .cons k c' rest, h => by
      by_cases hk : l = k
      · subst hk
        simp only [Row2.lookup, Row2.fields, List.lookup_cons, beq_self_eq_true, ite_true,
          Option.some.injEq] at h
        subst h
        simp [Row2.subst, Row2.lookup, Row2.fields, List.lookup_cons]
      · have hne : (l == k) = false := by simpa using hk
        have h' : rest.lookup l = some c := by
          simpa [Row2.lookup, Row2.fields, List.lookup_cons, hne] using h
        have := Row2.lookup_subst σ h'
        simpa [Row2.lookup, Row2.fields, Row2.subst, List.lookup_cons, hne] using this
  | .tail (.var _), h => by simp [Row2.lookup, Row2.fields, Tail2.fields] at h
  | .tail (.nest r), h => by
      have h' : r.lookup l = some c := h
      have := Row2.lookup_subst σ h'
      exact this

theorem Sig2.lookupPath_subst (σ : Subst2) :
    ∀ (p : List Label) {s u : Sig2}, s.lookupPath p = some u →
      (s.subst σ).lookupPath p = some (u.subst σ)
  | [], s, u, h => by simp only [Sig2.lookupPath, Option.some.injEq] at h ⊢; rw [h]
  | l :: p, .str r, u, h => by
      simp only [Sig2.lookupPath] at h
      split at h
      · rename_i c hc
        simp only [Sig2.subst, Sig2.lookupPath, Row2.lookup_subst σ hc]
        exact Sig2.lookupPath_subst σ p h
      · cases h
  | _ :: _, .val _, _, h | _ :: _, .typ _, _, h | _ :: _, .sig _, _, h
  | _ :: _, .rcomp _, _, h | _ :: _, .fct _ _ _, _, h => by simp [Sig2.lookupPath] at h

theorem TyRooted.subst {ks : List Kind2} {s : Sig2} (h : TyRooted ks s) (σ : Subst2)
    (hσ : ∀ i, i < ks.length → σ.ty i = .var i) : TyRooted ks (s.subst σ) := by
  intro i hi hk
  obtain ⟨p, hp⟩ := h i hi hk
  refine ⟨p, ?_⟩
  have := Sig2.lookupPath_subst σ p hp
  simp only [Sig2.subst, Ty.subst, hσ i hi] at this
  exact this

/-! ## Rootedness under renaming and substitution -/

mutual
  theorem Sig2.Rt_rename (f : Nat → Nat) : ∀ s : Sig2, s.Rt → (s.rename f).Rt
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .sig x, h => ASig2.Rt_rename f x h
    | .str r, h => Row2.Rt_rename f r h
    | .rcomp r, h => Row2.Rt_rename f r h
    | .fct ks s x, ⟨hr, hs, hx⟩ => by
        refine ⟨?_, Sig2.Rt_rename _ s hs, ASig2.Rt_rename _ x hx⟩
        rw [Sig2.rename_eq_subst]
        exact hr.subst _ (fun i hi => by simp [Subst2.ofRen, Ren.lift, hi])
  theorem ASig2.Rt_rename (f : Nat → Nat) : ∀ x : ASig2, x.Rt → (x.rename f).Rt
    | .ex ks s, ⟨hr, hs⟩ => by
        refine ⟨?_, Sig2.Rt_rename _ s hs⟩
        rw [Sig2.rename_eq_subst]
        exact hr.subst _ (fun i hi => by simp [Subst2.ofRen, Ren.lift, hi])
  theorem Row2.Rt_rename (f : Nat → Nat) : ∀ r : Row2, r.Rt → (r.rename f).Rt
    | .nil, _ => trivial
    | .cons _ s r, ⟨h₁, h₂⟩ => ⟨Sig2.Rt_rename f s h₁, Row2.Rt_rename f r h₂⟩
    | .tail t, h => Tail2.Rt_rename f t h
  theorem Tail2.Rt_rename (f : Nat → Nat) : ∀ t : Tail2, t.Rt → (t.rename f).Rt
    | .var _, _ => trivial
    | .nest r, h => Row2.Rt_rename f r h
end

/-- Every row a substitution puts in is rooted. -/
def Subst2.RowsRt (σ : Subst2) : Prop := ∀ j, (σ.row j).Rt

theorem Subst2.RowsRt.lift {σ : Subst2} (h : σ.RowsRt) (k : Nat) : (σ.lift k).RowsRt := by
  intro j
  simp only [Subst2.lift]
  split
  · trivial
  · exact Tail2.Rt_rename _ _ (h _)

mutual
  theorem Sig2.Rt_subst {σ : Subst2} (hσ : σ.RowsRt) : ∀ s : Sig2, s.Rt → (s.subst σ).Rt
    | .val _, _ => trivial
    | .typ _, _ => trivial
    | .sig x, h => ASig2.Rt_subst hσ x h
    | .str r, h => Row2.Rt_subst hσ r h
    | .rcomp r, h => Row2.Rt_subst hσ r h
    | .fct ks s x, ⟨hr, hs, hx⟩ =>
        ⟨hr.subst _ (fun i hi => by simp [Subst2.lift, Subst.lift, hi]),
          Sig2.Rt_subst (hσ.lift _) s hs, ASig2.Rt_subst (hσ.lift _) x hx⟩
  theorem ASig2.Rt_subst {σ : Subst2} (hσ : σ.RowsRt) : ∀ x : ASig2, x.Rt → (x.subst σ).Rt
    | .ex ks s, ⟨hr, hs⟩ =>
        ⟨hr.subst _ (fun i hi => by simp [Subst2.lift, Subst.lift, hi]),
          Sig2.Rt_subst (hσ.lift _) s hs⟩
  theorem Row2.Rt_subst {σ : Subst2} (hσ : σ.RowsRt) : ∀ r : Row2, r.Rt → (r.subst σ).Rt
    | .nil, _ => trivial
    | .cons _ s r, ⟨h₁, h₂⟩ => ⟨Sig2.Rt_subst hσ s h₁, Row2.Rt_subst hσ r h₂⟩
    | .tail t, h => Tail2.Rt_subst hσ t h
  theorem Tail2.Rt_subst {σ : Subst2} (hσ : σ.RowsRt) : ∀ t : Tail2, t.Rt → (t.subst σ).Rt
    | .var j, _ => hσ j
    | .nest r, h => Row2.Rt_subst hσ r h
end

/-! ## Rooted subterms -/

theorem Row2.Rt_of_mem : ∀ {r : Row2} {l : Label} {c : Sig2}, r.Rt → (l, c) ∈ r.fields → c.Rt
  | .nil, _, _, _, hm => by simp [Row2.fields] at hm
  | .cons _ s r, _, _, ⟨h₁, h₂⟩, hm => by
      simp only [Row2.fields, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨-, rfl⟩ | hm
      · exact h₁
      · exact Row2.Rt_of_mem h₂ hm
  | .tail (.var _), _, _, _, hm => by simp [Row2.fields, Tail2.fields] at hm
  | .tail (.nest r), _, _, h, hm => Row2.Rt_of_mem (r := r) h (by simpa [Row2.fields, Tail2.fields] using hm)

theorem Sig2.lookupPath_Rt : ∀ (p : List Label) {s u : Sig2}, s.Rt → s.lookupPath p = some u → u.Rt
  | [], s, u, h, hl => by simp only [Sig2.lookupPath, Option.some.injEq] at hl; subst hl; exact h
  | l :: p, .str r, u, h, hl => by
      simp only [Sig2.lookupPath] at hl
      split at hl
      · rename_i c hc
        exact Sig2.lookupPath_Rt p (Row2.Rt_of_mem h (List.mem_of_lookup hc)) hl
      · cases hl
  | _ :: _, .val _, _, _, hl | _ :: _, .typ _, _, _, hl | _ :: _, .sig _, _, _, hl
  | _ :: _, .rcomp _, _, _, hl | _ :: _, .fct _ _ _, _, _, hl => by simp [Sig2.lookupPath] at hl

theorem Row2.Rt_ofFlat : ∀ (fs : List (Label × Sig2)) (t : Option Nat),
    (∀ p ∈ fs, p.2.Rt) → (Row2.ofFlat fs t).Rt
  | [], none, _ => trivial
  | [], some _, _ => trivial
  | (l, c) :: fs, t, h => ⟨h (l, c) (by simp), Row2.Rt_ofFlat fs t (fun p hp => h p (by simp [hp]))⟩

theorem Row2.Rt_fields {r : Row2} (h : r.Rt) : ∀ p ∈ r.fields, p.2.Rt :=
  fun _ hp => Row2.Rt_of_mem h hp

theorem rowWit_Rt {src tgt : Sig2} {j : Nat} {w : Tail2} (h : rowWit src tgt j = some w)
    (hs : src.Rt) : w.Rt := by
  simp only [rowWit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, -, st, -, ss, hss, h⟩ := h
  have hr := Sig2.lookupPath_Rt p hs hss
  split at h <;> (try cases h) <;>
  · rename_i rt rs₀ _ _
    simp only [Row2.rem] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact Row2.Rt_ofFlat _ _ (fun q hq => Row2.Rt_fields hr q (List.mem_filter.mp hq).1)
    · cases h

/-! ## Roots and lookups -/

/-- A path of a row's `pathsWhere` goes through one of its fields. -/
theorem Row2.mem_pathsWhere_inv {P : Sig2 → Bool} : ∀ (r : Row2) (p : List Label),
    p ∈ r.pathsWhere P → ∃ l q c, p = l :: q ∧ (l, c) ∈ r.fields ∧ q ∈ c.pathsWhere P
  | .nil, _, hp => by simp [Row2.pathsWhere] at hp
  | .cons l s r, p, hp => by
      simp only [Row2.pathsWhere, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | hp
      · exact ⟨l, q, s, rfl, by simp [Row2.fields], hq⟩
      · obtain ⟨l', q, c, rfl, hm, hq⟩ := Row2.mem_pathsWhere_inv r p hp
        exact ⟨l', q, c, rfl, by simp [Row2.fields, hm], hq⟩
  | .tail (.var _), _, hp => by simp [Row2.pathsWhere, Tail2.pathsWhere] at hp
  | .tail (.nest r), p, hp => by
      obtain ⟨l', q, c, rfl, hm, hq⟩ := Row2.mem_pathsWhere_inv r p hp
      exact ⟨l', q, c, rfl, by simpa [Row2.fields, Tail2.fields] using hm, hq⟩

theorem Sig2.mem_pathsWhere_nil {P : Sig2 → Bool} {t : Sig2} (h : [] ∈ t.pathsWhere P) :
    P t = true := by
  cases t with
  | str r =>
      simp only [Sig2.pathsWhere, List.mem_append] at h
      rcases h with h | h
      · split at h
        · assumption
        · simp at h
      · obtain ⟨_, _, _, e, _⟩ := Row2.mem_pathsWhere_inv r [] h; cases e
  | _ =>
      simp only [Sig2.pathsWhere] at h
      split at h
      · assumption
      · simp at h

/-- On a well-formed signature, a path `pathsWhere` enumerates is found by lookup. -/
theorem Sig2.lookup_of_pathsWhere {Γ : Ctx2} {P : Sig2 → Bool} : ∀ (p : List Label) (t : Sig2),
    t.WF Γ → p ∈ t.pathsWhere P → ∃ u, t.lookupPath p = some u ∧ P u = true
  | [], t, _, hp => ⟨t, rfl, Sig2.mem_pathsWhere_nil hp⟩
  | l :: q, .str r, hw, hp => by
      simp only [Sig2.pathsWhere, List.mem_append] at hp
      rcases hp with hp | hp
      · split at hp <;> simp at hp
      · obtain ⟨l', q', c, e, hm, hq⟩ := Row2.mem_pathsWhere_inv r _ hp
        simp only [List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨u, hu, hPu⟩ := Sig2.lookup_of_pathsWhere q c (Row2.WF_of_mem hw.2.2 hm) hq
        exact ⟨u, by simp [Sig2.lookupPath, Row2.lookup_of_mem hw.1.1 hm, hu], hPu⟩
  | _ :: _, .val _, _, hp | _ :: _, .typ _, _, hp | _ :: _, .sig _, _, hp
  | _ :: _, .rcomp _, _, hp | _ :: _, .fct _ _ _, _, hp => by
      simp only [Sig2.pathsWhere] at hp
      split at hp <;> simp at hp

theorem Sig2.typeRoot_lookup {Γ : Ctx2} {t : Sig2} {i : Nat} {p : List Label} (hw : t.WF Γ)
    (h : t.typeRoot i = some p) : t.lookupPath p = some (.typ (.var i)) := by
  obtain ⟨u, hu, hP⟩ := Sig2.lookup_of_pathsWhere p t hw (pathMin_mem h)
  rw [hu]
  cases u with
  | typ τ =>
      cases τ with
      | var i' => simp [Sig2.isTypVar] at hP; rw [hP]
      | _ => simp [Sig2.isTypVar] at hP
  | _ => simp [Sig2.isTypVar] at hP

theorem Sig2.typeRoot_isSome {t : Sig2} {i : Nat} {p : List Label}
    (h : t.lookupPath p = some (.typ (.var i))) : (t.typeRoot i).isSome := by
  have hm := Sig2.mem_pathsWhere (P := Sig2.isTypVar i) p t _ h (by simp [Sig2.isTypVar])
  unfold Sig2.typeRoot
  generalize t.pathsWhere (Sig2.isTypVar i) = ps at hm
  cases ps with
  | nil => simp at hm
  | cons _ _ => simp [pathMin]

/-! ## Exact subtyping along a path -/

theorem SubXH.path {Δ : Ctx2} : ∀ (p : List Label) {n : Nat} {s t u : Sig2}, SubXH Δ n s t →
    t.lookupPath p = some u → ∃ n' u', s.lookupPath p = some u' ∧ SubXH Δ n' u' u
  | [], n, s, t, u, h, hl => by
      simp only [Sig2.lookupPath, Option.some.injEq] at hl; subst hl
      exact ⟨n, s, rfl, h⟩
  | l :: p, n, s, .str r', u, h, hl => by
      simp only [Sig2.lookupPath] at hl
      split at hl
      · rename_i c hc
        cases h with
        | str ht g =>
            rename_i r _
            obtain ⟨s₁, hs₁, hsub⟩ := FSubXH.find g (List.mem_of_lookup hc)
            obtain ⟨n', u', hu', hsu⟩ := SubXH.path p hsub hl
            exact ⟨n', u', by simp [Sig2.lookupPath, hs₁, hu'], hsu⟩
      · cases hl
  | _ :: _, _, _, .val _, _, _, hl | _ :: _, _, _, .typ _, _, _, hl
  | _ :: _, _, _, .sig _, _, _, hl | _ :: _, _, _, .rcomp _, _, _, hl
  | _ :: _, _, _, .fct _ _ _, _, _, hl => by simp [Sig2.lookupPath] at hl

/-! ## The exact witnesses agree with a derivation's -/

theorem List.mapM_isSome_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → (l.mapM f).isSome
  | [], _ => by simp
  | a :: l, h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
        (List.mapM_isSome_of (l := l) (fun x hx => h x (by simp [hx])))
      simp [List.mapM_cons, hb, hbs]

theorem wits_isSome {ks : List Kind2} {src tgt : Sig2}
    (h₁ : ∀ i (hi : i < ks.length), ks[i] = .ty → (tyWit src tgt i).isSome)
    (h₂ : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rowWit src tgt i).isSome) :
    (wits ks src tgt).isSome := by
  unfold wits
  simp only [Option.bind_eq_bind]
  apply Option.isSome_iff_exists.mpr
  refine ⟨_, Option.bind_eq_some_iff.mpr ⟨_, (Option.some_get ?A).symm,
    Option.bind_eq_some_iff.mpr ⟨_, (Option.some_get ?B).symm, rfl⟩⟩⟩
  · refine List.mapM_isSome_of (fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [List.getElem?_eq_getElem hi']
    cases hk : ks[i] with
    | ty => exact h₁ i hi' hk
    | row L => rfl
  · refine List.mapM_isSome_of (fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [List.getElem?_eq_getElem hi']
    cases hk : ks[i] with
    | ty => rfl
    | row L => exact h₂ i hi' L hk

/-- Under exact subtyping into an instance of a rooted, well-formed target, the lookup witness
of a type binder is the instance's. -/
theorem tyWit_exact {Γt Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {n m : Nat} (hw : tgt.WF Γt) (hr : TyRooted ks tgt)
    (hsub : SubXH Δ n src (tgt.subst (Subst2.inst ks.length m ts rs))) {i : Nat}
    (hi : i < ks.length) (hk : ks[i] = .ty) : tyWit src tgt i = some (ts i) := by
  obtain ⟨p₀, hp₀⟩ := hr i hi hk
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (Sig2.typeRoot_isSome hp₀)
  have hl := Sig2.typeRoot_lookup hw hp
  have hl' := Sig2.lookupPath_subst (Subst2.inst ks.length m ts rs) p hl
  simp only [Sig2.subst, Ty.subst, Subst2.inst, hi, ite_true] at hl'
  obtain ⟨n', u', hu', hsu⟩ := SubXH.path p hsub hl'
  have e : u' = .typ (ts i) := by cases hsu; rfl
  subst e
  simp only [tyWit, hp, hu']

/-- **The checker's exact witnesses exist and agree with a derivation's** on every binder of
its kind. -/
theorem wits_agree {Γt Δ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} {n m : Nat} (hw : tgt.WF Γt) (hr : TyRooted ks tgt)
    (hex : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit src tgt i = some (rs i))
    (hsub : SubXH Δ n src (tgt.subst (Subst2.inst ks.length m ts rs))) :
    ∃ ts₀ rs₀, wits ks src tgt = some (ts₀, rs₀) ∧
      (∀ i (hi : i < ks.length), ks[i] = .ty → ts₀ i = ts i) ∧
      (∀ i (hi : i < ks.length) L, ks[i] = .row L → rs₀ i = rs i) := by
  obtain ⟨⟨ts₀, rs₀⟩, h⟩ := Option.isSome_iff_exists.mp (wits_isSome (src := src) (tgt := tgt)
    (fun i hi hk => by rw [tyWit_exact hw hr hsub hi hk]; rfl)
    (fun i hi L hk => by rw [hex i hi L hk]; rfl))
  refine ⟨ts₀, rs₀, h, fun i hi hk => ?_, fun i hi L hk => ?_⟩
  · have := wits_tys h i hi hk
    rw [tyWit_exact hw hr hsub hi hk] at this
    exact (Option.some.inj this).symm
  · have := wits_rows h i hi L hk
    rw [hex i hi L hk] at this
    exact (Option.some.inj this).symm

/-- Witnesses agreeing on every binder of its kind give the same instance of a well-kinded
signature. -/
theorem inst_agree {Γ : Ctx2} {ks : List Kind2} {m : Nat} {ts ts' : Nat → Ty}
    {rs rs' : Nat → Tail2}
    (ht : ∀ i (hi : i < ks.length), ks[i] = .ty → ts' i = ts i)
    (hr : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rs' i = rs i) :
    (∀ s : Sig2, s.WK (ks ++ Γ) →
      s.subst (Subst2.inst ks.length m ts' rs') = s.subst (Subst2.inst ks.length m ts rs)) ∧
    (∀ x : ASig2, x.WK (ks ++ Γ) →
      x.subst (Subst2.inst ks.length m ts' rs') = x.subst (Subst2.inst ks.length m ts rs)) := by
  have hty : ∀ i, (ks ++ Γ)[i]? = some .ty →
      (Subst2.inst ks.length m ts' rs').ty i = (Subst2.inst ks.length m ts rs).ty i := by
    intro i hi
    simp only [Subst2.inst]
    split
    · rename_i hlt
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at hi
      exact ht i hlt hi
    · rfl
  have hrow : ∀ i L, (ks ++ Γ)[i]? = some (.row L) →
      (Subst2.inst ks.length m ts' rs').row i = (Subst2.inst ks.length m ts rs).row i := by
    intro i L hi
    simp only [Subst2.inst]
    split
    · rename_i hlt
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at hi
      exact hr i hlt L hi
    · rfl
  refine ⟨fun s hs => ?_, fun x hx => ?_⟩
  · have := Sig2.WK_fv s hs
    exact Sig2.subst_ext_fv s (fun i h => hty i (this.1 i h))
      (fun i h => by obtain ⟨L, hL⟩ := this.2 i h; exact hrow i L hL)
  · have := ASig2.WK_fv x hx
    exact ASig2.subst_ext_fv x (fun i h => hty i (this.1 i h))
      (fun i h => by obtain ⟨L, hL⟩ := this.2 i h; exact hrow i L hL)

/-! ## Instantiating with exact witnesses -/

/-- Exact witnesses for binders `ks` (under Δ = ks' ++ Γ) give a substitution that keeps
signatures well-kinded, well-formed and rooted. -/
theorem ExactWits.inst {Γ : Ctx2} {ks ks' : List Kind2} {src tgt : Sig2} {ts : Nat → Ty}
    {rs : Nat → Tail2} (he : ExactWits (ks' ++ Γ) ks src tgt ts rs) (hk : src.WK (ks' ++ Γ))
    (hw : src.WF (ks' ++ Γ)) (hr : src.Rt) :
    (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ) ∧
      (Subst2.inst ks.length ks'.length ts rs).RowsRt := by
  have hrow : ∀ i (hi : i < ks.length) L, ks[i] = .row L →
      rowWit src tgt i = some (rs i) := fun i hi L hk => by
    have := he i hi; rw [hk] at this; exact this.1
  refine ⟨Subst2.inst_okL
    (witWKB_of (fun i hi hk => by have := he i hi; rw [hk] at this; exact this.1)
      (fun i hi L hkd => (rowWit_ok (hrow i hi L hkd) hk hw).1))
    he.fits
    (fun i hi L hkd => (rowWit_ok (hrow i hi L hkd) hk hw).2), fun j => ?_⟩
  simp only [Subst2.inst]
  split
  · rename_i hj
    cases hkd : ks[j] with
    | ty => have := he j hj; rw [hkd] at this; rw [this.2]; trivial
    | row L => exact rowWit_Rt (hrow j hj L hkd) hr
  · trivial

/-! ## The checker, by induction on exact derivations -/

theorem fields_ok {Γ : Ctx2} {r : Row2} (hk : (Sig2.str r).WK Γ) (hw : (Sig2.str r).WF Γ)
    (hr : (Sig2.str r).Rt) : ∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt :=
  fun p hp => ⟨((Row2.WK_iff r Γ).mp hk).1 p hp, Row2.WF_of_fields hw.2.2 p hp,
    Row2.Rt_fields hr p hp⟩

theorem fields_ok' {Γ : Ctx2} {r : Row2} (hk : (Sig2.rcomp r).WK Γ) (hw : (Sig2.rcomp r).WF Γ)
    (hr : (Sig2.rcomp r).Rt) : (Sig2.str r).WK Γ ∧ (Sig2.str r).WF Γ ∧ (Sig2.str r).Rt :=
  ⟨hk, hw, hr⟩

/-- `recA` accepts when every field of the target is found, by lookup, above a subtype. -/
theorem recA_of {sv : Solver} {Γ : Ctx2} {r r' : Row2} {f : Nat} (ht : r.tailLeB r' = true)
    (key : ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subA sv f Γ s₁ p.2 = true) :
    recA sv f Γ r r' = true := by
  simp only [recA, ht, Bool.true_and, List.all_eq_true]
  rintro ⟨⟨l, s₂⟩, hm⟩ -
  obtain ⟨s₁, hl, hs⟩ := key (l, s₂) hm
  simp only [hl, hs]

mutual
  theorem subA_rooted (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {s t : Sig2}, SubXH Γ n s t →
      s.WK Γ → s.WF Γ → s.Rt → t.WK Γ → t.WF Γ → t.Rt →
      ∀ f, n ≤ f → subA sv f Γ s t = true
    | _, _, _, _, .val, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subA]
    | _, _, _, _, .typ, _, _, _, _, _, _, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        simp [subA]
    | Γ, _, .str r, .str r', .str (n := n) ht g, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have hrec := recA_of ht (fsub_rooted sv g (fields_ok sk sw sr) (fields_ok tk tw tr) f' (by omega))
        simp only [subA]
        split <;> first | rfl | exact hrec
    | Γ, _, .rcomp r, .rcomp r', .rcomp (n := n) h₁ h₂, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        cases h₁ with
        | str ht₁ g₁ =>
          cases h₂ with
          | str ht₂ g₂ =>
            have a := recA_of ht₁ (fsub_rooted sv g₁ (fields_ok sk sw sr) (fields_ok tk tw tr) f' (by omega))
            have b := recA_of ht₂ (fsub_rooted sv g₂ (fields_ok tk tw tr) (fields_ok sk sw sr) f' (by omega))
            simp only [subA]
            split
            · rfl
            · simp [a, b]
    | Γ, _, .sig x, .sig y, .sig (n := n) h₁ h₂, sk, sw, sr, tk, tw, tr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        have a := asubA_rooted sv h₁ sk sw sr tk tw tr f' (by omega)
        have b := asubA_rooted sv h₂ tk tw tr sk sw sr f' (by omega)
        simp only [subA]
        split
        · rfl
        · simp [a, b]
    | Γ, _, .fct ks s₀ x, .fct ks' s' x', .fct (n := n) ts rs he d c, sk, sw, sr, tk, tw, tr, f,
        hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨hok, hrt⟩ := ExactWits.inst he.wits tk.1 tw.2.1 tr.2.1
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks ++ Γ) sw.2.1 sr.1
          (fun i hi L hkd => by have := he.wits i hi; rw [hkd] at this; exact this.1) d
        obtain ⟨e₁, e₂⟩ := inst_agree (Γ := Γ) (m := ks'.length) hts hrs
        have hs₀k := Sig2.WK_subst hok s₀ sk.1
        have hs₀w := Sig2.WF_subst hok s₀ sk.1 sw.2.1
        have hs₀r := Sig2.Rt_subst hrt s₀ sr.2.1
        have hxk := ASig2.WK_subst hok x sk.2
        have hxw := ASig2.WF_subst hok x sk.2 sw.2.2
        have hxr := ASig2.Rt_subst hrt x sr.2.2
        have a := subA_rooted sv d tk.1 tw.2.1 tr.2.1 hs₀k hs₀w hs₀r f' (by omega)
        have b := asubA_rooted sv c hxk hxw hxr tk.2 tw.2.2 tr.2.2 f' (by omega)
        have hfit : witFitsB (ks' ++ Γ) ks rs₀ = true := by
          refine witFitsB_complete (fun i hi L hkd => ?_)
          rw [hrs i hi L hkd]; exact he.fits i hi L hkd
        rw [← e₁ s₀ sk.1] at a
        rw [← e₂ x sk.2] at b
        simp only [subA]
        split
        · rfl
        · simp [hwits, hfit, a, b]
  theorem asubA_rooted (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {x y : ASig2}, ASubXH Γ n x y →
      x.WK Γ → x.WF Γ → x.Rt → y.WK Γ → y.WF Γ → y.Rt →
      ∀ f, n ≤ f → asubA sv f Γ x y = true
    | Γ, _, .ex ks s, .ex ks' s', .ex (n := n) ts rs he d, xk, xw, xr, yk, yw, yr, f, hf => by
        obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        obtain ⟨hok, hrt⟩ := ExactWits.inst he.wits xk xw.2 xr.2
        obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks' ++ Γ) yw.2 yr.1
          (fun i hi L hkd => by have := he.wits i hi; rw [hkd] at this; exact this.1) d
        obtain ⟨e₁, -⟩ := inst_agree (Γ := Γ) (m := ks.length) hts hrs
        have hs'k := Sig2.WK_subst hok s' yk
        have hs'w := Sig2.WF_subst hok s' yk yw.2
        have hs'r := Sig2.Rt_subst hrt s' yr.2
        have a := subA_rooted sv d xk xw.2 xr.2 hs'k hs'w hs'r f' (by omega)
        have hfit : witFitsB (ks ++ Γ) ks' rs₀ = true := by
          refine witFitsB_complete (fun i hi L hkd => ?_)
          rw [hrs i hi L hkd]; exact he.fits i hi L hkd
        rw [← e₁ s' yk] at a
        simp [asubA, hwits, hfit, a]
  theorem fsub_rooted (sv : Solver) : ∀ {Γ : Ctx2} {n : Nat} {r : Row2} {fs : List (Label × Sig2)},
      FSubXH Γ n r fs → (∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt) →
      (∀ p ∈ fs, p.2.WK Γ ∧ p.2.WF Γ ∧ p.2.Rt) →
      ∀ f, n ≤ f → ∀ p ∈ fs, ∃ s₁, r.lookup p.1 = some s₁ ∧ subA sv f Γ s₁ p.2 = true
    | _, _, _, _, .nil, _, _, _, _, _, hp => by simp at hp
    | _, _, _, _, .cons (l := l) (s₁ := s₁) (s₂ := s₂) hl h g, hr, hfs, f, hf, p, hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · have o₁ := hr _ (List.mem_of_lookup hl)
          have o₂ := hfs _ List.mem_cons_self
          exact ⟨s₁, hl, subA_rooted sv h o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 f hf⟩
        · exact fsub_rooted sv g hr (fun q hq => hfs q (List.mem_cons_of_mem _ hq)) f hf p hp
end


/-! ## The rooted rules -/

/-- Exact subtyping between rooted signatures; application only of rooted functors. -/
def rootedRel : SubRel where
  sub Γ a b := (∃ n, SubXH Γ n a b) ∧ a.Rt ∧ b.Rt
  asub Γ x y := (∃ n, ASubXH Γ n x y) ∧ x.Rt ∧ y.Rt
  app _ f := f.Rt

/-- **Step 3b, rooted: the checker is complete.** -/
theorem checkerComplete_rooted : CheckerCompleteFor rootedRel := by
  intro Γ x y xk xw yk yw ⟨⟨n, h⟩, xr, yr⟩
  exact ⟨n, fun f hf => asubA_rooted genSolver h xk xw xr yk yw yr f hf⟩

theorem exactRowsB_complete {s₂ s : Sig2} {ks : List Kind2} {rs : Nat → Tail2}
    (h : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit s₂ s i = some (rs i)) :
    exactRowsB s₂ s ks rs = true := by
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have hi' := List.mem_range.mp hi
  simp only [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => rfl
  | row L => simp [h i hi' L hk]

/-- **Step 3b, rooted: matching for application is complete.** -/
theorem matchAppComplete_rooted : MatchAppCompleteFor rootedRel := by
  intro Γ s₂ ks s x ts rs s₂k s₂w fk fw fr ⟨wo, ⟨n, hsub⟩, s₂r, sσr⟩ hd
  obtain ⟨hroot, sr, xr⟩ := fr
  have hrow : ∀ i (hi : i < ks.length) L, ks[i] = .row L → rowWit s₂ s i = some (rs i) :=
    fun i hi L hk => by have := wo i hi; rw [hk] at this; exact this.1
  obtain ⟨ts₀, rs₀, hwits, hts, hrs⟩ := wits_agree (Γt := ks ++ Γ) fw.2.1 hroot hrow hsub
  obtain ⟨e₁, e₂⟩ := inst_agree (Γ := Γ) (m := 0) hts hrs
  have hok : Subst2.WitOk Γ ks ts rs := by
    intro i hi
    have := wo i hi
    split
    · rename_i hk; rw [hk] at this; exact this
    · rename_i L hk; rw [hk] at this
      exact ⟨(rowWit_ok this.1 s₂k s₂w).1, (rowWit_ok this.1 s₂k s₂w).2, this.2⟩
  obtain ⟨sσw, sσk⟩ := Sig2.WF_inst hok fk.1 fw.2.1
  refine ⟨n, fun f hf => ⟨ts₀, rs₀, ?_, ?_, ?_, e₂ x fk.2⟩⟩
  · have hc := subA_rooted genSolver hsub s₂k s₂w s₂r sσk sσw sσr f hf
    rw [← e₁ s fk.1] at hc
    have hfit : witLacksB Γ ks rs₀ = true := by
      refine witLacksB_complete (fun i hi L hk => ?_)
      rw [hrs i hi L hk]
      have := wo i hi; rw [hk] at this; exact this.2
    simp [matchApp, hwits, hfit, hc]
  · refine witWKB_of (fun i hi hk => ?_) (fun i hi L hk => ?_)
    · rw [hts i hi hk]; have := wo i hi; rw [hk] at this; exact this
    · rw [hrs i hi L hk]; exact (rowWit_ok (hrow i hi L hk) s₂k s₂w).1
  · exact exactRowsB_complete (fun i hi L hk => by rw [hrs i hi L hk]; exact hrow i hi L hk)

/-- **Completeness of elaboration on the rooted fragment (M1.3)**: if the rooted rules give a
closed `M : Ξ`, the elaborator returns `Ξ` for all large enough fuel. Assumes only the 2b join's
well-formedness (`JoinFlexWF`, to be proved). -/
theorem elab_complete_rooted (hj : JoinFlexWF) {f : Nat} {M : ModE2} {x : ASig2}
    (d : DeclM rootedRel ⟨[], [], [], f⟩ M x) :
    ∃ f₀, ∀ f' ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f'⟩ M = some (x, e) :=
  elabM2_complete hj checkerComplete_rooted matchAppComplete_rooted d
    (by constructor <;> intro _ h <;> cases h)

/-! ## The 2b join is well-formed (it checks), and the results without hypotheses -/

/-- **The 2b join returns well-formed signatures**: it checks its result (user decision
2026-12-17). -/
theorem joinFlexWF : JoinFlexWF := by
  intro Γ ks₁ ks₂ r₁ r₂ z _ _ _ _ h
  simp only [ASig2.joinFlex] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · split at h
            · rename_i hw
              simp only [Option.some.injEq] at h
              subst h
              exact ASig2.wfB_sound _ hw
            · cases h
          · cases h
        · cases h

/-- **Elaboration builds well-formed signatures** (M1.3 step 3, no hypotheses). -/
theorem elab_wf {f : Nat} {M : ModE2} {x : ASig2} {e : Tm}
    (h : elabM2 ⟨[], [], [], f⟩ M = some (x, e)) : x.WF [] :=
  elab_wf_of joinFlexWF h

/-- **Completeness of elaboration on the rooted fragment (M1.3), no hypotheses**: if the rooted
rules give a closed `M : Ξ`, the elaborator returns exactly `Ξ` for all large enough fuel. -/
theorem elab_complete_rooted' {f : Nat} {M : ModE2} {x : ASig2}
    (d : DeclM rootedRel ⟨[], [], [], f⟩ M x) :
    ∃ f₀, ∀ f' ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f'⟩ M = some (x, e) :=
  elab_complete_rooted joinFlexWF d

/-- For the exact rules (unrooted type parameters allowed), completeness holds given the two
matcher statements of step 3b that remain open. -/
theorem elab_complete_exact (H1 : CheckerComplete) (H2 : MatchAppComplete) {f : Nat}
    {M : ModE2} {x : ASig2} (d : DeclM exactRel ⟨[], [], [], f⟩ M x) :
    ∃ f₀, ∀ f' ≥ f₀, ∃ e, elabM2 ⟨[], [], [], f'⟩ M = some (x, e) :=
  elab_complete_of joinFlexWF H1 H2 d

end RowModules
