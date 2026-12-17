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

end RowModules
