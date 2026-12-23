import RowModules.Coerce2
import RowModules.Match2Complete

/-!
# C2, completeness: the checker accepts ⇒ the coercion is built

`coe2` follows `subA` step by step; it differs only in checking that the witnesses it picks
are well-kinded (`witWKB`), and in looking fields up by access path (`Row2.access`) rather than
in the flat view. So on well-kinded, well-formed signatures:

* the exact witnesses (`wits`) are well-kinded and well-formed (`wits_ok`), since they are parts
  of the well-formed source;
* the D8 solver is untrusted, so its proposals are assumed well-kinded and well-formed
  (`SolverOk`; `Solver.none`, the exact rule, satisfies it trivially);
* without `•` labels, a field's access path exists exactly when the flat view has the field
  (`Row2.access_of_lookup`, `Row2.tailAccess_of_tailVar`).

**`coe2_complete`**: if `subA` accepts, `coe2` (with the same fuel and solver) succeeds; likewise
`coeA2` for `asubA`.
-/

namespace RowModules

/-! ## Well-kindedness, decidably: completeness -/

theorem Ty.wkB_complete {Γ : Ctx2} : ∀ t : Ty, t.WK Γ → t.wkB Γ = true
  | .var i, h => by simpa [Ty.wkB, Ty.WK] using h
  | .int, _ => rfl
  | .base _, _ => rfl
  | .arr a b, h => by
      simp only [Ty.wkB, Bool.and_eq_true]
      exact ⟨Ty.wkB_complete a h.1, Ty.wkB_complete b h.2⟩

mutual
  theorem Sig2.wkB_complete {Γ : Ctx2} : ∀ s : Sig2, s.WK Γ → s.wkB Γ = true
    | .val t, h => Ty.wkB_complete t h
    | .typ t, h => Ty.wkB_complete t h
    | .sig x, h => ASig2.wkB_complete x h
    | .str r, h => Row2.wkB_complete r h
    | .rcomp r, h => Row2.wkB_complete r h
    | .fct ks s x, h => by
        simp only [Sig2.wkB, Bool.and_eq_true]
        exact ⟨Sig2.wkB_complete s h.1, ASig2.wkB_complete x h.2⟩
  theorem ASig2.wkB_complete {Γ : Ctx2} : ∀ x : ASig2, x.WK Γ → x.wkB Γ = true
    | .ex ks s, h => Sig2.wkB_complete s h
  theorem Row2.wkB_complete {Γ : Ctx2} : ∀ r : Row2, r.WK Γ → r.wkB Γ = true
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row2.wkB, Bool.and_eq_true]
        exact ⟨Sig2.wkB_complete s h.1, Row2.wkB_complete r h.2⟩
    | .tail t, h => Tail2.wkB_complete t h
  theorem Tail2.wkB_complete {Γ : Ctx2} : ∀ t : Tail2, t.WK Γ → t.wkB Γ = true
    | .var j, ⟨L, h⟩ => by simp [Tail2.wkB, h]
    | .nest r, h => Row2.wkB_complete r h
end

/-! ## Components along a path -/

theorem Sig2.lookupPath_ok {Γ : Ctx2} : ∀ (p : List Label) (s c : Sig2), s.lookupPath p = some c →
    (s.WK Γ → c.WK Γ) ∧ (s.WF Γ → c.WF Γ)
  | [], s, c, h => by simp only [Sig2.lookupPath, Option.some.injEq] at h; subst h; exact ⟨id, id⟩
  | l :: p, .str r, c, h => by
      simp only [Sig2.lookupPath] at h
      split at h
      · rename_i s hs
        have hm := List.mem_of_lookup hs
        obtain ⟨a, b⟩ := Sig2.lookupPath_ok p s c h
        exact ⟨fun hw => a (((Row2.WK_iff r Γ).mp hw).1 _ hm),
          fun hw => b (Row2.WF_of_mem hw.2.2 hm)⟩
      · cases h
  | _ :: _, .val _, _, h | _ :: _, .typ _, _, h | _ :: _, .sig _, _, h
  | _ :: _, .rcomp _, _, h | _ :: _, .fct _ _ _, _, h => by simp [Sig2.lookupPath] at h

/-! ## The exact witnesses are well-kinded and well-formed -/

theorem wits_tys {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : wits ks src tgt = some (ts, rs)) :
    ∀ i (hi : i < ks.length), ks[i] = .ty → tyWit src tgt i = some (ts i) := by
  intro i hi hk
  simp only [wits, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨tsL, hts, rsL, -, rfl, -⟩ := h
  obtain ⟨-, hspec⟩ := List.mapM_option_spec _ _ _ hts
  obtain ⟨hk', hg⟩ := hspec i (by simpa using hi)
  simp only [List.getElem_range, List.getElem?_eq_getElem hi, hk] at hg
  rw [hg]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']

theorem rem_ok {Γ : Ctx2} {rs rt : Row2} {w : Tail2} (h : Row2.rem rs rt = some w)
    (wk : rs.WK Γ) (wf : rs.WF Γ) : w.WK Γ ∧ w.WF Γ := by
  simp only [Row2.rem] at h
  split at h
  · simp only [Option.some.injEq] at h; subst h
    obtain ⟨fk, tk⟩ := (Row2.WK_iff rs Γ).mp wk
    refine ⟨(Row2.WK_iff _ Γ).mpr ⟨fun p hp => ?_, fun j hj => ?_⟩, (Row2.WF_iff _ Γ).mpr fun p hp => ?_⟩
    · rw [Row2.ofFlat_fields] at hp; exact fk p (List.mem_filter.mp hp).1
    · rw [Row2.ofFlat_tailVar] at hj; exact tk j hj
    · rw [Row2.ofFlat_fields] at hp; exact (Row2.WF_iff rs Γ).mp wf p (List.mem_filter.mp hp).1
  · cases h

theorem rowWit_ok {Γ : Ctx2} {src tgt : Sig2} {i : Nat} {w : Tail2}
    (h : rowWit src tgt i = some w) (wk : src.WK Γ) (wf : src.WF Γ) : w.WK Γ ∧ w.WF Γ := by
  simp only [rowWit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, -, st, -, ss, hs, h⟩ := h
  obtain ⟨a, b⟩ := Sig2.lookupPath_ok p src ss hs
  split at h
  · exact rem_ok h (a wk) (b wf).2.2
  · exact rem_ok h (a wk) (b wf).2.2
  · cases h

theorem tyWit_wk {Γ : Ctx2} {src tgt : Sig2} {i : Nat} {τ : Ty}
    (h : tyWit src tgt i = some τ) (wk : src.WK Γ) : τ.WK Γ := by
  simp only [tyWit] at h
  split at h
  · split at h
    · rename_i t hp
      simp only [Option.some.injEq] at h; subst h
      exact (Sig2.lookupPath_ok _ src _ hp).1 wk
    · cases h
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; trivial

/-- **The exact witnesses** of a well-kinded, well-formed source are well-kinded and well-formed. -/
theorem wits_ok {Γ : Ctx2} {ks : List Kind2} {src tgt : Sig2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (h : wits ks src tgt = some (ts, rs)) (wk : src.WK Γ) (wf : src.WF Γ) :
    (∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Γ) ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Γ ∧ (rs i).WF Γ :=
  ⟨fun i hi hk => tyWit_wk (wits_tys h i hi hk) wk,
    fun i hi L hk => rowWit_ok (wits_rows h i hi L hk) wk wf⟩

theorem witWKB_of {Γ : Ctx2} {ks : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (ht : ∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Γ)
    (hr : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Γ) :
    witWKB Γ ks ts rs = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hi']
  cases hk : ks[i] with
  | ty => exact Ty.wkB_complete _ (ht i hi' hk)
  | row L => exact Tail2.wkB_complete _ (hr i hi' L hk)

/-- The solver's proposals are well-kinded (types) and well-kinded, well-formed (rows). -/
def SolverOk (sv : Solver) : Prop :=
  ∀ f Γ ks P ts rs, sv f Γ ks P = some (ts, rs) →
    (∀ i (hi : i < ks.length), ks[i] = .ty → (ts i).WK Γ) ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WK Γ ∧ (rs i).WF Γ

theorem Solver.none_ok : SolverOk Solver.none := fun _ _ _ _ _ _ h => by cases h

/-! ## Instantiation -/

theorem Subst2.inst_okL {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hk : witWKB (ks' ++ Γ) ks ts rs = true) (hf : WitLacks (ks' ++ Γ) ks rs)
    (hw : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WF (ks' ++ Γ)) :
    (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ) := by
  have kok := Subst2.inst_kok hk
  refine ⟨kok.1, fun i L hi => ⟨kok.2 i L hi, ?_⟩⟩
  simp only [Subst2.inst]
  by_cases hlt : i < ks.length
  · simp only [hlt, ite_true]
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hi
    exact ⟨hw i hlt L (Option.some.inj hi), hf i hlt L (Option.some.inj hi)⟩
  · simp only [hlt, ite_false]
    rw [List.getElem?_append_right (by omega)] at hi
    refine ⟨trivial, Tail2.var_fits ?_⟩
    rw [List.getElem?_append_right (by omega)]
    simpa using hi

theorem Subst2.inst_ok' {Γ : Ctx2} {ks ks' : List Kind2} {ts : Nat → Ty} {rs : Nat → Tail2}
    (hk : witWKB (ks' ++ Γ) ks ts rs = true) (hf : witFitsB (ks' ++ Γ) ks rs = true)
    (hw : ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WF (ks' ++ Γ)) :
    (Subst2.inst ks.length ks'.length ts rs).Ok (ks ++ Γ) (ks' ++ Γ) :=
  Subst2.inst_okL hk (witFitsB_sound hf).lacks hw

/-! ## Access paths and the flat view -/

theorem Row2.access_of_lookup {l : Label} {s : Sig2} :
    ∀ r : Row2, tailLabel ∉ r.labels → r.fields.lookup l = some s → ∃ p, r.access l = some (p, s)
  | .nil, _, h => by simp [Row2.fields] at h
  | .cons k c rest, hb, h => by
      have hk : k ≠ tailLabel := fun e => hb (by simp [Row2.labels, Row2.fields, e])
      simp only [Row2.fields, List.lookup_cons] at h
      simp only [Row2.access]
      by_cases e : l = k
      · subst e
        simp only [beq_self_eq_true] at h
        exact ⟨[l], by simp [Option.some.inj h]⟩
      · have : (l == k) = false := by simp [e]
        rw [this] at h
        rw [if_neg (Ne.symm e), if_neg hk]
        exact Row2.access_of_lookup rest (fun h' => hb (by
          simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons] at h' ⊢
          exact .inr h')) h
  | .tail (.var _), _, h => by simp [Row2.fields, Tail2.fields] at h
  | .tail (.nest r), hb, h => by
      have hb' : tailLabel ∉ r.labels := by simpa [Row2.labels, Row2.fields, Tail2.fields] using hb
      have h' : r.fields.lookup l = some s := by simpa [Row2.fields, Tail2.fields] using h
      obtain ⟨p, hp⟩ := Row2.access_of_lookup r hb' h'
      exact ⟨tailLabel :: p, by simp [Row2.access, hp]⟩

theorem Row2.tailAccess_of_tailVar {j : Nat} :
    ∀ r : Row2, tailLabel ∉ r.labels → r.tailVar = some j → ∃ p, r.tailAccess = some (p, j)
  | .nil, _, h => by simp [Row2.tailVar] at h
  | .cons k c rest, hb, h => by
      have hk : k ≠ tailLabel := fun e => hb (by simp [Row2.labels, Row2.fields, e])
      simp only [Row2.tailAccess, if_neg hk]
      exact Row2.tailAccess_of_tailVar rest (fun h' => hb (by
        simp only [Row2.labels, Row2.fields, List.map_cons, List.mem_cons] at h' ⊢
        exact .inr h')) (by simpa [Row2.tailVar] using h)
  | .tail (.var k), _, h => by
      simp only [Row2.tailVar, Tail2.tailVar, Option.some.injEq] at h; subst h
      exact ⟨[tailLabel], rfl⟩
  | .tail (.nest r), hb, h => by
      have hb' : tailLabel ∉ r.labels := by simpa [Row2.labels, Row2.fields, Tail2.fields] using hb
      obtain ⟨p, hp⟩ := Row2.tailAccess_of_tailVar r hb' (by simpa [Row2.tailVar, Tail2.tailVar] using h)
      exact ⟨tailLabel :: p, by simp [Row2.tailAccess, hp]⟩

/-! ## Records -/

theorem coeR_complete {sv : Solver} {f : Nat} {Γ : Ctx2}
    (H : ∀ s t : Sig2, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → subA sv f Γ s t = true →
      (coe2 sv f Γ s t).isSome)
    {r : Row2} (hk : ∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ) (hb : tailLabel ∉ r.labels) :
    ∀ r' : Row2, (∀ p ∈ r'.fields, p.2.WK Γ ∧ p.2.WF Γ) →
      (r'.tailVar = none ∨ r'.tailVar = r.tailVar) →
      (∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subA sv f Γ s₁ p.2 = true) →
      (coeR sv f Γ r r').isSome
  | .nil, _, _, _ => by simp [coeR]
  | .cons l c' rest, hk', ht, hs => by
      obtain ⟨s₁, hl, hsub⟩ := hs (l, c') (by simp [Row2.fields])
      obtain ⟨p, hp⟩ := Row2.access_of_lookup r hb hl
      have hm := List.mem_of_lookup hl
      have e₁ := H s₁ c' (hk _ hm).1 (hk _ hm).2 (hk' (l, c') (by simp [Row2.fields])).1
        (hk' (l, c') (by simp [Row2.fields])).2 hsub
      have e₂ := coeR_complete H hk hb rest (fun q hq => hk' q (by simp [Row2.fields, hq]))
        (by simpa [Row2.tailVar] using ht) (fun q hq => hs q (by simp [Row2.fields, hq]))
      obtain ⟨k, hk₁⟩ := Option.isSome_iff_exists.mp e₁
      obtain ⟨t, ht₁⟩ := Option.isSome_iff_exists.mp e₂
      simp [coeR, hp, hk₁, ht₁]
  | .tail (.var j), _, ht, _ => by
      simp only [Row2.tailVar, Tail2.tailVar, reduceCtorEq, false_or] at ht
      obtain ⟨p, hp⟩ := Row2.tailAccess_of_tailVar r hb ht.symm
      simp [coeR, hp]
  | .tail (.nest r''), hk', ht, hs => by
      have := coeR_complete H hk hb r'' (by simpa [Row2.fields, Tail2.fields] using hk')
        (by simpa [Row2.tailVar, Tail2.tailVar] using ht)
        (by simpa [Row2.fields, Tail2.fields] using hs)
      simp only [coeR, Option.isSome_map]; exact this

theorem recA_spec {sv : Solver} {f : Nat} {Γ : Ctx2} {r r' : Row2}
    (h : recA sv f Γ r r' = true) :
    (r'.tailVar = none ∨ r'.tailVar = r.tailVar) ∧
      ∀ p ∈ r'.fields, ∃ s₁, r.lookup p.1 = some s₁ ∧ subA sv f Γ s₁ p.2 = true := by
  simp only [recA, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨Row2.tailLeB_sound h.1, fun p hp => ?_⟩
  have := h.2 ⟨p, hp⟩ (List.mem_attach _ _)
  obtain ⟨l, s₂⟩ := p
  simp only at this
  split at this
  · rename_i s₁ hl; exact ⟨s₁, hl, this⟩
  · cases this

theorem Sig2.str_parts {Γ : Ctx2} {r : Row2} (wk : (Sig2.str r).WK Γ) (wf : (Sig2.str r).WF Γ) :
    (∀ p ∈ r.fields, p.2.WK Γ ∧ p.2.WF Γ) ∧ tailLabel ∉ r.labels :=
  ⟨fun p hp => ⟨((Row2.WK_iff r Γ).mp wk).1 p hp, (Row2.WF_iff r Γ).mp wf.2.2 p hp⟩, wf.1.2⟩

/-! ## Witness choice -/

theorem pickFct_complete {sv : Solver} (hsv : SolverOk sv) {f : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {x : ASig2} {ks' : List Kind2} {s' : Sig2} {x' : ASig2}
    (wk : s'.WK (ks' ++ Γ)) (wf : s'.WF (ks' ++ Γ))
    (h : (match wits ks s' s with
      | some (ts, rs) =>
        witFitsB (ks' ++ Γ) ks rs &&
            subA sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts rs)) &&
          asubA sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts rs)) x' ||
        match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
        | some (ts', rs') =>
          witFitsB (ks' ++ Γ) ks rs' &&
              subA sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
            asubA sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x'
        | none => false
      | none =>
        match sv f (ks' ++ Γ) ks (fctProbs ks ks' s x s' x') with
        | some (ts', rs') =>
          witFitsB (ks' ++ Γ) ks rs' &&
              subA sv f (ks' ++ Γ) s' (s.subst (Subst2.inst ks.length ks'.length ts' rs')) &&
            asubA sv f (ks' ++ Γ) (x.subst (Subst2.inst ks.length ks'.length ts' rs')) x'
        | none => false) = true) :
    ∃ ts rs, pickFct sv f Γ ks s x ks' s' x' = some (ts, rs) ∧
      ∀ i (hi : i < ks.length) L, ks[i] = .row L → (rs i).WF (ks' ++ Γ) := by
  split at h
  · rename_i ts rs hw
    obtain ⟨wt, wr⟩ := wits_ok hw wk wf
    unfold pickFct
    rw [hw]
    simp only
    by_cases c₁ : fctOk sv f Γ ks s x ks' s' x' ts rs = true
    · exact ⟨ts, rs, by rw [if_pos c₁], fun i hi L hk => (wr i hi L hk).2⟩
    · rw [if_neg c₁]
      have wkb := witWKB_of wt fun i hi L hk => (wr i hi L hk).1
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨⟨a, b⟩, c⟩ | h
      · exact absurd (by simp only [fctOk, wkb, a, b, c, Bool.and_self]) c₁
      · split at h
        · rename_i ts₁ rs' hs
          obtain ⟨hot, hok⟩ := hsv _ _ _ _ _ _ hs
          have wkb' := witWKB_of hot fun i hi L hk => (hok i hi L hk).1
          have c₂ : fctOk sv f Γ ks s x ks' s' x' ts₁ rs' = true := by
            simp only [fctOk, wkb', Bool.and_true]; exact h
          rw [hs]; simp only
          exact ⟨ts₁, rs', by rw [if_pos c₂], fun i hi L hk => (hok i hi L hk).2⟩
        · cases h
  · rename_i hw
    split at h
    · rename_i ts' rs' hs
      obtain ⟨ht, hr⟩ := hsv _ _ _ _ _ _ hs
      have wkb' := witWKB_of ht fun i hi L hk => (hr i hi L hk).1
      have c₂ : fctOk sv f Γ ks s x ks' s' x' ts' rs' = true := by
        simp only [fctOk, wkb', Bool.and_true]; exact h
      unfold pickFct
      rw [hw]; simp only; rw [hs]; simp only
      exact ⟨ts', rs', by rw [if_pos c₂], fun i hi L hk => (hr i hi L hk).2⟩
    · cases h

theorem pickEx_complete {sv : Solver} (hsv : SolverOk sv) {f : Nat} {Γ : Ctx2}
    {ks : List Kind2} {s : Sig2} {ks' : List Kind2} {s' : Sig2}
    (wk : s.WK (ks ++ Γ)) (wf : s.WF (ks ++ Γ))
    (h : (match wits ks' s s' with
      | some (ts, rs) =>
        witFitsB (ks ++ Γ) ks' rs &&
            subA sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts rs)) ||
        match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
        | some (ts', rs') =>
          witFitsB (ks ++ Γ) ks' rs' &&
            subA sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs'))
        | none => false
      | none =>
        match sv f (ks ++ Γ) ks' (exProbs ks ks' s s') with
        | some (ts', rs') =>
          witFitsB (ks ++ Γ) ks' rs' &&
            subA sv f (ks ++ Γ) s (s'.subst (Subst2.inst ks'.length ks.length ts' rs'))
        | none => false) = true) :
    ∃ ts rs, pickEx sv f Γ ks s ks' s' = some (ts, rs) ∧
      ∀ i (hi : i < ks'.length) L, ks'[i] = .row L → (rs i).WF (ks ++ Γ) := by
  split at h
  · rename_i ts rs hw
    obtain ⟨wt, wr⟩ := wits_ok hw wk wf
    unfold pickEx
    rw [hw]
    simp only
    by_cases c₁ : exOk sv f Γ ks s ks' s' ts rs = true
    · exact ⟨ts, rs, by rw [if_pos c₁], fun i hi L hk => (wr i hi L hk).2⟩
    · rw [if_neg c₁]
      have wkb := witWKB_of wt fun i hi L hk => (wr i hi L hk).1
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨a, b⟩ | h
      · exact absurd (by simp only [exOk, wkb, a, b, Bool.and_self]) c₁
      · split at h
        · rename_i ts₁ rs' hs
          obtain ⟨hot, hok⟩ := hsv _ _ _ _ _ _ hs
          have wkb' := witWKB_of hot fun i hi L hk => (hok i hi L hk).1
          have c₂ : exOk sv f Γ ks s ks' s' ts₁ rs' = true := by
            simp only [exOk, wkb', Bool.and_true]; exact h
          rw [hs]; simp only
          exact ⟨ts₁, rs', by rw [if_pos c₂], fun i hi L hk => (hok i hi L hk).2⟩
        · cases h
  · rename_i hw
    split at h
    · rename_i ts' rs' hs
      obtain ⟨ht, hr⟩ := hsv _ _ _ _ _ _ hs
      have wkb' := witWKB_of ht fun i hi L hk => (hr i hi L hk).1
      have c₂ : exOk sv f Γ ks s ks' s' ts' rs' = true := by
        simp only [exOk, wkb', Bool.and_true]; exact h
      unfold pickEx
      rw [hw]; simp only; rw [hs]; simp only
      exact ⟨ts', rs', by rw [if_pos c₂], fun i hi L hk => (hr i hi L hk).2⟩
    · cases h

/-! ## C2, completeness -/

/-- **C2, completeness.** On well-kinded, well-formed signatures, whenever the checker accepts
(`subA`, `asubA`), the coercion generator succeeds with the same fuel and solver, provided the
solver proposes well-kinded, well-formed rows. -/
theorem coe2_complete (sv : Solver) (hsv : SolverOk sv) : ∀ f : Nat,
    (∀ Γ s t, s.WK Γ → s.WF Γ → t.WK Γ → t.WF Γ → subA sv f Γ s t = true →
      (coe2 sv f Γ s t).isSome) ∧
    (∀ Γ x y, x.WK Γ → x.WF Γ → y.WK Γ → y.WF Γ → asubA sv f Γ x y = true →
      (coeA2 sv f Γ x y).isSome)
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [subA] at h,
      fun _ x y _ _ _ _ h => by cases x; cases y; simp [asubA] at h⟩
  | f + 1 => by
    have ih := coe2_complete sv hsv f
    refine ⟨fun Γ s t ws fs wt ft h => ?_, fun Γ x y wx fx wy fy h => ?_⟩
    · by_cases e : s = t
      · subst e; cases s <;> simp only [coe2, ite_true, Option.isSome_some]
      cases s <;> cases t <;> simp only [subA, coe2, e, ite_false, reduceCtorEq,
        Bool.false_eq_true] at h ⊢
      · rfl
      · rename_i r r'
        obtain ⟨hk, hb⟩ := Sig2.str_parts ws fs
        obtain ⟨hk', -⟩ := Sig2.str_parts wt ft
        obtain ⟨ht, hs⟩ := recA_spec h
        simp only [Option.isSome_map]
        exact coeR_complete (ih.1 _) hk hb r' hk' ht hs
      · rfl
      · rename_i ks s₀ x ks' s' x'
        obtain ⟨ts, rs, hp, hwf⟩ := pickFct_complete hsv wt.1 ft.2.1 h
        have ok := pickFct_ok hp
        simp only [fctOk, Bool.and_eq_true] at ok
        obtain ⟨⟨⟨fit, wkb⟩, d⟩, c⟩ := ok
        have hO := Subst2.inst_ok' wkb fit hwf
        have e₁ := ih.1 _ s' _ wt.1 ft.2.1 (Sig2.WK_subst hO _ ws.1) (Sig2.WF_subst hO _ ws.1 fs.2.1) d
        have e₂ := ih.2 _ _ x' (ASig2.WK_subst hO _ ws.2) (ASig2.WF_subst hO _ ws.2 fs.2.2)
          wt.2 ft.2.2 c
        obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp e₁
        obtain ⟨cc, hcc⟩ := Option.isSome_iff_exists.mp e₂
        simp [hp, hcd, hcc]
    · obtain ⟨ks, s⟩ := x
      obtain ⟨ks', s'⟩ := y
      simp only [asubA] at h
      obtain ⟨ts, rs, hp, hwf⟩ := pickEx_complete hsv wx fx.2 h
      have ok := pickEx_ok hp
      simp only [exOk, Bool.and_eq_true] at ok
      obtain ⟨⟨fit, wkb⟩, d⟩ := ok
      have hO := Subst2.inst_ok' wkb fit hwf
      have e₁ := ih.1 _ s _ wx fx.2 (Sig2.WK_subst hO _ wy) (Sig2.WF_subst hO _ wy fy.2) d
      obtain ⟨cd, hcd⟩ := Option.isSome_iff_exists.mp e₁
      simp [coeA2, hp, hcd]

/-- The exact rule (no D8 solver). -/
theorem coe2_complete_exact (f : Nat) {Γ : Ctx2} {s t : Sig2} (ws : s.WK Γ) (fs : s.WF Γ)
    (wt : t.WK Γ) (ft : t.WF Γ) (h : subA Solver.none f Γ s t = true) :
    (coe2 Solver.none f Γ s t).isSome :=
  (coe2_complete Solver.none Solver.none_ok f).1 Γ s t ws fs wt ft h

end RowModules
