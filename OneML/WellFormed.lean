import OneML.Kinding
import OneML.SubstLemmas

/-!
# OneML: well-formed types

`WF Γ`: in every record the labels are distinct, none is the reserved `•`, and a rest contains none of
the labels next to it. Kinds are kept apart (`WK`). `Fine` is both.

`Wits.Valid` and `Subst.Valid` say that what is filled in is of the right kind, well-formed, and small
(for a type variable) or plain and without the forbidden labels (for a rest).
-/

namespace OneML

open RowModules (Label)

/-- `Γ ⊢ ρ_j` contains none of `L`. -/
def KCtx.Lacks (Γ : KCtx) (j : Nat) (L : List Label) : Prop :=
  ∃ L', Γ[j]? = some (.row L') ∧ ∀ l ∈ L, l ∈ L'

theorem KCtx.lacksB_iff {Γ : KCtx} {j : Nat} {L : List Label} : Γ.lacksB j L = true ↔ Γ.Lacks j L := by
  unfold KCtx.lacksB KCtx.Lacks
  cases h : Γ[j]? with
  | none => simp
  | some k => cases k with
    | ty => simp
    | row L' => simp [List.all_eq_true]

/-- `r` contains none of `L`. -/
def Row.Lacks (Γ : KCtx) (r : Row) (L : List Label) : Prop :=
  (∀ l ∈ r.labels, l ∉ L) ∧ ∀ j, r.rest = some j → Γ.Lacks j L

theorem Row.lacksB_iff {Γ : KCtx} {r : Row} {L : List Label} : r.lacksB Γ L = true ↔ r.Lacks Γ L := by
  unfold Row.lacksB Row.Lacks
  rw [Bool.and_eq_true]
  refine and_congr (by simp [List.all_eq_true]) ?_
  cases h : r.rest with
  | none => simp
  | some j => simp [KCtx.lacksB_iff]

/-- The labels of a record, and its rest, fit together. -/
def Row.Ok (Γ : KCtx) (r : Row) : Prop :=
  r.labels.Nodup ∧ restLabel ∉ r.labels ∧ ∀ j, r.rest = some j → Γ.Lacks j r.labels

mutual
  def STy.WF (Γ : KCtx) : STy → Prop
    | .var _ | .int | .bool => True
    | .typ x => x.WF Γ
    | .str r => r.Ok Γ ∧ r.WF Γ
    | .fn ks s x => s.WF (ks ++ Γ) ∧ x.WF (ks ++ Γ)
  def ATy.WF (Γ : KCtx) : ATy → Prop
    | .ex ks s => s.WF (ks ++ Γ)
  /-- Every field is well-formed. -/
  def Row.WF (Γ : KCtx) : Row → Prop
    | .nil => True
    | .cons _ s r => s.WF Γ ∧ r.WF Γ
    | .tail t => t.WF Γ
  def Tail.WF (Γ : KCtx) : Tail → Prop
    | .var _ => True
    | .nest r => r.WF Γ
end

mutual
  theorem Row.wf_iff (Γ : KCtx) : ∀ r : Row, r.WF Γ ↔ ∀ f ∈ r.fields, f.2.WF Γ
    | .nil => by simp [Row.WF, Row.fields]
    | .cons l s r => by simp [Row.WF, Row.fields, Row.wf_iff Γ r]
    | .tail t => by simpa [Row.WF, Row.fields] using Tail.wf_iff Γ t
  theorem Tail.wf_iff (Γ : KCtx) : ∀ t : Tail, t.WF Γ ↔ ∀ f ∈ t.fields, f.2.WF Γ
    | .var _ => by simp [Tail.WF, Tail.fields]
    | .nest r => by simpa [Tail.WF, Tail.fields] using Row.wf_iff Γ r
end

theorem Row.ofFlat_wf {Γ : KCtx} {fs : List (Label × STy)} {t : Option Nat} (h : ∀ f ∈ fs, f.2.WF Γ) :
    (Row.ofFlat fs t).WF Γ := (Row.wf_iff Γ _).mpr (by rwa [Row.ofFlat_fields])

theorem Row.ofFlat_labels (fs : List (Label × STy)) (t : Option Nat) :
    (Row.ofFlat fs t).labels = fs.map Prod.fst := by simp [Row.labels, Row.ofFlat_fields]

mutual
  theorem Row.access_mem {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.access l = some (p, s) → (l, s) ∈ r.fields
    | .nil, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · split at h
          · rename_i e; cases h; subst e; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (Row.access_mem h)
    | .tail t, _, _, h => Tail.access_mem (t := t) (by simpa [Row.access] using h)
  theorem Tail.access_mem {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.access l = some (p, s) → (l, s) ∈ t.fields
    | .var _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        cases h; exact Row.access_mem (r := r) hq
end

mutual
  /-- With distinct labels, every field is found. -/
  theorem Row.access_of_mem {l : Label} {s : STy} : ∀ {r : Row}, r.labels.Nodup → restLabel ∉ r.labels →
      (l, s) ∈ r.fields → ∃ p, r.access l = some (p, s)
    | .nil, _, _, h => by simp [Row.fields] at h
    | .cons k s' r, hn, hr, h => by
        simp only [Row.labels, Row.fields, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn hr
        simp only [Row.fields, List.mem_cons] at h
        have hk : k ≠ restLabel := fun e => hr.1 e.symm
        simp only [Row.access, hk, ite_false]
        rcases h with h | h
        · cases h; exact ⟨[l], by simp⟩
        · have hl : l ≠ k := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
          simp only [hl, ite_false]
          exact Row.access_of_mem (r := r) hn.2 hr.2 h
    | .tail t, hn, hr, h => by
        obtain ⟨p, hp⟩ := Tail.access_of_mem (t := t) hn hr h
        exact ⟨p, by simpa [Row.access] using hp⟩
  theorem Tail.access_of_mem {l : Label} {s : STy} : ∀ {t : Tail}, (t.fields.map Prod.fst).Nodup →
      restLabel ∉ t.fields.map Prod.fst → (l, s) ∈ t.fields → ∃ p, t.access l = some (p, s)
    | .var _, _, _, h => by simp [Tail.fields] at h
    | .nest r, hn, hr, h => by
        obtain ⟨p, hp⟩ := Row.access_of_mem (r := r) hn hr h
        exact ⟨restLabel :: p, by simp [Tail.access, hp]⟩
end

/-! ## Fields and rests after substitution -/

/-- The fields and the final variable that filling in `σ` puts at the end. -/
def restFields (σ : Subst) : Option Nat → List (Label × STy)
  | none => []
  | some j => (σ.row j).fields

mutual
  theorem Row.subst_fields (σ : Subst) : ∀ r : Row,
      (r.subst σ).fields = r.fields.map (fun f => (f.1, f.2.subst σ)) ++ restFields σ r.rest
    | .nil => rfl
    | .cons l s r => by simp [Row.subst, Row.fields, Row.rest, Row.subst_fields σ r]
    | .tail t => by simp [Row.subst, Row.fields, Row.rest, Tail.subst_fields σ t]
  theorem Tail.subst_fields (σ : Subst) : ∀ t : Tail,
      (t.subst σ).fields = t.fields.map (fun f => (f.1, f.2.subst σ)) ++ restFields σ t.rest
    | .var _ => by simp [Tail.subst, Tail.fields, Tail.rest, restFields]
    | .nest r => by simp [Tail.subst, Tail.fields, Tail.rest, Row.subst_fields σ r]
end

mutual
  theorem Row.subst_rest (σ : Subst) : ∀ r : Row, (r.subst σ).rest = r.rest.bind fun j => (σ.row j).rest
    | .nil => rfl
    | .cons l s r => by simp [Row.subst, Row.rest, Row.subst_rest σ r]
    | .tail t => by simp [Row.subst, Row.rest, Tail.subst_rest σ t]
  theorem Tail.subst_rest (σ : Subst) : ∀ t : Tail, (t.subst σ).rest = t.rest.bind fun j => (σ.row j).rest
    | .var _ => by simp [Tail.subst, Tail.rest]
    | .nest r => by simp [Tail.subst, Tail.rest, Row.subst_rest σ r]
end

theorem Row.subst_labels (σ : Subst) (r : Row) :
    (r.subst σ).labels = r.labels ++ (restFields σ r.rest).map Prod.fst := by
  simp [Row.labels, Row.subst_fields, Function.comp_def]

/-! ## Renaming -/

theorem Row.rename_labels (f : Nat → Nat) (r : Row) : (r.rename f).labels = r.labels := by
  rw [Row.rename_eq, Row.subst_labels]
  cases r.rest <;> simp [restFields, Subst.ren, Tail.fields]

theorem Row.rename_rest (f : Nat → Nat) (r : Row) : (r.rename f).rest = r.rest.map f := by
  rw [Row.rename_eq, Row.subst_rest]
  cases r.rest <;> simp [Subst.ren, Tail.rest]

theorem KCtx.Lacks.rename {f : Nat → Nat} {Γ Δ : KCtx} (h : ∀ i k, Γ[i]? = some k → Δ[f i]? = some k)
    {j : Nat} {L : List Label} : Γ.Lacks j L → Δ.Lacks (f j) L
  | ⟨L', hj, hl⟩ => ⟨L', h _ _ hj, hl⟩

theorem Row.Lacks.rename {f : Nat → Nat} {Γ Δ : KCtx} (h : ∀ i k, Γ[i]? = some k → Δ[f i]? = some k)
    {r : Row} {L : List Label} (hr : r.Lacks Γ L) : (r.rename f).Lacks Δ L := by
  refine ⟨by rw [Row.rename_labels]; exact hr.1, fun j hj => ?_⟩
  rw [Row.rename_rest, Option.map_eq_some_iff] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  exact (hr.2 i hi).rename h

theorem Row.Ok.rename {f : Nat → Nat} {Γ Δ : KCtx} (h : ∀ i k, Γ[i]? = some k → Δ[f i]? = some k)
    {r : Row} (hr : r.Ok Γ) : (r.rename f).Ok Δ := by
  refine ⟨by rw [Row.rename_labels]; exact hr.1, by rw [Row.rename_labels]; exact hr.2.1, fun j hj => ?_⟩
  rw [Row.rename_rest, Option.map_eq_some_iff] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  rw [Row.rename_labels]; exact (hr.2.2 i hi).rename h

mutual
  theorem STy.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → s.WF Γ → (s.rename f).WF Δ
    | _, _, .var _, _, _ | _, _, .int, _, _ | _, _, .bool, _, _ => trivial
    | _, _, .typ x, h, hs => ATy.wf_rename x h hs
    | _, _, .str r, h, hs => ⟨hs.1.rename h, Row.wf_rename r h hs.2⟩
    | _, _, .fn ks s x, h, hs =>
        ⟨STy.wf_rename s (liftRen_kinds ks h) hs.1, ATy.wf_rename x (liftRen_kinds ks h) hs.2⟩
  theorem ATy.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (x : ATy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → x.WF Γ → (x.rename f).WF Δ
    | _, _, .ex ks s, h, hs => STy.wf_rename s (liftRen_kinds ks h) hs
  theorem Row.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (r : Row),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → r.WF Γ → (r.rename f).WF Δ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ s r, h, hs => ⟨STy.wf_rename s h hs.1, Row.wf_rename r h hs.2⟩
    | _, _, .tail t, h, hs => Tail.wf_rename t h hs
  theorem Tail.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (t : Tail),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → t.WF Γ → (t.rename f).WF Δ
    | _, _, .var _, _, _ => trivial
    | _, _, .nest r, h, hs => Row.wf_rename r h hs
end

theorem Row.Ok.of_rename {f : Nat → Nat} {Γ Δ : KCtx} (h : ∀ i k, Δ[f i]? = some k → Γ[i]? = some k)
    {r : Row} (hr : (r.rename f).Ok Δ) : r.Ok Γ := by
  have ⟨h₁, h₂, h₃⟩ := hr
  rw [Row.rename_labels] at h₁ h₂ h₃
  refine ⟨h₁, h₂, fun j hj => ?_⟩
  obtain ⟨L, hL, hl⟩ := h₃ (f j) (by rw [Row.rename_rest, hj]; rfl)
  exact ⟨L, h _ _ hL, hl⟩

mutual
  theorem STy.wf_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STy),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (s.rename f).WF Δ → s.WF Γ
    | _, _, .var _, _, _ | _, _, .int, _, _ | _, _, .bool, _, _ => trivial
    | _, _, .typ x, h, hs => ATy.wf_of_rename x h hs
    | _, _, .str r, h, hs => ⟨Row.Ok.of_rename h hs.1, Row.wf_of_rename r h hs.2⟩
    | _, _, .fn ks s x, h, hs =>
        ⟨STy.wf_of_rename s (liftRen_kinds_inv ks h) hs.1, ATy.wf_of_rename x (liftRen_kinds_inv ks h) hs.2⟩
  theorem ATy.wf_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (x : ATy),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (x.rename f).WF Δ → x.WF Γ
    | _, _, .ex ks s, h, hs => STy.wf_of_rename s (liftRen_kinds_inv ks h) hs
  theorem Row.wf_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (r : Row),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (r.rename f).WF Δ → r.WF Γ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ s r, h, hs => ⟨STy.wf_of_rename s h hs.1, Row.wf_of_rename r h hs.2⟩
    | _, _, .tail t, h, hs => Tail.wf_of_rename t h hs
  theorem Tail.wf_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (t : Tail),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (t.rename f).WF Δ → t.WF Γ
    | _, _, .var _, _, _ => trivial
    | _, _, .nest r, h, hs => Row.wf_of_rename r h hs
end

/-! ## Valid choices -/

/-- Well-kinded and well-formed. -/
def STy.Fine (Γ : KCtx) (s : STy) : Prop := s.WK Γ ∧ s.WF Γ
def ATy.Fine (Γ : KCtx) (x : ATy) : Prop := x.WK Γ ∧ x.WF Γ

/-- `t` may stand for a rest of kind `Row \ L`. -/
structure Tail.Fits (Γ : KCtx) (L : List Label) (t : Tail) : Prop where
  plain : t.plain = true
  fine : (STy.str (.tail t)).Fine Γ
  lacks : (Row.tail t).Lacks Γ L

structure Subst.Valid (σ : Subst) (Γ Δ : KCtx) : Prop where
  ty : ∀ i, Γ[i]? = some .ty → (σ.ty i).small = true ∧ (σ.ty i).Fine Δ
  row : ∀ i L, Γ[i]? = some (.row L) → (σ.row i).Fits Δ L

/-- Valid choices for the variables `ks`. -/
structure Wits.Valid (w : Wits) (Γ : KCtx) (ks : List Kind) : Prop where
  ty : ∀ i, ks[i]? = some .ty → (w.ty i).small = true ∧ (w.ty i).Fine Γ
  row : ∀ i L, ks[i]? = some (.row L) → (w.row i).Fits Γ L

theorem Tail.var_fits {Γ : KCtx} {j : Nat} {L : List Label} (h : Γ[j]? = some (.row L)) :
    (Tail.var j).Fits Γ L where
  plain := rfl
  fine := ⟨⟨L, h⟩, ⟨by simp [Row.labels, Row.fields, Tail.fields], by simp [Row.labels, Row.fields, Tail.fields],
    fun i hi => ⟨L, by simp only [Row.rest, Tail.rest, Option.some.injEq] at hi; exact hi ▸ h,
      by simp [Row.labels, Row.fields, Tail.fields]⟩⟩,
    trivial⟩
  lacks := ⟨by simp [Row.labels, Row.fields, Tail.fields],
    fun i hi => ⟨L, by simp only [Row.rest, Tail.rest, Option.some.injEq] at hi; exact hi ▸ h, fun _ h => h⟩⟩

mutual
  theorem STy.small_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).small = s.small
    | .var _ | .int | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.small, ATy.small_rename f x]
    | .str r => by simp only [STy.rename, STy.small, Row.small_rename f r]
    | .fn ks s x => by simp only [STy.rename, STy.small, STy.small_rename _ s, ATy.small_rename _ x]
  theorem ATy.small_rename (f : Nat → Nat) : ∀ x : ATy, (x.rename f).small = x.small
    | .ex ks s => by simp only [ATy.rename, ATy.small, STy.small_rename _ s]
  theorem Row.small_rename (f : Nat → Nat) : ∀ r : Row, (r.rename f).small = r.small
    | .nil => rfl
    | .cons _ s r => by simp only [Row.rename, Row.small, STy.small_rename f s, Row.small_rename f r]
    | .tail t => by simp only [Row.rename, Row.small, Tail.small_rename f t]
  theorem Tail.small_rename (f : Nat → Nat) : ∀ t : Tail, (t.rename f).small = t.small
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.small, Row.small_rename f r]
end

mutual
  theorem STy.plain_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).plain = s.plain
    | .var _ | .int | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.plain, ATy.plain_rename f x]
    | .str r => by simp only [STy.rename, STy.plain, Row.plain_rename f r]
    | .fn ks s x => by simp only [STy.rename, STy.plain, STy.plain_rename _ s, ATy.plain_rename _ x]
  theorem ATy.plain_rename (f : Nat → Nat) : ∀ x : ATy, (x.rename f).plain = x.plain
    | .ex ks s => by simp only [ATy.rename, ATy.plain, STy.plain_rename _ s]
  theorem Row.plain_rename (f : Nat → Nat) : ∀ r : Row, (r.rename f).plain = r.plain
    | .nil => rfl
    | .cons _ s r => by simp only [Row.rename, Row.plain, STy.plain_rename f s, Row.plain_rename f r]
    | .tail t => by simp only [Row.rename, Row.plain, Tail.plain_rename f t]
  theorem Tail.plain_rename (f : Nat → Nat) : ∀ t : Tail, (t.rename f).plain = t.plain
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.plain, Row.plain_rename f r]
end

theorem shift_kinds (ks : List Kind) (Γ : KCtx) : ∀ i k, Γ[i]? = some k → (ks ++ Γ)[i + ks.length]? = some k :=
  fun i k h => by rw [getElem?_append_add]; exact h

theorem STy.Fine.shift {Γ : KCtx} (ks : List Kind) {s : STy} (h : s.Fine Γ) :
    (s.rename (· + ks.length)).Fine (ks ++ Γ) :=
  ⟨STy.wk_shift ks h.1, STy.wf_rename s (shift_kinds ks Γ) h.2⟩

theorem Tail.Fits.shift {Γ : KCtx} (ks : List Kind) {L : List Label} {t : Tail} (h : t.Fits Γ L) :
    (t.rename (· + ks.length)).Fits (ks ++ Γ) L where
  plain := by rw [Tail.plain_rename]; exact h.plain
  fine := h.fine.shift ks
  lacks := h.lacks.rename (r := .tail t) (shift_kinds ks Γ)

theorem Subst.Valid.lift {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) (ks : List Kind) :
    (σ.lift ks.length).Valid (ks ++ Γ) (ks ++ Δ) where
  ty i hi := by
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi
      exact ⟨rfl, by simp only [STy.WK]; rw [List.getElem?_append_left hlt]; exact hi, trivial⟩
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact ⟨by rw [STy.small_rename]; exact (h.ty _ hi).1, (h.ty _ hi).2.shift ks⟩
  row i L hi := by
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; exact Tail.var_fits (by rw [List.getElem?_append_left hlt] at hi ⊢; exact hi)
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact (h.row _ _ hi).shift ks

theorem Wits.Valid.inst {w : Wits} {Γ : KCtx} {ks ks' : List Kind} (h : w.Valid (ks' ++ Γ) ks) :
    (w.inst ks.length ks'.length).Valid (ks ++ Γ) (ks' ++ Γ) where
  ty i hi := by
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi; exact h.ty i hi
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact ⟨rfl, by simp only [STy.WK]; rw [getElem?_append_add]; exact hi, trivial⟩
  row i L hi := by
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi; exact h.row i L hi
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact Tail.var_fits (by rw [getElem?_append_add]; exact hi)

/-! ## Filling in valid choices keeps types well-formed -/

theorem Subst.Valid.wk {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) : σ.WK Γ Δ :=
  ⟨fun i hi => (h.ty i hi).2.1, fun i L hi => (h.row i L hi).fine.1⟩

theorem KCtx.Lacks.subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {j : Nat} {L : List Label}
    (hj : Γ.Lacks j L) : (Row.tail (σ.row j)).Lacks Δ L := by
  obtain ⟨L', hk, hl⟩ := hj
  have hf := (h.row j L' hk).lacks
  refine ⟨fun l hm hL => hf.1 l hm (hl l hL), fun i hi => ?_⟩
  obtain ⟨M, hM, hm⟩ := hf.2 i hi
  exact ⟨M, hM, fun l hL => hm l (hl l hL)⟩

theorem Row.Lacks.subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {r : Row} {L : List Label}
    (hr : r.Lacks Γ L) : (r.subst σ).Lacks Δ L := by
  refine ⟨fun l hl => ?_, fun i hi => ?_⟩
  · rw [Row.subst_labels, List.mem_append] at hl
    rcases hl with hl | hl
    · exact hr.1 l hl
    · cases hj : r.rest with
      | none => simp [hj, restFields] at hl
      | some j => rw [hj] at hl; exact ((hr.2 j hj).subst h).1 l hl
  · rw [Row.subst_rest] at hi
    cases hj : r.rest with
    | none => simp [hj] at hi
    | some j => rw [hj] at hi; exact ((hr.2 j hj).subst h).2 i hi

theorem Row.Ok.subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {r : Row} (hr : r.Ok Γ) :
    (r.subst σ).Ok Δ := by
  obtain ⟨h₁, h₂, h₃⟩ := hr
  cases hj : r.rest with
  | none =>
    have e : (r.subst σ).labels = r.labels := by simp [Row.subst_labels, hj, restFields]
    refine ⟨e ▸ h₁, e ▸ h₂, fun i hi => ?_⟩
    simp [Row.subst_rest, hj] at hi
  | some j =>
    have hl := (h₃ j hj).subst h
    obtain ⟨L, hL, -⟩ := h₃ j hj
    obtain ⟨o₁, o₂, o₃⟩ := (h.row j L hL).fine.2.1
    have e : (r.subst σ).labels = r.labels ++ (Row.tail (σ.row j)).labels := by
      rw [Row.subst_labels, hj]; rfl
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [e, List.nodup_append]
      exact ⟨h₁, o₁, fun a ha b hb hab => hl.1 b hb (hab ▸ ha)⟩
    · rw [e, List.mem_append]; exact fun h => h.elim h₂ o₂
    · rw [Row.subst_rest, hj] at hi
      obtain ⟨M, hM, hm⟩ := hl.2 i hi
      obtain ⟨M', hM', hm'⟩ := o₃ i hi
      rw [hM] at hM'; cases hM'
      refine ⟨M, hM, fun l hl => ?_⟩
      rw [e, List.mem_append] at hl
      exact hl.elim (hm l) (hm' l)

mutual
  theorem STy.wf_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.Valid Γ Δ → s.WK Γ → s.WF Γ →
      (s.subst σ).WF Δ
    | _, _, _, .var i, h, hk, _ => (h.ty i hk).2.2
    | _, _, _, .int, _, _, _ | _, _, _, .bool, _, _, _ => trivial
    | _, _, _, .typ x, h, hk, hs => ATy.wf_subst x h hk hs
    | _, _, _, .str r, h, hk, hs => ⟨hs.1.subst h, Row.wf_subst r h hk hs.2⟩
    | _, _, _, .fn ks s x, h, hk, hs =>
        ⟨STy.wf_subst s (h.lift ks) hk.1 hs.1, ATy.wf_subst x (h.lift ks) hk.2 hs.2⟩
  theorem ATy.wf_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.Valid Γ Δ → x.WK Γ → x.WF Γ →
      (x.subst σ).WF Δ
    | _, _, _, .ex ks s, h, hk, hs => STy.wf_subst s (h.lift ks) hk hs
  theorem Row.wf_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.Valid Γ Δ → r.WK Γ → r.WF Γ →
      (r.subst σ).WF Δ
    | _, _, _, .nil, _, _, _ => trivial
    | _, _, _, .cons _ s r, h, hk, hs => ⟨STy.wf_subst s h hk.1 hs.1, Row.wf_subst r h hk.2 hs.2⟩
    | _, _, _, .tail t, h, hk, hs => Tail.wf_subst t h hk hs
  theorem Tail.wf_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.Valid Γ Δ → t.WK Γ → t.WF Γ →
      (t.subst σ).WF Δ
    | _, _, _, .var j, h, ⟨L, hj⟩, _ => (h.row j L hj).fine.2.2
    | _, _, _, .nest r, h, hk, hs => Row.wf_subst r h hk hs
end

theorem STy.Fine.subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {s : STy} (hs : s.Fine Γ) :
    (s.subst σ).Fine Δ := ⟨STy.wk_subst s h.wk hs.1, STy.wf_subst s h hs.1 hs.2⟩
theorem ATy.Fine.subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {x : ATy} (hs : x.Fine Γ) :
    (x.subst σ).Fine Δ := ⟨ATy.wk_subst x h.wk hs.1, ATy.wf_subst x h hs.1 hs.2⟩

/-! ## Small stays small, plain stays plain

This is where rule 3 is used: a small type mentions no rest, so filling in a rest cannot make it large. -/

mutual
  theorem STy.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.Valid Γ Δ → s.WK Γ →
      s.small = true → (s.subst σ).small = true
    | _, _, _, .var i, h, hk, _ => (h.ty i hk).1
    | _, _, _, .int, _, _, _ | _, _, _, .bool, _, _, _ => rfl
    | _, _, _, .typ x, h, hk, hs => ATy.small_subst x h hk hs
    | _, _, _, .str r, h, hk, hs => Row.small_subst r h hk hs
    | _, _, _, .fn ks s x, h, hk, hs => by
        simp only [STy.small, Bool.and_eq_true] at hs
        simp only [STy.subst, STy.small, Bool.and_eq_true]
        exact ⟨⟨hs.1.1, STy.small_subst s (h.lift ks) hk.1 hs.1.2⟩, ATy.small_subst x (h.lift ks) hk.2 hs.2⟩
  theorem ATy.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.Valid Γ Δ → x.WK Γ →
      x.small = true → (x.subst σ).small = true
    | _, _, _, .ex ks s, h, hk, hs => by
        simp only [ATy.small, Bool.and_eq_true] at hs
        simp only [ATy.subst, ATy.small, Bool.and_eq_true]
        exact ⟨hs.1, STy.small_subst s (h.lift ks) hk hs.2⟩
  theorem Row.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.Valid Γ Δ → r.WK Γ →
      r.small = true → (r.subst σ).small = true
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons _ s r, h, hk, hs => by
        simp only [Row.small, Bool.and_eq_true] at hs
        simp only [Row.subst, Row.small, Bool.and_eq_true]
        exact ⟨STy.small_subst s h hk.1 hs.1, Row.small_subst r h hk.2 hs.2⟩
    | _, _, _, .tail t, h, hk, hs => Tail.small_subst t h hk hs
  theorem Tail.small_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.Valid Γ Δ → t.WK Γ →
      t.small = true → (t.subst σ).small = true
    | _, _, _, .var _, _, _, hs => by cases hs
    | _, _, _, .nest r, h, hk, hs => Row.small_subst r h hk hs
end

mutual
  theorem STy.plain_of_small : ∀ s : STy, s.small = true → s.plain = true
    | .var _, _ | .int, _ | .bool, _ => rfl
    | .typ x, h => ATy.plain_of_small x h
    | .str r, h => Row.plain_of_small r h
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        simp [STy.plain, STy.plain_of_small s hs, ATy.plain_of_small x hx]
  theorem ATy.plain_of_small : ∀ x : ATy, x.small = true → x.plain = true
    | .ex ks s, h => by
        simp only [ATy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨rfl, hs⟩ := h
        simp [ATy.plain, STy.plain_of_small s hs]
  theorem Row.plain_of_small : ∀ r : Row, r.small = true → r.plain = true
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row.small, Bool.and_eq_true] at h
        simp [Row.plain, STy.plain_of_small s h.1, Row.plain_of_small r h.2]
    | .tail t, h => Tail.plain_of_small t h
  theorem Tail.plain_of_small : ∀ t : Tail, t.small = true → t.plain = true
    | .var _, _ => rfl
    | .nest r, h => Row.plain_of_small r h
end

mutual
  theorem STy.plain_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.Valid Γ Δ → s.WK Γ →
      s.plain = true → (s.subst σ).plain = true
    | _, _, _, .var i, h, hk, _ => STy.plain_of_small _ (h.ty i hk).1
    | _, _, _, .int, _, _, _ | _, _, _, .bool, _, _, _ => rfl
    | _, _, _, .typ x, h, hk, hs => ATy.plain_subst x h hk hs
    | _, _, _, .str r, h, hk, hs => Row.plain_subst r h hk hs
    | _, _, _, .fn ks s x, h, hk, hs => by
        simp only [STy.plain, Bool.and_eq_true] at hs
        simp only [STy.subst, STy.plain, Bool.and_eq_true]
        exact ⟨⟨hs.1.1, STy.plain_subst s (h.lift ks) hk.1 hs.1.2⟩, ATy.plain_subst x (h.lift ks) hk.2 hs.2⟩
  theorem ATy.plain_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.Valid Γ Δ → x.WK Γ →
      x.plain = true → (x.subst σ).plain = true
    | _, _, _, .ex ks s, h, hk, hs => by
        simp only [ATy.plain, Bool.and_eq_true] at hs
        simp only [ATy.subst, ATy.plain, Bool.and_eq_true]
        exact ⟨hs.1, STy.plain_subst s (h.lift ks) hk hs.2⟩
  theorem Row.plain_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.Valid Γ Δ → r.WK Γ →
      r.plain = true → (r.subst σ).plain = true
    | _, _, _, .nil, _, _, _ => rfl
    | _, _, _, .cons _ s r, h, hk, hs => by
        simp only [Row.plain, Bool.and_eq_true] at hs
        simp only [Row.subst, Row.plain, Bool.and_eq_true]
        exact ⟨STy.plain_subst s h hk.1 hs.1, Row.plain_subst r h hk.2 hs.2⟩
    | _, _, _, .tail t, h, hk, hs => Tail.plain_subst t h hk hs
  theorem Tail.plain_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.Valid Γ Δ → t.WK Γ →
      t.plain = true → (t.subst σ).plain = true
    | _, _, _, .var j, h, ⟨L, hj⟩, _ => (h.row j L hj).plain
    | _, _, _, .nest r, h, hk, hs => Row.plain_subst r h hk hs
end

theorem Tail.Fits.subst {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) {L : List Label} {t : Tail}
    (ht : t.Fits Γ L) : (t.subst σ).Fits Δ L where
  plain := Tail.plain_subst t h ht.fine.1 ht.plain
  fine := ht.fine.subst h
  lacks := ht.lacks.subst h

/-- **Valid choices stay valid** when outer variables are filled in. -/
theorem Wits.Valid.subst {w : Wits} {σ : Subst} {Γ Δ : KCtx} {ks : List Kind} (h : σ.Valid Γ Δ)
    (hw : w.Valid Γ ks) : (w.subst σ).Valid Δ ks where
  ty i hi := ⟨STy.small_subst _ h (hw.ty i hi).2.1 (hw.ty i hi).1, (hw.ty i hi).2.subst h⟩
  row i L hi := (hw.row i L hi).subst h

end OneML
