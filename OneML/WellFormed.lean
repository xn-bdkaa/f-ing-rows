import OneML.ElabTyped
import OneML.Rules

/-!
# OneML: well-formed types

`WF Γ`: in every record the labels are distinct, none is the reserved `•`, and a rest contains none of the labels
next to it; and constructor arguments are in canonical form. Kinds are kept apart (`WK`). `Fine` is both, and is
what the checker decides (`STy.fine_iff`).

`Subst.Valid` and `Wits.Valid` say that what is filled in is of the right kind and well-formed. Filling in keeps
types well-formed (`STy.Fine.subst`), canonical arguments included (`STy.canon_subst`).
-/

namespace OneML

open Fw (Tm)

/-- `Γ ⊢ ρ_j` contains none of `L`. -/
def KCtx.Lacks (Γ : KCtx) (j : Nat) (L : List Label) : Prop :=
  ∃ L', Γ[j]? = some (.row L') ∧ ∀ l ∈ L, l ∈ L'

theorem KCtx.lacksB_iff {Γ : KCtx} {j : Nat} {L : List Label} : Γ.lacksB j L = true ↔ Γ.Lacks j L := by
  unfold KCtx.lacksB KCtx.Lacks
  cases h : Γ[j]? with
  | none => simp
  | some k => cases k with
    | ty _ => simp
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

theorem Row.okB_iff {Γ : KCtx} {r : Row} : r.okB Γ = true ↔ r.Ok Γ := by
  unfold Row.okB Row.Ok
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  refine and_congr (by simp) (and_congr (by simp) ?_)
  cases h : r.rest with
  | none => simp
  | some j => simp [KCtx.lacksB_iff]

mutual
  def STy.WF (Γ : KCtx) : STy → Prop
    | .var _ as => as.canon = as ∧ as.WF Γ
    | .int | .bool => True
    | .typ x => x.WF Γ
    | .str r => r.Ok Γ ∧ r.WF Γ
    | .fn ks s x => s.WF (ks ++ Γ) ∧ x.WF (ks ++ Γ)
    | .mu n b as => b.canon = b ∧ b.WF (muK n ++ Γ) ∧ as.canon = as ∧ as.WF Γ
    | .sum r => r.Ok Γ ∧ r.WF Γ
    | .pfn ks s t => s.WF (ks ++ Γ) ∧ t.WF (ks ++ Γ)
  def STys.WF (Γ : KCtx) : STys → Prop
    | .nil => True
    | .cons a as => a.WF Γ ∧ as.WF Γ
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

/-- Well-kinded and well-formed. -/
def STy.Fine (Γ : KCtx) (s : STy) : Prop := s.WK Γ ∧ s.WF Γ
def ATy.Fine (Γ : KCtx) (x : ATy) : Prop := x.WK Γ ∧ x.WF Γ

mutual
  theorem STy.fine_iff : ∀ {Γ : KCtx} (s : STy), s.fine Γ = true ↔ s.WK Γ ∧ s.WF Γ
    | Γ, .var i as => by
        simp only [STy.fine, Bool.and_eq_true, STys.fine_iff as, STy.WK, STy.WF]
        cases h : Γ[i]? with
        | none => simp
        | some k => cases k with
          | row L => simp
          | ty n =>
            simp only [beq_iff_eq, Option.some.injEq, Kind.ty.injEq]
            exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a.symm, c, b⟩, d, e⟩, fun ⟨⟨a, c, b⟩, d, e⟩ => ⟨a.symm, b, c, d, e⟩⟩
    | _, .int => by simp [STy.fine, STy.WK, STy.WF]
    | _, .bool => by simp [STy.fine, STy.WK, STy.WF]
    | _, .typ x => by simp only [STy.fine, STy.WK, STy.WF, ATy.fine_iff x]
    | _, .str r => by
        simp only [STy.fine, STy.WK, STy.WF, Bool.and_eq_true, Row.fine_iff r, Row.okB_iff]
        exact and_left_comm
    | _, .fn ks s x => by
        simp only [STy.fine, STy.WK, STy.WF, Bool.and_eq_true, STy.fine_iff s, ATy.fine_iff x]
        exact and_and_and_comm
    | _, .mu n b as => by
        simp only [STy.fine, Bool.and_eq_true, STy.fine_iff b, STys.fine_iff as, STy.WK, STy.WF, beq_iff_eq]
        constructor
        · rintro ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f, g, h, i⟩; exact ⟨⟨⟨c, a⟩, e, g, f⟩, d, b, h, i⟩
        · rintro ⟨⟨⟨c, a⟩, e, g, f⟩, d, b, h, i⟩; exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f, g, h, i⟩
    | _, .sum r => by
        simp only [STy.fine, STy.WK, STy.WF, Bool.and_eq_true, Row.fine_iff r, Row.okB_iff]
        exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨a, b, c, d⟩⟩
    | _, .pfn ks s x => by
        simp only [STy.fine, STy.WK, STy.WF, Bool.and_eq_true, STy.fine_iff s, STy.fine_iff x]
        exact and_and_and_comm
  theorem STys.fine_iff : ∀ {Γ : KCtx} (as : STys),
      as.fine Γ = true ↔ as.WK Γ ∧ as.small = true ∧ as.canon = as ∧ as.WF Γ
    | _, .nil => by simp [STys.fine, STys.WK, STys.WF, STys.small, STys.canon]
    | _, .cons a as => by
        simp only [STys.fine, STys.WK, STys.WF, STys.small, STys.canon, Bool.and_eq_true, STy.fine_iff a,
          STys.fine_iff as, beq_iff_eq, STys.cons.injEq]
        constructor
        · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e, f, g, h⟩; exact ⟨⟨a, e⟩, ⟨c, f⟩, ⟨d, g⟩, b, h⟩
        · rintro ⟨⟨a, e⟩, ⟨c, f⟩, ⟨d, g⟩, b, h⟩; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e, f, g, h⟩
  theorem ATy.fine_iff : ∀ {Γ : KCtx} (x : ATy), x.fine Γ = true ↔ x.WK Γ ∧ x.WF Γ
    | _, .ex ks s => by simp only [ATy.fine, ATy.WK, ATy.WF, STy.fine_iff s]
  theorem Row.fine_iff : ∀ {Γ : KCtx} (r : Row), r.fine Γ = true ↔ r.WK Γ ∧ r.WF Γ
    | _, .nil => by simp [Row.fine, Row.WK, Row.WF]
    | _, .cons _ s r => by
        simp only [Row.fine, Row.WK, Row.WF, Bool.and_eq_true, STy.fine_iff s, Row.fine_iff r]
        exact and_and_and_comm
    | _, .tail t => by simp only [Row.fine, Row.WK, Row.WF, Tail.fine_iff t]
  theorem Tail.fine_iff : ∀ {Γ : KCtx} (t : Tail), t.fine Γ = true ↔ t.WK Γ ∧ t.WF Γ
    | Γ, .var j => by
        simp only [Tail.fine, Tail.WK, Tail.WF, and_true]
        cases h : Γ[j]? with
        | none => simp
        | some k => cases k <;> simp
    | _, .nest r => by simp only [Tail.fine, Tail.WK, Tail.WF, Row.fine_iff r]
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

/-! ## Fields and rests after renaming -/

mutual
  theorem Row.rename_fields (f : Nat → Nat) : ∀ r : Row, (r.rename f).fields = r.fields.map fun q => (q.1, q.2.rename f)
    | .nil => rfl
    | .cons l s r => by simp only [Row.rename, Row.fields, List.map_cons, Row.rename_fields f r]
    | .tail t => by simp only [Row.rename, Row.fields, Tail.rename_fields f t]
  theorem Tail.rename_fields (f : Nat → Nat) : ∀ t : Tail, (t.rename f).fields = t.fields.map fun q => (q.1, q.2.rename f)
    | .var j => by rfl
    | .nest r => by simp only [Tail.rename, Tail.fields, Row.rename_fields f r]
end

theorem Row.rename_labels (f : Nat → Nat) (r : Row) : (r.rename f).labels = r.labels := by
  simp only [Row.labels, Row.rename_fields, List.map_map]; rfl

mutual
  theorem Row.rename_rest (f : Nat → Nat) : ∀ r : Row, (r.rename f).rest = r.rest.map f
    | .nil => rfl
    | .cons l s r => by simp only [Row.rename, Row.rest, Row.rename_rest f r]
    | .tail t => by simp only [Row.rename, Row.rest, Tail.rename_rest f t]
  theorem Tail.rename_rest (f : Nat → Nat) : ∀ t : Tail, (t.rename f).rest = t.rest.map f
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.rest, Row.rename_rest f r]
end

mutual
  theorem Row.gs_fields (g : GSub) : ∀ r : Row, (r.gs g).fields = r.fields.map fun q => (q.1, q.2.gs g)
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, Row.fields, List.map_cons, Row.gs_fields g r]
    | .tail t => by simp only [Row.gs, Row.fields, Tail.gs_fields g t]
  theorem Tail.gs_fields (g : GSub) : ∀ t : Tail, (t.gs g).fields = t.fields.map fun q => (q.1, q.2.gs g)
    | .var j => by simp only [Tail.gs]; cases g.row j <;> rfl
    | .nest r => by simp only [Tail.gs, Tail.fields, Row.gs_fields g r]
end

theorem Row.gs_labels (g : GSub) (r : Row) : (r.gs g).labels = r.labels := by
  simp only [Row.labels, Row.gs_fields, List.map_map]; rfl

mutual
  /-- A small record is closed. -/
  theorem Row.rest_of_small : ∀ r : Row, r.small = true → r.rest = none
    | .nil, _ => rfl
    | .cons _ s r, h => by
        simp only [Row.small, Bool.and_eq_true] at h
        simp only [Row.rest, Row.rest_of_small r h.2]
    | .tail t, h => Tail.rest_of_small t h
  theorem Tail.rest_of_small : ∀ t : Tail, t.small = true → t.rest = none
    | .var _, h => by cases h
    | .nest r, h => Row.rest_of_small r h
end

/-! ## Canonical forms, after renaming and filling in -/

theorem insertField_map (g : STy → STy) (l : Label) (s : STy) : ∀ fs : List (Label × STy),
    insertField (l, g s) (fs.map fun f => (f.1, g f.2)) = (insertField (l, s) fs).map fun f => (f.1, g f.2)
  | [] => rfl
  | f :: fs => by
      simp only [List.map_cons, insertField]
      split
      · rfl
      · simp only [List.map_cons, insertField_map g l s fs]

theorem Row.ofFlat_rename (f : Nat → Nat) : ∀ (fs : List (Label × STy)) (t : Option Nat),
    (Row.ofFlat fs t).rename f = Row.ofFlat (fs.map fun p => (p.1, p.2.rename f)) (t.map f)
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp only [Row.ofFlat, Row.rename, List.map_cons, Row.ofFlat_rename f fs t]
theorem Row.ofFlat_gs (g : GSub) : ∀ (fs : List (Label × STy)),
    (Row.ofFlat fs none).gs g = Row.ofFlat (fs.map fun p => (p.1, p.2.gs g)) none
  | [] => rfl
  | (l, s) :: fs => by simp only [Row.ofFlat, Row.gs, List.map_cons, Row.ofFlat_gs g fs]
theorem Row.ofFlat_subst (σ : Subst) : ∀ (fs : List (Label × STy)),
    (Row.ofFlat fs none).subst σ = Row.ofFlat (fs.map fun p => (p.1, p.2.subst σ)) none
  | [] => rfl
  | (l, s) :: fs => by simp only [Row.ofFlat, Row.subst, List.map_cons, Row.ofFlat_subst σ fs]

mutual
  theorem STy.canon_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).canon = s.canon.rename f
    | .var _ as => by simp only [STy.rename, STy.canon, STys.canon_rename f as]
    | .int => rfl
    | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.canon, ATy.canon_rename f x]
    | .str r => by simp only [STy.rename, STy.canon, Row.canon_rename f r, Row.rename_rest, Row.ofFlat_rename]
    | .fn ks s x => by simp only [STy.rename, STy.canon, STy.canon_rename _ s, ATy.canon_rename _ x]
    | .mu n b as => by simp only [STy.rename, STy.canon, STy.canon_rename _ b, STys.canon_rename f as]
    | .sum r => by simp only [STy.rename, STy.canon, Row.canon_rename f r, Row.rename_rest, Row.ofFlat_rename]
    | .pfn ks s x => by simp only [STy.rename, STy.canon, STy.canon_rename _ s, STy.canon_rename _ x]
  theorem STys.canon_rename (f : Nat → Nat) : ∀ as : STys, (as.rename f).canon = as.canon.rename f
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STys.canon, STy.canon_rename f a, STys.canon_rename f as]
  theorem ATy.canon_rename (f : Nat → Nat) : ∀ x : ATy, (x.rename f).canon = x.canon.rename f
    | .ex ks s => by simp only [ATy.rename, ATy.canon, STy.canon_rename _ s]
  theorem Row.canon_rename (f : Nat → Nat) : ∀ r : Row,
      (r.rename f).canon = r.canon.map fun p => (p.1, p.2.rename f)
    | .nil => rfl
    | .cons l s r => by
        simp only [Row.rename, Row.canon, STy.canon_rename f s, Row.canon_rename f r]
        exact insertField_map (STy.rename f) l _ _
    | .tail t => by simp only [Row.rename, Row.canon, Tail.canon_rename f t]
  theorem Tail.canon_rename (f : Nat → Nat) : ∀ t : Tail,
      (t.rename f).canon = t.canon.map fun p => (p.1, p.2.rename f)
    | .var _ => rfl
    | .nest r => by simp only [Tail.rename, Tail.canon, Row.canon_rename f r]
end

/-! ## Renaming -/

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

theorem Row.Ok.of_kinds {Γ Δ : KCtx} {r : Row} (h : r.Ok Γ) (e : Γ = Δ) : r.Ok Δ := e ▸ h

mutual
  theorem STy.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → s.WF Γ → (s.rename f).WF Δ
    | _, _, .var _ as, h, hs => ⟨by rw [STys.canon_rename, hs.1], STys.wf_rename as h hs.2⟩
    | _, _, .int, _, _ => trivial
    | _, _, .bool, _, _ => trivial
    | _, _, .typ x, h, hs => ATy.wf_rename x h hs
    | _, _, .str r, h, hs => ⟨hs.1.rename h, Row.wf_rename r h hs.2⟩
    | _, _, .fn ks s x, h, hs =>
        ⟨STy.wf_rename s (liftR_kinds ks h) hs.1, ATy.wf_rename x (liftR_kinds ks h) hs.2⟩
    | _, _, .mu n b as, h, hs => ⟨by rw [STy.canon_rename, hs.1], STy.wf_rename b (liftR_kinds (muK n) h) hs.2.1,
        by rw [STys.canon_rename, hs.2.2.1], STys.wf_rename as h hs.2.2.2⟩
    | _, _, .sum r, h, hs => ⟨hs.1.rename h, Row.wf_rename r h hs.2⟩
    | _, _, .pfn ks s x, h, hs =>
        ⟨STy.wf_rename s (liftR_kinds ks h) hs.1, STy.wf_rename x (liftR_kinds ks h) hs.2⟩
  theorem STys.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STys),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → s.WF Γ → (s.rename f).WF Δ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons a as, h, hs => ⟨STy.wf_rename a h hs.1, STys.wf_rename as h hs.2⟩
  theorem ATy.wf_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (x : ATy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → x.WF Γ → (x.rename f).WF Δ
    | _, _, .ex ks s, h, hs => STy.wf_rename s (liftR_kinds ks h) hs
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

mutual
  theorem STy.plain_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).plain = s.plain
    | .var _ _ => rfl
    | .int => rfl
    | .bool => rfl
    | .typ x => by simp only [STy.rename, STy.plain, ATy.plain_rename f x]
    | .str r => by simp only [STy.rename, STy.plain, Row.plain_rename f r]
    | .fn ks s x => by simp only [STy.rename, STy.plain, STy.plain_rename _ s, ATy.plain_rename _ x]
    | .mu _ _ _ => rfl
    | .sum r => by simp only [STy.rename, STy.plain, Row.plain_rename f r]
    | .pfn ks s x => by simp only [STy.rename, STy.plain, STy.plain_rename _ s, STy.plain_rename _ x]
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

theorem STy.Fine.shift {Γ : KCtx} (ks : List Kind) {s : STy} (h : s.Fine Γ) :
    (s.rename (· + ks.length)).Fine (ks ++ Γ) :=
  ⟨STy.wk_shift ks h.1, STy.wf_rename s (shift_kinds ks Γ) h.2⟩

/-! ## Applying a constructor -/

structure GSub.Valid (g : GSub) (Γ Δ : KCtx) : Prop where
  wk : g.WK Γ Δ
  gnd : ∀ i n t, Γ[i]? = some (.ty n) → g.ty i = .gnd t → t.canon = t ∧ t.WF Δ

theorem GSub.Valid.lift {g : GSub} {Γ Δ : KCtx} (h : g.Valid Γ Δ) (ks : List Kind) :
    (g.lift ks.length).Valid (ks ++ Γ) (ks ++ Δ) where
  wk := h.wk.lift ks
  gnd i n t hi ht := by
    simp only [GSub.lift] at ht
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt] at ht; cases ht
    · rw [ite_eq_right hlt] at ht
      rw [List.getElem?_append_right (by omega)] at hi
      cases e : g.ty (i - ks.length) with
      | ren j => rw [e] at ht; cases ht
      | gnd t' =>
        rw [e] at ht; cases ht
        have := h.gnd _ _ _ hi e
        exact ⟨by rw [STy.canon_rename, this.1], STy.wf_rename t' (shift_kinds ks Δ) this.2⟩

theorem STys.get_wf {Γ : KCtx} : ∀ {as : STys} (i : Nat), as.canon = as → as.WF Γ →
    (as.get i).canon = as.get i ∧ (as.get i).WF Γ
  | .nil, _, _, _ => ⟨rfl, trivial⟩
  | .cons _ _, 0, c, h => by simp only [STys.canon, STys.cons.injEq] at c; exact ⟨c.1, h.1⟩
  | .cons _ as, i + 1, c, h => by
      simp only [STys.canon, STys.cons.injEq] at c; exact STys.get_wf (as := as) i c.2 h.2

theorem argG_valid {Γ : KCtx} (n : Nat) {as : STys} (hm : as.small = true) (h : as.WK Γ) (hc : as.canon = as)
    (hw : as.WF Γ) : (argG n as).Valid (tyKinds n ++ Γ) Γ where
  wk := argG_wk n hm h
  gnd i m t _ ht := by
    simp only [argG] at ht
    split at ht
    · cases ht; exact STys.get_wf i hc hw
    · cases ht

mutual
  theorem STy.canon_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : STy), g.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.gs g).canon = s.canon.gs g
    | g, Γ, Δ, .var i as, h, hk, hw, _ => by
        simp only [STy.gs, STy.canon]
        cases e : g.ty i with
        | ren j => simp only [STy.canon, STys.canon_gs as h hk.2.2 hw.2 hk.2.1]
        | gnd t => exact (h.gnd _ _ _ hk.1 e).1
    | _, _, _, .int, _, _, _, _ => rfl
    | _, _, _, .bool, _, _, _, _ => rfl
    | _, _, _, .typ x, h, hk, hw, hm => by simp only [STy.gs, STy.canon, ATy.canon_gs x h hk hw hm]
    | g, _, _, .str r, h, hk, hw, hm => by
        have h₁ : (r.gs g).rest = none := Row.rest_of_small _ (Row.small_gs r h.wk hk hm)
        simp only [STy.gs, STy.canon, h₁, Row.rest_of_small r hm, Row.canon_gs r h hk hw.2 hm, Row.ofFlat_gs]
    | _, _, _, .fn ks s x, h, hk, hw, hm => by
        simp only [STy.small, Bool.and_eq_true] at hm
        simp only [STy.gs, STy.canon, STy.canon_gs s (h.lift ks) hk.1 hw.1 hm.1.2,
          ATy.canon_gs x (h.lift ks) hk.2 hw.2 hm.2]
    | _, _, _, .mu n b as, h, hk, hw, _ => by
        simp only [STy.gs, STy.canon, STy.canon_gs b (h.lift (muK n)) hk.1.2 hw.2.1 hk.1.1,
          STys.canon_gs as h hk.2.2.2 hw.2.2.2 hk.2.2.1]
    | g, _, _, .sum r, h, hk, hw, hm => by
        have h₁ : (r.gs g).rest = none := Row.rest_of_small _ (Row.small_gs r h.wk hk.2 hm)
        simp only [STy.gs, STy.canon, h₁, Row.rest_of_small r hm, Row.canon_gs r h hk.2 hw.2 hm, Row.ofFlat_gs]
    | _, _, _, .pfn _ _ _, _, _, _, hm => by cases hm
  theorem STys.canon_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : STys), g.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.gs g).canon = s.canon.gs g
    | _, _, _, .nil, _, _, _, _ => rfl
    | _, _, _, .cons a as, h, hk, hw, hm => by
        simp only [STys.small, Bool.and_eq_true] at hm
        simp only [STys.gs, STys.canon, STy.canon_gs a h hk.1 hw.1 hm.1, STys.canon_gs as h hk.2 hw.2 hm.2]
  theorem ATy.canon_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : ATy), g.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.gs g).canon = s.canon.gs g
    | _, _, _, .ex ks s, h, hk, hw, hm => by
        simp only [ATy.small, Bool.and_eq_true] at hm
        simp only [ATy.gs, ATy.canon, STy.canon_gs s (h.lift ks) hk hw hm.2]
  theorem Row.canon_gs : ∀ {g : GSub} {Γ Δ : KCtx} (r : Row), g.Valid Γ Δ → r.WK Γ → r.WF Γ → r.small = true →
      (r.gs g).canon = r.canon.map fun p => (p.1, p.2.gs g)
    | _, _, _, .nil, _, _, _, _ => rfl
    | g, _, _, .cons l s r, h, hk, hw, hm => by
        simp only [Row.small, Bool.and_eq_true] at hm
        simp only [Row.gs, Row.canon, STy.canon_gs s h hk.1 hw.1 hm.1, Row.canon_gs r h hk.2 hw.2 hm.2]
        exact insertField_map (STy.gs g) l _ _
    | _, _, _, .tail t, h, hk, hw, hm => Tail.canon_gs t h hk hw hm
  theorem Tail.canon_gs : ∀ {g : GSub} {Γ Δ : KCtx} (t : Tail), g.Valid Γ Δ → t.WK Γ → t.WF Γ → t.small = true →
      (t.gs g).canon = t.canon.map fun p => (p.1, p.2.gs g)
    | _, _, _, .var _, _, _, _, hm => by cases hm
    | _, _, _, .nest r, h, hk, hw, hm => Row.canon_gs r h hk hw hm
end

mutual
  theorem STy.wf_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : STy), g.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.gs g).WF Δ
    | g, _, _, .var i as, h, hk, hw, _ => by
        simp only [STy.gs]
        cases e : g.ty i with
        | ren j =>
          exact ⟨by rw [STys.canon_gs as h hk.2.2 hw.2 hk.2.1, hw.1], STys.wf_gs as h hk.2.2 hw.2 hk.2.1⟩
        | gnd t => exact (h.gnd _ _ _ hk.1 e).2
    | _, _, _, .int, _, _, _, _ => trivial
    | _, _, _, .bool, _, _, _, _ => trivial
    | _, _, _, .typ x, h, hk, hw, hm => ATy.wf_gs x h hk hw hm
    | g, _, _, .str r, h, hk, hw, hm => by
        have h₁ : (r.gs g).rest = none := Row.rest_of_small _ (Row.small_gs r h.wk hk hm)
        exact ⟨⟨by rw [Row.gs_labels]; exact hw.1.1, by rw [Row.gs_labels]; exact hw.1.2.1,
          fun j hj => by rw [h₁] at hj; cases hj⟩, Row.wf_gs r h hk hw.2 hm⟩
    | _, _, _, .fn ks s x, h, hk, hw, hm => by
        simp only [STy.small, Bool.and_eq_true] at hm
        exact ⟨STy.wf_gs s (h.lift ks) hk.1 hw.1 hm.1.2, ATy.wf_gs x (h.lift ks) hk.2 hw.2 hm.2⟩
    | _, _, _, .mu n b as, h, hk, hw, _ =>
        ⟨by rw [STy.canon_gs b (h.lift (muK n)) hk.1.2 hw.2.1 hk.1.1, hw.1],
          STy.wf_gs b (h.lift (muK n)) hk.1.2 hw.2.1 hk.1.1,
          by rw [STys.canon_gs as h hk.2.2.2 hw.2.2.2 hk.2.2.1, hw.2.2.1], STys.wf_gs as h hk.2.2.2 hw.2.2.2 hk.2.2.1⟩
    | g, _, _, .sum r, h, hk, hw, hm => by
        have h₁ : (r.gs g).rest = none := Row.rest_of_small _ (Row.small_gs r h.wk hk.2 hm)
        exact ⟨⟨by rw [Row.gs_labels]; exact hw.1.1, by rw [Row.gs_labels]; exact hw.1.2.1,
          fun j hj => by rw [h₁] at hj; cases hj⟩, Row.wf_gs r h hk.2 hw.2 hm⟩
    | _, _, _, .pfn _ _ _, _, _, _, hm => by cases hm
  theorem STys.wf_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : STys), g.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.gs g).WF Δ
    | _, _, _, .nil, _, _, _, _ => trivial
    | _, _, _, .cons a as, h, hk, hw, hm => by
        simp only [STys.small, Bool.and_eq_true] at hm
        exact ⟨STy.wf_gs a h hk.1 hw.1 hm.1, STys.wf_gs as h hk.2 hw.2 hm.2⟩
  theorem ATy.wf_gs : ∀ {g : GSub} {Γ Δ : KCtx} (s : ATy), g.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.gs g).WF Δ
    | _, _, _, .ex ks s, h, hk, hw, hm => by
        simp only [ATy.small, Bool.and_eq_true] at hm
        exact STy.wf_gs s (h.lift ks) hk hw hm.2
  theorem Row.wf_gs : ∀ {g : GSub} {Γ Δ : KCtx} (r : Row), g.Valid Γ Δ → r.WK Γ → r.WF Γ → r.small = true →
      (r.gs g).WF Δ
    | _, _, _, .nil, _, _, _, _ => trivial
    | _, _, _, .cons l s r, h, hk, hw, hm => by
        simp only [Row.small, Bool.and_eq_true] at hm
        exact ⟨STy.wf_gs s h hk.1 hw.1 hm.1, Row.wf_gs r h hk.2 hw.2 hm.2⟩
    | _, _, _, .tail t, h, hk, hw, hm => Tail.wf_gs t h hk hw hm
  theorem Tail.wf_gs : ∀ {g : GSub} {Γ Δ : KCtx} (t : Tail), g.Valid Γ Δ → t.WK Γ → t.WF Γ → t.small = true →
      (t.gs g).WF Δ
    | _, _, _, .var _, _, _, _, hm => by cases hm
    | _, _, _, .nest r, h, hk, hw, hm => Row.wf_gs r h hk hw hm
end

/-! ## Valid choices -/

/-- The body is canonical and well-formed. -/
def Con.WF (Γ : KCtx) (c : Con) : Prop := c.body.canon = c.body ∧ c.body.WF (tyKinds c.arity ++ Γ)

/-- `t` may stand for a rest of kind `Row \ L`. -/
structure Tail.Fits (Γ : KCtx) (L : List Label) (t : Tail) : Prop where
  plain : t.plain = true
  fine : (STy.str (.tail t)).Fine Γ
  lacks : (Row.tail t).Lacks Γ L

structure Subst.Valid (σ : Subst) (Γ Δ : KCtx) : Prop where
  wk : σ.WK Γ Δ
  con : ∀ i n c, Γ[i]? = some (.ty n) → σ.ty i = .con c → c.WF Δ
  row : ∀ i L, Γ[i]? = some (.row L) → (σ.row i).Fits Δ L

/-- Valid choices for the variables `ks`. -/
def Wits.Valid (w : Wits) (Γ : KCtx) (ks : List Kind) : Prop :=
  ∀ (i : Nat) (k : Kind), ks[i]? = some k → match k with
    | .ty n => (w.ty i).arity = n ∧ (w.ty i).WK Γ ∧ (w.ty i).WF Γ
    | .row L => (w.row i).Fits Γ L

theorem Con.okAt_iff {Γ : KCtx} {n : Nat} {c : Con} : c.okAt Γ n = true ↔ c.arity = n ∧ c.WK Γ ∧ c.WF Γ := by
  simp only [Con.okAt, Bool.and_eq_true, beq_iff_eq, STy.fine_iff, Con.WK, Con.WF]
  constructor
  · rintro ⟨⟨⟨rfl, a⟩, b⟩, c, d⟩; exact ⟨rfl, ⟨a, c⟩, b, d⟩
  · rintro ⟨rfl, ⟨a, c⟩, b, d⟩; exact ⟨⟨⟨rfl, a⟩, b⟩, c, d⟩

theorem Tail.okAt_iff {Γ : KCtx} {L : List Label} {t : Tail} : t.okAt Γ L = true ↔ t.Fits Γ L := by
  simp only [Tail.okAt, Bool.and_eq_true, STy.fine_iff, Row.lacksB_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem Wits.ok_iff {w : Wits} {Γ : KCtx} {ks : List Kind} : w.ok Γ ks = true ↔ w.Valid Γ ks := by
  simp only [Wits.ok, List.all_eq_true, List.mem_range, Wits.Valid]
  constructor
  · intro h i k hi
    have := h i (List.getElem?_eq_some_iff.mp hi).1
    simp only [hi] at this
    cases k with
    | ty n => exact Con.okAt_iff.mp this
    | row L => exact Tail.okAt_iff.mp this
  · intro h i hi
    have := h i _ (List.getElem?_eq_getElem hi)
    rw [List.getElem?_eq_getElem hi]
    revert this
    cases ks[i] with
    | ty n => exact Con.okAt_iff.mpr
    | row L => exact Tail.okAt_iff.mpr

theorem Tail.var_fits {Γ : KCtx} {j : Nat} {L : List Label} (h : Γ[j]? = some (.row L)) :
    (Tail.var j).Fits Γ L where
  plain := rfl
  fine := ⟨⟨L, h⟩, ⟨by simp [Row.labels, Row.fields, Tail.fields], by simp [Row.labels, Row.fields, Tail.fields],
    fun i hi => ⟨L, by simp only [Row.rest, Tail.rest, Option.some.injEq] at hi; exact hi ▸ h,
      by simp [Row.labels, Row.fields, Tail.fields]⟩⟩,
    trivial⟩
  lacks := ⟨by simp [Row.labels, Row.fields, Tail.fields],
    fun i hi => ⟨L, by simp only [Row.rest, Tail.rest, Option.some.injEq] at hi; exact hi ▸ h, fun _ h => h⟩⟩

theorem Tail.Fits.shift {Γ : KCtx} (ks : List Kind) {L : List Label} {t : Tail} (h : t.Fits Γ L) :
    (t.rename (· + ks.length)).Fits (ks ++ Γ) L where
  plain := by rw [Tail.plain_rename]; exact h.plain
  fine := h.fine.shift ks
  lacks := h.lacks.rename (r := .tail t) (shift_kinds ks Γ)

theorem Con.WF.shift {Γ : KCtx} (ks : List Kind) {c : Con} (h : c.WF Γ) :
    (c.rename (· + ks.length)).WF (ks ++ Γ) := by
  have := STy.wf_rename c.body (liftR_kinds (tyKinds c.arity) (shift_kinds ks Γ)) h.2
  rw [tyKinds_length] at this
  exact ⟨by simp only [Con.rename, STy.canon_rename, h.1], this⟩

theorem Subst.Valid.lift {σ : Subst} {Γ Δ : KCtx} (h : σ.Valid Γ Δ) (ks : List Kind) :
    (σ.lift ks.length).Valid (ks ++ Γ) (ks ++ Δ) where
  wk := h.wk.lift ks
  con i n c hi hc := by
    simp only [Subst.lift] at hc
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt] at hc; cases hc
    · rw [ite_eq_right hlt] at hc
      rw [List.getElem?_append_right (by omega)] at hi
      cases e : σ.ty (i - ks.length) with
      | ren j => rw [e] at hc; cases hc
      | con c' => rw [e] at hc; cases hc; exact (h.con _ _ _ hi e).shift ks
  row i L hi := by
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; exact Tail.var_fits (by rw [List.getElem?_append_left hlt] at hi ⊢; exact hi)
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact (h.row _ _ hi).shift ks

theorem Wits.Valid.wk {w : Wits} {Γ : KCtx} {ks : List Kind} (h : w.Valid Γ ks) : w.WK Γ ks :=
  Wits.wk_of_ok (Wits.ok_iff.mpr h)

theorem Wits.Valid.inst {w : Wits} {Γ : KCtx} {ks : List Kind} (ks' : List Kind) (h : w.Valid (ks' ++ Γ) ks) :
    (w.inst ks.length ks'.length).Valid (ks ++ Γ) (ks' ++ Γ) where
  wk := h.wk.inst ks'
  con i n c hi hc := by
    simp only [Wits.inst] at hc
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt] at hc; rw [List.getElem?_append_left hlt] at hi
      cases hc; exact (h i _ hi).2.2
    · rw [ite_eq_right hlt] at hc; cases hc
  row i L hi := by
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi; exact h i _ hi
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact Tail.var_fits (by rw [getElem?_append_add]; exact hi)

/-! ## Filling in valid choices keeps types well-formed -/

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
  theorem STy.canon_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.subst σ).canon = s.canon.subst σ
    | σ, Γ, Δ, .var i as, h, hk, hw, _ => by
        have e₁ := STys.canon_subst as h hk.2.2 hw.2 hk.2.1
        have wk := h.wk.1 _ _ hk.1
        simp only [STy.subst, STy.canon]
        cases e : σ.ty i with
        | ren j => simp only [STy.canon, e₁]
        | con c =>
          rw [e] at wk
          have hc := h.con _ _ _ hk.1 e
          have e₂ : (as.subst σ).canon = as.subst σ := by rw [e₁, hw.1]
          rw [STy.canon_gs c.body (argG_valid c.arity (STys.small_subst as h.wk hk.2.2 hk.2.1)
            (STys.wk_subst as h.wk hk.2.2) e₂ (STys.wf_subst as h hk.2.2 hw.2)) wk.2.2 hc.2 wk.2.1, hc.1, hw.1]
    | _, _, _, .int, _, _, _, _ => rfl
    | _, _, _, .bool, _, _, _, _ => rfl
    | _, _, _, .typ x, h, hk, hw, hm => by simp only [STy.subst, STy.canon, ATy.canon_subst x h hk hw hm]
    | σ, _, _, .str r, h, hk, hw, hm => by
        have h₁ : (r.subst σ).rest = none := Row.rest_of_small _ (Row.small_subst r h.wk hk hm)
        simp only [STy.subst, STy.canon, h₁, Row.rest_of_small r hm, Row.canon_subst r h hk hw.2 hm, Row.ofFlat_subst]
    | _, _, _, .fn ks s x, h, hk, hw, hm => by
        simp only [STy.small, Bool.and_eq_true] at hm
        simp only [STy.subst, STy.canon, STy.canon_subst s (h.lift ks) hk.1 hw.1 hm.1.2,
          ATy.canon_subst x (h.lift ks) hk.2 hw.2 hm.2]
    | _, _, _, .mu n b as, h, hk, hw, _ => by
        simp only [STy.subst, STy.canon, STy.canon_subst b (h.lift (muK n)) hk.1.2 hw.2.1 hk.1.1,
          STys.canon_subst as h hk.2.2.2 hw.2.2.2 hk.2.2.1]
    | σ, _, _, .sum r, h, hk, hw, hm => by
        have h₁ : (r.subst σ).rest = none := Row.rest_of_small _ (Row.small_subst r h.wk hk.2 hm)
        simp only [STy.subst, STy.canon, h₁, Row.rest_of_small r hm, Row.canon_subst r h hk.2 hw.2 hm, Row.ofFlat_subst]
    | _, _, _, .pfn _ _ _, _, _, _, hm => by cases hm
  theorem STys.canon_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STys), σ.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.subst σ).canon = s.canon.subst σ
    | _, _, _, .nil, _, _, _, _ => rfl
    | _, _, _, .cons a as, h, hk, hw, hm => by
        simp only [STys.small, Bool.and_eq_true] at hm
        simp only [STys.subst, STys.canon, STy.canon_subst a h hk.1 hw.1 hm.1, STys.canon_subst as h hk.2 hw.2 hm.2]
  theorem ATy.canon_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : ATy), σ.Valid Γ Δ → s.WK Γ → s.WF Γ → s.small = true →
      (s.subst σ).canon = s.canon.subst σ
    | _, _, _, .ex ks s, h, hk, hw, hm => by
        simp only [ATy.small, Bool.and_eq_true] at hm
        simp only [ATy.subst, ATy.canon, STy.canon_subst s (h.lift ks) hk hw hm.2]
  theorem Row.canon_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.Valid Γ Δ → r.WK Γ → r.WF Γ → r.small = true →
      (r.subst σ).canon = r.canon.map fun p => (p.1, p.2.subst σ)
    | _, _, _, .nil, _, _, _, _ => rfl
    | σ, _, _, .cons l s r, h, hk, hw, hm => by
        simp only [Row.small, Bool.and_eq_true] at hm
        simp only [Row.subst, Row.canon, STy.canon_subst s h hk.1 hw.1 hm.1, Row.canon_subst r h hk.2 hw.2 hm.2]
        exact insertField_map (STy.subst σ) l _ _
    | _, _, _, .tail t, h, hk, hw, hm => Tail.canon_subst t h hk hw hm
  theorem Tail.canon_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.Valid Γ Δ → t.WK Γ → t.WF Γ → t.small = true →
      (t.subst σ).canon = t.canon.map fun p => (p.1, p.2.subst σ)
    | _, _, _, .var _, _, _, _, hm => by cases hm
    | _, _, _, .nest r, h, hk, hw, hm => Row.canon_subst r h hk hw hm
  theorem STy.wf_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.Valid Γ Δ → s.WK Γ → s.WF Γ →
      (s.subst σ).WF Δ
    | σ, _, _, .var i as, h, hk, hw => by
        have e₂ : (as.subst σ).canon = as.subst σ := by rw [STys.canon_subst as h hk.2.2 hw.2 hk.2.1, hw.1]
        have w₂ := STys.wf_subst as h hk.2.2 hw.2
        have wk := h.wk.1 _ _ hk.1
        simp only [STy.subst]
        cases e : σ.ty i with
        | ren j => exact ⟨e₂, w₂⟩
        | con c =>
          rw [e] at wk
          exact STy.wf_gs c.body (argG_valid c.arity (STys.small_subst as h.wk hk.2.2 hk.2.1)
            (STys.wk_subst as h.wk hk.2.2) e₂ w₂) wk.2.2 (h.con _ _ _ hk.1 e).2 wk.2.1
    | _, _, _, .int, _, _, _ => trivial
    | _, _, _, .bool, _, _, _ => trivial
    | _, _, _, .typ x, h, hk, hs => ATy.wf_subst x h hk hs
    | _, _, _, .str r, h, hk, hs => ⟨hs.1.subst h, Row.wf_subst r h hk hs.2⟩
    | _, _, _, .fn ks s x, h, hk, hs =>
        ⟨STy.wf_subst s (h.lift ks) hk.1 hs.1, ATy.wf_subst x (h.lift ks) hk.2 hs.2⟩
    | _, _, _, .mu n b as, h, hk, hw =>
        ⟨by rw [STy.canon_subst b (h.lift (muK n)) hk.1.2 hw.2.1 hk.1.1, hw.1], STy.wf_subst b (h.lift (muK n)) hk.1.2 hw.2.1,
          by rw [STys.canon_subst as h hk.2.2.2 hw.2.2.2 hk.2.2.1, hw.2.2.1], STys.wf_subst as h hk.2.2.2 hw.2.2.2⟩
    | _, _, _, .sum r, h, hk, hs => ⟨hs.1.subst h, Row.wf_subst r h hk.2 hs.2⟩
    | _, _, _, .pfn ks s x, h, hk, hs =>
        ⟨STy.wf_subst s (h.lift ks) hk.1 hs.1, STy.wf_subst x (h.lift ks) hk.2 hs.2⟩
  theorem STys.wf_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STys), σ.Valid Γ Δ → s.WK Γ → s.WF Γ →
      (s.subst σ).WF Δ
    | _, _, _, .nil, _, _, _ => trivial
    | _, _, _, .cons a as, h, hk, hs => ⟨STy.wf_subst a h hk.1 hs.1, STys.wf_subst as h hk.2 hs.2⟩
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

/-! ## Plain stays plain -/

mutual
  theorem STy.plain_of_small : ∀ s : STy, s.small = true → s.plain = true
    | .var _ _, _ => rfl
    | .int, _ => rfl
    | .bool, _ => rfl
    | .typ x, h => ATy.plain_of_small x h
    | .str r, h => Row.plain_of_small r h
    | .fn ks s x, h => by
        simp only [STy.small, Bool.and_eq_true, List.isEmpty_iff] at h
        obtain ⟨⟨rfl, hs⟩, hx⟩ := h
        simp [STy.plain, STy.plain_of_small s hs, ATy.plain_of_small x hx]
    | .mu _ _ _, _ => rfl
    | .sum r, h => Row.plain_of_small r h
    | .pfn _ _ _, h => by cases h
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
    | .var _, h => by cases h
    | .nest r, h => Row.plain_of_small r h
end

mutual
  theorem STy.plain_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.Valid Γ Δ → s.WK Γ →
      s.plain = true → (s.subst σ).plain = true
    | _, _, _, .var i as, h, hk, _ => STy.plain_of_small _ (STy.small_subst _ h.wk hk hk.2.1)
    | _, _, _, .int, _, _, _ => rfl
    | _, _, _, .bool, _, _, _ => rfl
    | _, _, _, .typ x, h, hk, hs => ATy.plain_subst x h hk hs
    | _, _, _, .str r, h, hk, hs => Row.plain_subst r h hk hs
    | _, _, _, .fn ks s x, h, hk, hs => by
        simp only [STy.plain, Bool.and_eq_true] at hs
        simp only [STy.subst, STy.plain, Bool.and_eq_true]
        exact ⟨⟨hs.1.1, STy.plain_subst s (h.lift ks) hk.1 hs.1.2⟩, ATy.plain_subst x (h.lift ks) hk.2 hs.2⟩
    | _, _, _, .mu _ _ _, _, _, _ => rfl
    | _, _, _, .sum r, h, hk, hs => Row.plain_subst r h hk.2 hs
    | _, _, _, .pfn ks s x, h, hk, hs => by
        simp only [STy.plain, Bool.and_eq_true] at hs
        simp only [STy.subst, STy.plain, Bool.and_eq_true]
        exact ⟨⟨hs.1.1, STy.plain_subst s (h.lift ks) hk.1 hs.1.2⟩, STy.plain_subst x (h.lift ks) hk.2 hs.2⟩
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

/-- **Valid choices stay valid** when outer variables are filled in. A small type mentions no rest, so filling in a
rest cannot make it large. -/
theorem Wits.Valid.subst {w : Wits} {σ : Subst} {Γ Δ : KCtx} {ks : List Kind} (h : σ.Valid Γ Δ)
    (hw : w.Valid Γ ks) : (w.subst σ).Valid Δ ks := by
  intro i k hi
  have := hw i k hi
  cases k with
  | row L => exact Tail.Fits.subst h this
  | ty n =>
    obtain ⟨ha, hk, hc⟩ := this
    have hσ := h.lift (tyKinds (w.ty i).arity)
    rw [tyKinds_length] at hσ
    exact ⟨ha, ⟨STy.small_subst _ hσ.wk hk.2 hk.1, STy.wk_subst _ hσ.wk hk.2⟩,
      by simp only [Wits.subst, Con.subst]; rw [STy.canon_subst _ hσ hk.2 hc.2 hk.1, hc.1],
      STy.wf_subst _ hσ hk.2 hc.2⟩

end OneML
