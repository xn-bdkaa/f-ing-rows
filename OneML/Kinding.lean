import OneML.Checker

/-!
# OneML: well-kinded types, and the translation under substitution

`WK Γ`: every variable is in scope and used at its kind, a type variable as a type and a row variable
as a rest. For such types, filling in variables commutes with the translation to System F (`tr_subst`).
-/

namespace OneML

open RowModules (Label FTy Tm FSubst)

mutual
  def STy.WK (Γ : KCtx) : STy → Prop
    | .var i => Γ[i]? = some .ty
    | .int | .bool => True
    | .typ x => x.WK Γ
    | .str r => r.WK Γ
    | .fn ks s x => s.WK (ks ++ Γ) ∧ x.WK (ks ++ Γ)
  def ATy.WK (Γ : KCtx) : ATy → Prop
    | .ex ks s => s.WK (ks ++ Γ)
  def Row.WK (Γ : KCtx) : Row → Prop
    | .nil => True
    | .cons _ s r => s.WK Γ ∧ r.WK Γ
    | .tail t => t.WK Γ
  def Tail.WK (Γ : KCtx) : Tail → Prop
    | .var j => ∃ L, Γ[j]? = some (.row L)
    | .nest r => r.WK Γ
end

/-! ## Rows -/

mutual
  theorem Row.wk_iff (Γ : KCtx) : ∀ r : Row,
      r.WK Γ ↔ (∀ f ∈ r.fields, f.2.WK Γ) ∧ ∀ j, r.rest = some j → ∃ L, Γ[j]? = some (Kind.row L)
    | .nil => by simp [Row.WK, Row.fields, Row.rest]
    | .cons l s r => by simp [Row.WK, Row.fields, Row.rest, Row.wk_iff Γ r, and_assoc]
    | .tail t => by simpa [Row.WK, Row.fields, Row.rest] using Tail.wk_iff Γ t
  theorem Tail.wk_iff (Γ : KCtx) : ∀ t : Tail,
      t.WK Γ ↔ (∀ f ∈ t.fields, f.2.WK Γ) ∧ ∀ j, t.rest = some j → ∃ L, Γ[j]? = some (Kind.row L)
    | .var j => by simp [Tail.WK, Tail.fields, Tail.rest]
    | .nest r => by simpa [Tail.WK, Tail.fields, Tail.rest] using Row.wk_iff Γ r
end

theorem Row.ofFlat_fields : ∀ (fs : List (Label × STy)) (t : Option Nat), (Row.ofFlat fs t).fields = fs
  | [], none => rfl
  | [], some _ => rfl
  | (l, s) :: fs, t => by simp [Row.ofFlat, Row.fields, Row.ofFlat_fields fs t]

theorem Row.ofFlat_rest : ∀ (fs : List (Label × STy)) (t : Option Nat), (Row.ofFlat fs t).rest = t
  | [], none => rfl
  | [], some _ => rfl
  | (_, _) :: fs, t => by simp [Row.ofFlat, Row.rest, Row.ofFlat_rest fs t]

theorem Row.ofFlat_wk {Γ : KCtx} {fs : List (Label × STy)} {t : Option Nat} (h : ∀ f ∈ fs, f.2.WK Γ)
    (ht : ∀ j, t = some j → ∃ L, Γ[j]? = some (Kind.row L)) : (Row.ofFlat fs t).WK Γ :=
  (Row.wk_iff Γ _).mpr ⟨by rwa [Row.ofFlat_fields], by rwa [Row.ofFlat_rest]⟩

mutual
  theorem Row.access_wk {Γ : KCtx} {l : Label} : ∀ {r : Row} {p : List Label} {s : STy},
      r.WK Γ → r.access l = some (p, s) → s.WK Γ
    | .nil, _, _, _, h => by simp [Row.access] at h
    | .cons k s r, _, _, hr, h => by
        simp only [Row.access] at h
        split at h
        · cases h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact hr.1
          · exact Row.access_wk hr.2 h
    | .tail t, _, _, hr, h => Tail.access_wk (t := t) hr (by simpa [Row.access] using h)
  theorem Tail.access_wk {Γ : KCtx} {l : Label} : ∀ {t : Tail} {p : List Label} {s : STy},
      t.WK Γ → t.access l = some (p, s) → s.WK Γ
    | .var _, _, _, _, h => by simp [Tail.access] at h
    | .nest r, _, _, hr, h => by
        simp only [Tail.access, Option.map_eq_some_iff] at h
        obtain ⟨⟨q, s'⟩, hq, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact Row.access_wk (r := r) hr hq
end

/-! ## Renaming -/

theorem liftRen_kinds {f : Nat → Nat} {Γ Δ : KCtx} (ks : List Kind)
    (h : ∀ i k, Γ[i]? = some k → Δ[f i]? = some k) :
    ∀ i k, (ks ++ Γ)[i]? = some k → (ks ++ Δ)[liftRen ks.length f i]? = some k := by
  intro i k hi
  unfold liftRen
  by_cases hlt : i < ks.length
  · rw [ite_eq_left hlt, List.getElem?_append_left hlt]; rwa [List.getElem?_append_left hlt] at hi
  · rw [ite_eq_right hlt, List.getElem?_append_right (by omega), Nat.add_sub_cancel]
    rw [List.getElem?_append_right (by omega)] at hi; exact h _ _ hi

mutual
  theorem STy.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → s.WK Γ → (s.rename f).WK Δ
    | _, _, .var i, h, hs => h i _ hs
    | _, _, .int, _, _ => trivial
    | _, _, .bool, _, _ => trivial
    | _, _, .typ x, h, hs => ATy.wk_rename x h hs
    | _, _, .str r, h, hs => Row.wk_rename r h hs
    | _, _, .fn ks s x, h, hs =>
        ⟨STy.wk_rename s (liftRen_kinds ks h) hs.1, ATy.wk_rename x (liftRen_kinds ks h) hs.2⟩
  theorem ATy.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (x : ATy),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → x.WK Γ → (x.rename f).WK Δ
    | _, _, .ex ks s, h, hs => STy.wk_rename s (liftRen_kinds ks h) hs
  theorem Row.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (r : Row),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → r.WK Γ → (r.rename f).WK Δ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ s r, h, hs => ⟨STy.wk_rename s h hs.1, Row.wk_rename r h hs.2⟩
    | _, _, .tail t, h, hs => Tail.wk_rename t h hs
  theorem Tail.wk_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (t : Tail),
      (∀ i k, Γ[i]? = some k → Δ[f i]? = some k) → t.WK Γ → (t.rename f).WK Δ
    | _, _, .var j, h, ⟨L, hj⟩ => ⟨L, h j _ hj⟩
    | _, _, .nest r, h, hs => Row.wk_rename r h hs
end

theorem liftRen_kinds_inv {f : Nat → Nat} {Γ Δ : KCtx} (ks : List Kind)
    (h : ∀ i k, Δ[f i]? = some k → Γ[i]? = some k) :
    ∀ i k, (ks ++ Δ)[liftRen ks.length f i]? = some k → (ks ++ Γ)[i]? = some k := by
  intro i k hi
  unfold liftRen at hi
  by_cases hlt : i < ks.length
  · rw [ite_eq_left hlt, List.getElem?_append_left hlt] at hi; rwa [List.getElem?_append_left hlt]
  · rw [ite_eq_right hlt, List.getElem?_append_right (by omega), Nat.add_sub_cancel] at hi
    rw [List.getElem?_append_right (by omega)]; exact h _ _ hi

mutual
  theorem STy.wk_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (s : STy),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (s.rename f).WK Δ → s.WK Γ
    | _, _, .var i, h, hs => h i _ hs
    | _, _, .int, _, _ => trivial
    | _, _, .bool, _, _ => trivial
    | _, _, .typ x, h, hs => ATy.wk_of_rename x h hs
    | _, _, .str r, h, hs => Row.wk_of_rename r h hs
    | _, _, .fn ks s x, h, hs =>
        ⟨STy.wk_of_rename s (liftRen_kinds_inv ks h) hs.1, ATy.wk_of_rename x (liftRen_kinds_inv ks h) hs.2⟩
  theorem ATy.wk_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (x : ATy),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (x.rename f).WK Δ → x.WK Γ
    | _, _, .ex ks s, h, hs => STy.wk_of_rename s (liftRen_kinds_inv ks h) hs
  theorem Row.wk_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (r : Row),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (r.rename f).WK Δ → r.WK Γ
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ s r, h, hs => ⟨STy.wk_of_rename s h hs.1, Row.wk_of_rename r h hs.2⟩
    | _, _, .tail t, h, hs => Tail.wk_of_rename t h hs
  theorem Tail.wk_of_rename {f : Nat → Nat} : ∀ {Γ Δ : KCtx} (t : Tail),
      (∀ i k, Δ[f i]? = some k → Γ[i]? = some k) → (t.rename f).WK Δ → t.WK Γ
    | _, _, .var j, h, ⟨L, hj⟩ => ⟨L, h j _ hj⟩
    | _, _, .nest r, h, hs => Row.wk_of_rename r h hs
end

theorem getElem?_append_add (ks : List Kind) (Γ : KCtx) (i : Nat) : (ks ++ Γ)[i + ks.length]? = Γ[i]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

theorem STy.wk_shift {Γ : KCtx} (ks : List Kind) {s : STy} (h : s.WK Γ) :
    (s.rename (· + ks.length)).WK (ks ++ Γ) :=
  STy.wk_rename s (fun i k hi => by rw [getElem?_append_add]; exact hi) h

theorem Row.wk_shift {Γ : KCtx} (ks : List Kind) {r : Row} (h : r.WK Γ) :
    (r.rename (· + ks.length)).WK (ks ++ Γ) :=
  Row.wk_rename r (fun i k hi => by rw [getElem?_append_add]; exact hi) h

theorem Tail.wk_shift {Γ : KCtx} (ks : List Kind) {t : Tail} (h : t.WK Γ) :
    (t.rename (· + ks.length)).WK (ks ++ Γ) :=
  Tail.wk_rename t (fun i k hi => by rw [getElem?_append_add]; exact hi) h

/-! ## Substitution -/

/-- `σ` fills in each variable of Γ with something of its kind. -/
def Subst.WK (σ : Subst) (Γ Δ : KCtx) : Prop :=
  (∀ i, Γ[i]? = some .ty → (σ.ty i).WK Δ) ∧ ∀ i L, Γ[i]? = some (.row L) → (σ.row i).WK Δ

theorem Subst.WK.lift {σ : Subst} {Γ Δ : KCtx} (h : σ.WK Γ Δ) (ks : List Kind) :
    (σ.lift ks.length).WK (ks ++ Γ) (ks ++ Δ) := by
  constructor
  · intro i hi
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi
      simp only [STy.WK]; rw [List.getElem?_append_left hlt]; exact hi
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact STy.wk_shift ks (h.1 _ hi)
  · intro i L hi
    simp only [Subst.lift]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; rw [List.getElem?_append_left hlt] at hi
      exact ⟨L, by rw [List.getElem?_append_left hlt]; exact hi⟩
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact Tail.wk_shift ks (h.2 _ _ hi)

mutual
  theorem STy.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (s : STy), σ.WK Γ Δ → s.WK Γ → (s.subst σ).WK Δ
    | _, _, _, .var i, h, hs => h.1 i hs
    | _, _, _, .int, _, _ => trivial
    | _, _, _, .bool, _, _ => trivial
    | _, _, _, .typ x, h, hs => ATy.wk_subst x h hs
    | _, _, _, .str r, h, hs => Row.wk_subst r h hs
    | _, _, _, .fn ks s x, h, hs => ⟨STy.wk_subst s (h.lift ks) hs.1, ATy.wk_subst x (h.lift ks) hs.2⟩
  theorem ATy.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (x : ATy), σ.WK Γ Δ → x.WK Γ → (x.subst σ).WK Δ
    | _, _, _, .ex ks s, h, hs => STy.wk_subst s (h.lift ks) hs
  theorem Row.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (r : Row), σ.WK Γ Δ → r.WK Γ → (r.subst σ).WK Δ
    | _, _, _, .nil, _, _ => trivial
    | _, _, _, .cons _ s r, h, hs => ⟨STy.wk_subst s h hs.1, Row.wk_subst r h hs.2⟩
    | _, _, _, .tail t, h, hs => Tail.wk_subst t h hs
  theorem Tail.wk_subst : ∀ {σ : Subst} {Γ Δ : KCtx} (t : Tail), σ.WK Γ Δ → t.WK Γ → (t.subst σ).WK Δ
    | _, _, _, .var j, h, ⟨L, hj⟩ => h.2 j L hj
    | _, _, _, .nest r, h, hs => Row.wk_subst r h hs
end

/-- Choices that are well-kinded, whichever part is read. -/
def Wits.WK (w : Wits) (Γ : KCtx) : Prop := (∀ i, (w.ty i).WK Γ) ∧ ∀ i, (w.row i).WK Γ

theorem Wits.WK.inst {w : Wits} {Γ : KCtx} (ks ks' : List Kind) (h : w.WK (ks' ++ Γ)) :
    (w.inst ks.length ks'.length).WK (ks ++ Γ) (ks' ++ Γ) := by
  constructor
  · intro i hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; exact h.1 i
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      simp only [STy.WK]; rw [getElem?_append_add]; exact hi
  · intro i L hi
    simp only [Wits.inst]
    by_cases hlt : i < ks.length
    · rw [ite_eq_left hlt]; exact h.2 i
    · rw [ite_eq_right hlt]; rw [List.getElem?_append_right (by omega)] at hi
      exact ⟨L, by rw [getElem?_append_add]; exact hi⟩

/-! ## The translation under renaming -/

theorem lift_ren (f : Nat → Nat) (n : Nat) :
    ∀ i, FSubst.lift (fun i => .var (f i)) n i = .var (liftRen n f i) := by
  intro i; simp only [FSubst.lift, liftRen]; split
  · rfl
  · rw [FTy.shift_var]

theorem boolF_fsubst (σ : FSubst) : boolF.fsubst σ = boolF := by
  simp [boolF, FTy.fsubst, FSubst.lift]

mutual
  theorem STy.tr_rename (f : Nat → Nat) : ∀ s : STy, (s.rename f).tr = s.tr.fsubst fun i => .var (f i)
    | .var _ => rfl
    | .int => rfl
    | .bool => by simp only [STy.rename, STy.tr, boolF_fsubst]
    | .typ x => by simp [STy.rename, STy.tr, ATy.tr_rename f x, FTy.fsubst]
    | .str r => by simp [STy.rename, STy.tr, Row.tr_rename f r]
    | .fn ks s x => by
        simp only [STy.rename, STy.tr, FTy.fsubst]
        rw [FTy.fsubst_ext (lift_ren f _), FTy.fsubst_ext (lift_ren f _), STy.tr_rename _ s,
          ATy.tr_rename _ x]
  theorem ATy.tr_rename (f : Nat → Nat) : ∀ x : ATy, (x.rename f).tr = x.tr.fsubst fun i => .var (f i)
    | .ex ks s => by
        simp only [ATy.rename, ATy.tr, FTy.fsubst]
        rw [FTy.fsubst_ext (lift_ren f _), STy.tr_rename _ s]
  theorem Row.tr_rename (f : Nat → Nat) : ∀ r : Row, (r.rename f).tr = r.tr.fsubst fun i => .var (f i)
    | .nil => rfl
    | .cons l s r => by simp [Row.rename, Row.tr, STy.tr_rename f s, Row.tr_rename f r, FTy.fsubst]
    | .tail t => by simp [Row.rename, Row.tr, Tail.tr_rename f t, FTy.fsubst]
  theorem Tail.tr_rename (f : Nat → Nat) : ∀ t : Tail, (t.rename f).tr = t.tr.fsubst fun i => .var (f i)
    | .var _ => rfl
    | .nest r => by simp [Tail.rename, Tail.tr, Row.tr_rename f r]
end

theorem shift_eq_fsubst (n : Nat) (a : FTy) : a.shift n = a.fsubst fun i => .var (i + n) := by
  rw [FTy.shift, FTy.subst_eq_fsubst]; rfl

theorem STy.tr_shift (n : Nat) (s : STy) : (s.rename (· + n)).tr = s.tr.shift n := by
  rw [STy.tr_rename, shift_eq_fsubst]
theorem Row.tr_shift (n : Nat) (r : Row) : (r.rename (· + n)).tr = r.tr.shift n := by
  rw [Row.tr_rename, shift_eq_fsubst]
theorem Tail.tr_shift (n : Nat) (t : Tail) : (t.rename (· + n)).tr = t.tr.shift n := by
  rw [Tail.tr_rename, shift_eq_fsubst]

/-! ## The translation under substitution -/

/-- What `σ` does in the target: a variable's image is read at its kind. -/
def Subst.toF (σ : Subst) (Γ : KCtx) : FSubst := fun i =>
  match Γ[i]? with
  | some (.row _) => (σ.row i).tr
  | _ => (σ.ty i).tr

theorem Subst.toF_lift (σ : Subst) (Γ : KCtx) (ks : List Kind) :
    ∀ i, (σ.lift ks.length).toF (ks ++ Γ) i = (σ.toF Γ).lift ks.length i := by
  intro i
  simp only [Subst.toF, Subst.lift, FSubst.lift]
  by_cases h : i < ks.length
  · rw [List.getElem?_append_left h]
    simp only [h, ite_true, List.getElem?_eq_getElem h]
    cases ks[i] <;> rfl
  · rw [List.getElem?_append_right (by omega)]
    simp only [h, ite_false]
    cases Γ[i - ks.length]? with
    | none => exact STy.tr_shift _ _
    | some k => cases k with
      | ty => exact STy.tr_shift _ _
      | row _ => exact Tail.tr_shift _ _

mutual
  theorem STy.tr_subst (σ : Subst) : ∀ {Γ : KCtx} (s : STy), s.WK Γ →
      (s.subst σ).tr = s.tr.fsubst (σ.toF Γ)
    | Γ, .var i, h => by
        simp only [STy.WK] at h
        simp [STy.subst, STy.tr, FTy.fsubst, Subst.toF, h]
    | _, .int, _ => rfl
    | _, .bool, _ => by simp only [STy.subst, STy.tr, boolF_fsubst]
    | _, .typ x, h => by simp [STy.subst, STy.tr, ATy.tr_subst σ x h, FTy.fsubst]
    | _, .str r, h => by simp [STy.subst, STy.tr, Row.tr_subst σ r h]
    | Γ, .fn ks s x, h => by
        simp only [STy.subst, STy.tr, FTy.fsubst]
        rw [STy.tr_subst _ s h.1, ATy.tr_subst _ x h.2,
          FTy.fsubst_ext (Subst.toF_lift σ Γ ks), FTy.fsubst_ext (Subst.toF_lift σ Γ ks)]
  theorem ATy.tr_subst (σ : Subst) : ∀ {Γ : KCtx} (x : ATy), x.WK Γ →
      (x.subst σ).tr = x.tr.fsubst (σ.toF Γ)
    | Γ, .ex ks s, h => by
        simp only [ATy.subst, ATy.tr, FTy.fsubst]
        rw [STy.tr_subst _ s h, FTy.fsubst_ext (Subst.toF_lift σ Γ ks)]
  theorem Row.tr_subst (σ : Subst) : ∀ {Γ : KCtx} (r : Row), r.WK Γ →
      (r.subst σ).tr = r.tr.fsubst (σ.toF Γ)
    | _, .nil, _ => rfl
    | _, .cons l s r, h => by
        simp [Row.subst, Row.tr, STy.tr_subst σ s h.1, Row.tr_subst σ r h.2, FTy.fsubst]
    | _, .tail t, h => by simp [Row.subst, Row.tr, Tail.tr_subst σ t h, FTy.fsubst]
  theorem Tail.tr_subst (σ : Subst) : ∀ {Γ : KCtx} (t : Tail), t.WK Γ →
      (t.subst σ).tr = t.tr.fsubst (σ.toF Γ)
    | _, .var j, h => by
        obtain ⟨L, hL⟩ := h
        simp [Tail.subst, Tail.tr, FTy.fsubst, Subst.toF, hL]
    | _, .nest r, h => by simp [Tail.subst, Tail.tr, Row.tr_subst σ r h]
end

theorem Wits.trs_length (w : Wits) (ks : List Kind) : (w.trs ks).length = ks.length := by
  simp [Wits.trs]

/-- Applying a System F term to the choices, after moving its type under `m` binders, is filling them
in: `(A↑)[w̄] = A[w̄]`. -/
theorem inst_tr (w : Wits) (ks : List Kind) (Γ : KCtx) (m : Nat) (A : FTy) :
    (A.subst ((RowModules.Subst.shiftBy m).lift ks.length)).fsubst
        (FSubst.inst ks.length (FSubst.ofList (w.trs ks))) =
      A.fsubst ((w.inst ks.length m).toF (ks ++ Γ)) := by
  rw [FTy.subst_fsubst]
  apply FTy.fsubst_ext; intro i
  by_cases h : i < ks.length
  · simp only [RowModules.Subst.lift, h, ite_true, RowModules.Ty.toF, FTy.fsubst, FSubst.inst,
      Subst.toF, Wits.inst, List.getElem?_append_left h, List.getElem?_eq_getElem h]
    simp only [FSubst.ofList, Wits.trs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range h, Option.map_some, Option.getD_some, List.getElem?_eq_getElem h]
    cases ks[i] <;> rfl
  · have e : ((RowModules.Subst.shiftBy m).lift ks.length i).toF = .var (i - ks.length + m + ks.length) := by
      simp [RowModules.Subst.lift, h, RowModules.Subst.shiftBy, RowModules.Ty.shift, RowModules.Ty.rename,
        RowModules.Ty.toF]
    rw [e]
    simp only [FTy.fsubst, FSubst.inst, show ¬ (i - ks.length + m + ks.length < ks.length) by omega,
      ite_false, Nat.add_sub_cancel, Subst.toF, Wits.inst, h, List.getElem?_append_right (Nat.le_of_not_lt h)]
    cases Γ[i - ks.length]? with
    | none => rfl
    | some k => cases k <;> rfl

end OneML
