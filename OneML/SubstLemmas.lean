import OneML.Syntax

/-! # OneML: substitution lemmas (composition, identity) -/

namespace OneML

@[local simp] theorem add_lt_right_false (i n : Nat) : (i + n < n) = False := by
  simp only [eq_iff_iff, iff_false]; omega

/-- Pointwise equality. -/
def Subst.Eqv (σ τ : Subst) : Prop := (∀ i, σ.ty i = τ.ty i) ∧ ∀ i, σ.row i = τ.row i

theorem Subst.Eqv.lift {σ τ : Subst} (h : σ.Eqv τ) (n : Nat) : (σ.lift n).Eqv (τ.lift n) :=
  ⟨fun i => by simp only [Subst.lift, h.1], fun i => by simp only [Subst.lift, h.2]⟩

mutual
  theorem STy.subst_ext : ∀ {σ τ : Subst} (s : STy), σ.Eqv τ → s.subst σ = s.subst τ
    | _, _, .var i, h => h.1 i
    | _, _, .int, _ | _, _, .bool, _ => rfl
    | _, _, .typ x, h => by simp only [STy.subst, ATy.subst_ext x h]
    | _, _, .str r, h => by simp only [STy.subst, Row.subst_ext r h]
    | _, _, .fn ks s x, h => by
        simp only [STy.subst, STy.subst_ext s (h.lift _), ATy.subst_ext x (h.lift _)]
  theorem ATy.subst_ext : ∀ {σ τ : Subst} (x : ATy), σ.Eqv τ → x.subst σ = x.subst τ
    | _, _, .ex ks s, h => by simp only [ATy.subst, STy.subst_ext s (h.lift _)]
  theorem Row.subst_ext : ∀ {σ τ : Subst} (r : Row), σ.Eqv τ → r.subst σ = r.subst τ
    | _, _, .nil, _ => rfl
    | _, _, .cons _ s r, h => by simp only [Row.subst, STy.subst_ext s h, Row.subst_ext r h]
    | _, _, .tail t, h => by simp only [Row.subst, Tail.subst_ext t h]
  theorem Tail.subst_ext : ∀ {σ τ : Subst} (t : Tail), σ.Eqv τ → t.subst σ = t.subst τ
    | _, _, .var i, h => h.2 i
    | _, _, .nest r, h => by simp only [Tail.subst, Row.subst_ext r h]
end

/-- A renaming, as a substitution. -/
def Subst.ren (f : Nat → Nat) : Subst := ⟨fun i => .var (f i), fun i => .var (f i)⟩

theorem Subst.lift_ren (f : Nat → Nat) (n : Nat) : ((Subst.ren f).lift n).Eqv (.ren (liftRen n f)) := by
  constructor <;> intro i <;> simp only [Subst.lift, Subst.ren, liftRen] <;> split <;> rfl

mutual
  theorem STy.rename_eq : ∀ (f : Nat → Nat) (s : STy), s.rename f = s.subst (.ren f)
    | _, .var _ | _, .int | _, .bool => rfl
    | f, .typ x => by simp only [STy.rename, STy.subst, ATy.rename_eq f x]
    | f, .str r => by simp only [STy.rename, STy.subst, Row.rename_eq f r]
    | f, .fn ks s x => by
        simp only [STy.rename, STy.subst, STy.subst_ext s (Subst.lift_ren f _),
          ATy.subst_ext x (Subst.lift_ren f _), STy.rename_eq _ s, ATy.rename_eq _ x]
  theorem ATy.rename_eq : ∀ (f : Nat → Nat) (x : ATy), x.rename f = x.subst (.ren f)
    | f, .ex ks s => by
        simp only [ATy.rename, ATy.subst, STy.subst_ext s (Subst.lift_ren f _), STy.rename_eq _ s]
  theorem Row.rename_eq : ∀ (f : Nat → Nat) (r : Row), r.rename f = r.subst (.ren f)
    | _, .nil => rfl
    | f, .cons _ s r => by simp only [Row.rename, Row.subst, STy.rename_eq f s, Row.rename_eq f r]
    | f, .tail t => by simp only [Row.rename, Row.subst, Tail.rename_eq f t]
  theorem Tail.rename_eq : ∀ (f : Nat → Nat) (t : Tail), t.rename f = t.subst (.ren f)
    | _, .var _ => rfl
    | f, .nest r => by simp only [Tail.rename, Tail.subst, Row.rename_eq f r]
end

/-! ## Rename, then substitute -/

theorem Subst.lift_pre (f : Nat → Nat) (τ : Subst) (n : Nat) :
    Subst.Eqv ⟨fun i => (τ.lift n).ty (liftRen n f i), fun i => (τ.lift n).row (liftRen n f i)⟩
      (Subst.lift ⟨fun i => τ.ty (f i), fun i => τ.row (f i)⟩ n) := by
  constructor <;> intro i <;> simp only [Subst.lift, liftRen] <;> by_cases h : i < n
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

mutual
  theorem STy.rename_subst : ∀ (f : Nat → Nat) (τ : Subst) (s : STy),
      (s.rename f).subst τ = s.subst ⟨fun i => τ.ty (f i), fun i => τ.row (f i)⟩
    | _, _, .var _ | _, _, .int | _, _, .bool => rfl
    | f, τ, .typ x => by simp only [STy.rename, STy.subst, ATy.rename_subst f τ x]
    | f, τ, .str r => by simp only [STy.rename, STy.subst, Row.rename_subst f τ r]
    | f, τ, .fn ks s x => by
        simp only [STy.rename, STy.subst, STy.rename_subst _ _ s, ATy.rename_subst _ _ x,
          STy.subst_ext s (Subst.lift_pre f τ _), ATy.subst_ext x (Subst.lift_pre f τ _)]
  theorem ATy.rename_subst : ∀ (f : Nat → Nat) (τ : Subst) (x : ATy),
      (x.rename f).subst τ = x.subst ⟨fun i => τ.ty (f i), fun i => τ.row (f i)⟩
    | f, τ, .ex ks s => by
        simp only [ATy.rename, ATy.subst, STy.rename_subst _ _ s, STy.subst_ext s (Subst.lift_pre f τ _)]
  theorem Row.rename_subst : ∀ (f : Nat → Nat) (τ : Subst) (r : Row),
      (r.rename f).subst τ = r.subst ⟨fun i => τ.ty (f i), fun i => τ.row (f i)⟩
    | _, _, .nil => rfl
    | f, τ, .cons _ s r => by
        simp only [Row.rename, Row.subst, STy.rename_subst f τ s, Row.rename_subst f τ r]
    | f, τ, .tail t => by simp only [Row.rename, Row.subst, Tail.rename_subst f τ t]
  theorem Tail.rename_subst : ∀ (f : Nat → Nat) (τ : Subst) (t : Tail),
      (t.rename f).subst τ = t.subst ⟨fun i => τ.ty (f i), fun i => τ.row (f i)⟩
    | _, _, .var _ => rfl
    | f, τ, .nest r => by simp only [Tail.rename, Tail.subst, Row.rename_subst f τ r]
end

theorem STy.rename_rename (f g : Nat → Nat) (s : STy) : (s.rename f).rename g = s.rename fun i => g (f i) := by
  rw [STy.rename_eq g, STy.rename_subst, STy.rename_eq]; rfl
theorem Tail.rename_rename (f g : Nat → Nat) (s : Tail) : (s.rename f).rename g = s.rename fun i => g (f i) := by
  rw [Tail.rename_eq g, Tail.rename_subst, Tail.rename_eq]; rfl

/-! ## Substitute, then rename -/

theorem liftRen_add (n : Nat) (f : Nat → Nat) (i : Nat) : liftRen n f (i + n) = f i + n := by
  simp [liftRen]

theorem Subst.lift_post (σ : Subst) (f : Nat → Nat) (n : Nat) :
    Subst.Eqv ⟨fun i => ((σ.lift n).ty i).rename (liftRen n f), fun i => ((σ.lift n).row i).rename (liftRen n f)⟩
      (Subst.lift ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩ n) := by
  constructor <;> intro i <;> simp only [Subst.lift] <;> by_cases h : i < n
  · simp [h, STy.rename, liftRen]
  · simp [h, STy.rename_rename, liftRen_add]
  · simp [h, Tail.rename, liftRen]
  · simp [h, Tail.rename_rename, liftRen_add]

mutual
  theorem STy.subst_rename : ∀ (σ : Subst) (f : Nat → Nat) (s : STy),
      (s.subst σ).rename f = s.subst ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩
    | _, _, .var _ | _, _, .int | _, _, .bool => rfl
    | σ, f, .typ x => by simp only [STy.rename, STy.subst, ATy.subst_rename σ f x]
    | σ, f, .str r => by simp only [STy.rename, STy.subst, Row.subst_rename σ f r]
    | σ, f, .fn ks s x => by
        simp only [STy.rename, STy.subst, STy.subst_rename _ _ s, ATy.subst_rename _ _ x,
          STy.subst_ext s (Subst.lift_post σ f _), ATy.subst_ext x (Subst.lift_post σ f _)]
  theorem ATy.subst_rename : ∀ (σ : Subst) (f : Nat → Nat) (x : ATy),
      (x.subst σ).rename f = x.subst ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩
    | σ, f, .ex ks s => by
        simp only [ATy.rename, ATy.subst, STy.subst_rename _ _ s, STy.subst_ext s (Subst.lift_post σ f _)]
  theorem Row.subst_rename : ∀ (σ : Subst) (f : Nat → Nat) (r : Row),
      (r.subst σ).rename f = r.subst ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩
    | _, _, .nil => rfl
    | σ, f, .cons _ s r => by
        simp only [Row.rename, Row.subst, STy.subst_rename σ f s, Row.subst_rename σ f r]
    | σ, f, .tail t => by simp only [Row.rename, Row.subst, Tail.subst_rename σ f t]
  theorem Tail.subst_rename : ∀ (σ : Subst) (f : Nat → Nat) (t : Tail),
      (t.subst σ).rename f = t.subst ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩
    | _, _, .var _ => rfl
    | σ, f, .nest r => by simp only [Tail.rename, Tail.subst, Row.subst_rename σ f r]
end

/-! ## Composition -/

def Subst.comp (σ τ : Subst) : Subst := ⟨fun i => (σ.ty i).subst τ, fun i => (σ.row i).subst τ⟩

/-- Moving under binders, then substituting there, is substituting first. -/
theorem lift_after_shift (τ : Subst) (n : Nat) :
    Subst.Eqv ⟨fun i => (τ.lift n).ty (i + n), fun i => (τ.lift n).row (i + n)⟩
      ⟨fun i => (τ.ty i).rename (· + n), fun i => (τ.row i).rename (· + n)⟩ :=
  ⟨fun i => by simp [Subst.lift], fun i => by simp [Subst.lift]⟩

theorem Subst.lift_comp (σ τ : Subst) (n : Nat) :
    ((σ.lift n).comp (τ.lift n)).Eqv ((σ.comp τ).lift n) := by
  constructor <;> intro i <;> simp only [Subst.comp] <;> by_cases h : i < n
  · simp [Subst.lift, h, STy.subst]
  · have e : ∀ s : STy, (s.rename (· + n)).subst (τ.lift n) = (s.subst τ).rename (· + n) := fun s => by
      rw [STy.rename_subst, STy.subst_rename, STy.subst_ext s (lift_after_shift τ n)]
    simp only [Subst.lift, h, ite_false] at e ⊢; exact e _
  · simp [Subst.lift, h, Tail.subst]
  · have e : ∀ s : Tail, (s.rename (· + n)).subst (τ.lift n) = (s.subst τ).rename (· + n) := fun s => by
      rw [Tail.rename_subst, Tail.subst_rename, Tail.subst_ext s (lift_after_shift τ n)]
    simp only [Subst.lift, h, ite_false] at e ⊢; exact e _

mutual
  theorem STy.subst_comp : ∀ (σ τ : Subst) (s : STy), (s.subst σ).subst τ = s.subst (σ.comp τ)
    | _, _, .var _ | _, _, .int | _, _, .bool => rfl
    | σ, τ, .typ x => by simp only [STy.subst, ATy.subst_comp σ τ x]
    | σ, τ, .str r => by simp only [STy.subst, Row.subst_comp σ τ r]
    | σ, τ, .fn ks s x => by
        simp only [STy.subst, STy.subst_comp _ _ s, ATy.subst_comp _ _ x,
          STy.subst_ext s (Subst.lift_comp σ τ _), ATy.subst_ext x (Subst.lift_comp σ τ _)]
  theorem ATy.subst_comp : ∀ (σ τ : Subst) (x : ATy), (x.subst σ).subst τ = x.subst (σ.comp τ)
    | σ, τ, .ex ks s => by
        simp only [ATy.subst, STy.subst_comp _ _ s, STy.subst_ext s (Subst.lift_comp σ τ _)]
  theorem Row.subst_comp : ∀ (σ τ : Subst) (r : Row), (r.subst σ).subst τ = r.subst (σ.comp τ)
    | _, _, .nil => rfl
    | σ, τ, .cons _ s r => by simp only [Row.subst, STy.subst_comp σ τ s, Row.subst_comp σ τ r]
    | σ, τ, .tail t => by simp only [Row.subst, Tail.subst_comp σ τ t]
  theorem Tail.subst_comp : ∀ (σ τ : Subst) (t : Tail), (t.subst σ).subst τ = t.subst (σ.comp τ)
    | _, _, .var _ => rfl
    | σ, τ, .nest r => by simp only [Tail.subst, Row.subst_comp σ τ r]
end

/-! ## Identity -/

def Subst.id : Subst := ⟨.var, .var⟩

theorem Subst.lift_id (n : Nat) : (Subst.id.lift n).Eqv .id := by
  constructor <;> intro i <;> simp only [Subst.lift, Subst.id] <;> split
  · rfl
  · simp only [STy.rename]; congr 1; omega
  · rfl
  · simp only [Tail.rename]; congr 1; omega

mutual
  theorem STy.subst_id : ∀ s : STy, s.subst .id = s
    | .var _ | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, ATy.subst_id x]
    | .str r => by simp only [STy.subst, Row.subst_id r]
    | .fn ks s x => by
        simp only [STy.subst, STy.subst_ext s (Subst.lift_id _), ATy.subst_ext x (Subst.lift_id _),
          STy.subst_id s, ATy.subst_id x]
  theorem ATy.subst_id : ∀ x : ATy, x.subst .id = x
    | .ex ks s => by simp only [ATy.subst, STy.subst_ext s (Subst.lift_id _), STy.subst_id s]
  theorem Row.subst_id : ∀ r : Row, r.subst .id = r
    | .nil => rfl
    | .cons _ s r => by simp only [Row.subst, STy.subst_id s, Row.subst_id r]
    | .tail t => by simp only [Row.subst, Tail.subst_id t]
  theorem Tail.subst_id : ∀ t : Tail, t.subst .id = t
    | .var _ => rfl
    | .nest r => by simp only [Tail.subst, Row.subst_id r]
end

/-! ## Filling in choices -/

/-- Substitute in the choices. -/
def Wits.subst (w : Wits) (σ : Subst) : Wits := ⟨fun i => (w.ty i).subst σ, fun i => (w.row i).subst σ⟩

/-- Choosing, then substituting, is substituting, then making the substituted choices. -/
theorem Wits.inst_comp (w : Wits) (σ : Subst) (n m : Nat) :
    ((w.inst n m).comp (σ.lift m)).Eqv ((σ.lift n).comp ((w.subst (σ.lift m)).inst n m)) := by
  constructor <;> intro i <;> simp only [Subst.comp, Wits.inst] <;> by_cases h : i < n
  · simp [h, Subst.lift, STy.subst, Wits.subst]
  · have e : ∀ s : STy, (s.rename (· + n)).subst ((w.subst (σ.lift m)).inst n m) = s.rename (· + m) := by
      intro s; rw [STy.rename_subst, STy.rename_eq]
      exact STy.subst_ext s ⟨fun i => by simp [Wits.inst, Subst.ren], fun i => by simp [Wits.inst, Subst.ren]⟩
    have e' : (σ.lift n).ty i = (σ.ty (i - n)).rename (· + n) := by simp [Subst.lift, h]
    have := e (σ.ty (i - n))
    simp only [Wits.inst] at this
    rw [e', this]; simp [h, STy.subst, Subst.lift]
  · simp [h, Subst.lift, Tail.subst, Wits.subst]
  · have e : ∀ s : Tail, (s.rename (· + n)).subst ((w.subst (σ.lift m)).inst n m) = s.rename (· + m) := by
      intro s; rw [Tail.rename_subst, Tail.rename_eq]
      exact Tail.subst_ext s ⟨fun i => by simp [Wits.inst, Subst.ren], fun i => by simp [Wits.inst, Subst.ren]⟩
    have e' : (σ.lift n).row i = (σ.row (i - n)).rename (· + n) := by simp [Subst.lift, h]
    have := e (σ.row (i - n))
    simp only [Wits.inst] at this
    rw [e', this]; simp [h, Tail.subst, Subst.lift]

theorem STy.inst_subst (w : Wits) (σ : Subst) (n m : Nat) (s : STy) :
    (s.subst (w.inst n m)).subst (σ.lift m) = (s.subst (σ.lift n)).subst ((w.subst (σ.lift m)).inst n m) := by
  rw [STy.subst_comp, STy.subst_comp, STy.subst_ext s (w.inst_comp σ n m)]
theorem ATy.inst_subst (w : Wits) (σ : Subst) (n m : Nat) (x : ATy) :
    (x.subst (w.inst n m)).subst (σ.lift m) = (x.subst (σ.lift n)).subst ((w.subst (σ.lift m)).inst n m) := by
  rw [ATy.subst_comp, ATy.subst_comp, ATy.subst_ext x (w.inst_comp σ n m)]

/-- Choosing each variable to be itself changes nothing. -/
def Wits.self : Wits := ⟨.var, .var⟩

theorem Wits.self_inst (n : Nat) : (Wits.self.inst n n).Eqv .id := by
  constructor <;> intro i <;> simp only [Wits.inst, Wits.self, Subst.id] <;> split
  · rfl
  · congr 1; omega
  · rfl
  · congr 1; omega

end OneML
