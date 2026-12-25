import OneML.Syntax

/-!
# OneML: substitution lemmas

The same sequence of lemmas as `OneML/FwTypes.lean`, over five mutually defined kinds of syntax: renaming,
ground substitution, substitution, and how each composes with the others.
-/

namespace OneML

/-! ## Renaming -/

theorem liftR_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (n i : Nat) : liftR n f i = liftR n g i := by
  simp only [liftR, h]
theorem liftR_id (n i : Nat) : liftR n id i = id i := by simp only [liftR, id]; split <;> omega
theorem liftR_comp (n : Nat) (f g : Nat → Nat) (i : Nat) :
    liftR n g (liftR n f i) = liftR n (fun i => g (f i)) i := by
  by_cases h : i < n
  · simp [liftR, h]
  · simp [liftR, h, show ¬ (f (i - n) + n < n) by omega]
theorem liftR_add (n : Nat) (f : Nat → Nat) (i : Nat) : liftR n f (i + n) = f i + n := by
  simp [liftR, show ¬ (i + n < n) by omega]

mutual
  theorem STy.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : STy, a.rename f = a.rename g
    | .var i as => by
        simp only [STy.rename, h, STys.rename_ext h as]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.rename, ATy.rename_ext h x]
    | .str r => by simp only [STy.rename, Row.rename_ext h r]
    | .sum r => by simp only [STy.rename, Row.rename_ext h r]
    | .fn ks s x => by simp only [STy.rename, STy.rename_ext (liftR_ext h _) s, ATy.rename_ext (liftR_ext h _) x]
    | .mu n b as => by simp only [STy.rename, STy.rename_ext (liftR_ext h _) b, STys.rename_ext h as]
    | .pfn ks s t => by simp only [STy.rename, STy.rename_ext (liftR_ext h _) s, STy.rename_ext (liftR_ext h _) t]
  theorem STys.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : STys, a.rename f = a.rename g
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STy.rename_ext h a, STys.rename_ext h as]
  theorem ATy.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : ATy, a.rename f = a.rename g
    | .ex ks s => by simp only [ATy.rename, STy.rename_ext (liftR_ext h _) s]
  theorem Row.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : Row, a.rename f = a.rename g
    | .nil => rfl
    | .cons l s r => by simp only [Row.rename, STy.rename_ext h s, Row.rename_ext h r]
    | .tail t => by simp only [Row.rename, Tail.rename_ext h t]
  theorem Tail.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : Tail, a.rename f = a.rename g
    | .var j => by simp only [Tail.rename, h]
    | .nest r => by simp only [Tail.rename, Row.rename_ext h r]
end

mutual
  theorem STy.rename_id  : ∀ a : STy, a.rename id = a
    | .var i as => by
        simp only [STy.rename, STys.rename_id as, id]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.rename, ATy.rename_id x]
    | .str r => by simp only [STy.rename, Row.rename_id r]
    | .sum r => by simp only [STy.rename, Row.rename_id r]
    | .fn ks s x => by simp only [STy.rename, STy.rename_id s, STy.rename_ext (liftR_id _) s, ATy.rename_id x, ATy.rename_ext (liftR_id _) x]
    | .mu n b as => by simp only [STy.rename, STy.rename_id b, STy.rename_ext (liftR_id _) b, STys.rename_id as]
    | .pfn ks s t => by simp only [STy.rename, STy.rename_id s, STy.rename_ext (liftR_id _) s, STy.rename_id t, STy.rename_ext (liftR_id _) t]
  theorem STys.rename_id  : ∀ a : STys, a.rename id = a
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STy.rename_id a, STys.rename_id as]
  theorem ATy.rename_id  : ∀ a : ATy, a.rename id = a
    | .ex ks s => by simp only [ATy.rename, STy.rename_id s, STy.rename_ext (liftR_id _) s]
  theorem Row.rename_id  : ∀ a : Row, a.rename id = a
    | .nil => rfl
    | .cons l s r => by simp only [Row.rename, STy.rename_id s, Row.rename_id r]
    | .tail t => by simp only [Row.rename, Tail.rename_id t]
  theorem Tail.rename_id  : ∀ a : Tail, a.rename id = a
    | .var j => rfl
    | .nest r => by simp only [Tail.rename, Row.rename_id r]
end

mutual
  theorem STy.rename_rename (f g : Nat → Nat) : ∀ a : STy, (a.rename f).rename g = a.rename fun i => g (f i)
    | .var i as => by
        simp only [STy.rename, STys.rename_rename f g as]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.rename, ATy.rename_rename f g x]
    | .str r => by simp only [STy.rename, Row.rename_rename f g r]
    | .sum r => by simp only [STy.rename, Row.rename_rename f g r]
    | .fn ks s x => by simp only [STy.rename, STy.rename_rename _ _ s, STy.rename_ext (liftR_comp _ f g) s, ATy.rename_rename _ _ x, ATy.rename_ext (liftR_comp _ f g) x]
    | .mu n b as => by simp only [STy.rename, STy.rename_rename _ _ b, STy.rename_ext (liftR_comp _ f g) b, STys.rename_rename f g as]
    | .pfn ks s t => by simp only [STy.rename, STy.rename_rename _ _ s, STy.rename_ext (liftR_comp _ f g) s, STy.rename_rename _ _ t, STy.rename_ext (liftR_comp _ f g) t]
  theorem STys.rename_rename (f g : Nat → Nat) : ∀ a : STys, (a.rename f).rename g = a.rename fun i => g (f i)
    | .nil => rfl
    | .cons a as => by simp only [STys.rename, STy.rename_rename f g a, STys.rename_rename f g as]
  theorem ATy.rename_rename (f g : Nat → Nat) : ∀ a : ATy, (a.rename f).rename g = a.rename fun i => g (f i)
    | .ex ks s => by simp only [ATy.rename, STy.rename_rename _ _ s, STy.rename_ext (liftR_comp _ f g) s]
  theorem Row.rename_rename (f g : Nat → Nat) : ∀ a : Row, (a.rename f).rename g = a.rename fun i => g (f i)
    | .nil => rfl
    | .cons l s r => by simp only [Row.rename, STy.rename_rename f g s, Row.rename_rename f g r]
    | .tail t => by simp only [Row.rename, Tail.rename_rename f g t]
  theorem Tail.rename_rename (f g : Nat → Nat) : ∀ a : Tail, (a.rename f).rename g = a.rename fun i => g (f i)
    | .var j => rfl
    | .nest r => by simp only [Tail.rename, Row.rename_rename f g r]
end

theorem STys.get_rename (f : Nat → Nat) : ∀ (as : STys) (i : Nat), (as.rename f).get i = (as.get i).rename f
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => STys.get_rename f as i

/-! ## Ground substitution -/

def GSub.Eqv (g h : GSub) : Prop := (∀ i, g.ty i = h.ty i) ∧ ∀ i, g.row i = h.row i

theorem GSub.Eqv.lift {g h : GSub} (e : g.Eqv h) (n : Nat) : (g.lift n).Eqv (h.lift n) :=
  ⟨fun i => by simp only [GSub.lift, e.1], fun i => by simp only [GSub.lift, e.2]⟩

mutual
  theorem STy.gs_ext {g h : GSub} (e : g.Eqv h) : ∀ a : STy, a.gs g = a.gs h
    | .var i as => by
        simp only [STy.gs, e.1, STys.gs_ext e as]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.gs, ATy.gs_ext e x]
    | .str r => by simp only [STy.gs, Row.gs_ext e r]
    | .sum r => by simp only [STy.gs, Row.gs_ext e r]
    | .fn ks s x => by simp only [STy.gs, STy.gs_ext (e.lift _) s, ATy.gs_ext (e.lift _) x]
    | .mu n b as => by simp only [STy.gs, STy.gs_ext (e.lift _) b, STys.gs_ext e as]
    | .pfn ks s t => by simp only [STy.gs, STy.gs_ext (e.lift _) s, STy.gs_ext (e.lift _) t]
  theorem STys.gs_ext {g h : GSub} (e : g.Eqv h) : ∀ a : STys, a.gs g = a.gs h
    | .nil => rfl
    | .cons a as => by simp only [STys.gs, STy.gs_ext e a, STys.gs_ext e as]
  theorem ATy.gs_ext {g h : GSub} (e : g.Eqv h) : ∀ a : ATy, a.gs g = a.gs h
    | .ex ks s => by simp only [ATy.gs, STy.gs_ext (e.lift _) s]
  theorem Row.gs_ext {g h : GSub} (e : g.Eqv h) : ∀ a : Row, a.gs g = a.gs h
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, STy.gs_ext e s, Row.gs_ext e r]
    | .tail t => by simp only [Row.gs, Tail.gs_ext e t]
  theorem Tail.gs_ext {g h : GSub} (e : g.Eqv h) : ∀ a : Tail, a.gs g = a.gs h
    | .var j => by simp only [Tail.gs, e.2]
    | .nest r => by simp only [Tail.gs, Row.gs_ext e r]
end

theorem GSub.lift_add (g : GSub) (n i : Nat) : (g.lift n).ty (i + n) = (g.ty i).rename (· + n) := by
  simp [GSub.lift, show ¬ (i + n < n) by omega]

theorem GSub.lift_addR (g : GSub) (n i : Nat) : (g.lift n).row (i + n) = (g.row i).map (· + n) := by
  simp [GSub.lift, show ¬ (i + n < n) by omega]

/-- A renaming, as a ground substitution. -/
def GSub.ren (f : Nat → Nat) : GSub := ⟨fun i => .ren (f i), fun i => some (f i)⟩

theorem GSub.lift_ren (f : Nat → Nat) (n : Nat) : ((GSub.ren f).lift n).Eqv (.ren (liftR n f)) :=
  ⟨fun i => by simp only [GSub.lift, GSub.ren, liftR, GImg.rename]; split <;> rfl,
    fun i => by simp only [GSub.lift, GSub.ren, liftR]; split <;> rfl⟩

mutual
  theorem STy.gs_ren (f : Nat → Nat) : ∀ a : STy, a.gs (.ren f) = a.rename f
    | .var i as => by
        simp only [STy.gs, STy.rename, GSub.ren]; rw [← STys.gs_ren f as]; rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.gs, STy.rename, ATy.gs_ren f x]
    | .str r => by simp only [STy.gs, STy.rename, Row.gs_ren f r]
    | .sum r => by simp only [STy.gs, STy.rename, Row.gs_ren f r]
    | .fn ks s x => by simp only [STy.gs, STy.rename, STy.gs_ren (liftR ks.length f) s, STy.gs_ext (GSub.lift_ren f _) s, ATy.gs_ren (liftR ks.length f) x, ATy.gs_ext (GSub.lift_ren f _) x]
    | .mu n b as => by simp only [STy.gs, STy.rename, STy.gs_ren (liftR (muK n).length f) b, STy.gs_ext (GSub.lift_ren f _) b, STys.gs_ren f as]
    | .pfn ks s t => by simp only [STy.gs, STy.rename, STy.gs_ren (liftR ks.length f) s, STy.gs_ext (GSub.lift_ren f _) s, STy.gs_ren (liftR ks.length f) t, STy.gs_ext (GSub.lift_ren f _) t]
  theorem STys.gs_ren (f : Nat → Nat) : ∀ a : STys, a.gs (.ren f) = a.rename f
    | .nil => rfl
    | .cons a as => by simp only [STys.gs, STys.rename, STy.gs_ren f a, STys.gs_ren f as]
  theorem ATy.gs_ren (f : Nat → Nat) : ∀ a : ATy, a.gs (.ren f) = a.rename f
    | .ex ks s => by simp only [ATy.gs, ATy.rename, STy.gs_ren (liftR ks.length f) s, STy.gs_ext (GSub.lift_ren f _) s]
  theorem Row.gs_ren (f : Nat → Nat) : ∀ a : Row, a.gs (.ren f) = a.rename f
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, Row.rename, STy.gs_ren f s, Row.gs_ren f r]
    | .tail t => by simp only [Row.gs, Row.rename, Tail.gs_ren f t]
  theorem Tail.gs_ren (f : Nat → Nat) : ∀ a : Tail, a.gs (.ren f) = a.rename f
    | .var j => rfl
    | .nest r => by simp only [Tail.gs, Tail.rename, Row.gs_ren f r]
end

/-- Rename first. -/
def GSub.pre (f : Nat → Nat) (g : GSub) : GSub := ⟨fun i => g.ty (f i), fun i => g.row (f i)⟩
/-- Rename after. -/
def GSub.post (g : GSub) (f : Nat → Nat) : GSub := ⟨fun i => (g.ty i).rename f, fun i => (g.row i).map f⟩

theorem GSub.lift_pre (f : Nat → Nat) (g : GSub) (n : Nat) :
    (GSub.pre (liftR n f) (g.lift n)).Eqv ((GSub.pre f g).lift n) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [GSub.pre, GSub.lift, liftR, h]
  · simp [GSub.pre, GSub.lift, liftR, h, show ¬ (f (i - n) + n < n) by omega]
  · simp [GSub.pre, GSub.lift, liftR, h]
  · simp [GSub.pre, GSub.lift, liftR, h, show ¬ (f (i - n) + n < n) by omega]

mutual
  theorem STy.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : STy, (a.rename f).gs g = a.gs (.pre f g)
    | .var i as => by
        simp only [STy.gs, STy.rename, STys.rename_gs f g as, GSub.pre]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.gs, STy.rename, ATy.rename_gs f g x]
    | .str r => by simp only [STy.gs, STy.rename, Row.rename_gs f g r]
    | .sum r => by simp only [STy.gs, STy.rename, Row.rename_gs f g r]
    | .fn ks s x => by simp only [STy.gs, STy.rename, STy.rename_gs _ _ s, STy.gs_ext (GSub.lift_pre f g _) s, ATy.rename_gs _ _ x, ATy.gs_ext (GSub.lift_pre f g _) x]
    | .mu n b as => by simp only [STy.gs, STy.rename, STy.rename_gs _ _ b, STy.gs_ext (GSub.lift_pre f g _) b, STys.rename_gs f g as]
    | .pfn ks s t => by simp only [STy.gs, STy.rename, STy.rename_gs _ _ s, STy.gs_ext (GSub.lift_pre f g _) s, STy.rename_gs _ _ t, STy.gs_ext (GSub.lift_pre f g _) t]
  theorem STys.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : STys, (a.rename f).gs g = a.gs (.pre f g)
    | .nil => rfl
    | .cons a as => by simp only [STys.gs, STys.rename, STy.rename_gs f g a, STys.rename_gs f g as]
  theorem ATy.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : ATy, (a.rename f).gs g = a.gs (.pre f g)
    | .ex ks s => by simp only [ATy.gs, ATy.rename, STy.rename_gs _ _ s, STy.gs_ext (GSub.lift_pre f g _) s]
  theorem Row.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : Row, (a.rename f).gs g = a.gs (.pre f g)
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, Row.rename, STy.rename_gs f g s, Row.rename_gs f g r]
    | .tail t => by simp only [Row.gs, Row.rename, Tail.rename_gs f g t]
  theorem Tail.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : Tail, (a.rename f).gs g = a.gs (.pre f g)
    | .var j => rfl
    | .nest r => by simp only [Tail.gs, Tail.rename, Row.rename_gs f g r]
end

theorem GImg.rename_rename (f g : Nat → Nat) (t : GImg) : (t.rename f).rename g = t.rename fun i => g (f i) := by
  cases t <;> simp only [GImg.rename, STy.rename_rename]

theorem GSub.lift_post (g : GSub) (f : Nat → Nat) (n : Nat) :
    (GSub.post (g.lift n) (liftR n f)).Eqv ((g.post f).lift n) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [GSub.post, GSub.lift, h, GImg.rename, liftR]
  · simp only [GSub.post, GSub.lift, h, ite_false, GImg.rename_rename, liftR_add]
  · simp [GSub.post, GSub.lift, h, liftR]
  · simp only [GSub.post, GSub.lift, h, ite_false, Option.map_map]
    cases g.row (i - n) with
    | none => rfl
    | some j => simp only [Option.map_some, Function.comp, liftR_add]

mutual
  theorem STy.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : STy, (a.gs g).rename f = a.gs (g.post f)
    | .var i as => by
        simp only [STy.gs, GSub.post]
        cases g.ty i with
        | ren j => simp only [GImg.rename, STy.rename, STys.gs_rename g f as]; rfl
        | gnd t => rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.gs, STy.rename, ATy.gs_rename g f x]
    | .str r => by simp only [STy.gs, STy.rename, Row.gs_rename g f r]
    | .sum r => by simp only [STy.gs, STy.rename, Row.gs_rename g f r]
    | .fn ks s x => by simp only [STy.gs, STy.rename, STy.gs_rename _ _ s, STy.gs_ext (GSub.lift_post g f _) s, ATy.gs_rename _ _ x, ATy.gs_ext (GSub.lift_post g f _) x]
    | .mu n b as => by simp only [STy.gs, STy.rename, STy.gs_rename _ _ b, STy.gs_ext (GSub.lift_post g f _) b, STys.gs_rename g f as]
    | .pfn ks s t => by simp only [STy.gs, STy.rename, STy.gs_rename _ _ s, STy.gs_ext (GSub.lift_post g f _) s, STy.gs_rename _ _ t, STy.gs_ext (GSub.lift_post g f _) t]
  theorem STys.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : STys, (a.gs g).rename f = a.gs (g.post f)
    | .nil => rfl
    | .cons a as => by simp only [STys.gs, STys.rename, STy.gs_rename g f a, STys.gs_rename g f as]
  theorem ATy.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : ATy, (a.gs g).rename f = a.gs (g.post f)
    | .ex ks s => by simp only [ATy.gs, ATy.rename, STy.gs_rename _ _ s, STy.gs_ext (GSub.lift_post g f _) s]
  theorem Row.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : Row, (a.gs g).rename f = a.gs (g.post f)
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, Row.rename, STy.gs_rename g f s, Row.gs_rename g f r]
    | .tail t => by simp only [Row.gs, Row.rename, Tail.gs_rename g f t]
  theorem Tail.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : Tail, (a.gs g).rename f = a.gs (g.post f)
    | .var j => by simp only [Tail.gs, GSub.post]; cases g.row j <;> rfl
    | .nest r => by simp only [Tail.gs, Tail.rename, Row.gs_rename g f r]
end

theorem GSub.pre_shift (g : GSub) (n : Nat) : (GSub.pre (· + n) (g.lift n)).Eqv (g.post (· + n)) :=
  ⟨fun i => g.lift_add n i, fun i => g.lift_addR n i⟩

theorem STy.shift_gs (g : GSub) (n : Nat) (a : STy) :
    (a.rename (· + n)).gs (g.lift n) = (a.gs g).rename (· + n) := by
  rw [STy.rename_gs, STy.gs_rename, STy.gs_ext (g.pre_shift n)]
theorem Tail.shift_gs (g : GSub) (n : Nat) (a : Tail) :
    (a.rename (· + n)).gs (g.lift n) = (a.gs g).rename (· + n) := by
  rw [Tail.rename_gs, Tail.gs_rename, Tail.gs_ext (g.pre_shift n)]

def GImg.gs (h : GSub) : GImg → GImg
  | .ren j => h.ty j
  | .gnd t => .gnd (t.gs h)

def GSub.comp (g h : GSub) : GSub := ⟨fun i => (g.ty i).gs h, fun i => (g.row i).bind h.row⟩

theorem GSub.lift_comp (g h : GSub) (n : Nat) : ((g.lift n).comp (h.lift n)).Eqv ((g.comp h).lift n) := by
  refine ⟨fun i => ?_, fun i => by
    by_cases hi : i < n
    · simp [GSub.comp, GSub.lift, hi]
    · have e := h.lift_addR n
      rw [show i = (i - n) + n by omega, (g.comp h).lift_addR]
      simp only [GSub.comp, g.lift_addR]
      cases g.row (i - n) with
      | none => rfl
      | some j => simp only [Option.map_some, Option.bind_some, e]⟩
  by_cases hi : i < n
  · simp [GSub.comp, GSub.lift, hi, GImg.gs]
  · have e : ∀ t : GImg, (t.rename (· + n)).gs (h.lift n) = (t.gs h).rename (· + n) := by
      intro t; cases t with
      | ren j => simp only [GImg.rename, GImg.gs, GSub.lift_add]
      | gnd t => simp only [GImg.rename, GImg.gs, STy.shift_gs]
    have := e (g.ty (i - n))
    simp only [GSub.comp, GSub.lift, hi, ite_false] at this ⊢; exact this

mutual
  theorem STy.gs_gs (g h : GSub) : ∀ a : STy, (a.gs g).gs h = a.gs (g.comp h)
    | .var i as => by
        simp only [STy.gs, GSub.comp]
        cases g.ty i with
        | ren j => simp only [GImg.gs, STy.gs, STys.gs_gs g h as]; rfl
        | gnd t => rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.gs, ATy.gs_gs g h x]
    | .str r => by simp only [STy.gs, Row.gs_gs g h r]
    | .sum r => by simp only [STy.gs, Row.gs_gs g h r]
    | .fn ks s x => by simp only [STy.gs, STy.gs_gs _ _ s, STy.gs_ext (GSub.lift_comp g h _) s, ATy.gs_gs _ _ x, ATy.gs_ext (GSub.lift_comp g h _) x]
    | .mu n b as => by simp only [STy.gs, STy.gs_gs _ _ b, STy.gs_ext (GSub.lift_comp g h _) b, STys.gs_gs g h as]
    | .pfn ks s t => by simp only [STy.gs, STy.gs_gs _ _ s, STy.gs_ext (GSub.lift_comp g h _) s, STy.gs_gs _ _ t, STy.gs_ext (GSub.lift_comp g h _) t]
  theorem STys.gs_gs (g h : GSub) : ∀ a : STys, (a.gs g).gs h = a.gs (g.comp h)
    | .nil => rfl
    | .cons a as => by simp only [STys.gs, STy.gs_gs g h a, STys.gs_gs g h as]
  theorem ATy.gs_gs (g h : GSub) : ∀ a : ATy, (a.gs g).gs h = a.gs (g.comp h)
    | .ex ks s => by simp only [ATy.gs, STy.gs_gs _ _ s, STy.gs_ext (GSub.lift_comp g h _) s]
  theorem Row.gs_gs (g h : GSub) : ∀ a : Row, (a.gs g).gs h = a.gs (g.comp h)
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, STy.gs_gs g h s, Row.gs_gs g h r]
    | .tail t => by simp only [Row.gs, Tail.gs_gs g h t]
  theorem Tail.gs_gs (g h : GSub) : ∀ a : Tail, (a.gs g).gs h = a.gs (g.comp h)
    | .var j => by simp only [Tail.gs, GSub.comp]; cases g.row j <;> rfl
    | .nest r => by simp only [Tail.gs, Row.gs_gs g h r]
end

theorem STys.get_gs (g : GSub) : ∀ (as : STys) (i : Nat), (as.gs g).get i = (as.get i).gs g
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => STys.get_gs g as i

theorem argG_zero (as : STys) : (argG 0 as).Eqv (.ren id) := ⟨fun i => by simp [argG, GSub.ren], fun i => by simp [argG, GSub.ren]⟩

/-- With no parameters, the arguments do not matter. -/
theorem STy.gs_argG_zero (as : STys) (a : STy) : a.gs (argG 0 as) = a := by
  rw [STy.gs_ext (argG_zero as), STy.gs_ren, STy.rename_id]

theorem pre_shift_argG (n : Nat) (as : STys) : (GSub.pre (· + n) (argG n as)).Eqv (.ren id) :=
  ⟨fun i => by simp [GSub.pre, argG, GSub.ren, show ¬ (i + n < n) by omega], fun i => by simp [GSub.pre, argG, GSub.ren, show ¬ (i + n < n) by omega]⟩

/-- Arguments for binders that a shift introduced. -/
theorem STy.shift_gs_argG (n : Nat) (as : STys) (a : STy) : (a.rename (· + n)).gs (argG n as) = a := by
  rw [STy.rename_gs, STy.gs_ext (pre_shift_argG n as), STy.gs_ren, STy.rename_id]
theorem Tail.shift_gs_argG (n : Nat) (as : STys) (a : Tail) : (a.rename (· + n)).gs (argG n as) = a := by
  rw [Tail.rename_gs, Tail.gs_ext (pre_shift_argG n as), Tail.gs_ren, Tail.rename_id]

theorem argG_rename (n : Nat) (as : STys) (f : Nat → Nat) (b : STy) :
    (b.gs (argG n as)).rename f = (b.rename (liftR n f)).gs (argG n (as.rename f)) := by
  rw [STy.gs_rename, STy.rename_gs]
  refine STy.gs_ext ⟨fun i => ?_, fun i => ?_⟩ b <;> by_cases h : i < n
  · simp [GSub.post, GSub.pre, argG, liftR, h, GImg.rename, STys.get_rename]
  · simp [GSub.post, GSub.pre, argG, liftR, h, GImg.rename, show ¬ (f (i - n) + n < n) by omega]
  · simp [GSub.post, GSub.pre, argG, liftR, h]
  · simp [GSub.post, GSub.pre, argG, liftR, h, show ¬ (f (i - n) + n < n) by omega]

theorem argG_gs (n : Nat) (as : STys) (g : GSub) (b : STy) :
    (b.gs (argG n as)).gs g = (b.gs (g.lift n)).gs (argG n (as.gs g)) := by
  rw [STy.gs_gs, STy.gs_gs]
  refine STy.gs_ext ⟨fun i => ?_, fun i => ?_⟩ b <;> by_cases h : i < n
  · simp [GSub.comp, argG, GSub.lift, h, GImg.gs, STys.get_gs]
  · simp only [GSub.comp, argG, GSub.lift, h, ite_false, GImg.gs]
    cases g.ty (i - n) with
    | ren j => simp [GImg.rename, show ¬ (j + n < n) by omega]
    | gnd t => simp only [GImg.rename]; congr 1; exact (STy.shift_gs_argG n _ t).symm
  · simp [GSub.comp, argG, GSub.lift, h]
  · simp only [GSub.comp, argG, GSub.lift, h, ite_false]
    cases e : g.row (i - n) with
    | none => simp [e]
    | some j => simp [e, show ¬ (j + n < n) by omega]

/-! ## Substitution -/

def Subst.Eqv (σ τ : Subst) : Prop := (∀ i, σ.ty i = τ.ty i) ∧ ∀ i, σ.row i = τ.row i

theorem Subst.Eqv.lift {σ τ : Subst} (e : σ.Eqv τ) (n : Nat) : (σ.lift n).Eqv (τ.lift n) :=
  ⟨fun i => by simp only [Subst.lift, e.1], fun i => by simp only [Subst.lift, e.2]⟩

mutual
  theorem STy.subst_ext {σ τ : Subst} (e : σ.Eqv τ) : ∀ a : STy, a.subst σ = a.subst τ
    | .var i as => by
        simp only [STy.subst, e.1, STys.subst_ext e as]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, ATy.subst_ext e x]
    | .str r => by simp only [STy.subst, Row.subst_ext e r]
    | .sum r => by simp only [STy.subst, Row.subst_ext e r]
    | .fn ks s x => by simp only [STy.subst, STy.subst_ext (e.lift _) s, ATy.subst_ext (e.lift _) x]
    | .mu n b as => by simp only [STy.subst, STy.subst_ext (e.lift _) b, STys.subst_ext e as]
    | .pfn ks s t => by simp only [STy.subst, STy.subst_ext (e.lift _) s, STy.subst_ext (e.lift _) t]
  theorem STys.subst_ext {σ τ : Subst} (e : σ.Eqv τ) : ∀ a : STys, a.subst σ = a.subst τ
    | .nil => rfl
    | .cons a as => by simp only [STys.subst, STy.subst_ext e a, STys.subst_ext e as]
  theorem ATy.subst_ext {σ τ : Subst} (e : σ.Eqv τ) : ∀ a : ATy, a.subst σ = a.subst τ
    | .ex ks s => by simp only [ATy.subst, STy.subst_ext (e.lift _) s]
  theorem Row.subst_ext {σ τ : Subst} (e : σ.Eqv τ) : ∀ a : Row, a.subst σ = a.subst τ
    | .nil => rfl
    | .cons l s r => by simp only [Row.subst, STy.subst_ext e s, Row.subst_ext e r]
    | .tail t => by simp only [Row.subst, Tail.subst_ext e t]
  theorem Tail.subst_ext {σ τ : Subst} (e : σ.Eqv τ) : ∀ a : Tail, a.subst σ = a.subst τ
    | .var j => by simp only [Tail.subst, e.2]
    | .nest r => by simp only [Tail.subst, Row.subst_ext e r]
end

theorem Subst.lift_add (σ : Subst) (n i : Nat) : (σ.lift n).ty (i + n) = (σ.ty i).rename (· + n) := by
  simp [Subst.lift, show ¬ (i + n < n) by omega]
theorem Subst.lift_addR (σ : Subst) (n i : Nat) : (σ.lift n).row (i + n) = (σ.row i).rename (· + n) := by
  simp [Subst.lift, show ¬ (i + n < n) by omega]

/-- A renaming, as a substitution. -/
def Subst.ren (f : Nat → Nat) : Subst := ⟨fun i => .ren (f i), fun i => .var (f i)⟩

theorem Subst.lift_ren (f : Nat → Nat) (n : Nat) : ((Subst.ren f).lift n).Eqv (.ren (liftR n f)) :=
  ⟨fun i => by simp only [Subst.lift, Subst.ren, liftR, Img.rename]; split <;> rfl,
    fun i => by simp only [Subst.lift, Subst.ren, liftR, Tail.rename]; split <;> rfl⟩

mutual
  theorem STy.subst_ren (f : Nat → Nat) : ∀ a : STy, a.subst (.ren f) = a.rename f
    | .var i as => by
        simp only [STy.subst, STy.rename, Subst.ren]; rw [← STys.subst_ren f as]; rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, STy.rename, ATy.subst_ren f x]
    | .str r => by simp only [STy.subst, STy.rename, Row.subst_ren f r]
    | .sum r => by simp only [STy.subst, STy.rename, Row.subst_ren f r]
    | .fn ks s x => by simp only [STy.subst, STy.rename, STy.subst_ren (liftR ks.length f) s, STy.subst_ext (Subst.lift_ren f _) s, ATy.subst_ren (liftR ks.length f) x, ATy.subst_ext (Subst.lift_ren f _) x]
    | .mu n b as => by simp only [STy.subst, STy.rename, STy.subst_ren (liftR (muK n).length f) b, STy.subst_ext (Subst.lift_ren f _) b, STys.subst_ren f as]
    | .pfn ks s t => by simp only [STy.subst, STy.rename, STy.subst_ren (liftR ks.length f) s, STy.subst_ext (Subst.lift_ren f _) s, STy.subst_ren (liftR ks.length f) t, STy.subst_ext (Subst.lift_ren f _) t]
  theorem STys.subst_ren (f : Nat → Nat) : ∀ a : STys, a.subst (.ren f) = a.rename f
    | .nil => rfl
    | .cons a as => by simp only [STys.subst, STys.rename, STy.subst_ren f a, STys.subst_ren f as]
  theorem ATy.subst_ren (f : Nat → Nat) : ∀ a : ATy, a.subst (.ren f) = a.rename f
    | .ex ks s => by simp only [ATy.subst, ATy.rename, STy.subst_ren (liftR ks.length f) s, STy.subst_ext (Subst.lift_ren f _) s]
  theorem Row.subst_ren (f : Nat → Nat) : ∀ a : Row, a.subst (.ren f) = a.rename f
    | .nil => rfl
    | .cons l s r => by simp only [Row.subst, Row.rename, STy.subst_ren f s, Row.subst_ren f r]
    | .tail t => by simp only [Row.subst, Row.rename, Tail.subst_ren f t]
  theorem Tail.subst_ren (f : Nat → Nat) : ∀ a : Tail, a.subst (.ren f) = a.rename f
    | .var j => rfl
    | .nest r => by simp only [Tail.subst, Tail.rename, Row.subst_ren f r]
end

def Subst.pre (f : Nat → Nat) (σ : Subst) : Subst := ⟨fun i => σ.ty (f i), fun i => σ.row (f i)⟩
def Subst.post (σ : Subst) (f : Nat → Nat) : Subst := ⟨fun i => (σ.ty i).rename f, fun i => (σ.row i).rename f⟩

theorem Subst.lift_pre (f : Nat → Nat) (σ : Subst) (n : Nat) :
    (Subst.pre (liftR n f) (σ.lift n)).Eqv ((Subst.pre f σ).lift n) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [Subst.pre, Subst.lift, liftR, h]
  · simp [Subst.pre, Subst.lift, liftR, h, show ¬ (f (i - n) + n < n) by omega]
  · simp [Subst.pre, Subst.lift, liftR, h]
  · simp [Subst.pre, Subst.lift, liftR, h, show ¬ (f (i - n) + n < n) by omega]

mutual
  theorem STy.rename_subst (f : Nat → Nat) (σ : Subst) : ∀ a : STy, (a.rename f).subst σ = a.subst (.pre f σ)
    | .var i as => by
        simp only [STy.subst, STy.rename, STys.rename_subst f σ as, Subst.pre]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, STy.rename, ATy.rename_subst f σ x]
    | .str r => by simp only [STy.subst, STy.rename, Row.rename_subst f σ r]
    | .sum r => by simp only [STy.subst, STy.rename, Row.rename_subst f σ r]
    | .fn ks s x => by simp only [STy.subst, STy.rename, STy.rename_subst _ _ s, STy.subst_ext (Subst.lift_pre f σ _) s, ATy.rename_subst _ _ x, ATy.subst_ext (Subst.lift_pre f σ _) x]
    | .mu n b as => by simp only [STy.subst, STy.rename, STy.rename_subst _ _ b, STy.subst_ext (Subst.lift_pre f σ _) b, STys.rename_subst f σ as]
    | .pfn ks s t => by simp only [STy.subst, STy.rename, STy.rename_subst _ _ s, STy.subst_ext (Subst.lift_pre f σ _) s, STy.rename_subst _ _ t, STy.subst_ext (Subst.lift_pre f σ _) t]
  theorem STys.rename_subst (f : Nat → Nat) (σ : Subst) : ∀ a : STys, (a.rename f).subst σ = a.subst (.pre f σ)
    | .nil => rfl
    | .cons a as => by simp only [STys.subst, STys.rename, STy.rename_subst f σ a, STys.rename_subst f σ as]
  theorem ATy.rename_subst (f : Nat → Nat) (σ : Subst) : ∀ a : ATy, (a.rename f).subst σ = a.subst (.pre f σ)
    | .ex ks s => by simp only [ATy.subst, ATy.rename, STy.rename_subst _ _ s, STy.subst_ext (Subst.lift_pre f σ _) s]
  theorem Row.rename_subst (f : Nat → Nat) (σ : Subst) : ∀ a : Row, (a.rename f).subst σ = a.subst (.pre f σ)
    | .nil => rfl
    | .cons l s r => by simp only [Row.subst, Row.rename, STy.rename_subst f σ s, Row.rename_subst f σ r]
    | .tail t => by simp only [Row.subst, Row.rename, Tail.rename_subst f σ t]
  theorem Tail.rename_subst (f : Nat → Nat) (σ : Subst) : ∀ a : Tail, (a.rename f).subst σ = a.subst (.pre f σ)
    | .var j => rfl
    | .nest r => by simp only [Tail.subst, Tail.rename, Row.rename_subst f σ r]
end

theorem Con.rename_rename (f g : Nat → Nat) (c : Con) : (c.rename f).rename g = c.rename fun i => g (f i) := by
  simp only [Con.rename, STy.rename_rename, STy.rename_ext (liftR_comp c.arity f g)]
theorem Img.rename_rename (f g : Nat → Nat) (t : Img) : (t.rename f).rename g = t.rename fun i => g (f i) := by
  cases t <;> simp only [Img.rename, Con.rename_rename]

theorem Subst.lift_post (σ : Subst) (f : Nat → Nat) (n : Nat) :
    (Subst.post (σ.lift n) (liftR n f)).Eqv ((σ.post f).lift n) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [Subst.post, Subst.lift, h, Img.rename, liftR]
  · simp only [Subst.post, Subst.lift, h, ite_false, Img.rename_rename, liftR_add]
  · simp [Subst.post, Subst.lift, h, Tail.rename, liftR]
  · simp only [Subst.post, Subst.lift, h, ite_false, Tail.rename_rename, liftR_add]

mutual
  theorem STy.subst_rename (σ : Subst) (f : Nat → Nat) : ∀ a : STy, (a.subst σ).rename f = a.subst (σ.post f)
    | .var i as => by
        simp only [STy.subst, Subst.post]
        cases σ.ty i with
        | ren j => simp only [Img.rename, STy.rename, STys.subst_rename σ f as]; rfl
        | con c => simp only [Img.rename, Con.rename, argG_rename, STys.subst_rename σ f as]; rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, STy.rename, ATy.subst_rename σ f x]
    | .str r => by simp only [STy.subst, STy.rename, Row.subst_rename σ f r]
    | .sum r => by simp only [STy.subst, STy.rename, Row.subst_rename σ f r]
    | .fn ks s x => by simp only [STy.subst, STy.rename, STy.subst_rename _ _ s, STy.subst_ext (Subst.lift_post σ f _) s, ATy.subst_rename _ _ x, ATy.subst_ext (Subst.lift_post σ f _) x]
    | .mu n b as => by simp only [STy.subst, STy.rename, STy.subst_rename _ _ b, STy.subst_ext (Subst.lift_post σ f _) b, STys.subst_rename σ f as]
    | .pfn ks s t => by simp only [STy.subst, STy.rename, STy.subst_rename _ _ s, STy.subst_ext (Subst.lift_post σ f _) s, STy.subst_rename _ _ t, STy.subst_ext (Subst.lift_post σ f _) t]
  theorem STys.subst_rename (σ : Subst) (f : Nat → Nat) : ∀ a : STys, (a.subst σ).rename f = a.subst (σ.post f)
    | .nil => rfl
    | .cons a as => by simp only [STys.subst, STys.rename, STy.subst_rename σ f a, STys.subst_rename σ f as]
  theorem ATy.subst_rename (σ : Subst) (f : Nat → Nat) : ∀ a : ATy, (a.subst σ).rename f = a.subst (σ.post f)
    | .ex ks s => by simp only [ATy.subst, ATy.rename, STy.subst_rename _ _ s, STy.subst_ext (Subst.lift_post σ f _) s]
  theorem Row.subst_rename (σ : Subst) (f : Nat → Nat) : ∀ a : Row, (a.subst σ).rename f = a.subst (σ.post f)
    | .nil => rfl
    | .cons l s r => by simp only [Row.subst, Row.rename, STy.subst_rename σ f s, Row.subst_rename σ f r]
    | .tail t => by simp only [Row.subst, Row.rename, Tail.subst_rename σ f t]
  theorem Tail.subst_rename (σ : Subst) (f : Nat → Nat) : ∀ a : Tail, (a.subst σ).rename f = a.subst (σ.post f)
    | .var j => rfl
    | .nest r => by simp only [Tail.subst, Tail.rename, Row.subst_rename σ f r]
end

theorem Subst.pre_shift (σ : Subst) (n : Nat) : (Subst.pre (· + n) (σ.lift n)).Eqv (σ.post (· + n)) :=
  ⟨fun i => σ.lift_add n i, fun i => σ.lift_addR n i⟩

theorem STy.shift_subst (σ : Subst) (n : Nat) (a : STy) :
    (a.rename (· + n)).subst (σ.lift n) = (a.subst σ).rename (· + n) := by
  rw [STy.rename_subst, STy.subst_rename, STy.subst_ext (σ.pre_shift n)]
theorem Tail.shift_subst (σ : Subst) (n : Nat) (a : Tail) :
    (a.rename (· + n)).subst (σ.lift n) = (a.subst σ).rename (· + n) := by
  rw [Tail.rename_subst, Tail.subst_rename, Tail.subst_ext (σ.pre_shift n)]

theorem liftR_zero (f : Nat → Nat) (i : Nat) : liftR 0 f i = f i := by simp [liftR]

/-! ### Ground, then a substitution -/

def GImg.subst (τ : Subst) : GImg → Img
  | .ren j => τ.ty j
  | .gnd t => .con ⟨0, t.subst τ⟩

/-- A row variable that has nowhere to go is the empty row. -/
def rowImg (τ : Subst) : Option Nat → Tail
  | some k => τ.row k
  | none => .nest .nil

def GSub.thenSubst (g : GSub) (τ : Subst) : Subst := ⟨fun i => (g.ty i).subst τ, fun i => rowImg τ (g.row i)⟩

theorem GSub.lift_thenSubst (g : GSub) (τ : Subst) (n : Nat) :
    ((g.lift n).thenSubst (τ.lift n)).Eqv ((g.thenSubst τ).lift n) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [GSub.thenSubst, GSub.lift, Subst.lift, h, GImg.subst]
  · rw [show i = (i - n) + n by omega, Subst.lift_add]
    simp only [GSub.thenSubst, GSub.lift_add]
    cases g.ty (i - n) with
    | ren j => simp only [GImg.rename, GImg.subst, Subst.lift_add]
    | gnd t =>
      simp only [GImg.rename, GImg.subst, Img.rename, Con.rename, STy.shift_subst]
      rw [STy.rename_ext (liftR_zero _)]
  · simp [GSub.thenSubst, GSub.lift, Subst.lift, h, rowImg]
  · rw [show i = (i - n) + n by omega, Subst.lift_addR]
    simp only [GSub.thenSubst, GSub.lift_addR]
    cases g.row (i - n) with
    | none => rfl
    | some j => simp only [Option.map_some, rowImg, Subst.lift_addR]

mutual
  theorem STy.gs_subst (g : GSub) (τ : Subst) : ∀ a : STy, (a.gs g).subst τ = a.subst (g.thenSubst τ)
    | .var i as => by
        simp only [STy.gs, STy.subst, GSub.thenSubst]
        cases g.ty i with
        | ren j => simp only [GImg.subst, STy.subst, STys.gs_subst g τ as]; rfl
        | gnd t => simp only [GImg.subst, STy.gs_argG_zero]
    | .int | .bool => rfl
    | .typ x => by simp only [STy.gs, STy.subst, ATy.gs_subst g τ x]
    | .str r => by simp only [STy.gs, STy.subst, Row.gs_subst g τ r]
    | .sum r => by simp only [STy.gs, STy.subst, Row.gs_subst g τ r]
    | .fn ks s x => by simp only [STy.gs, STy.subst, STy.gs_subst _ _ s, STy.subst_ext (GSub.lift_thenSubst g τ _) s, ATy.gs_subst _ _ x, ATy.subst_ext (GSub.lift_thenSubst g τ _) x]
    | .mu n b as => by simp only [STy.gs, STy.subst, STy.gs_subst _ _ b, STy.subst_ext (GSub.lift_thenSubst g τ _) b, STys.gs_subst g τ as]
    | .pfn ks s t => by simp only [STy.gs, STy.subst, STy.gs_subst _ _ s, STy.subst_ext (GSub.lift_thenSubst g τ _) s, STy.gs_subst _ _ t, STy.subst_ext (GSub.lift_thenSubst g τ _) t]
  theorem STys.gs_subst (g : GSub) (τ : Subst) : ∀ a : STys, (a.gs g).subst τ = a.subst (g.thenSubst τ)
    | .nil => rfl
    | .cons a as => by simp only [STys.gs, STys.subst, STy.gs_subst g τ a, STys.gs_subst g τ as]
  theorem ATy.gs_subst (g : GSub) (τ : Subst) : ∀ a : ATy, (a.gs g).subst τ = a.subst (g.thenSubst τ)
    | .ex ks s => by simp only [ATy.gs, ATy.subst, STy.gs_subst _ _ s, STy.subst_ext (GSub.lift_thenSubst g τ _) s]
  theorem Row.gs_subst (g : GSub) (τ : Subst) : ∀ a : Row, (a.gs g).subst τ = a.subst (g.thenSubst τ)
    | .nil => rfl
    | .cons l s r => by simp only [Row.gs, Row.subst, STy.gs_subst g τ s, Row.gs_subst g τ r]
    | .tail t => by simp only [Row.gs, Row.subst, Tail.gs_subst g τ t]
  theorem Tail.gs_subst (g : GSub) (τ : Subst) : ∀ a : Tail, (a.gs g).subst τ = a.subst (g.thenSubst τ)
    | .var j => by simp only [Tail.gs, Tail.subst, GSub.thenSubst]; cases g.row j <;> rfl
    | .nest r => by simp only [Tail.gs, Tail.subst, Row.gs_subst g τ r]
end

/-! ### A substitution, then ground -/

def Img.gs (h : GSub) : Img → Img
  | .ren j => match h.ty j with
    | .ren k => .ren k
    | .gnd t => .con ⟨0, t⟩
  | .con c => .con ⟨c.arity, c.body.gs (h.lift c.arity)⟩

def Subst.thenGs (σ : Subst) (h : GSub) : Subst := ⟨fun i => (σ.ty i).gs h, fun i => (σ.row i).gs h⟩

theorem GSub.lift_shift (h : GSub) (n m : Nat) (b : STy) :
    (b.rename (liftR m (· + n))).gs ((h.lift n).lift m) = (b.gs (h.lift m)).rename (liftR m (· + n)) := by
  rw [STy.rename_gs, STy.gs_rename]
  rw [STy.gs_ext (GSub.lift_pre _ _ _), STy.gs_ext (GSub.lift_post _ _ _)]
  exact STy.gs_ext ((h.pre_shift n).lift m) b

theorem Img.shift_gs (h : GSub) (n : Nat) (t : Img) :
    (t.rename (· + n)).gs (h.lift n) = (t.gs h).rename (· + n) := by
  cases t with
  | ren j =>
    simp only [Img.rename, Img.gs, GSub.lift_add]
    cases h.ty j with
    | ren k => rfl
    | gnd t => simp only [GImg.rename, Con.rename]; rw [STy.rename_ext (liftR_zero _)]
  | con c => simp only [Img.rename, Img.gs, Con.rename, GSub.lift_shift]

theorem Subst.lift_thenGs (σ : Subst) (h : GSub) (n : Nat) :
    ((σ.lift n).thenGs (h.lift n)).Eqv ((σ.thenGs h).lift n) := by
  constructor <;> intro i <;> by_cases hi : i < n
  · simp [Subst.thenGs, Subst.lift, GSub.lift, hi, Img.gs]
  · rw [show i = (i - n) + n by omega, Subst.lift_add]
    simp only [Subst.thenGs, Subst.lift_add, Img.shift_gs]
  · simp [Subst.thenGs, Subst.lift, GSub.lift, hi, Tail.gs]
  · rw [show i = (i - n) + n by omega, Subst.lift_addR]
    simp only [Subst.thenGs, Subst.lift_addR, Tail.shift_gs]

mutual
  theorem STy.subst_gs (σ : Subst) (h : GSub) : ∀ a : STy, (a.subst σ).gs h = a.subst (σ.thenGs h)
    | .var i as => by
        simp only [STy.subst, Subst.thenGs]
        cases σ.ty i with
        | ren j =>
          simp only [STy.gs]
          cases e : h.ty j with
          | ren k =>
            rw [show Img.gs h (.ren j) = .ren k by simp only [Img.gs, e]]
            simp only [STys.subst_gs σ h as]; rfl
          | gnd t =>
            rw [show Img.gs h (.ren j) = .con ⟨0, t⟩ by simp only [Img.gs, e]]
            simp only [STy.gs_argG_zero]
        | con c => simp only [Img.gs, argG_gs, STys.subst_gs σ h as]; rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, STy.gs, ATy.subst_gs σ h x]
    | .str r => by simp only [STy.subst, STy.gs, Row.subst_gs σ h r]
    | .sum r => by simp only [STy.subst, STy.gs, Row.subst_gs σ h r]
    | .fn ks s x => by simp only [STy.subst, STy.gs, STy.subst_gs _ _ s, STy.subst_ext (Subst.lift_thenGs σ h _) s, ATy.subst_gs _ _ x, ATy.subst_ext (Subst.lift_thenGs σ h _) x]
    | .mu n b as => by simp only [STy.subst, STy.gs, STy.subst_gs _ _ b, STy.subst_ext (Subst.lift_thenGs σ h _) b, STys.subst_gs σ h as]
    | .pfn ks s t => by simp only [STy.subst, STy.gs, STy.subst_gs _ _ s, STy.subst_ext (Subst.lift_thenGs σ h _) s, STy.subst_gs _ _ t, STy.subst_ext (Subst.lift_thenGs σ h _) t]
  theorem STys.subst_gs (σ : Subst) (h : GSub) : ∀ a : STys, (a.subst σ).gs h = a.subst (σ.thenGs h)
    | .nil => rfl
    | .cons a as => by simp only [STys.subst, STys.gs, STy.subst_gs σ h a, STys.subst_gs σ h as]
  theorem ATy.subst_gs (σ : Subst) (h : GSub) : ∀ a : ATy, (a.subst σ).gs h = a.subst (σ.thenGs h)
    | .ex ks s => by simp only [ATy.subst, ATy.gs, STy.subst_gs _ _ s, STy.subst_ext (Subst.lift_thenGs σ h _) s]
  theorem Row.subst_gs (σ : Subst) (h : GSub) : ∀ a : Row, (a.subst σ).gs h = a.subst (σ.thenGs h)
    | .nil => rfl
    | .cons l s r => by simp only [Row.subst, Row.gs, STy.subst_gs σ h s, Row.subst_gs σ h r]
    | .tail t => by simp only [Row.subst, Row.gs, Tail.subst_gs σ h t]
  theorem Tail.subst_gs (σ : Subst) (h : GSub) : ∀ a : Tail, (a.subst σ).gs h = a.subst (σ.thenGs h)
    | .var j => rfl
    | .nest r => by simp only [Tail.subst, Tail.gs, Row.subst_gs σ h r]
end

theorem STys.get_subst (σ : Subst) : ∀ (as : STys) (i : Nat), (as.subst σ).get i = (as.get i).subst σ
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => STys.get_subst σ as i

theorem lift_argG (n m : Nat) (as : STys) :
    (GSub.pre (liftR m (· + n)) ((argG n as).lift m)).Eqv (.ren id) := by
  have := GSub.lift_pre (· + n) (argG n as) m
  have h := (pre_shift_argG n as).lift m
  have k := GSub.lift_ren id m
  exact ⟨fun i => by rw [this.1, h.1, k.1]; simp only [GSub.ren, liftR_id],
    fun i => by rw [this.2, h.2, k.2]; simp only [GSub.ren, liftR_id]⟩

/-- What was moved under `n` binders, given arguments for them, is itself again. -/
theorem Img.shift_gs_argG (n : Nat) (as : STys) (t : Img) : (t.rename (· + n)).gs (argG n as) = t := by
  cases t with
  | ren j => simp [Img.rename, Img.gs, argG, show ¬ (j + n < n) by omega]
  | con c =>
    simp only [Img.rename, Con.rename, Img.gs]
    rw [STy.rename_gs, STy.gs_ext (lift_argG n _ as), STy.gs_ren, STy.rename_id]

/-- Applying, then substituting, is substituting in both, then applying. -/
theorem argG_subst (n : Nat) (as : STys) (τ : Subst) (b : STy) :
    (b.gs (argG n as)).subst τ = (b.subst (τ.lift n)).gs (argG n (as.subst τ)) := by
  rw [STy.gs_subst, STy.subst_gs]
  refine STy.subst_ext ⟨fun i => ?_, fun i => ?_⟩ b <;> by_cases h : i < n
  · simp [GSub.thenSubst, Subst.thenGs, argG, Subst.lift, h, GImg.subst, Img.gs, STys.get_subst]
  · simp only [GSub.thenSubst, Subst.thenGs, argG, Subst.lift, h, ite_false, GImg.subst]
    exact (Img.shift_gs_argG n _ _).symm
  · simp [GSub.thenSubst, Subst.thenGs, argG, Subst.lift, h, rowImg, Tail.gs]
  · simp only [GSub.thenSubst, Subst.thenGs, argG, Subst.lift, h, ite_false, rowImg]
    exact (Tail.shift_gs_argG n _ _).symm

/-! ### Two substitutions -/

def Con.subst (σ : Subst) (c : Con) : Con := ⟨c.arity, c.body.subst (σ.lift c.arity)⟩

def Img.subst (τ : Subst) : Img → Img
  | .ren j => τ.ty j
  | .con c => .con (c.subst τ)

def Subst.comp (σ τ : Subst) : Subst := ⟨fun i => (σ.ty i).subst τ, fun i => (σ.row i).subst τ⟩

theorem Con.shift_subst (τ : Subst) (n : Nat) (c : Con) :
    (c.rename (· + n)).subst (τ.lift n) = (c.subst τ).rename (· + n) := by
  simp only [Con.rename, Con.subst]
  rw [STy.rename_subst, STy.subst_rename, STy.subst_ext (Subst.lift_pre _ _ _),
    STy.subst_ext (Subst.lift_post _ _ _), STy.subst_ext ((τ.pre_shift n).lift _)]

theorem Subst.lift_comp (σ τ : Subst) (n : Nat) : ((σ.lift n).comp (τ.lift n)).Eqv ((σ.comp τ).lift n) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [Subst.comp, Subst.lift, h, Img.subst]
  · rw [show i = (i - n) + n by omega, Subst.lift_add]
    simp only [Subst.comp, Subst.lift_add]
    cases σ.ty (i - n) with
    | ren j => simp only [Img.rename, Img.subst, Subst.lift_add]
    | con c => simp only [Img.rename, Img.subst, Con.shift_subst]
  · simp [Subst.comp, Subst.lift, h, Tail.subst]
  · rw [show i = (i - n) + n by omega, Subst.lift_addR]
    simp only [Subst.comp, Subst.lift_addR, Tail.shift_subst]

mutual
  /-- **Substitutions compose.** -/
  theorem STy.subst_subst (σ τ : Subst) : ∀ a : STy, (a.subst σ).subst τ = a.subst (σ.comp τ)
    | .var i as => by
        simp only [STy.subst, Subst.comp]
        cases σ.ty i with
        | ren j => simp only [Img.subst, STy.subst, STys.subst_subst σ τ as]; rfl
        | con c => simp only [Img.subst, Con.subst, argG_subst, STys.subst_subst σ τ as]; rfl
    | .int | .bool => rfl
    | .typ x => by simp only [STy.subst, ATy.subst_subst σ τ x]
    | .str r => by simp only [STy.subst, Row.subst_subst σ τ r]
    | .sum r => by simp only [STy.subst, Row.subst_subst σ τ r]
    | .fn ks s x => by simp only [STy.subst, STy.subst_subst _ _ s, STy.subst_ext (Subst.lift_comp σ τ _) s, ATy.subst_subst _ _ x, ATy.subst_ext (Subst.lift_comp σ τ _) x]
    | .mu n b as => by simp only [STy.subst, STy.subst_subst _ _ b, STy.subst_ext (Subst.lift_comp σ τ _) b, STys.subst_subst σ τ as]
    | .pfn ks s t => by simp only [STy.subst, STy.subst_subst _ _ s, STy.subst_ext (Subst.lift_comp σ τ _) s, STy.subst_subst _ _ t, STy.subst_ext (Subst.lift_comp σ τ _) t]
  theorem STys.subst_subst (σ τ : Subst) : ∀ a : STys, (a.subst σ).subst τ = a.subst (σ.comp τ)
    | .nil => rfl
    | .cons a as => by simp only [STys.subst, STy.subst_subst σ τ a, STys.subst_subst σ τ as]
  theorem ATy.subst_subst (σ τ : Subst) : ∀ a : ATy, (a.subst σ).subst τ = a.subst (σ.comp τ)
    | .ex ks s => by simp only [ATy.subst, STy.subst_subst _ _ s, STy.subst_ext (Subst.lift_comp σ τ _) s]
  theorem Row.subst_subst (σ τ : Subst) : ∀ a : Row, (a.subst σ).subst τ = a.subst (σ.comp τ)
    | .nil => rfl
    | .cons l s r => by simp only [Row.subst, STy.subst_subst σ τ s, Row.subst_subst σ τ r]
    | .tail t => by simp only [Row.subst, Tail.subst_subst σ τ t]
  theorem Tail.subst_subst (σ τ : Subst) : ∀ a : Tail, (a.subst σ).subst τ = a.subst (σ.comp τ)
    | .var j => rfl
    | .nest r => by simp only [Tail.subst, Row.subst_subst σ τ r]
end

theorem STy.subst_id (a : STy) : a.subst (.ren id) = a := (STy.subst_ren id a).trans (STy.rename_id a)
theorem ATy.subst_id (a : ATy) : a.subst (.ren id) = a := (ATy.subst_ren id a).trans (ATy.rename_id a)
theorem Tail.subst_id (a : Tail) : a.subst (.ren id) = a := (Tail.subst_ren id a).trans (Tail.rename_id a)

/-! ## Filling in choices -/

def Wits.subst (w : Wits) (σ : Subst) : Wits := ⟨fun i => (w.ty i).subst σ, fun i => (w.row i).subst σ⟩

theorem inst_shift (w : Wits) (n m : Nat) : (Subst.pre (· + n) (w.inst n m)).Eqv (.ren (· + m)) :=
  ⟨fun i => by simp [Subst.pre, Wits.inst, Subst.ren, show ¬ (i + n < n) by omega],
    fun i => by simp [Subst.pre, Wits.inst, Subst.ren, show ¬ (i + n < n) by omega]⟩

theorem STy.shift_inst (w : Wits) (n m : Nat) (s : STy) : (s.rename (· + n)).subst (w.inst n m) = s.rename (· + m) := by
  rw [STy.rename_subst, STy.subst_ext (inst_shift w n m), STy.subst_ren]
theorem Tail.shift_inst (w : Wits) (n m : Nat) (s : Tail) : (s.rename (· + n)).subst (w.inst n m) = s.rename (· + m) := by
  rw [Tail.rename_subst, Tail.subst_ext (inst_shift w n m), Tail.subst_ren]
theorem Con.shift_inst (w : Wits) (n m : Nat) (c : Con) : (c.rename (· + n)).subst (w.inst n m) = c.rename (· + m) := by
  simp only [Con.rename, Con.subst]
  rw [STy.rename_subst, STy.subst_ext (Subst.lift_pre _ _ _), STy.subst_ext ((inst_shift w n m).lift _),
    STy.subst_ext (Subst.lift_ren _ _), STy.subst_ren]
theorem Img.shift_inst (w : Wits) (n m : Nat) (t : Img) : (t.rename (· + n)).subst (w.inst n m) = t.rename (· + m) := by
  cases t with
  | ren j => simp [Img.rename, Img.subst, Wits.inst, show ¬ (j + n < n) by omega]
  | con c => simp only [Img.rename, Img.subst, Con.shift_inst]

/-- Choosing, then substituting, is substituting, then making the substituted choices. -/
theorem Wits.inst_comp (w : Wits) (σ : Subst) (n m : Nat) :
    ((w.inst n m).comp (σ.lift m)).Eqv ((σ.lift n).comp ((w.subst (σ.lift m)).inst n m)) := by
  constructor <;> intro i <;> by_cases h : i < n
  · simp [Subst.comp, Wits.inst, h, Subst.lift, Img.subst, Wits.subst]
  · rw [show i = (i - n) + n by omega]
    simp only [Subst.comp, Subst.lift_add, Img.shift_inst]
    simp only [Wits.inst, show ¬ (i - n + n < n) by omega, ite_false, Nat.add_sub_cancel, Img.subst, Subst.lift_add]
  · simp [Subst.comp, Wits.inst, h, Subst.lift, Tail.subst, Wits.subst]
  · rw [show i = (i - n) + n by omega]
    simp only [Subst.comp, Subst.lift_addR, Tail.shift_inst]
    simp only [Wits.inst, show ¬ (i - n + n < n) by omega, ite_false, Nat.add_sub_cancel, Tail.subst, Subst.lift_addR]

theorem STy.inst_subst (w : Wits) (σ : Subst) (n m : Nat) (s : STy) :
    (s.subst (w.inst n m)).subst (σ.lift m) = (s.subst (σ.lift n)).subst ((w.subst (σ.lift m)).inst n m) := by
  rw [STy.subst_subst, STy.subst_subst, STy.subst_ext (w.inst_comp σ n m)]
theorem ATy.inst_subst (w : Wits) (σ : Subst) (n m : Nat) (s : ATy) :
    (s.subst (w.inst n m)).subst (σ.lift m) = (s.subst (σ.lift n)).subst ((w.subst (σ.lift m)).inst n m) := by
  rw [ATy.subst_subst, ATy.subst_subst, ATy.subst_ext (w.inst_comp σ n m)]

end OneML
