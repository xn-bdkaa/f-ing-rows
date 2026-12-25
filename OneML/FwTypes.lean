/-!
# The target with type constructors: types

System F extended with first-order type constructors: a type variable `β` may take arguments, `β τ₁ … τₙ`,
and can be filled in with `λᾱ. τ`. Constructors take types, not constructors.

Filling in is one step: the arguments replace `ᾱ` in `τ` at once (`FTy.gs`). So types never contain an
applied `λ`, and equality of types is plain equality. Full System Fω needs a theory of type equality here.

A variable's number of arguments is not checked, as `RowModules.Target` does not check kinds: safety does
not need it.
-/

namespace OneML.Fw

abbrev Label := String

mutual
  inductive FTy where
    /-- `α` or `β τ̄`. -/
    | var : Nat → FTys → FTy
    | int : FTy
    | arr : FTy → FTy → FTy
    /-- `∀ n. τ`: binds `0 … n-1`. -/
    | all : Nat → FTy → FTy
    | ex : Nat → FTy → FTy
    /-- `(μβ. λᾱ. τ) τ̄`, with `n` parameters: binds the parameters `0 … n-1` and `β = n` in `τ`. -/
    | mu : Nat → FTy → FTys → FTy
    | rnil : FTy
    /-- `⟨l₁ : τ₁, …⟩`, one of the alternatives in the record type given. -/
    | sum : FTy → FTy
    | rcons : Label → FTy → FTy → FTy
  inductive FTys where
    | nil : FTys
    | cons : FTy → FTys → FTys
end

deriving instance Repr for FTy, FTys
deriving instance DecidableEq for FTy, FTys
instance : Inhabited FTy := ⟨.int⟩

/-- The `i`-th argument; `int` if there is none. -/
def FTys.get : FTys → Nat → FTy
  | .nil, _ => .int
  | .cons a _, 0 => a
  | .cons _ as, i + 1 => as.get i

/-! ## Renaming -/

def liftR (n : Nat) (f : Nat → Nat) : Nat → Nat := fun i => if i < n then i else f (i - n) + n

mutual
  def FTy.rename (f : Nat → Nat) : FTy → FTy
    | .var i as => .var (f i) (as.rename f)
    | .int => .int
    | .arr a b => .arr (a.rename f) (b.rename f)
    | .all n a => .all n (a.rename (liftR n f))
    | .ex n a => .ex n (a.rename (liftR n f))
    | .mu n a as => .mu n (a.rename (liftR (n + 1) f)) (as.rename f)
    | .rnil => .rnil
    | .sum a => .sum (a.rename f)
    | .rcons l a r => .rcons l (a.rename f) (r.rename f)
  def FTys.rename (f : Nat → Nat) : FTys → FTys
    | .nil => .nil
    | .cons a as => .cons (a.rename f) (as.rename f)
end

def FTy.shift (n : Nat) (a : FTy) : FTy := a.rename (· + n)

/-- Undo `shift n`; fails if a variable below `n` occurs. -/
def FTy.unshift (n : Nat) (a : FTy) : Option FTy :=
  let d := a.rename (· - n)
  if d.shift n = a then some d else none

/-! ## Ground substitution: types for variables without arguments -/

inductive GImg where
  | ren : Nat → GImg
  | gnd : FTy → GImg

abbrev GSub := Nat → GImg

def GImg.rename (f : Nat → Nat) : GImg → GImg
  | .ren j => .ren (f j)
  | .gnd t => .gnd (t.rename f)

def GSub.lift (g : GSub) (n : Nat) : GSub := fun i => if i < n then .ren i else (g (i - n)).rename (· + n)

mutual
  def FTy.gs (g : GSub) : FTy → FTy
    | .var i as => match g i with
      | .ren j => .var j (as.gs g)
      | .gnd t => t
    | .int => .int
    | .arr a b => .arr (a.gs g) (b.gs g)
    | .all n a => .all n (a.gs (g.lift n))
    | .ex n a => .ex n (a.gs (g.lift n))
    | .mu n a as => .mu n (a.gs (g.lift (n + 1))) (as.gs g)
    | .rnil => .rnil
    | .sum a => .sum (a.gs g)
    | .rcons l a r => .rcons l (a.gs g) (r.gs g)
  def FTys.gs (g : GSub) : FTys → FTys
    | .nil => .nil
    | .cons a as => .cons (a.gs g) (as.gs g)
end

/-- The arguments of a constructor with `n` parameters. -/
def argG (n : Nat) (as : FTys) : GSub := fun i => if i < n then .gnd (as.get i) else .ren (i - n)

/-! ## Constructor substitution -/

/-- `λ n. body`; the parameters are `0 … n-1`. For `n = 0` a type. -/
structure Con where
  arity : Nat
  body : FTy
  deriving Repr, DecidableEq, Inhabited

def Con.rename (f : Nat → Nat) (c : Con) : Con := ⟨c.arity, c.body.rename (liftR c.arity f)⟩

inductive Img where
  | ren : Nat → Img
  | con : Con → Img

abbrev FSub := Nat → Img

def Img.rename (f : Nat → Nat) : Img → Img
  | .ren j => .ren (f j)
  | .con c => .con (c.rename f)

def FSub.lift (σ : FSub) (n : Nat) : FSub := fun i => if i < n then .ren i else (σ (i - n)).rename (· + n)

mutual
  def FTy.subst (σ : FSub) : FTy → FTy
    | .var i as => match σ i with
      | .ren j => .var j (as.subst σ)
      | .con c => c.body.gs (argG c.arity (as.subst σ))
    | .int => .int
    | .arr a b => .arr (a.subst σ) (b.subst σ)
    | .all n a => .all n (a.subst (σ.lift n))
    | .ex n a => .ex n (a.subst (σ.lift n))
    | .mu n a as => .mu n (a.subst (σ.lift (n + 1))) (as.subst σ)
    | .rnil => .rnil
    | .sum a => .sum (a.subst σ)
    | .rcons l a r => .rcons l (a.subst σ) (r.subst σ)
  def FTys.subst (σ : FSub) : FTys → FTys
    | .nil => .nil
    | .cons a as => .cons (a.subst σ) (as.subst σ)
end

def Con.subst (σ : FSub) (c : Con) : Con := ⟨c.arity, c.body.subst (σ.lift c.arity)⟩

/-- Fill in the `n` innermost variables. -/
def FSub.inst (n : Nat) (cs : List Con) : FSub := fun i => if i < n then .con (cs.getD i ⟨0, .int⟩) else .ren (i - n)

/-! ## Renaming lemmas -/

theorem liftR_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (n i : Nat) : liftR n f i = liftR n g i := by
  simp only [liftR, h]

mutual
  theorem FTy.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : FTy, a.rename f = a.rename g
    | .var i as => by simp only [FTy.rename, h, FTys.rename_ext h as]
    | .int => rfl
    | .arr a b => by simp only [FTy.rename, FTy.rename_ext h a, FTy.rename_ext h b]
    | .all n a => by simp only [FTy.rename, FTy.rename_ext (liftR_ext h n) a]
    | .ex n a => by simp only [FTy.rename, FTy.rename_ext (liftR_ext h n) a]
    | .mu n a as => by simp only [FTy.rename, FTy.rename_ext (liftR_ext h (n + 1)) a, FTys.rename_ext h as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.rename, FTy.rename_ext h a]
    | .rcons l a r => by simp only [FTy.rename, FTy.rename_ext h a, FTy.rename_ext h r]
  theorem FTys.rename_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) : ∀ a : FTys, a.rename f = a.rename g
    | .nil => rfl
    | .cons a as => by simp only [FTys.rename, FTy.rename_ext h a, FTys.rename_ext h as]
end

theorem liftR_id (n : Nat) (i : Nat) : liftR n id i = i := by simp only [liftR, id]; split <;> omega

theorem liftR_comp (n : Nat) (f g : Nat → Nat) (i : Nat) :
    liftR n g (liftR n f i) = liftR n (fun i => g (f i)) i := by
  by_cases h : i < n
  · simp [liftR, h]
  · simp [liftR, h, show ¬ (f (i - n) + n < n) by omega]

mutual
  theorem FTy.rename_id : ∀ a : FTy, a.rename id = a
    | .var i as => by simp only [FTy.rename, FTys.rename_id as, id]
    | .int => rfl
    | .arr a b => by simp only [FTy.rename, FTy.rename_id a, FTy.rename_id b]
    | .all n a => by simp only [FTy.rename, FTy.rename_ext (liftR_id n) a]; rw [show a.rename (fun i => i) = a from FTy.rename_id a]
    | .ex n a => by simp only [FTy.rename, FTy.rename_ext (liftR_id n) a]; rw [show a.rename (fun i => i) = a from FTy.rename_id a]
    | .mu n a as => by simp only [FTy.rename, FTy.rename_ext (liftR_id (n + 1)) a, FTys.rename_id as]; rw [show a.rename (fun i => i) = a from FTy.rename_id a]
    | .rnil => rfl
    | .sum a => by simp only [FTy.rename, FTy.rename_id a]
    | .rcons l a r => by simp only [FTy.rename, FTy.rename_id a, FTy.rename_id r]
  theorem FTys.rename_id : ∀ a : FTys, a.rename id = a
    | .nil => rfl
    | .cons a as => by simp only [FTys.rename, FTy.rename_id a, FTys.rename_id as]
end

mutual
  theorem FTy.rename_rename (f g : Nat → Nat) : ∀ a : FTy, (a.rename f).rename g = a.rename fun i => g (f i)
    | .var i as => by simp only [FTy.rename, FTys.rename_rename f g as]
    | .int => rfl
    | .arr a b => by simp only [FTy.rename, FTy.rename_rename f g a, FTy.rename_rename f g b]
    | .all n a => by simp only [FTy.rename, FTy.rename_rename _ _ a, FTy.rename_ext (liftR_comp n f g) a]
    | .ex n a => by simp only [FTy.rename, FTy.rename_rename _ _ a, FTy.rename_ext (liftR_comp n f g) a]
    | .mu n a as => by simp only [FTy.rename, FTy.rename_rename _ _ a, FTy.rename_ext (liftR_comp (n + 1) f g) a, FTys.rename_rename f g as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.rename, FTy.rename_rename f g a]
    | .rcons l a r => by simp only [FTy.rename, FTy.rename_rename f g a, FTy.rename_rename f g r]
  theorem FTys.rename_rename (f g : Nat → Nat) : ∀ a : FTys, (a.rename f).rename g = a.rename fun i => g (f i)
    | .nil => rfl
    | .cons a as => by simp only [FTys.rename, FTy.rename_rename f g a, FTys.rename_rename f g as]
end

theorem FTys.get_rename (f : Nat → Nat) : ∀ (as : FTys) (i : Nat), (as.rename f).get i = (as.get i).rename f
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => FTys.get_rename f as i

theorem FTy.shift_zero (a : FTy) : a.shift 0 = a := FTy.rename_id a

theorem FTy.shift_shift (n m : Nat) (a : FTy) : (a.shift n).shift m = a.shift (n + m) := by
  simp only [FTy.shift, FTy.rename_rename, Nat.add_assoc]

/-! ## Ground substitution lemmas -/

theorem GSub.lift_ext {g h : GSub} (e : ∀ i, g i = h i) (n : Nat) : ∀ i, g.lift n i = h.lift n i :=
  fun i => by simp only [GSub.lift, e]

mutual
  theorem FTy.gs_ext {g h : GSub} (e : ∀ i, g i = h i) : ∀ a : FTy, a.gs g = a.gs h
    | .var i as => by simp only [FTy.gs, e, FTys.gs_ext e as]
    | .int => rfl
    | .arr a b => by simp only [FTy.gs, FTy.gs_ext e a, FTy.gs_ext e b]
    | .all n a => by simp only [FTy.gs, FTy.gs_ext (GSub.lift_ext e n) a]
    | .ex n a => by simp only [FTy.gs, FTy.gs_ext (GSub.lift_ext e n) a]
    | .mu n a as => by simp only [FTy.gs, FTy.gs_ext (GSub.lift_ext e (n + 1)) a, FTys.gs_ext e as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.gs, FTy.gs_ext e a]
    | .rcons l a r => by simp only [FTy.gs, FTy.gs_ext e a, FTy.gs_ext e r]
  theorem FTys.gs_ext {g h : GSub} (e : ∀ i, g i = h i) : ∀ a : FTys, a.gs g = a.gs h
    | .nil => rfl
    | .cons a as => by simp only [FTys.gs, FTy.gs_ext e a, FTys.gs_ext e as]
end

theorem GSub.lift_add (g : GSub) (n i : Nat) : g.lift n (i + n) = (g i).rename (· + n) := by
  simp [GSub.lift, show ¬ (i + n < n) by omega]

/-- A renaming is a ground substitution. -/
theorem GSub.lift_ren (f : Nat → Nat) (n : Nat) (i : Nat) :
    GSub.lift (fun i => .ren (f i)) n i = .ren (liftR n f i) := by
  simp only [GSub.lift, liftR, GImg.rename]; split <;> rfl

mutual
  theorem FTy.gs_ren (f : Nat → Nat) : ∀ a : FTy, a.gs (fun i => .ren (f i)) = a.rename f
    | .var i as => by simp only [FTy.gs, FTy.rename, FTys.gs_ren f as]
    | .int => rfl
    | .arr a b => by simp only [FTy.gs, FTy.rename, FTy.gs_ren f a, FTy.gs_ren f b]
    | .all n a => by simp only [FTy.gs, FTy.rename, FTy.gs_ext (GSub.lift_ren f n) a, FTy.gs_ren _ a]
    | .ex n a => by simp only [FTy.gs, FTy.rename, FTy.gs_ext (GSub.lift_ren f n) a, FTy.gs_ren _ a]
    | .mu n a as => by simp only [FTy.gs, FTy.rename, FTy.gs_ext (GSub.lift_ren f (n + 1)) a, FTy.gs_ren _ a, FTys.gs_ren f as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.gs, FTy.rename, FTy.gs_ren f a]
    | .rcons l a r => by simp only [FTy.gs, FTy.rename, FTy.gs_ren f a, FTy.gs_ren f r]
  theorem FTys.gs_ren (f : Nat → Nat) : ∀ a : FTys, a.gs (fun i => .ren (f i)) = a.rename f
    | .nil => rfl
    | .cons a as => by simp only [FTys.gs, FTys.rename, FTy.gs_ren f a, FTys.gs_ren f as]
end

theorem GSub.lift_pre (f : Nat → Nat) (g : GSub) (n i : Nat) :
    g.lift n (liftR n f i) = GSub.lift (fun i => g (f i)) n i := by
  by_cases h : i < n
  · simp [GSub.lift, liftR, h]
  · simp [GSub.lift, liftR, h, show ¬ (f (i - n) + n < n) by omega]

mutual
  theorem FTy.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : FTy, (a.rename f).gs g = a.gs fun i => g (f i)
    | .var i as => by simp only [FTy.gs, FTy.rename, FTys.rename_gs f g as]
    | .int => rfl
    | .arr a b => by simp only [FTy.gs, FTy.rename, FTy.rename_gs f g a, FTy.rename_gs f g b]
    | .all n a => by simp only [FTy.gs, FTy.rename, FTy.rename_gs _ _ a, FTy.gs_ext (GSub.lift_pre f g n) a]
    | .ex n a => by simp only [FTy.gs, FTy.rename, FTy.rename_gs _ _ a, FTy.gs_ext (GSub.lift_pre f g n) a]
    | .mu n a as => by simp only [FTy.gs, FTy.rename, FTy.rename_gs _ _ a, FTy.gs_ext (GSub.lift_pre f g (n + 1)) a, FTys.rename_gs f g as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.gs, FTy.rename, FTy.rename_gs f g a]
    | .rcons l a r => by simp only [FTy.gs, FTy.rename, FTy.rename_gs f g a, FTy.rename_gs f g r]
  theorem FTys.rename_gs (f : Nat → Nat) (g : GSub) : ∀ a : FTys, (a.rename f).gs g = a.gs fun i => g (f i)
    | .nil => rfl
    | .cons a as => by simp only [FTys.gs, FTys.rename, FTy.rename_gs f g a, FTys.rename_gs f g as]
end

theorem liftR_add (n : Nat) (f : Nat → Nat) (i : Nat) : liftR n f (i + n) = f i + n := by
  simp [liftR, show ¬ (i + n < n) by omega]

theorem GImg.rename_rename (f g : Nat → Nat) (t : GImg) : (t.rename f).rename g = t.rename fun i => g (f i) := by
  cases t <;> simp only [GImg.rename, FTy.rename_rename]

theorem GSub.lift_post (g : GSub) (f : Nat → Nat) (n i : Nat) :
    (g.lift n i).rename (liftR n f) = GSub.lift (fun i => (g i).rename f) n i := by
  by_cases h : i < n
  · simp [GSub.lift, h, GImg.rename, liftR]
  · simp only [GSub.lift, h, ite_false, GImg.rename_rename, liftR_add]

mutual
  theorem FTy.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : FTy, (a.gs g).rename f = a.gs fun i => (g i).rename f
    | .var i as => by
        simp only [FTy.gs]
        cases g i with
        | ren j => simp only [GImg.rename, FTy.rename, FTys.gs_rename g f as]
        | gnd t => rfl
    | .int => rfl
    | .arr a b => by simp only [FTy.gs, FTy.rename, FTy.gs_rename g f a, FTy.gs_rename g f b]
    | .all n a => by simp only [FTy.gs, FTy.rename, FTy.gs_rename _ _ a, FTy.gs_ext (GSub.lift_post g f n) a]
    | .ex n a => by simp only [FTy.gs, FTy.rename, FTy.gs_rename _ _ a, FTy.gs_ext (GSub.lift_post g f n) a]
    | .mu n a as => by simp only [FTy.gs, FTy.rename, FTy.gs_rename _ _ a, FTy.gs_ext (GSub.lift_post g f (n + 1)) a, FTys.gs_rename g f as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.gs, FTy.rename, FTy.gs_rename g f a]
    | .rcons l a r => by simp only [FTy.gs, FTy.rename, FTy.gs_rename g f a, FTy.gs_rename g f r]
  theorem FTys.gs_rename (g : GSub) (f : Nat → Nat) : ∀ a : FTys, (a.gs g).rename f = a.gs fun i => (g i).rename f
    | .nil => rfl
    | .cons a as => by simp only [FTys.gs, FTys.rename, FTy.gs_rename g f a, FTys.gs_rename g f as]
end

/-- Going under binders commutes with ground substitution. -/
theorem FTy.shift_gs (g : GSub) (n : Nat) (a : FTy) : (a.shift n).gs (g.lift n) = (a.gs g).shift n := by
  simp only [FTy.shift, FTy.rename_gs, FTy.gs_rename]
  exact FTy.gs_ext (fun i => by simp [GSub.lift, show ¬ (i + n < n) by omega]) a

def GImg.gs (h : GSub) : GImg → GImg
  | .ren j => h j
  | .gnd t => .gnd (t.gs h)

theorem GImg.lift_gs (g h : GSub) (n i : Nat) :
    (g.lift n i).gs (h.lift n) = GSub.lift (fun i => (g i).gs h) n i := by
  by_cases hi : i < n
  · simp [GSub.lift, hi, GImg.gs]
  · simp only [GSub.lift, hi, ite_false]
    cases g (i - n) with
    | ren j => simp only [GImg.rename, GImg.gs, GSub.lift_add]
    | gnd t => simp only [GImg.rename, GImg.gs]; congr 1; exact FTy.shift_gs h n t

mutual
  theorem FTy.gs_gs (g h : GSub) : ∀ a : FTy, (a.gs g).gs h = a.gs fun i => (g i).gs h
    | .var i as => by
        simp only [FTy.gs]
        cases g i with
        | ren j => simp only [GImg.gs, FTy.gs, FTys.gs_gs g h as]
        | gnd t => rfl
    | .int => rfl
    | .arr a b => by simp only [FTy.gs, FTy.gs_gs g h a, FTy.gs_gs g h b]
    | .all n a => by simp only [FTy.gs, FTy.gs_gs _ _ a, FTy.gs_ext (GImg.lift_gs g h n) a]
    | .ex n a => by simp only [FTy.gs, FTy.gs_gs _ _ a, FTy.gs_ext (GImg.lift_gs g h n) a]
    | .mu n a as => by simp only [FTy.gs, FTy.gs_gs _ _ a, FTy.gs_ext (GImg.lift_gs g h (n + 1)) a, FTys.gs_gs g h as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.gs, FTy.gs_gs g h a]
    | .rcons l a r => by simp only [FTy.gs, FTy.gs_gs g h a, FTy.gs_gs g h r]
  theorem FTys.gs_gs (g h : GSub) : ∀ a : FTys, (a.gs g).gs h = a.gs fun i => (g i).gs h
    | .nil => rfl
    | .cons a as => by simp only [FTys.gs, FTy.gs_gs g h a, FTys.gs_gs g h as]
end

theorem FTys.get_gs (g : GSub) : ∀ (as : FTys) (i : Nat), (as.gs g).get i = (as.get i).gs g
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => FTys.get_gs g as i

/-- With no parameters, the arguments do not matter. -/
theorem FTy.gs_argG_zero (as : FTys) (a : FTy) : a.gs (argG 0 as) = a := by
  rw [FTy.gs_ext (h := fun i => .ren (id i)) (fun i => by simp [argG]) a, FTy.gs_ren, FTy.rename_id]

/-- Arguments for binders that a shift introduced. -/
theorem FTy.shift_gs_argG (n : Nat) (as : FTys) (a : FTy) : (a.shift n).gs (argG n as) = a := by
  rw [FTy.shift, FTy.rename_gs,
    FTy.gs_ext (h := fun i => .ren (id i)) (fun i => by simp [argG, show ¬ (i + n < n) by omega]) a,
    FTy.gs_ren, FTy.rename_id]

theorem argG_rename (n : Nat) (as : FTys) (f : Nat → Nat) (b : FTy) :
    (b.gs (argG n as)).rename f = (b.rename (liftR n f)).gs (argG n (as.rename f)) := by
  rw [FTy.gs_rename, FTy.rename_gs]
  refine FTy.gs_ext (fun i => ?_) b
  by_cases h : i < n
  · simp [argG, liftR, h, GImg.rename, FTys.get_rename]
  · simp [argG, liftR, h, GImg.rename, show ¬ (f (i - n) + n < n) by omega]

theorem argG_gs (n : Nat) (as : FTys) (g : GSub) (b : FTy) :
    (b.gs (argG n as)).gs g = (b.gs (g.lift n)).gs (argG n (as.gs g)) := by
  rw [FTy.gs_gs, FTy.gs_gs]
  refine FTy.gs_ext (fun i => ?_) b
  by_cases h : i < n
  · simp [argG, GSub.lift, h, GImg.gs, FTys.get_gs]
  · simp only [argG, GSub.lift, h, ite_false, GImg.gs]
    cases g (i - n) with
    | ren j => simp [GImg.rename, show ¬ (j + n < n) by omega]
    | gnd t => simp only [GImg.rename]; congr 1; exact (FTy.shift_gs_argG n _ t).symm

/-! ## Constructor substitution lemmas -/

theorem FSub.lift_ext {σ τ : FSub} (e : ∀ i, σ i = τ i) (n : Nat) : ∀ i, σ.lift n i = τ.lift n i :=
  fun i => by simp only [FSub.lift, e]

mutual
  theorem FTy.subst_ext {σ τ : FSub} (e : ∀ i, σ i = τ i) : ∀ a : FTy, a.subst σ = a.subst τ
    | .var i as => by simp only [FTy.subst, e, FTys.subst_ext e as]
    | .int => rfl
    | .arr a b => by simp only [FTy.subst, FTy.subst_ext e a, FTy.subst_ext e b]
    | .all n a => by simp only [FTy.subst, FTy.subst_ext (FSub.lift_ext e n) a]
    | .ex n a => by simp only [FTy.subst, FTy.subst_ext (FSub.lift_ext e n) a]
    | .mu n a as => by simp only [FTy.subst, FTy.subst_ext (FSub.lift_ext e (n + 1)) a, FTys.subst_ext e as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.subst, FTy.subst_ext e a]
    | .rcons l a r => by simp only [FTy.subst, FTy.subst_ext e a, FTy.subst_ext e r]
  theorem FTys.subst_ext {σ τ : FSub} (e : ∀ i, σ i = τ i) : ∀ a : FTys, a.subst σ = a.subst τ
    | .nil => rfl
    | .cons a as => by simp only [FTys.subst, FTy.subst_ext e a, FTys.subst_ext e as]
end

theorem FSub.lift_add (σ : FSub) (n i : Nat) : σ.lift n (i + n) = (σ i).rename (· + n) := by
  simp [FSub.lift, show ¬ (i + n < n) by omega]

theorem FSub.lift_ren (f : Nat → Nat) (n i : Nat) : FSub.lift (fun i => .ren (f i)) n i = .ren (liftR n f i) := by
  simp only [FSub.lift, liftR, Img.rename]; split <;> rfl

mutual
  theorem FTy.subst_ren (f : Nat → Nat) : ∀ a : FTy, a.subst (fun i => .ren (f i)) = a.rename f
    | .var i as => by simp only [FTy.subst, FTy.rename, FTys.subst_ren f as]
    | .int => rfl
    | .arr a b => by simp only [FTy.subst, FTy.rename, FTy.subst_ren f a, FTy.subst_ren f b]
    | .all n a => by simp only [FTy.subst, FTy.rename, FTy.subst_ext (FSub.lift_ren f n) a, FTy.subst_ren _ a]
    | .ex n a => by simp only [FTy.subst, FTy.rename, FTy.subst_ext (FSub.lift_ren f n) a, FTy.subst_ren _ a]
    | .mu n a as => by simp only [FTy.subst, FTy.rename, FTy.subst_ext (FSub.lift_ren f (n + 1)) a, FTy.subst_ren _ a, FTys.subst_ren f as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.subst, FTy.rename, FTy.subst_ren f a]
    | .rcons l a r => by simp only [FTy.subst, FTy.rename, FTy.subst_ren f a, FTy.subst_ren f r]
  theorem FTys.subst_ren (f : Nat → Nat) : ∀ a : FTys, a.subst (fun i => .ren (f i)) = a.rename f
    | .nil => rfl
    | .cons a as => by simp only [FTys.subst, FTys.rename, FTy.subst_ren f a, FTys.subst_ren f as]
end

theorem FSub.lift_pre (f : Nat → Nat) (σ : FSub) (n i : Nat) :
    σ.lift n (liftR n f i) = FSub.lift (fun i => σ (f i)) n i := by
  by_cases h : i < n
  · simp [FSub.lift, liftR, h]
  · simp [FSub.lift, liftR, h, show ¬ (f (i - n) + n < n) by omega]

mutual
  theorem FTy.rename_subst (f : Nat → Nat) (σ : FSub) : ∀ a : FTy, (a.rename f).subst σ = a.subst fun i => σ (f i)
    | .var i as => by simp only [FTy.subst, FTy.rename, FTys.rename_subst f σ as]
    | .int => rfl
    | .arr a b => by simp only [FTy.subst, FTy.rename, FTy.rename_subst f σ a, FTy.rename_subst f σ b]
    | .all n a => by simp only [FTy.subst, FTy.rename, FTy.rename_subst _ _ a, FTy.subst_ext (FSub.lift_pre f σ n) a]
    | .ex n a => by simp only [FTy.subst, FTy.rename, FTy.rename_subst _ _ a, FTy.subst_ext (FSub.lift_pre f σ n) a]
    | .mu n a as => by simp only [FTy.subst, FTy.rename, FTy.rename_subst _ _ a, FTy.subst_ext (FSub.lift_pre f σ (n + 1)) a, FTys.rename_subst f σ as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.subst, FTy.rename, FTy.rename_subst f σ a]
    | .rcons l a r => by simp only [FTy.subst, FTy.rename, FTy.rename_subst f σ a, FTy.rename_subst f σ r]
  theorem FTys.rename_subst (f : Nat → Nat) (σ : FSub) : ∀ a : FTys, (a.rename f).subst σ = a.subst fun i => σ (f i)
    | .nil => rfl
    | .cons a as => by simp only [FTys.subst, FTys.rename, FTy.rename_subst f σ a, FTys.rename_subst f σ as]
end

theorem Con.rename_rename (f g : Nat → Nat) (c : Con) : (c.rename f).rename g = c.rename fun i => g (f i) := by
  simp only [Con.rename, FTy.rename_rename, FTy.rename_ext (liftR_comp c.arity f g)]

theorem Img.rename_rename (f g : Nat → Nat) (t : Img) : (t.rename f).rename g = t.rename fun i => g (f i) := by
  cases t <;> simp only [Img.rename, Con.rename_rename]

theorem FSub.lift_post (σ : FSub) (f : Nat → Nat) (n i : Nat) :
    (σ.lift n i).rename (liftR n f) = FSub.lift (fun i => (σ i).rename f) n i := by
  by_cases h : i < n
  · simp [FSub.lift, h, Img.rename, liftR]
  · simp only [FSub.lift, h, ite_false, Img.rename_rename, liftR_add]

mutual
  theorem FTy.subst_rename (σ : FSub) (f : Nat → Nat) : ∀ a : FTy, (a.subst σ).rename f = a.subst fun i => (σ i).rename f
    | .var i as => by
        simp only [FTy.subst]
        cases σ i with
        | ren j => simp only [Img.rename, FTy.rename, FTys.subst_rename σ f as]
        | con c => simp only [Img.rename, Con.rename, argG_rename, FTys.subst_rename σ f as]
    | .int => rfl
    | .arr a b => by simp only [FTy.subst, FTy.rename, FTy.subst_rename σ f a, FTy.subst_rename σ f b]
    | .all n a => by simp only [FTy.subst, FTy.rename, FTy.subst_rename _ _ a, FTy.subst_ext (FSub.lift_post σ f n) a]
    | .ex n a => by simp only [FTy.subst, FTy.rename, FTy.subst_rename _ _ a, FTy.subst_ext (FSub.lift_post σ f n) a]
    | .mu n a as => by simp only [FTy.subst, FTy.rename, FTy.subst_rename _ _ a, FTy.subst_ext (FSub.lift_post σ f (n + 1)) a, FTys.subst_rename σ f as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.subst, FTy.rename, FTy.subst_rename σ f a]
    | .rcons l a r => by simp only [FTy.subst, FTy.rename, FTy.subst_rename σ f a, FTy.subst_rename σ f r]
  theorem FTys.subst_rename (σ : FSub) (f : Nat → Nat) : ∀ a : FTys, (a.subst σ).rename f = a.subst fun i => (σ i).rename f
    | .nil => rfl
    | .cons a as => by simp only [FTys.subst, FTys.rename, FTy.subst_rename σ f a, FTys.subst_rename σ f as]
end

theorem FTy.shift_subst (σ : FSub) (n : Nat) (a : FTy) : (a.shift n).subst (σ.lift n) = (a.subst σ).shift n := by
  simp only [FTy.shift, FTy.rename_subst, FTy.subst_rename]
  exact FTy.subst_ext (fun i => by simp [FSub.lift, show ¬ (i + n < n) by omega]) a

theorem Con.shift_zero_lift (n : Nat) (t : FTy) : Con.rename (· + n) ⟨0, t⟩ = ⟨0, t.shift n⟩ := by
  simp only [Con.rename, FTy.shift]; congr 1

/-- Ground, then constructors. -/
def GImg.subst (τ : FSub) : GImg → Img
  | .ren j => τ j
  | .gnd t => .con ⟨0, t.subst τ⟩

theorem GImg.lift_subst (g : GSub) (τ : FSub) (n i : Nat) :
    (g.lift n i).subst (τ.lift n) = FSub.lift (fun i => (g i).subst τ) n i := by
  by_cases h : i < n
  · simp [GSub.lift, FSub.lift, h, GImg.subst]
  · simp only [GSub.lift, FSub.lift, h, ite_false]
    cases g (i - n) with
    | ren j => simp only [GImg.rename, GImg.subst, FSub.lift_add]
    | gnd t =>
      simp only [GImg.rename, GImg.subst, Img.rename, Con.shift_zero_lift]
      congr 2; exact FTy.shift_subst τ n t

mutual
  theorem FTy.gs_subst (g : GSub) (τ : FSub) : ∀ a : FTy, (a.gs g).subst τ = a.subst fun i => (g i).subst τ
    | .var i as => by
        simp only [FTy.gs, FTy.subst]
        cases g i with
        | ren j => simp only [GImg.subst, FTy.subst, FTys.gs_subst g τ as]
        | gnd t => simp only [GImg.subst, FTy.gs_argG_zero]
    | .int => rfl
    | .arr a b => by simp only [FTy.gs, FTy.subst, FTy.gs_subst g τ a, FTy.gs_subst g τ b]
    | .all n a => by simp only [FTy.gs, FTy.subst, FTy.gs_subst _ _ a, FTy.subst_ext (GImg.lift_subst g τ n) a]
    | .ex n a => by simp only [FTy.gs, FTy.subst, FTy.gs_subst _ _ a, FTy.subst_ext (GImg.lift_subst g τ n) a]
    | .mu n a as => by simp only [FTy.gs, FTy.subst, FTy.gs_subst _ _ a, FTy.subst_ext (GImg.lift_subst g τ (n + 1)) a, FTys.gs_subst g τ as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.gs, FTy.subst, FTy.gs_subst g τ a]
    | .rcons l a r => by simp only [FTy.gs, FTy.subst, FTy.gs_subst g τ a, FTy.gs_subst g τ r]
  theorem FTys.gs_subst (g : GSub) (τ : FSub) : ∀ a : FTys, (a.gs g).subst τ = a.subst fun i => (g i).subst τ
    | .nil => rfl
    | .cons a as => by simp only [FTys.gs, FTys.subst, FTy.gs_subst g τ a, FTys.gs_subst g τ as]
end

theorem Img.rename_zero (t : Img) : t.rename (· + 0) = t := by
  cases t with
  | ren j => rfl
  | con c =>
    simp only [Img.rename, Con.rename]
    congr 1
    obtain ⟨n, b⟩ := c
    simp only [Con.mk.injEq, true_and]
    refine (FTy.rename_ext (g := id) (fun i => ?_) b).trans (FTy.rename_id b)
    simp only [liftR, id]; split <;> omega

/-- Constructors, then ground. -/
def Img.gs (h : GSub) : Img → Img
  | .ren j => match h j with
    | .ren k => .ren k
    | .gnd t => .con ⟨0, t⟩
  | .con c => .con ⟨c.arity, c.body.gs (h.lift c.arity)⟩

theorem GSub.lift_shift (h : GSub) (n m : Nat) (b : FTy) :
    (b.rename (liftR m (· + n))).gs ((h.lift n).lift m) = (b.gs (h.lift m)).rename (liftR m (· + n)) := by
  rw [FTy.rename_gs, FTy.gs_rename]
  refine FTy.gs_ext (fun i => ?_) b
  rw [GSub.lift_pre, GSub.lift_post]
  exact GSub.lift_ext (fun i => by simp [GSub.lift, show ¬ (i + n < n) by omega]) m i

theorem Img.lift_gs (σ : FSub) (h : GSub) (n i : Nat) :
    (σ.lift n i).gs (h.lift n) = FSub.lift (fun i => (σ i).gs h) n i := by
  by_cases hi : i < n
  · simp [FSub.lift, GSub.lift, hi, Img.gs]
  · simp only [FSub.lift, hi, ite_false]
    cases σ (i - n) with
    | ren j =>
      simp only [Img.rename, Img.gs, GSub.lift, show ¬ (j + n < n) by omega, ite_false, Nat.add_sub_cancel]
      cases h j with
      | ren k => rfl
      | gnd t => simp only [GImg.rename, Con.shift_zero_lift]; rfl
    | con c => simp only [Img.rename, Img.gs, Con.rename, GSub.lift_shift]

mutual
  theorem FTy.subst_gs (σ : FSub) (h : GSub) : ∀ a : FTy, (a.subst σ).gs h = a.subst fun i => (σ i).gs h
    | .var i as => by
        simp only [FTy.subst]
        cases σ i with
        | ren j =>
          simp only [FTy.gs]
          cases e : h j with
          | ren k =>
            rw [show Img.gs h (.ren j) = .ren k by simp only [Img.gs, e]]
            simp only [FTys.subst_gs σ h as]
          | gnd t =>
            rw [show Img.gs h (.ren j) = .con ⟨0, t⟩ by simp only [Img.gs, e]]
            simp only [FTy.gs_argG_zero]
        | con c => simp only [Img.gs, argG_gs, FTys.subst_gs σ h as]
    | .int => rfl
    | .arr a b => by simp only [FTy.subst, FTy.gs, FTy.subst_gs σ h a, FTy.subst_gs σ h b]
    | .all n a => by simp only [FTy.subst, FTy.gs, FTy.subst_gs _ _ a, FTy.subst_ext (Img.lift_gs σ h n) a]
    | .ex n a => by simp only [FTy.subst, FTy.gs, FTy.subst_gs _ _ a, FTy.subst_ext (Img.lift_gs σ h n) a]
    | .mu n a as => by simp only [FTy.subst, FTy.gs, FTy.subst_gs _ _ a, FTy.subst_ext (Img.lift_gs σ h (n + 1)) a, FTys.subst_gs σ h as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.subst, FTy.gs, FTy.subst_gs σ h a]
    | .rcons l a r => by simp only [FTy.subst, FTy.gs, FTy.subst_gs σ h a, FTy.subst_gs σ h r]
  theorem FTys.subst_gs (σ : FSub) (h : GSub) : ∀ a : FTys, (a.subst σ).gs h = a.subst fun i => (σ i).gs h
    | .nil => rfl
    | .cons a as => by simp only [FTys.subst, FTys.gs, FTy.subst_gs σ h a, FTys.subst_gs σ h as]
end

theorem FTys.get_subst (σ : FSub) : ∀ (as : FTys) (i : Nat), (as.subst σ).get i = (as.get i).subst σ
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ as, i + 1 => FTys.get_subst σ as i

/-- A constructor that was moved under `n` binders, given arguments for them, is itself again. -/
theorem Img.shift_gs_argG (n : Nat) (as : FTys) (t : Img) : (t.rename (· + n)).gs (argG n as) = t := by
  cases t with
  | ren j => simp [Img.rename, Img.gs, argG, show ¬ (j + n < n) by omega]
  | con c =>
    simp only [Img.rename, Con.rename, Img.gs]
    congr 1
    obtain ⟨m, b⟩ := c
    simp only [Con.mk.injEq, true_and]
    rw [FTy.rename_gs, FTy.gs_ext (h := fun i => .ren (id i)) (fun i => ?_) b, FTy.gs_ren, FTy.rename_id]
    rw [GSub.lift_pre]
    by_cases h : i < m
    · simp [GSub.lift, h]
    · simp [GSub.lift, h, argG, show ¬ (i - m + n < n) by omega, GImg.rename]; omega

/-- Applying, then substituting, is substituting in both, then applying. -/
theorem argG_subst (n : Nat) (as : FTys) (τ : FSub) (b : FTy) :
    (b.gs (argG n as)).subst τ = (b.subst (τ.lift n)).gs (argG n (as.subst τ)) := by
  rw [FTy.gs_subst, FTy.subst_gs]
  refine FTy.subst_ext (fun i => ?_) b
  by_cases h : i < n
  · simp [argG, FSub.lift, h, GImg.subst, Img.gs, FTys.get_subst]
  · simp only [argG, FSub.lift, h, ite_false, GImg.subst]
    exact (Img.shift_gs_argG n _ _).symm

def Img.subst (τ : FSub) : Img → Img
  | .ren j => τ j
  | .con c => .con (c.subst τ)

theorem Con.shift_subst (τ : FSub) (n : Nat) (c : Con) :
    (c.rename (· + n)).subst (τ.lift n) = (c.subst τ).rename (· + n) := by
  simp only [Con.rename, Con.subst]
  congr 1
  rw [FTy.rename_subst, FTy.subst_rename]
  refine FTy.subst_ext (fun i => ?_) c.body
  rw [FSub.lift_pre, FSub.lift_post]
  exact FSub.lift_ext (fun i => by simp [FSub.lift, show ¬ (i + n < n) by omega]) _ i

theorem Img.lift_subst (σ τ : FSub) (n i : Nat) :
    (σ.lift n i).subst (τ.lift n) = FSub.lift (fun i => (σ i).subst τ) n i := by
  by_cases h : i < n
  · simp [FSub.lift, h, Img.subst]
  · simp only [FSub.lift, h, ite_false]
    cases σ (i - n) with
    | ren j => simp only [Img.rename, Img.subst, FSub.lift_add]
    | con c => simp only [Img.rename, Img.subst]; congr 1; exact Con.shift_subst τ n c

mutual
  /-- **Substitutions compose.** -/
  theorem FTy.subst_subst (σ τ : FSub) : ∀ a : FTy, (a.subst σ).subst τ = a.subst fun i => (σ i).subst τ
    | .var i as => by
        simp only [FTy.subst]
        cases σ i with
        | ren j => simp only [Img.subst, FTy.subst, FTys.subst_subst σ τ as]
        | con c => simp only [Img.subst, Con.subst, argG_subst, FTys.subst_subst σ τ as]
    | .int => rfl
    | .arr a b => by simp only [FTy.subst, FTy.subst_subst σ τ a, FTy.subst_subst σ τ b]
    | .all n a => by simp only [FTy.subst, FTy.subst_subst _ _ a, FTy.subst_ext (Img.lift_subst σ τ n) a]
    | .ex n a => by simp only [FTy.subst, FTy.subst_subst _ _ a, FTy.subst_ext (Img.lift_subst σ τ n) a]
    | .mu n a as => by simp only [FTy.subst, FTy.subst_subst _ _ a, FTy.subst_ext (Img.lift_subst σ τ (n + 1)) a, FTys.subst_subst σ τ as]
    | .rnil => rfl
    | .sum a => by simp only [FTy.subst, FTy.subst_subst σ τ a]
    | .rcons l a r => by simp only [FTy.subst, FTy.subst_subst σ τ a, FTy.subst_subst σ τ r]
  theorem FTys.subst_subst (σ τ : FSub) : ∀ a : FTys, (a.subst σ).subst τ = a.subst fun i => (σ i).subst τ
    | .nil => rfl
    | .cons a as => by simp only [FTys.subst, FTy.subst_subst σ τ a, FTys.subst_subst σ τ as]
end

theorem FTy.subst_id (a : FTy) : a.subst (fun i => .ren i) = a := (FTy.subst_ren id a).trans (FTy.rename_id a)

/-! ## Instantiation -/

theorem FTy.shift_inst (n : Nat) (cs : List Con) (a : FTy) : (a.shift n).subst (FSub.inst n cs) = a := by
  rw [FTy.shift, FTy.rename_subst]
  conv => rhs; rw [← FTy.subst_id a]
  exact FTy.subst_ext (fun i => by simp [FSub.inst, show ¬ (i + n < n) by omega]) a

theorem getD_map_con (σ : FSub) (cs : List Con) (i : Nat) :
    (cs.map (·.subst σ)).getD i ⟨0, .int⟩ = (cs.getD i ⟨0, .int⟩).subst σ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> rfl

/-- What a shift made room for, filled in. -/
theorem Img.shift_inst (n : Nat) (cs : List Con) (t : Img) : (t.rename (· + n)).subst (FSub.inst n cs) = t := by
  cases t with
  | ren j => simp [Img.rename, Img.subst, FSub.inst, show ¬ (j + n < n) by omega]
  | con c =>
    simp only [Img.rename, Con.rename, Img.subst, Con.subst]
    congr 1
    obtain ⟨m, b⟩ := c
    simp only [Con.mk.injEq, true_and]
    rw [FTy.rename_subst]
    conv => rhs; rw [← FTy.subst_id b]
    refine FTy.subst_ext (fun i => ?_) b
    rw [FSub.lift_pre]
    by_cases h : i < m
    · simp [FSub.lift, h]
    · simp [FSub.lift, h, FSub.inst, show ¬ (i - m + n < n) by omega, Img.rename]; omega

/-- Instantiating after substituting under the binder is substituting after instantiating. -/
theorem FTy.subst_lift_inst (σ : FSub) (n : Nat) (cs : List Con) (b : FTy) :
    (b.subst (σ.lift n)).subst (FSub.inst n (cs.map (·.subst σ))) = (b.subst (FSub.inst n cs)).subst σ := by
  rw [FTy.subst_subst, FTy.subst_subst]
  refine FTy.subst_ext (fun i => ?_) b
  by_cases h : i < n
  · simp only [FSub.lift, FSub.inst, h, ite_true, Img.subst, getD_map_con]
  · simp only [FSub.lift, h, ite_false, FSub.inst, Img.subst]
    exact Img.shift_inst n _ _

/-! ## Recursive types -/

/-- The parameters `0 … n-1`, as arguments. -/
def FTys.vars : Nat → Nat → FTys
  | _, 0 => .nil
  | k, n + 1 => .cons (.var k .nil) (FTys.vars (k + 1) n)

/-- `λᾱ. (μβ. λᾱ. b) ᾱ`. -/
def muCon (n : Nat) (b : FTy) : Con := ⟨n, .mu n (b.rename (liftR (n + 1) (· + n))) (.vars 0 n)⟩

/-- What the variables of `μ` stand for in the unfolding: the arguments, and the recursive constructor itself. -/
def muCons (n : Nat) (b : FTy) (as : FTys) : List Con := (List.range n).map (fun i => ⟨0, as.get i⟩) ++ [muCon n b]

/-- The unfolding of `(μβ. λᾱ. b) τ̄`. -/
def FTy.unfold (n : Nat) (b : FTy) (as : FTys) : FTy := b.subst (FSub.inst (n + 1) (muCons n b as))

theorem FTys.vars_subst (σ : FSub) : ∀ (n k : Nat), (∀ i, i < k + n → σ i = .ren i) →
    (FTys.vars k n).subst σ = .vars k n
  | 0, _, _ => rfl
  | n + 1, k, h => by
      simp only [FTys.vars, FTys.subst, FTy.subst, h k (by omega), FTys.vars_subst σ n (k + 1) fun i hi => h i (by omega)]

theorem muCon_subst (σ : FSub) (n : Nat) (b : FTy) : (muCon n b).subst σ = muCon n (b.subst (σ.lift (n + 1))) := by
  have := Con.shift_subst σ n ⟨n + 1, b⟩
  simp only [Con.rename, Con.subst, Con.mk.injEq, true_and] at this
  simp only [muCon, Con.subst, FTy.subst, this]
  rw [FTys.vars_subst _ n 0 fun i hi => by simp [FSub.lift, show i < n by omega]]

theorem muCons_subst (σ : FSub) (n : Nat) (b : FTy) (as : FTys) :
    (muCons n b as).map (·.subst σ) = muCons n (b.subst (σ.lift (n + 1))) (as.subst σ) := by
  simp only [muCons, List.map_append, List.map_map, List.map_cons, List.map_nil, muCon_subst]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Con.subst, FTys.get_subst]
  congr 1
  exact FTy.subst_ext (fun j => by
    simp only [FSub.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero]
    exact Img.rename_zero _) _

/-- Unfolding commutes with substitution. -/
theorem FTy.unfold_subst (σ : FSub) (n : Nat) (b : FTy) (as : FTys) :
    (FTy.unfold n b as).subst σ = .unfold n (b.subst (σ.lift (n + 1))) (as.subst σ) := by
  rw [FTy.unfold, FTy.unfold, ← muCons_subst, FTy.subst_lift_inst]

/-! ## Moving out of binders, and fields -/

theorem FTy.unshift_shift (n : Nat) (a : FTy) : (a.shift n).unshift n = some a := by
  have : (a.shift n).rename (· - n) = a := by
    rw [FTy.shift, FTy.rename_rename]
    exact (FTy.rename_ext (fun i => by simp) a).trans (FTy.rename_id a)
  simp [FTy.unshift, this]

theorem FTy.eq_of_unshift {n : Nat} {a d : FTy} (h : a.unshift n = some d) : a = d.shift n := by
  simp only [FTy.unshift] at h
  split at h
  · rename_i e; cases h; exact e.symm
  · cases h

/-- Field lookup in a record type (first match). -/
def FTy.lookup : FTy → Label → Option FTy
  | .rcons l a r, l' => if l' = l then some a else r.lookup l'
  | _, _ => none

theorem FTy.lookup_subst (σ : FSub) (l : Label) : ∀ {a A : FTy}, a.lookup l = some A →
    (a.subst σ).lookup l = some (A.subst σ)
  | .rcons l' a r, A, h => by
      simp only [FTy.lookup] at h
      simp only [FTy.subst, FTy.lookup]
      split at h
      · rename_i e; cases h; simp [e]
      · rename_i e; simp [e, FTy.lookup_subst σ l h]
  | .var _ _, _, h | .int, _, h | .arr _ _, _, h | .all _ _, _, h | .ex _ _, _, h | .mu _ _ _, _, h | .sum _, _, h | .rnil, _, h => by
      simp [FTy.lookup] at h

/-! ## Sums -/

/-- What handles each alternative, with a result of type `t`. The empty `∀` is there because functions of the source
language always have one. -/
def FTy.handlers : FTy → FTy → FTy
  | .rcons l a r, t => .rcons l (.all 0 (.arr a t)) (r.handlers t)
  | _, _ => .rnil

theorem FSub.lift_zero (σ : FSub) (i : Nat) : σ.lift 0 i = σ i := by
  simp only [FSub.lift, Nat.not_lt_zero, ite_false, Nat.sub_zero]; exact Img.rename_zero _

theorem FTy.handlers_lookup (t : FTy) (l : Label) : ∀ {r a : FTy}, r.lookup l = some a →
    (r.handlers t).lookup l = some (.all 0 (.arr a t))
  | .rcons l' b r, a, h => by
      simp only [FTy.lookup] at h
      simp only [FTy.handlers, FTy.lookup]
      split at h
      · rename_i e; cases h; simp [e]
      · rename_i e; simp [e, FTy.handlers_lookup t l h]
  | .var _ _, _, h | .int, _, h | .arr _ _, _, h | .all _ _, _, h | .ex _ _, _, h | .mu _ _ _, _, h | .sum _, _, h
  | .rnil, _, h => by simp [FTy.lookup] at h

/-- Only alternatives: a record type written out. -/
def FTy.closed : FTy → Bool
  | .rnil => true
  | .rcons _ _ r => r.closed
  | _ => false

theorem FTy.closed_subst (σ : FSub) : ∀ {r : FTy}, r.closed = true → (r.subst σ).closed = true
  | .rnil, _ => rfl
  | .rcons _ _ r, h => FTy.closed_subst σ (r := r) h
  | .var _ _, h | .int, h | .arr _ _, h | .all _ _, h | .ex _ _, h | .mu _ _ _, h | .sum _, h => by cases h

theorem FTy.handlers_subst (σ : FSub) (t : FTy) : ∀ {r : FTy}, r.closed = true →
    (r.handlers t).subst σ = (r.subst σ).handlers (t.subst σ)
  | .rnil, _ => rfl
  | .rcons l a r, h => by
      simp only [FTy.handlers, FTy.subst, FTy.handlers_subst σ t (r := r) h, FTy.subst_ext (FSub.lift_zero σ)]
  | .var _ _, h | .int, h | .arr _ _, h | .all _ _, h | .ex _ _, h | .mu _ _ _, h | .sum _, h => by cases h

end OneML.Fw
