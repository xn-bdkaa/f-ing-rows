import OneML.Infer
import OneML.FunctorsOnce
import OneML.References

/-!
# Signatures that are computed once and used many times

An `Cached` is a signature of a functor body, or a scheme of a value, with a proof that it is right in every later scope and under every replacement of the types in scope (`right_once`).
`Cached.use` answers a question about the same expression in a later environment from the entry, without looking at the expression. Whether an entry fits is checked; if not, nothing is lost.
-/

namespace OneML.Principal

open Ty

deriving instance DecidableEq for WTy
deriving instance DecidableEq for Sig
deriving instance DecidableEq for SigF
deriving instance DecidableEq for ExpF
deriving instance DecidableEq for Den

/-! ## Checks -/

def Ty.aboveB (l : String) : Ty → Bool
  | .cons l' _ _ => decide (l < l')
  | _ => true

def Kind.leB : Kind → Kind → Bool
  | .ty, .ty => true
  | .row ls, .row ls' => ls.all fun l => decide (l ∈ ls')
  | .con m, .con m' => decide (m = m')
  | _, _ => false

theorem Kind.leB_ok : ∀ {κ κ' : Kind}, κ.leB κ' = true → κ.Le κ'
  | .ty, .ty, _ => trivial
  | .con _, .con _, h => by simp only [leB, decide_eq_true_eq] at h; exact h
  | .row _, .row _, h => fun l hl => by simp only [leB, List.all_eq_true, decide_eq_true_eq] at h; exact h l hl
  | .ty, .row _, h | .row _, .ty, h | .ty, .con _, h | .con _, .ty, h | .con _, .row _, h | .row _, .con _, h => by cases h

instance Ty.decShape : ∀ (m : Nat) (t : Ty), Decidable (t.Shape m)
  | 0, _ => .isTrue trivial
  | m + 1, .arr _ b => decShape m b
  | _ + 1, .int | _ + 1, .bool | _ + 1, .con _ | _ + 1, .unk _ | _ + 1, .typ _ | _ + 1, .rcd _ | _ + 1, .nil | _ + 1, .cons _ _ _ | _ + 1, .app _ _ | _ + 1, .lam _ _ | _ + 1, .bv _ _ => .isFalse id

def takesB (K : List Kind) (c : Nat) (a : Ty) : Bool := match K[c]? with | some (.con m) => decide (a.Shape m) | _ => false

theorem takesB_ok {K : List Kind} {c : Nat} {a : Ty} (h : takesB K c a = true) : Takes K c a := by
  unfold takesB at h; split at h
  · next m hm => exact ⟨m, hm, of_decide_eq_true h⟩
  · cases h

/-- May `bv m i` be mentioned? -/
def paramB (o : Option Nat) (m i : Nat) : Bool := decide (o = some m) && decide (i ≤ m)
theorem paramB_ok {o : Option Nat} {m i : Nat} (h : paramB o m i = true) : o = some m ∧ i ≤ m := by simpa [paramB] using h

def Ty.wfB (K : List Kind) (t : Ty) (κ : Kind) (o : Option Nat := none) : Bool :=
  match t, κ with
  | .int, .ty | .bool, .ty | .nil, .row _ => true
  | .con i, κ => match K[i]? with | some κ' => κ.leB κ' | none => false
  | .arr a b, .ty => a.wfB K .ty o && b.wfB K .ty o
  | .typ a, .ty => a.wfB K .ty o
  | .rcd r, .ty => r.wfB K (.row []) o
  | .cons l a r, .row ls => decide (l ∉ ls) && (a.wfB K .ty o && (r.wfB K (.row (l :: ls)) o && r.aboveB l))
  | .app c a, .ty => takesB K c a && a.wfB K .ty o
  | .lam m b, .con m' => decide (m = m') && b.wfB K .ty (some m)
  | .bv m i, .ty => paramB o m i
  | _, _ => false

theorem Ty.wfB_ok {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.wfB K κ o = true → t.WF K κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con i, κ, _, h => by
    simp only [wfB] at h
    cases hi : K[i]? with
    | none => simp [hi] at h
    | some κ' => simp only [hi] at h; exact (WF.le (Kind.leB_ok h) (con_WF hi)).relax
  | .arr a b, .ty, _, h => by simp only [wfB, Bool.and_eq_true] at h; exact ⟨wfB_ok h.1, wfB_ok h.2⟩
  | .typ a, .ty, _, h => wfB_ok (t := a) h
  | .rcd r, .ty, _, h => wfB_ok (t := r) h
  | .app c a, .ty, _, h => by simp only [wfB, Bool.and_eq_true] at h; exact ⟨takesB_ok h.1, wfB_ok h.2⟩
  | .lam _ b, .con _, _, h => by simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, wfB_ok (t := b) (κ := .ty) h.2⟩
  | .bv _ _, .ty, _, h => paramB_ok h
  | .cons l a r, .row ls, _, h => by
    simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1, wfB_ok h.2.1, wfB_ok h.2.2.1, ?_⟩
    have := h.2.2.2
    cases r <;> first | trivial | simpa [aboveB, Above] using this
  | .unk _, .ty, _, h | .unk _, .row _, _, h | .unk _, .con _, _, h => by simp [wfB] at h

def Den.wfB (K : List Kind) : Den → Bool
  | .sm t => t.wfB K .ty
  | .tc m t => t.wfB K .ty (some m)
  | .mod r b => r.wfB K (.row b.labels) && b.wfB K
  | .fct s _ Γ => decide s.WF && Γ.wfB K
  | .poly _ Γ a => Γ.wfB K && a.wfB K
  | .nil | .tail _ => true
  | .bind d Γ => d.wfB K && Γ.wfB K
  | .field l d b => decide (l ∉ b.labels) && (d.wfB K && b.wfB K)

theorem Den.wfB_ok {K : List Kind} : ∀ {d : Den}, d.wfB K = true → d.WF K
  | .sm t, h => Ty.wfB_ok (t := t) h
  | .tc _ t, h => Ty.wfB_ok (t := t) h
  | .mod _ _, h => by simp only [wfB, Bool.and_eq_true] at h; exact ⟨Ty.wfB_ok h.1, wfB_ok h.2⟩
  | .fct _ _ _, h => by simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, wfB_ok h.2⟩
  | .poly _ _ _, h => by simp only [wfB, Bool.and_eq_true] at h; exact ⟨wfB_ok h.1, wfB_ok h.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => by simp only [wfB, Bool.and_eq_true] at h; exact ⟨wfB_ok h.1, wfB_ok h.2⟩
  | .field _ _ _, h => by simp only [wfB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, wfB_ok h.2.1, wfB_ok h.2.2⟩

def Ty.pwB (U : Unks) (K : List Kind) (t : Ty) (κ : Kind) (o : Option Nat := none) : Bool :=
  match t, κ with
  | .int, .ty | .bool, .ty | .nil, .row _ => true
  | .con i, κ => match K[i]? with | some κ' => κ.leB κ' | none => false
  | .unk i, κ => (U i).1.isPrefixOf K && κ.leB (U i).2
  | .arr a b, .ty => a.pwB U K .ty o && b.pwB U K .ty o
  | .typ a, .ty => a.pwB U K .ty o
  | .rcd r, .ty => r.pwB U K (.row []) o
  | .cons l a r, .row ls => decide (l ∉ ls) && (a.pwB U K .ty o && r.pwB U K (.row (l :: ls)) o)
  | .app c a, .ty => takesB K c a && a.pwB U K .ty o
  | .lam m b, .con m' => decide (m = m') && b.pwB U K .ty (some m)
  | .bv m i, .ty => paramB o m i
  | _, _ => false

theorem Ty.pwB_ok {U : Unks} {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.pwB U K κ o = true → PWF U K t κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con i, κ, _, h => by
    simp only [pwB] at h
    cases hi : K[i]? with
    | none => simp [hi] at h
    | some κ' => simp only [hi] at h; exact (PWF.le (Kind.leB_ok h) (con_PWF hi)).relax
  | .unk i, κ, _, h => by simp only [pwB, Bool.and_eq_true] at h; exact ⟨List.isPrefixOf_iff_prefix.mp h.1, Kind.leB_ok h.2⟩
  | .arr a b, .ty, _, h => by simp only [pwB, Bool.and_eq_true] at h; exact ⟨pwB_ok h.1, pwB_ok h.2⟩
  | .typ a, .ty, _, h => pwB_ok (t := a) (κ := .ty) h
  | .rcd r, .ty, _, h => pwB_ok (t := r) (κ := .row []) h
  | .app c a, .ty, _, h => by simp only [pwB, Bool.and_eq_true] at h; exact ⟨takesB_ok h.1, pwB_ok h.2⟩
  | .lam _ b, .con _, _, h => by simp only [pwB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, pwB_ok (t := b) (κ := .ty) h.2⟩
  | .bv _ _, .ty, _, h => paramB_ok h
  | .cons l a r, .row ls, _, h => by
    simp only [pwB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, pwB_ok h.2.1, pwB_ok h.2.2⟩

def Den.pwB (U : Unks) (K : List Kind) : Den → Bool
  | .sm t => t.pwB U K .ty
  | .tc m t => t.pwB U K .ty (some m)
  | .mod r b => r.pwB U K (.row b.labels) && b.pwB U K
  | .fct s _ Γ => decide s.WF && Γ.pwB U K
  | .poly _ Γ a => Γ.pwB U K && a.pwB U K
  | .nil | .tail _ => true
  | .bind d Γ => d.pwB U K && Γ.pwB U K
  | .field l d b => decide (l ∉ b.labels) && (d.pwB U K && b.pwB U K)

theorem Den.pwB_ok {U : Unks} {K : List Kind} : ∀ {d : Den}, d.pwB U K = true → d.PW U K
  | .sm t, h => Ty.pwB_ok (t := t) (κ := .ty) h
  | .tc _ t, h => Ty.pwB_ok (t := t) h
  | .mod _ _, h => by simp only [pwB, Bool.and_eq_true] at h; exact ⟨Ty.pwB_ok h.1, pwB_ok h.2⟩
  | .fct _ _ _, h => by simp only [pwB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, pwB_ok h.2⟩
  | .poly _ _ _, h => by simp only [pwB, Bool.and_eq_true] at h; exact ⟨pwB_ok h.1, pwB_ok h.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => by simp only [pwB, Bool.and_eq_true] at h; exact ⟨pwB_ok h.1, pwB_ok h.2⟩
  | .field _ _ _, h => by simp only [pwB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, pwB_ok h.2.1, pwB_ok h.2.2⟩

/-! ## Types without unknowns -/

theorem Ty.WF.pwf {U : Unks} {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.WF K κ o → PWF U K t κ o
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ => trivial
  | .con _, .ty, _, h | .con _, .con _, _, h | .bv _ _, .ty, _, h => h
  | .con _, .row _, _, h => h
  | .arr _ _, .ty, _, h => ⟨h.1.pwf, h.2.pwf⟩
  | .typ a, .ty, _, h => Ty.WF.pwf (t := a) (κ := .ty) h
  | .rcd a, .ty, _, h => Ty.WF.pwf (t := a) (κ := .row []) h
  | .app _ _, .ty, _, h => ⟨h.1, h.2.pwf⟩
  | .lam _ a, .con _, _, h => ⟨h.1, Ty.WF.pwf (t := a) (κ := .ty) h.2⟩
  | .cons _ _ _, .row _, _, h => ⟨h.1, h.2.1.pwf, h.2.2.1.pwf⟩

theorem Ty.WF.unks {K : List Kind} : ∀ {t : Ty} {κ : Kind} {o : Option Nat}, t.WF K κ o → t.unks = []
  | .int, .ty, _, _ | .bool, .ty, _, _ | .nil, .row _, _, _ | .con _, _, _, _ | .bv _ _, _, _, _ => rfl
  | .arr _ _, .ty, _, h => by simp [Ty.unks, h.1.unks, h.2.unks]
  | .typ a, .ty, _, h => Ty.WF.unks (t := a) (κ := .ty) h
  | .rcd a, .ty, _, h => Ty.WF.unks (t := a) (κ := .row []) h
  | .app _ a, .ty, _, h => Ty.WF.unks (t := a) (κ := .ty) h.2
  | .lam _ a, .con _, _, h => Ty.WF.unks (t := a) (κ := .ty) h.2
  | .cons _ _ _, .row _, _, h => by simp [Ty.unks, h.2.1.unks, h.2.2.1.unks]

theorem Den.WF.pw {U : Unks} {K : List Kind} : ∀ {d : Den}, d.WF K → d.PW U K
  | .sm t, h => Ty.WF.pwf (t := t) (κ := .ty) h
  | .tc _ t, h => Ty.WF.pwf (t := t) (κ := .ty) h
  | .mod _ _, h => ⟨h.1.pwf, h.2.pw⟩
  | .fct _ _ Γ, h => ⟨h.1, WF.pw (d := Γ) h.2⟩
  | .poly _ _ _, h => ⟨h.1.pw, h.2.pw⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => ⟨h.1.pw, h.2.pw⟩
  | .field _ _ _, h => ⟨h.1, h.2.1.pw, h.2.2.pw⟩

theorem Den.WF.unks {K : List Kind} : ∀ {d : Den}, d.WF K → d.unks = []
  | .sm t, h => Ty.WF.unks (t := t) (κ := .ty) h
  | .tc _ t, h => Ty.WF.unks (t := t) (κ := .ty) h
  | .mod _ _, h => by simp [Den.unks, h.1.unks, h.2.unks]
  | .fct _ _ Γ, h => WF.unks (d := Γ) h.2
  | .poly _ _ _, h => by simp [Den.unks, h.1.unks, h.2.unks]
  | .nil, _ | .tail _, _ => rfl
  | .bind _ _, h => by simp [Den.unks, h.1.unks, h.2.unks]
  | .field _ _ _, h => by simp [Den.unks, h.2.1.unks, h.2.2.unks]

theorem fill_unk : ∀ {t : Ty} {K : List Kind} {κ : Kind} {o : Option Nat}, t.WF K κ o → t.fillIn .unk = t
  | .int, _, .ty, _, _ | .bool, _, .ty, _, _ | .nil, _, .row _, _, _ | .con _, _, _, _, _ | .bv _ _, _, _, _, _ => rfl
  | .arr _ _, _, .ty, _, h => by simp only [fillIn, fill_unk h.1, fill_unk h.2]
  | .typ a, _, .ty, _, h => by simp only [fillIn, fill_unk (t := a) (κ := .ty) h]
  | .rcd a, _, .ty, _, h => by simp only [fillIn, fill_unk (t := a) (κ := .row []) h]
  | .app _ a, _, .ty, _, h => by simp only [fillIn, fill_unk (t := a) (κ := .ty) h.2]
  | .lam _ a, _, .con _, _, h => by simp only [fillIn, fill_unk (t := a) (κ := .ty) h.2]
  | .cons _ _ _, _, .row _, _, h => by simp only [fillIn, fill_unk h.2.1, fill_unk h.2.2.1, insert_above h.2.2.1 h.2.2.2]

theorem fill_closed {t : Ty} {K : List Kind} {κ : Kind} {o : Option Nat} (h : t.WF K κ o) (θ : Nat → Ty) : t.fillIn θ = t := by
  rw [Ty.fill_congr (S' := .unk) fun i hi => by rw [h.unks] at hi; cases hi]; exact fill_unk h

theorem Den.fill_closed {K : List Kind} (θ : Nat → Ty) : ∀ {d : Den}, d.WF K → d.fillIn θ = d
  | .sm t, h => by simp only [fillIn, Principal.fill_closed (t := t) (κ := .ty) h θ]
  | .tc _ t, h => by simp only [fillIn, Principal.fill_closed (t := t) (κ := .ty) h θ]
  | .mod _ _, h => by simp only [fillIn, Principal.fill_closed h.1 θ, fill_closed θ h.2]
  | .fct _ _ Γ, h => by simp only [fillIn, fill_closed (d := Γ) θ h.2]
  | .poly _ _ _, h => by simp only [fillIn, fill_closed θ h.1, fill_closed θ h.2]
  | .nil, _ | .tail _, _ => rfl
  | .bind _ _, h => by simp only [fillIn, fill_closed θ h.1, fill_closed θ h.2]
  | .field _ _ _, h => by simp only [fillIn, fill_closed θ h.2.1, fill_closed θ h.2.2]

/-- Information about unknowns that says that there are none in the scope `K` -/
def noUnks (K : List Kind) : Unks := fun _ => (K ++ [.ty], .ty)

theorem not_noUnks {K : List Kind} {i : Nat} : ¬ (noUnks K i).1 <+: K := fun h => by have := h.length_le; simp [noUnks] at this; omega

theorem noUnks_sol (K : List Kind) : Sol (noUnks K) fun _ => .int := fun _ => trivial

/-- Replacing constants by types with unknowns -/
theorem subst_rescope {U : Unks} {K K' : List Kind} {σ : Nat → Ty} (h : ∀ i κ, K[i]? = some κ → PWF U K' (σ i) κ) (hn : ∀ i m, K[i]? = some (.con m) → ∀ j, σ i ≠ .unk j) : Rescope (noUnks K) U K K' σ :=
  ⟨h, hn, fun _ h => absurd h not_noUnks⟩

theorem subst_fill {U : Unks} {K K' : List Kind} {σ : Nat → Ty} (h : ∀ i κ, K[i]? = some κ → PWF U K' (σ i) κ) (hn : ∀ i m, K[i]? = some (.con m) → ∀ j, σ i ≠ .unk j) {θ : Nat → Ty} (hθ : Sol U θ) {t : Ty} {κ : Kind} (ht : t.WF K κ) :
    (t.subst σ).fillIn θ = t.subst fun i => (σ i).fillIn θ := by
  have := (subst_rescope h hn).fill (noUnks_sol K) hθ (τ := fun i => (σ i).fillIn θ) (fun _ _ _ => rfl) (fun _ h => absurd h not_noUnks) (Ty.WF.pwf ht)
  rwa [fill_closed ht] at this

theorem Den.subst_fill {U : Unks} {K K' : List Kind} {σ : Nat → Ty} (h : ∀ i κ, K[i]? = some κ → PWF U K' (σ i) κ) (hn : ∀ i m, K[i]? = some (.con m) → ∀ j, σ i ≠ .unk j) {θ : Nat → Ty} (hθ : Sol U θ) {d : Den} (hd : d.WF K) :
    (d.subst σ).fillIn θ = d.subst fun i => (σ i).fillIn θ := by
  have := (subst_rescope h hn).fillD (noUnks_sol K) hθ (τ := fun i => (σ i).fillIn θ) (fun _ _ _ => rfl) (fun _ h => absurd h not_noUnks) (Den.WF.pw hd)
  rwa [Den.fill_closed _ hd] at this

/-! ## Entries -/

/-- Scopes and kinds of the unknowns of a signature, among parameters and new types -/
def sigU (ps news : List Kind) (us : List Known) : Unks := fun j =>
  match us[j]? with
  | some (.opn n κ) => ((ps ++ news).take n, κ)
  | some (.is κ _) => ([], κ)
  | none => ([], .row [])

/-- The same at a call in the scope `K` -/
def callU (K ps news : List Kind) (us : List Known) : Unks := fun j =>
  match us[j]? with
  | some (.opn n κ) => (K ++ (ps ++ news).take n, κ)
  | some (.is κ _) => (K, κ)
  | none => ([], .row [])

theorem sig_rescope (K ps news : List Kind) (us : List Known) : Rescope (sigU ps news us) (callU K ps news us) (ps ++ news) (K ++ ps ++ news) (lift 0 K.length) :=
  ⟨fun i κ hi => con_PWF (by rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi), fun _ _ _ _ h => (by simp only [lift, Nat.not_lt_zero, ite_false] at h; cases h), fun i _ => by
    unfold callU sigU
    cases h : us[i]? with
    | none => exact ⟨List.nil_prefix, rfl⟩
    | some u =>
      cases u with
      | is κ t => exact ⟨by rw [List.append_assoc]; exact List.prefix_append _ _, rfl⟩
      | opn n κ => exact ⟨by rw [List.append_assoc]; exact (List.prefix_append_right_inj K).mpr (List.take_prefix _ _), rfl⟩⟩

/-- The types of `e` in the environment `Γ₀`, in the scope `K₀` followed by parameters `ps`, for every replacement of `K₀` -/
structure Cached where
  e : ExpF
  K₀ : List Kind
  ps : List Kind
  Γ₀ : Den
  us : List Known
  news : List Kind
  D : Den
  /-- The constants that are replaced are not type constructors (`stable_signature`); the parameters may be. -/
  noCon : NoCon K₀
  wf : Γ₀.WF (K₀ ++ ps)
  us_wf : ∀ κ t, Known.is κ t ∈ us → t.WF K₀ κ
  pw : D.PW (sigU ps news us) (ps ++ news)
  low : D.Low us.length
  once : ∀ (K₂ : List Kind) (r : Nat → Ty), Repl K₀ K₂ r → ∀ ns b, Typing.has e (K₂ ++ ps) (Γ₀.subst (up K₀.length K₂.length r)) ns b ↔
    ns = news ∧ ∃ f, FillsS (us.map (Known.map (Ty.subst r))) K₂ ps news f ∧ b = at_ K₂.length D f

section
variable {n : Nat} {U : Unks}

/-- What an entry says in the scope `K₂`, where `r` replaces the constants of `K₀` -/
def Cached.found (E : Cached) (K₂ : List Kind) (r : Nat → Ty) (hr : ∀ i κ, E.K₀[i]? = some κ → PWF U K₂ (r i) κ) (hrl : ∀ i, ∀ j ∈ (r i).unks, j < n) :
    Found n U (HasShape (K₂ ++ E.ps)) fun θ ns d => Typing.has E.e (K₂ ++ E.ps) ((E.Γ₀.subst (up E.K₀.length K₂.length r)).fillIn θ) ns d :=
  let c := E.us.length
  let U₂ : Unks := fun i => if i < n then U i else match E.us[i - n]? with
    | some (.opn m κ) => (K₂ ++ (E.ps ++ E.news).take m, κ) | some (.is κ _) => (K₂, κ) | none => ([], .ty)
  let S : Nat → Ty := fun j => match E.us[j]? with | some (.is _ t) => t.subst r | some (.opn _ _) => .unk (n + j) | none => .nil
  have hold : ∀ i, i < n → U₂ i = U i := fun i hi => by simp only [U₂, hi, ite_true]
  have hnew : ∀ j, U₂ (n + j) = match E.us[j]? with | some (.opn m κ) => (K₂ ++ (E.ps ++ E.news).take m, κ) | some (.is κ _) => (K₂, κ) | none => ([], .ty) := fun j => by
    simp only [U₂, show ¬ n + j < n by omega, ite_false, Nat.add_sub_cancel_left]
  have hr₂ : ∀ i κ, E.K₀[i]? = some κ → PWF U₂ K₂ (r i) κ := fun i κ hi => (hr i κ hi).change fun j hj => hold j (hrl i j hj)
  have hn : ∀ i m, E.K₀[i]? = some (.con m) → ∀ j, r i ≠ .unk j := fun i m hi => (E.noCon.at hi).elim
  have hS : IsSub c (callU K₂ E.ps E.news E.us) (n + c) U₂ S := fun j hj => by
    simp only [callU, S]
    cases h : E.us[j]? with
    | none => rw [List.getElem?_eq_none_iff] at h; omega
    | some u =>
      cases u with
      | is κ t =>
        exact ⟨(subst_rescope hr₂ hn).pwf (Ty.WF.pwf (E.us_wf κ t (List.mem_of_getElem? h))), fun k hk => by
          rcases subst_unks hk with hk | ⟨i, hk⟩
          · rw [(E.us_wf κ t (List.mem_of_getElem? h)).unks] at hk; cases hk
          · exact Nat.lt_of_lt_of_le (hrl i k hk) (Nat.le_add_right _ _)⟩
      | opn m κ => exact ⟨by show (U₂ (n + j)).1 <+: _ ∧ κ.Le (U₂ (n + j)).2; rw [hnew, h]; exact ⟨List.prefix_refl _, Le_refl _⟩, fun k hk => by rw [List.mem_singleton.mp hk]; omega⟩
  have hD := (sig_rescope K₂ E.ps E.news E.us).pw E.pw
  have hDl : (E.D.subst (lift 0 K₂.length)).Low c := substD_low (fun j i hi => by simp only [lift, Nat.not_lt_zero, ite_false, Ty.unks] at hi; cases hi) E.low
  have hfill : ∀ θ, ((E.D.subst (lift 0 K₂.length)).fillIn S).fillIn θ = at_ K₂.length E.D fun j => (S j).fillIn θ := fun θ => by
    rw [Den.fill_after hS θ hD hDl]; exact Den.fill_low (fun i hi => after_eq i hi) hDl
  -- the entry, for the types `θ` of the unknowns
  have key : ∀ θ, Sol U θ → ∀ ns d, Typing.has E.e (K₂ ++ E.ps) ((E.Γ₀.subst (up E.K₀.length K₂.length r)).fillIn θ) ns d ↔
      ns = E.news ∧ ∃ f, FillsS (E.us.map (Known.map (Ty.subst fun i => (r i).fillIn θ))) K₂ E.ps E.news f ∧ d = at_ K₂.length E.D f := fun θ hθ ns d => by
    rw [← E.once K₂ (fun i => (r i).fillIn θ) (fun i κ hi => fillIn_WF hθ (hr i κ hi)) ns d]
    have : (E.Γ₀.subst (up E.K₀.length K₂.length r)).fillIn θ = E.Γ₀.subst (up E.K₀.length K₂.length fun i => (r i).fillIn θ) := by
      rw [Den.subst_fill (U := U) (K' := K₂ ++ E.ps) (fun i κ hi => ?_) (fun i m hi j => ?_) hθ E.wf]
      · congr 1; funext i; unfold up; split <;> rfl
      · unfold up; split
        · next h => rw [List.getElem?_append_left h] at hi; exact (hr i κ hi).of_prefix (List.prefix_append _ _)
        · next h => rw [List.getElem?_append_right (by omega)] at hi; exact con_PWF (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]; exact hi)
      · unfold up; split
        · next h => rw [List.getElem?_append_left h] at hi; exact hn i m hi j
        · exact Ty.noConfusion
    rw [this]
  ⟨E.news, .ok (n + c) U₂ .unk ((E.D.subst (lift 0 K₂.length)).fillIn S)
    ⟨Nat.le_add_right _ _, fun i hi => ⟨by show (U₂ i).1 <+: _ ∧ Kind.Le _ (U₂ i).2; rw [hold i hi]; exact ⟨List.prefix_refl _, Le_refl _⟩, fun k hk => by rw [List.mem_singleton.mp hk]; omega⟩,
      Den.sub_PW hS hD hDl, Den.sub_low hS hDl,
      fun θ θ' hθ hθ' he => by
        refine (key θ hθ _ _).mpr ⟨rfl, _, ⟨fun j κ t hj => ?_, fun j m κ hj => ?_, fun j hj => ?_⟩, hfill θ'⟩
        · rw [List.getElem?_map, Option.map_eq_some_iff] at hj
          obtain ⟨u, hu, e⟩ := hj
          cases u with
          | opn _ _ => cases e
          | is κ' t' =>
            cases e; simp only [S, hu]
            rw [subst_fill hr₂ hn hθ' (E.us_wf _ _ (List.mem_of_getElem? hu))]
            congr 1; funext i; exact (Ty.fill_congr fun j hj => he j (hrl i j hj)).symm
        · rw [List.getElem?_map, Option.map_eq_some_iff] at hj
          obtain ⟨u, hu, e⟩ := hj
          cases u with
          | is _ _ => cases e
          | opn m' κ' =>
            cases e; simp only [S, hu, Ty.fillIn]
            have := hθ' (n + j); rw [hnew, hu] at this
            exact ⟨WF_prefix (by rw [List.append_assoc]; exact (List.prefix_append_right_inj K₂).mpr (List.take_prefix _ _)) this,
              (below_of_WF this).mono (by simp only [List.length_append, List.length_take]; omega)⟩
        · simp only [S, List.getElem?_eq_none (show E.us.length ≤ j by simpa using hj)]; rfl,
      fun θ g hθ h => by
        obtain ⟨_, f, ⟨hf₁, hf₂, hf₃⟩, rfl⟩ := (key θ hθ _ _).mp h
        have hopn : ∀ {j m κ}, E.us[j]? = some (.opn m κ) → (f j).WF (K₂ ++ (E.ps ++ E.news).take m) κ := fun {j m κ} hu => by
          have := hf₂ j m κ (by rw [List.getElem?_map, hu]; rfl)
          obtain ⟨rest, hrest⟩ : K₂ ++ (E.ps ++ E.news).take m <+: K₂ ++ E.ps ++ E.news := by rw [List.append_assoc]; exact (List.prefix_append_right_inj K₂).mpr (List.take_prefix _ _)
          rw [← hrest] at this
          refine this.1.strengthen (below_of_cs (Ty.Cs.and (fun i h h' => ?_) (cs_of_below this.2) (cs_of_below (below_of_WF (hrest ▸ this.1)))))
          simp only [List.length_append, List.length_take] at h h' ⊢; omega
        let θ' : Nat → Ty := fun i => if i < n then θ i else match E.us[i - n]? with | some (.opn _ _) => f (i - n) | some (.is κ _) => κ.some | none => .int
        have hsol : Sol U₂ θ' := fun i => by
          by_cases hi : i < n
          · rw [hold i hi]; simp only [θ', hi, ite_true]; exact hθ i
          · simp only [U₂, θ', hi, ite_false]
            cases hu : E.us[i - n]? with
            | none => trivial
            | some u =>
              cases u with
              | is κ t => exact some_WF _ _
              | opn m κ => exact hopn hu
        refine ⟨θ', hsol, fun i hi => by simp only [Ty.fillIn, θ', hi, ite_true], ?_⟩
        · rw [hfill θ']; congr 1; funext j
          simp only [S]
          cases hu : E.us[j]? with
          | none => exact hf₃ j (by simpa using hu)
          | some u =>
            cases u with
            | is κ t =>
              rw [hf₁ j κ _ (by rw [List.getElem?_map, hu]; rfl), subst_fill hr₂ hn hsol (E.us_wf _ _ (List.mem_of_getElem? hu))]
              congr 1; funext i; exact Ty.fill_congr fun j hj => by simp only [θ', hrl i j hj, ite_true]
            | opn m κ => simp only [Ty.fillIn, θ', show ¬ n + j < n by omega, ite_false, Nat.add_sub_cancel_left, hu]⟩,
    fun θ ns d hθ h => ((key θ hθ _ _).mp h).1⟩

end

end OneML.Principal
