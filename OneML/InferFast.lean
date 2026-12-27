import OneML.InferCache
import OneML.InferStops

/-!
# Inference that types a functor's body once

`fast f C` is `algo f` with a list `C` of signatures (`Cached`). Before it looks at an expression, it looks for a signature that fits. At `let x = e in e'`, signatures for `e` and for the
functors in it are made and used in `e'`. So the body of a functor with a name is not typed again when the functor is called. The answers are right and complete by their type, as before;
`inferFast` finds the same schemes as `infer`, up to the names of unknowns (`fast_agree`).
-/

namespace OneML.Principal

open Ty

/-! ## Using a signature -/

/-- Find what the constants below `k` stand for, if `pat` with this replacement is to be `t`. A guess: the result is checked. -/
def guessTy (k : Nat) : Ty → Ty → List (Nat × Ty) → List (Nat × Ty)
  | .con i, t, acc => if i < k then (if (acc.lookup i).isSome then acc else (i, t) :: acc) else acc
  | .arr a b, .arr a' b', acc => guessTy k b b' (guessTy k a a' acc)
  | .typ a, .typ a', acc => guessTy k a a' acc
  | .rcd r, .rcd r', acc => guessTy k r r' acc
  | .app _ a, .app _ a', acc => guessTy k a a' acc
  | .cons l a r, t, acc => match t.look l with | some a' => guessTy k r (t.without [l]) (guessTy k a a' acc) | none => acc
  | _, _, acc => acc

def guess (k : Nat) : Den → Den → List (Nat × Ty) → List (Nat × Ty)
  | .sm t, .sm t', acc => guessTy k t t' acc
  | .tc _ t, .tc _ t', acc => guessTy k t t' acc
  | .mod r b, .mod r' b', acc => guess k b b' (guessTy k r r' acc)
  | .fct _ _ Γ, .fct _ _ Γ', acc => guess k Γ Γ' acc
  | .poly _ Γ a, .poly _ Γ' a', acc => guess k a a' (guess k Γ Γ' acc)
  | .bind d Γ, .bind d' Γ', acc => guess k Γ Γ' (guess k d d' acc)
  | .field _ d b, .field _ d' b', acc => guess k b b' (guess k d d' acc)
  | _, _, acc => acc

section
variable {n : Nat} {U : Unks}

/-- The types of `e` from a signature, if it is for `e` and fits the environment -/
def Cached.use (E : Cached) (e : ExpF) (K : List Kind) (Γ : Den) : AskR n U (HasShape K) fun θ ns d => Typing.has e K (Γ.fillIn θ) ns d :=
  if he : E.e = e then
    let K₂ := K.take (K.length - E.ps.length)
    if hK : K₂ ++ E.ps = K then
      let m := guess E.K₀.length E.Γ₀ Γ []
      let r : Nat → Ty := fun i => match E.K₀[i]? with | some κ => (m.lookup i).getD κ.some | none => .int
      if hr : ∀ i, i < E.K₀.length → (r i).pwB U K₂ ((E.K₀[i]?).getD .ty) = true ∧ ∀ j ∈ (r i).unks, j < n then
        if hΓ : E.Γ₀.subst (up E.K₀.length K₂.length r) = Γ then
          have F := E.found (n := n) K₂ r (fun i κ hi => by
              have := (hr i (List.getElem?_eq_some_iff.mp hi).1).1
              rw [hi] at this; exact Ty.pwB_ok this) fun i j hj => by
              by_cases h : i < E.K₀.length
              · exact (hr i h).2 j hj
              · simp only [r, List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
          some (by rw [hΓ, he, hK] at F; exact F)
        else none
      else none
    else none
  else none

/-- The first signature that fits -/
def lookC (C : List Cached) (e : ExpF) (K : List Kind) (Γ : Den) : AskR n U (HasShape K) fun θ ns d => Typing.has e K (Γ.fillIn θ) ns d :=
  C.findSome? fun E => E.use e K Γ

end

def Algo.memo (C : List Cached) (A : Algo) : Algo where
  has e K _ _ Γ hΓ hΓl := match lookC C e K Γ with | some a => some a | Option.none => A.has e K Γ hΓ hΓl
  mat := A.mat

/-! ## Making a signature -/

/-- The constants of a type -/
def Ty.consts : Ty → List Nat
  | .con i => [i]
  | .arr a b => a.consts ++ b.consts
  | .typ a => a.consts
  | .rcd r => r.consts
  | .cons _ a r => a.consts ++ r.consts
  | .app c a => c :: a.consts
  | .lam _ a => a.consts
  | _ => []

def Den.consts : Den → List Nat
  | .sm t => t.consts
  | .tc _ t => t.consts
  | .mod r b => r.consts ++ b.consts
  | .fct _ _ Γ => Γ.consts
  | .poly _ Γ a => Γ.consts ++ a.consts
  | .nil | .tail _ => []
  | .bind d Γ => d.consts ++ Γ.consts
  | .field _ d b => d.consts ++ b.consts

/-- Constants below `k` become unknowns, numbered by `c`; the others move down. Unknowns are numbered again, by `u`. -/
def Ty.shift (k : Nat) (c u : Nat → Nat) : Ty → Ty
  | .con i => if i < k then .unk (c i) else .con (i - k)
  | .unk j => .unk (u j)
  | .arr a b => .arr (a.shift k c u) (b.shift k c u)
  | .typ a => .typ (a.shift k c u)
  | .rcd r => .rcd (r.shift k c u)
  | .cons l a r => .cons l (a.shift k c u) (r.shift k c u)
  | .app i a => .app (i - k) (a.shift k c u)
  | .lam m a => .lam m (a.shift k c u)
  | t => t

def Den.shift (k : Nat) (c u : Nat → Nat) : Den → Den
  | .sm t => .sm (t.shift k c u)
  | .tc m t => .tc m (t.shift k c u)
  | .mod r b => .mod (r.shift k c u) (b.shift k c u)
  | .fct s e Γ => .fct s e (Γ.shift k c u)
  | .poly e Γ a => .poly e (Γ.shift k c u) (a.shift k c u)
  | .nil => .nil
  | .tail k => .tail k
  | .bind d Γ => .bind (d.shift k c u) (Γ.shift k c u)
  | .field l d b => .field l (d.shift k c u) (b.shift k c u)

theorem look_shift {k : Nat} {c u : Nat → Nat} {l : String} : ∀ {r : Ty}, r.look l = none → (r.shift k c u).look l = none
  | .cons m c r, h => by
    by_cases e : l = m
    · simp [look, e] at h
    · simp only [look, e, ite_false] at h; simp only [Ty.shift, look, e, ite_false]; exact look_shift h
  | .con _, _ => by unfold Ty.shift; split <;> rfl
  | .int, _ | .bool, _ | .unk _, _ | .arr _ _, _ | .typ _, _ | .rcd _, _ | .nil, _ | .app _ _, _ | .lam _ _, _ | .bv _ _, _ => rfl

theorem shift_fill {U : Unks} {K : List Kind} {k : Nat} {c u : Nat → Nat} {f θ : Nat → Ty} : (hk : ∀ i m, i < k → K[i]? ≠ some (.con m)) → ∀ {t : Ty} {κ : Kind} {o : Option Nat}, PWF U K t κ o → (∀ j ∈ t.unks, f (u j) = θ j) → (∀ i ∈ t.consts, i < k → f (c i) = .con i) →
    ((t.shift k c u).subst (lift 0 k)).fillIn f = t.fillIn θ
  | hk, .int, _, _, _, _, _ | hk, .bool, _, _, _, _, _ | hk, .nil, _, _, _, _, _ | hk, .bv _ _, _, _, _, _, _ => rfl
  | hk, .con i, _, _, _, _, h => by
    unfold Ty.shift; split
    · next h' => exact h i (List.mem_singleton.mpr rfl) h'
    · next h => simp only [Ty.subst, lift, Nat.not_lt_zero, ite_false, Ty.fillIn]; congr 1; omega
  | hk, .unk j, _, _, _, h, _ => h j (List.mem_singleton.mpr rfl)
  | hk, .arr _ _, .ty, _, h, h', hc => by
    simp only [Ty.shift, Ty.subst, Ty.fillIn]
    rw [shift_fill hk h.1 (fun j hj => h' j (List.mem_append_left _ hj)) (fun j hj => hc j (List.mem_append_left _ hj)), shift_fill hk h.2 (fun j hj => h' j (List.mem_append_right _ hj)) (fun j hj => hc j (List.mem_append_right _ hj))]
  | hk, .typ a, .ty, _, h, h', hc => by simp only [Ty.shift, Ty.subst, Ty.fillIn]; rw [shift_fill hk (t := a) (κ := .ty) h h' hc]
  | hk, .rcd a, .ty, _, h, h', hc => by simp only [Ty.shift, Ty.subst, Ty.fillIn]; rw [shift_fill hk (t := a) (κ := .row []) h h' hc]
  | hk, .app i a, .ty, _, h, h', hc => by
    have hi : ¬ i < k := fun hi => h.1.elim fun m h => hk i m hi h.1
    simp only [Ty.shift, Ty.subst, lift, Nat.not_lt_zero, ite_false, appTy, Ty.fillIn]
    rw [shift_fill hk h.2 h' fun j hj => hc j (List.mem_cons_of_mem _ hj)]; congr 1; omega
  | hk, .lam _ a, .con _, _, h, h', hc => by simp only [Ty.shift, Ty.subst, Ty.fillIn]; rw [shift_fill hk (t := a) (κ := .ty) h.2 h' hc]
  | hk, .cons l a r, .row _, _, h, h', hc => by
    simp only [Ty.shift, Ty.subst, Ty.fillIn]
    rw [fillIn_insert (by
      rw [show lift 0 k = ren (fun i => i + k) from funext fun i => by simp [lift, ren]]
      exact look_ren_none _ (look_shift (look_of_PWF h.2.2 List.mem_cons_self))),
      shift_fill hk h.2.1 (fun j hj => h' j (List.mem_append_left _ hj)) (fun j hj => hc j (List.mem_append_left _ hj)), shift_fill hk h.2.2 (fun j hj => h' j (List.mem_append_right _ hj)) (fun j hj => hc j (List.mem_append_right _ hj))]

theorem Den.shift_fill {U : Unks} {K : List Kind} {k : Nat} {c u : Nat → Nat} {f θ : Nat → Ty} (hk : ∀ i m, i < k → K[i]? ≠ some (.con m)) : ∀ {d : Den}, d.PW U K → (∀ j ∈ d.unks, f (u j) = θ j) → (∀ i ∈ d.consts, i < k → f (c i) = .con i) →
    at_ k (d.shift k c u) f = d.fillIn θ
  | .sm t, h, h', hc => by simp only [at_, Den.shift, Den.subst, Den.fillIn]; rw [Principal.shift_fill hk (t := t) (κ := .ty) h h' hc]
  | .tc _ t, h, h', hc => by simp only [at_, Den.shift, Den.subst, Den.fillIn]; rw [Principal.shift_fill hk (t := t) (κ := .ty) h h' hc]
  | .mod _ b, h, h', hc => by
    have := shift_fill hk (d := b) h.2 (fun j hj => h' j (List.mem_append_right _ hj)) (fun j hj => hc j (List.mem_append_right _ hj))
    simp only [at_, Den.shift, Den.subst, Den.fillIn] at this ⊢
    rw [this, Principal.shift_fill hk h.1 (fun j hj => h' j (List.mem_append_left _ hj)) (fun j hj => hc j (List.mem_append_left _ hj))]
  | .fct _ _ Γ, h, h', hc => by have := shift_fill hk (d := Γ) h.2 h' hc; simp only [at_, Den.shift, Den.subst, Den.fillIn] at this ⊢; rw [this]
  | .poly _ Γ a, h, h', hc => by
    have h₁ := shift_fill hk (d := Γ) h.1 (fun j hj => h' j (List.mem_append_left _ hj)) (fun j hj => hc j (List.mem_append_left _ hj))
    have h₂ := shift_fill hk (d := a) h.2 (fun j hj => h' j (List.mem_append_right _ hj)) (fun j hj => hc j (List.mem_append_right _ hj))
    simp only [at_, Den.shift, Den.subst, Den.fillIn] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .nil, _, _, _ | .tail _, _, _, _ => rfl
  | .bind d Γ, h, h', hc => by
    have h₁ := shift_fill hk (d := d) h.1 (fun j hj => h' j (List.mem_append_left _ hj)) (fun j hj => hc j (List.mem_append_left _ hj))
    have h₂ := shift_fill hk (d := Γ) h.2 (fun j hj => h' j (List.mem_append_right _ hj)) (fun j hj => hc j (List.mem_append_right _ hj))
    simp only [at_, Den.shift, Den.subst, Den.fillIn] at h₁ h₂ ⊢; rw [h₁, h₂]
  | .field _ d b, h, h', hc => by
    have h₁ := shift_fill hk (d := d) h.2.1 (fun j hj => h' j (List.mem_append_left _ hj)) (fun j hj => hc j (List.mem_append_left _ hj))
    have h₂ := shift_fill hk (d := b) h.2.2 (fun j hj => h' j (List.mem_append_right _ hj)) (fun j hj => hc j (List.mem_append_right _ hj))
    simp only [at_, Den.shift, Den.subst, Den.fillIn] at h₁ h₂ ⊢; rw [h₁, h₂]

instance : ∀ κ : Kind, Decidable κ.NC
  | .con _ => .isFalse id
  | .ty | .row _ => .isTrue trivial

/-- A signature that is right where it was found -/
structure Here (e : ExpF) (K₀ ps : List Kind) (Γ₀ : Den) where
  us : List Known
  news : List Kind
  D : Den
  noCon : NoCon K₀
  us_kind : ∀ u ∈ us, u.kind.NC
  us_wf : ∀ κ t, Known.is κ t ∈ us → t.WF K₀ κ
  pw : D.PW (sigU ps news us) (ps ++ news)
  low : D.Low us.length
  cs : D.Cs (· < (ps ++ news).length)
  gen : (D.fillIn (gen (ps ++ news).length us.length)).WF (genK ps news us)
  right : ∀ ns b, Typing.has e (K₀ ++ ps) Γ₀ ns b ↔ ns = news ∧ ∃ f, FillsS us K₀ ps news f ∧ b = at_ K₀.length D f

def Den.csB (n : Nat) : Den → Bool := Den.belowB n

theorem Ty.cs_of_belowB {n : Nat} : ∀ {t : Ty}, t.belowB n = true → t.Cs (· < n)
  | .con i, h => by simp only [Ty.belowB, decide_eq_true_eq] at h; exact h
  | .arr _ _, h => by simp only [Ty.belowB, Bool.and_eq_true] at h; exact ⟨cs_of_belowB h.1, cs_of_belowB h.2⟩
  | .typ a, h => cs_of_belowB (t := a) h
  | .rcd a, h => cs_of_belowB (t := a) h
  | .cons _ _ _, h => by simp only [Ty.belowB, Bool.and_eq_true] at h; exact ⟨cs_of_belowB h.1, cs_of_belowB h.2⟩
  | .app _ _, h => by simp only [Ty.belowB, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1, cs_of_belowB h.2⟩
  | .lam _ a, h => cs_of_belowB (t := a) h
  | .int, _ | .bool, _ | .nil, _ | .unk _, _ | .bv _ _, _ => trivial

theorem Den.cs_of_belowB {n : Nat} : ∀ {d : Den}, d.belowB n = true → d.Cs (· < n)
  | .sm t, h => Ty.cs_of_belowB (t := t) h
  | .tc _ t, h => Ty.cs_of_belowB (t := t) h
  | .mod _ _, h => by simp only [Den.belowB, Bool.and_eq_true] at h; exact ⟨Ty.cs_of_belowB h.1, cs_of_belowB h.2⟩
  | .fct _ _ Γ, h => cs_of_belowB (d := Γ) h
  | .poly _ _ _, h => by simp only [Den.belowB, Bool.and_eq_true] at h; exact ⟨cs_of_belowB h.1, cs_of_belowB h.2⟩
  | .nil, _ | .tail _, _ => trivial
  | .bind _ _, h => by simp only [Den.belowB, Bool.and_eq_true] at h; exact ⟨cs_of_belowB h.1, cs_of_belowB h.2⟩
  | .field _ _ _, h => by simp only [Den.belowB, Bool.and_eq_true] at h; exact ⟨cs_of_belowB h.1, cs_of_belowB h.2⟩

/-- Infer the types of `e` in an environment without unknowns, and write the answer as a signature. -/
def Algo.here (A : Algo) (e : ExpF) (K₀ ps : List Kind) (Γ₀ : Den) (hΓ : Γ₀.WF (K₀ ++ ps)) : Option (Here e K₀ ps Γ₀) :=
  match A.has e (K₀ ++ ps) (n := 0) (U := fun _ => ([], .ty)) Γ₀ (Den.WF.pw hΓ) (Den.low_iff.mpr fun i hi => by rw [Den.WF.unks hΓ] at hi; cases hi) with
  | some ⟨news, .ok n U _ d a, u⟩ =>
    let k := K₀.length
    let q := (ps ++ news).length
    -- the unknowns and the constants of `K₀` that occur
    let vs := d.unks.eraseDups
    let cs := (d.consts.filter (· < k)).eraseDups
    let us : List Known := (vs.map fun j => .opn ((U j).1.length - k) (U j).2) ++ cs.map fun i => .is ((K₀[i]?).getD .ty) (.con i)
    let D := d.shift k (fun i => vs.length + cs.idxOf i) vs.idxOf
    if hlen : ∀ i ∈ vs, k ≤ (U i).1.length then
      if h : D.pwB (sigU ps news us) (ps ++ news) = true ∧ D.belowB q = true ∧ (D.fillIn (Principal.gen q us.length)).wfB (genK ps news us) = true ∧ (∀ i ∈ D.unks, i < us.length) ∧ (∀ κ ∈ K₀, κ.NC) ∧ ∀ u ∈ us, u.kind.NC then
        have hl : us.length = vs.length + cs.length := by simp [us]
        have hvs : ∀ {j}, j ∈ d.unks → j ∈ vs := fun h => List.mem_eraseDups.mpr h
        have hvs' : ∀ {j}, j ∈ vs → j ∈ d.unks := fun h => List.mem_eraseDups.mp h
        have hcs : ∀ {i}, i ∈ d.consts → i < k → i ∈ cs := fun h h' => List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨h, by simpa using h'⟩)
        have hcs' : ∀ {i}, i ∈ cs → i < k := fun h => by simpa using (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
        have hus₁ : ∀ {j}, j ∈ vs → us[vs.idxOf j]? = some (.opn ((U j).1.length - k) (U j).2) := fun {j} hj => by
          have h₁ := List.idxOf_lt_length_of_mem hj
          simp only [us]; rw [List.getElem?_append_left (by simpa using h₁), List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem_idxOf]; rfl
        have hus₂ : ∀ {i}, i ∈ cs → us[vs.length + cs.idxOf i]? = some (.is ((K₀[i]?).getD .ty) (.con i)) := fun {i} hi => by
          have h₁ := List.idxOf_lt_length_of_mem hi
          simp only [us]; rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem h₁, List.getElem_idxOf]; rfl
        have hsplit : ∀ {j u}, us[j]? = some u → (∃ v, vs[j]? = some v ∧ u = .opn ((U v).1.length - k) (U v).2) ∨
            (vs.length ≤ j ∧ ∃ i, cs[j - vs.length]? = some i ∧ u = .is ((K₀[i]?).getD .ty) (.con i)) := fun {j u} hj => by
          simp only [us] at hj
          by_cases h : j < vs.length
          · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, Option.map_eq_some_iff] at hj
            obtain ⟨v, h₁, h₂⟩ := hj; exact .inl ⟨v, h₁, h₂.symm⟩
          · rw [List.getElem?_append_right (by simpa using h), List.length_map, List.getElem?_map, Option.map_eq_some_iff] at hj
            obtain ⟨i, h₁, h₂⟩ := hj; exact .inr ⟨by omega, i, h₁, h₂.symm⟩
        have h₀ : Sol (fun _ => ([], .ty)) fun _ => .int := fun _ => trivial
        have hpw : d.PW U (K₀ ++ ps ++ news) := a.out
        have hKc : ∀ i m, i < k → (K₀ ++ ps ++ news)[i]? ≠ some (.con m) := fun i m hi e => by
          rw [List.append_assoc, List.getElem?_append_left hi] at e; exact h.2.2.2.2.1 _ (List.mem_of_getElem? e)
        some ⟨us, news, D, h.2.2.2.2.1, h.2.2.2.2.2, fun κ t ht => by
            obtain ⟨j, hj⟩ := List.getElem?_of_mem ht
            rcases hsplit hj with ⟨_, _, e⟩ | ⟨_, i, hi, e⟩
            · cases e
            · cases e
              have hi := hcs' (List.mem_of_getElem? hi)
              rw [List.getElem?_eq_getElem hi]; exact con_WF (List.getElem?_eq_getElem hi),
          Den.pwB_ok h.1, Den.low_iff.mpr h.2.2.2.1, Den.cs_of_belowB h.2.1, Den.wfB_ok h.2.2.1, fun ns b => by
            constructor
            · intro hb
              have hb' : Typing.has e (K₀ ++ ps) (Γ₀.fillIn fun _ => .int) ns b := by rw [Den.fill_closed _ hΓ]; exact hb
              obtain rfl := u _ ns b h₀ hb'
              obtain ⟨θ, h₁, _, rfl⟩ := a.complete _ b h₀ hb'
              let f : Nat → Ty := fun j => match vs[j]? with | some v => θ v | Option.none => (match cs[j - vs.length]? with | some i => .con i | Option.none => .nil)
              refine ⟨rfl, f, ⟨fun j κ t hj => ?_, fun j m κ hj => ?_, fun j hj => ?_⟩, ?_⟩
              · rcases hsplit hj with ⟨_, _, e⟩ | ⟨hl, i, hi, e⟩
                · cases e
                · cases e; simp only [f, List.getElem?_eq_none hl, hi]
              · rcases hsplit hj with ⟨v, hv, e⟩ | ⟨_, _, _, e⟩
                · cases e
                  simp only [f, hv]
                  have hv := List.mem_of_getElem? hv
                  exact ⟨WF_prefix (Den.unk_info hpw (hvs' hv)) (h₁ v), (below_of_WF (h₁ v)).mono (by have := hlen v hv; simp only [k] at this ⊢; omega)⟩
                · cases e
              · simp only [f, List.getElem?_eq_none (show vs.length ≤ j by omega), List.getElem?_eq_none (show cs.length ≤ j - vs.length by omega)]
              · refine (Den.shift_fill (f := f) (θ := θ) hKc hpw (fun j hj => ?_) fun i hi hik => ?_).symm
                · have h₁ := List.idxOf_lt_length_of_mem (hvs hj)
                  simp only [f, List.getElem?_eq_getElem h₁, List.getElem_idxOf]
                · have h₁ := List.idxOf_lt_length_of_mem (hcs hi hik)
                  simp only [f, List.getElem?_eq_none (Nat.le_add_right vs.length _), Nat.add_sub_cancel_left, List.getElem?_eq_getElem h₁, List.getElem_idxOf]
            · rintro ⟨rfl, f, ⟨hf₁, hf₂, _⟩, rfl⟩
              let θ : Nat → Ty := fun j => if j ∈ vs then f (vs.idxOf j) else (U j).2.some
              have hθ : Sol U θ := fun j => by
                by_cases hv : j ∈ vs
                · simp only [θ, hv, ite_true]
                  have := hf₂ _ _ _ (hus₁ hv)
                  obtain ⟨rest, e₁⟩ := Den.unk_info hpw (hvs' hv)
                  have e₂ : K₀.length + ((U j).1.length - k) = (U j).1.length := by have := hlen j hv; simp only [k] at this ⊢; omega
                  rw [e₂, ← e₁] at this; exact this.1.strengthen this.2
                · simp only [θ, hv, ite_false]; exact some_WF _ _
              have := a.sound _ θ h₀ hθ fun i hi => absurd hi (Nat.not_lt_zero i)
              rw [Den.fill_closed _ hΓ] at this
              have e' : at_ K₀.length D f = d.fillIn θ := Den.shift_fill hKc hpw (fun j hj => by simp only [θ, hvs hj, ite_true]) fun i hi hik => hf₁ _ _ _ (hus₂ (hcs hi hik))
              rw [e']; exact this⟩
      else Option.none
    else Option.none
  | _ => Option.none

/-- Values make no abstract types. -/
theorem value_news : ∀ {e : ExpF} {K : List Kind} {Γ : Den} {ns : List Kind} {d : Den}, e.isValue → Typing.has e K Γ ns d → ns = []
  | .var _, _, _, _, _, _, h | .extP _ _ _, _, _, _, _, _, h | .low _, _, _, _, _, _, h | .tcon _ _, _, _, _, _, _, h | .int, _, _, _, _, _, h | .bool, _, _, _, _, _, h | .lam _, _, _, _, _, _, h | .emp, _, _, _, _, _, h | .typ _, _, _, _, _, _, h
  | .fn _ _, _, _, _, _, _, h | .ext _ _ _, _, _, _, _, _, h | .drop _ _, _, _, _, _, _, h | .dot _ _, _, _, _, _, _, h => (has_iff.mp h).1

/-- `{}` -/
def noSig : SigF := .base ⟨[], .nil, none⟩

theorem noSig_wf : noSig.WF := ⟨by decide, by decide, by simp [noSig, SigF.funLabels], by simp [noSig, SigF.sig]⟩

/-- A name for the value, below a parameter that is not used: a functor whose body is the value -/
theorem value_body {e : ExpF} {K : List Kind} {Γ a : Den} (he : e.isValue) {ns : List Kind} {b : Den} :
    Body noSig (.var 1) (.bind (.poly e Γ a) .nil) K ns b ↔ Typing.has e (K ++ []) Γ ns b := by
  constructor
  · rintro ⟨p, _, h⟩
    obtain ⟨rfl, E, h₁, h₂⟩ := has_iff.mp h
    cases h₁
    rcases h₂ with ⟨_, _, _, e', h₂⟩ | ⟨h₂, _⟩
    · cases e'; exact h₂
    · exact absurd rfl (h₂ _ _ _)
  · intro h
    obtain rfl := value_news he h
    exact ⟨.sm (.rcd .nil), ⟨.nil, ⟨.nil, rfl, rfl⟩, .inl ⟨rfl, rfl⟩, trivial⟩, has_iff.mpr ⟨rfl, _, rfl, .inl ⟨e, Γ, a, rfl, h⟩⟩⟩

/-- A value -/
def Here.value {e : ExpF} {K₀ : List Kind} {Γ₀ : Den} (H : Here e K₀ [] Γ₀) (he : e.isValue) (hΓ : Γ₀.WF (K₀ ++ [])) : Cached :=
  ⟨e, K₀, [], Γ₀, H.us, H.news, H.D, H.noCon, hΓ, H.us_wf, H.pw, H.low, fun K₂ r hr ns b => by
    have hΓ' : Γ₀.WF K₀ := by simpa using hΓ
    have := right_once (s := noSig) (e := .var 1) (Γ := .bind (.poly e Γ₀ (.sm .int)) .nil) H.noCon H.us_kind noSig_wf ⟨⟨hΓ', trivial⟩, trivial⟩ H.us_wf H.cs H.gen
      (fun ns b => (value_body he).trans (H.right ns b)) K₂ r hr ns b
    rw [Den.subst_congr up_old hΓ']
    exact (value_body he).symm.trans this⟩

/-- The body of a functor -/
def Here.body {s : SigF} {e : ExpF} {K₀ : List Kind} {Γ₀ p : Den} (H : Here e K₀ s.kinds (.bind p Γ₀)) (hs : s.WF) (hΓ : Γ₀.WF K₀) (hp : SelfF s K₀ Γ₀ p) : Cached :=
  have hpw : p.WF (K₀ ++ s.kinds) := by obtain ⟨_, _, _, h⟩ := hp; exact h
  have hb : ∀ {K : List Kind} {Γ q : Den}, SelfF s K Γ q → ∀ ns b, Body s e Γ K ns b ↔ Typing.has e (K ++ s.kinds) (.bind q Γ) ns b := fun hq ns b =>
    ⟨fun ⟨_, h, h'⟩ => by rw [← Store.Self_one h hq]; exact h', fun h => ⟨_, hq, h⟩⟩
  ⟨e, K₀, s.kinds, .bind p Γ₀, H.us, H.news, H.D, H.noCon, ⟨hpw, hΓ.weaken _⟩, H.us_wf, H.pw, H.low, fun K₂ r hr ns b => by
    have := right_once H.noCon H.us_kind hs hΓ H.us_wf H.cs H.gen (fun ns b => (hb hp ns b).trans (H.right ns b)) K₂ r hr ns b
    rw [Den.subst, Den.subst_congr up_old hΓ, ← hb (SelfF_subst hr hΓ hs (β := .tail false) trivial hp)]
    exact this⟩

/-- The parameter, for an environment without unknowns -/
def selfClosed (s : SigF) (K : List Kind) (Γ : Den) (hs : s.WF) (hΓ : Γ.WF K) : Option { p : Den // SelfF s K Γ p } :=
  if hsc : s.Scoped then
    match selfA (n := 0) (U := fun _ => ([], .ty)) s hs hsc Γ (Den.WF.pw hΓ) (Den.low_iff.mpr fun i hi => by rw [Den.WF.unks hΓ] at hi; cases hi) with
    | some (.ok _ U _ p a) =>
      if hp : p.wfB (K ++ s.kinds) = true then some ⟨p, by
        have := a.sound (fun _ => .int) (fun i => (U i).2.some) (fun _ => trivial) (fun i => some_WF _ _) fun i hi => absurd hi (Nat.not_lt_zero i)
        rwa [Den.fill_closed _ hΓ, Den.fill_closed _ (Den.wfB_ok hp)] at this⟩
      else none
    | _ => none
  else none

/-- The functors of a module -/
def Den.fcts : Den → List (SigF × ExpF × Den)
  | .fct s e Γ => [(s, e, Γ)]
  | .mod _ b => b.fcts
  | .field _ d b => d.fcts ++ b.fcts
  | .poly _ _ a => a.fcts
  | _ => []

/-- The polymorphic fields of a module -/
def Den.vals : Den → List (ExpF × Den)
  | .mod _ b => b.vals
  | .field _ d b => d.vals ++ b.vals
  | .poly e Γ a => (e, Γ) :: a.vals
  | _ => []

def bodyC (A : Algo) (K₀ : List Kind) (s : SigF) (e : ExpF) (Γ₀ : Den) : Option Cached :=
  if h : s.WF ∧ Γ₀.wfB K₀ = true then
    (selfClosed s K₀ Γ₀ h.1 (Den.wfB_ok h.2)).bind fun ⟨p, hp⟩ =>
      (A.here e K₀ s.kinds (.bind p Γ₀) ⟨by obtain ⟨_, _, _, h⟩ := hp; exact h, (Den.wfB_ok h.2).weaken _⟩).map fun H => H.body h.1 (Den.wfB_ok h.2) hp
  else none

def valueC (A : Algo) (K₀ : List Kind) (e : ExpF) (Γ₀ : Den) : Option Cached :=
  if h : e.isValue ∧ Γ₀.wfB (K₀ ++ []) = true then (A.here e K₀ [] Γ₀ (Den.wfB_ok h.2)).map fun H => H.value h.1 (Den.wfB_ok h.2) else none

/-- Signatures for `e`, which stands for `a`, and for the functors in `a`. Unknowns become constants. -/
def signatures (A : Algo) (U : Unks) (K : List Kind) (e : ExpF) (Γ a : Den) : List Cached :=
  let vs := (Γ.unks ++ a.unks).eraseDups
  let K₀ := K ++ vs.map fun v => (U v).2
  let τ : Nat → Ty := fun v => .con (K.length + vs.idxOf v)
  let bodies := (a.fillIn τ).fcts.filterMap fun (s, e, Γ₀) => bodyC A K₀ s e Γ₀
  (valueC (A.memo bodies) K₀ e (Γ.fillIn τ)).toList ++ (a.fillIn τ).vals.filterMap (fun (e, Γ₀) => valueC (A.memo bodies) K₀ e Γ₀) ++ bodies

/-! ## The algorithm -/

section
variable {n : Nat} {U : Unks} {K : List Kind}

/-- `letA`, where the algorithm for the second expression may depend on what is known about the first -/
def letF (A : Algo) (B : List Cached → Algo) (e e' : ExpF) (Γ : Den) (hΓ : Γ.PW U K) (hΓl : Γ.Low n) : AskR n U (HasShape K) fun θ ns d => Typing.has (.let_ e e') K (Γ.fillIn θ) ns d :=
  if hv : e.isValue then
    AskR.congr (Q := fun θ ns d => ∃ ms a, Typing.has e K (Γ.fillIn θ) ms a ∧ ms = [] ∧ Typing.has e' K (.bind (.poly e (Γ.fillIn θ) a) (Γ.fillIn θ)) ns d)
      (fun θ ns d _ => by
        have : Typing.has (.let_ e e') K (Γ.fillIn θ) ns d ↔ ∃ a, Typing.has e K (Γ.fillIn θ) [] a ∧ Typing.has e' K (.bind (.poly e (Γ.fillIn θ) a) (Γ.fillIn θ)) ns d := by
          rw [has_iff]; simp only [Step, hv, ite_true]
        rw [this]
        exact ⟨fun ⟨_, a, h, e, h'⟩ => ⟨a, by rw [← e]; exact h, h'⟩, fun ⟨a, h, h'⟩ => ⟨_, a, h, rfl, h'⟩⟩) <|
    .andThen (P₂ := fun θ ms a ns d => ms = [] ∧ Typing.has e' K (.bind (.poly e (Γ.fillIn θ) a) (Γ.fillIn θ)) ns d) (A.has e K Γ hΓ hΓl)
      (fun _ a θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun ms n₁ U₁ S₁ a _ hS₁ ha hal =>
    if hm : ms = [] then
      have ha' : a.PW U₁ K := by subst hm; exact PW_un ha
      have hΓ₁ := Den.sub_PW hS₁ hΓ hΓl; have hl₁ := Den.sub_low hS₁ hΓl
      ((B (signatures A U₁ K e (Γ.fillIn S₁) a)).has e' K (.bind (.poly e (Γ.fillIn S₁) a) (Γ.fillIn S₁)) ⟨⟨hΓ₁, ha'⟩, hΓ₁⟩ ⟨⟨hl₁, hal⟩, hl₁⟩).congr fun θ ns g _ => by
        simp only [Den.fillIn]; rw [Den.fill_after hS₁ θ hΓ hΓl]; simp [hm]
    else .no fun _ _ _ _ h => hm h.1
  else
    AskR.congr (Q := fun θ ns d => ∃ ms a, Typing.has e K (Γ.fillIn θ) ms a ∧ ∃ ns', ns = ms ++ ns' ∧ Typing.has e' (K ++ ms) (.bind a (Γ.fillIn θ)) ns' d)
      (fun θ ns d _ => by
        rw [has_iff]; simp only [Step, hv]
        exact ⟨fun ⟨ms, a, h, ns', e, h'⟩ => ⟨ms, a, ns', e, h, h'⟩, fun ⟨ms, a, ns', e, h, h'⟩ => ⟨ms, a, h, ns', e, h'⟩⟩) <|
    .andThen (P₂ := fun θ ms a ns d => ∃ ns', ns = ms ++ ns' ∧ Typing.has e' (K ++ ms) (.bind a (Γ.fillIn θ)) ns' d) (A.has e K Γ hΓ hΓl)
      (fun _ a θ θ₂ ns g he h => by dsimp only; rw [← Den.fill_low he hΓl]; exact h) fun ms n₁ U₁ S₁ a _ hS₁ ha hal =>
    (AskR.prepend ms ((B (signatures A U₁ (K ++ ms) e (Γ.fillIn S₁) a)).has e' (K ++ ms) (.bind a (Γ.fillIn S₁)) ⟨ha, (Den.sub_PW hS₁ hΓ hΓl).of_prefix (List.prefix_append _ _)⟩
        ⟨hal, Den.sub_low hS₁ hΓl⟩)).congr fun θ ns g _ => by
      simp only [Den.fillIn]; rw [Den.fill_after hS₁ θ hΓ hΓl]

end

/-- `Algo.next`, but for `let` -/
def Algo.nextF (A : Algo) (B : List Cached → Algo) : Algo where
  has e K _ _ Γ hΓ hΓl := match e with
    | .let_ e e' => letF A B e e' Γ hΓ hΓl
    | e => A.next.has e K Γ hΓ hΓl
  mat := A.next.mat

def fast : Nat → List Cached → Algo
  | 0, _ => .none
  | f + 1, C => ((fast f C).nextF fun C' => fast f (C' ++ C)).memo C

/-! ## Whole programs -/

def inferFast (f : Nat) (e : ExpF) : Option (Option SchemeF) := (fast f []).infer e

/-- **The answers of `inferFast` are right and complete.** -/
theorem fast_some {f : Nat} {e : ExpF} {σ : SchemeF} (h : inferFast f e = some (some σ)) (ns : List Kind) (d : Den) : HasDen e [] .nil ns d ↔ σ.Inst ns d := Algo.infer_some h ns d

theorem fast_none {f : Nat} {e : ExpF} (h : inferFast f e = some none) (ns : List Kind) (d : Den) : ¬ HasDen e [] .nil ns d := Algo.infer_none h ns d

/-- `inferFast` and `infer` find schemes with the same instances. -/
theorem fast_agree {f f' : Nat} {e : ExpF} {σ σ' : SchemeF} (h : inferFast f e = some (some σ)) (h' : infer f' e = some (some σ')) (ns : List Kind) (d : Den) : σ.Inst ns d ↔ σ'.Inst ns d := by
  rw [← fast_some h, ← infer_some h']

/-- The type of a program, or nothing if it has none. If `inferFast` gives up, which we have not seen, `principal` answers. -/
def principalFast (e : ExpF) (he : e.Deep) (f : Nat := 1000) : Option SchemeF := match inferFast f e with | some r => r | none => principal e he

theorem principalFast_some {e : ExpF} {he : e.Deep} {f : Nat} {σ : SchemeF} (h : principalFast e he f = some σ) (ns : List Kind) (d : Den) : HasDen e [] .nil ns d ↔ σ.Inst ns d := by
  unfold principalFast at h
  split at h
  · next r hr => subst h; exact fast_some hr ns d
  · exact principal_some h ns d

theorem principalFast_none {e : ExpF} {he : e.Deep} {f : Nat} (h : principalFast e he f = none) (ns : List Kind) (d : Den) : ¬ HasDen e [] .nil ns d := by
  unfold principalFast at h
  split at h
  · next r hr => subst h; exact fast_none hr ns d
  · exact principal_none h ns d

end OneML.Principal
